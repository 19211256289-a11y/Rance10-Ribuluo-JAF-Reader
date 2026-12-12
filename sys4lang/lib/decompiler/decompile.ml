(* Copyright (C) 2024 kichikuou <KichikuouChrome@gmail.com>
 *
 * This program is free software; you can redistribute it and/or modify
 * it under the terms of the GNU General Public License as published by
 * the Free Software Foundation; either version 2 of the License, or
 * (at your option) any later version.
 *
 * This program is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU General Public License for more details.
 *
 * You should have received a copy of the GNU General Public License
 * along with this program; if not, see <http://gnu.org/licenses/>.
 *)

open Base
open Loc
open Ast

let collect_lambdas lambdas parent body =
  let acc = ref [] in
  Ast.walk body ~expr_cb:(function
    | BoundMethod (_, ({ kind = Lambda; _ } as f)) ->
        let f = Hashtbl.find_exn lambdas f.id in
        f.CodeSection.parent <- Some parent;
        acc := f :: !acc
    | _ -> ());
  List.rev !acc

(* HACK: In the Darknesshero Rance mod, damageall/quakeall/healall use an
   array<tagBattleBusho> as an array of nullable references.  For example, the
   essential bytecode sequence

     batnums; i; REF; DELETE; PUSH -1; ASSIGN

   releases the object referenced by batnums[i] and stores NULL in that array
   slot.  The VM supports this, but JAF/sys4c cannot express reference
   assignment to a struct-array element directly.  Rewrite the temporary to the
   representation used by the original Rance7.ain instead.  In source-like
   notation, the transformation is:

     // DHR semantics; the assignment itself is not valid JAF.
     array@tagBattleBusho batnums[6]; batnums[i] <- value;
       =>
     // Valid JAF accepted by sys4c.
     array@RefTagBattleBusho batnums[6]; batnums[i].value <- value;

   RefTagBattleBusho contains a single `ref tagBattleBusho value` member, so
   this preserves the references held by the array while producing valid JAF. *)
let rewrite_dhr_battle_busho_array (f : CodeSection.function_t) stmt =
  let affected_function =
    List.mem
      [ "tagBattle@damageall"; "tagBattle@quakeall"; "tagBattle@healall" ]
      f.func.name ~equal:String.equal
  in
  if not affected_function then stmt
  else
    match
      ( Hashtbl.find Ain.ain.struct_by_name "tagBattleBusho",
        Hashtbl.find Ain.ain.struct_by_name "RefTagBattleBusho" )
    with
    | Some busho, Some wrapper -> (
        match
          ( Array.find_mapi f.func.vars ~f:(fun i v ->
                match v with
                | { name = "batnums"; type_ = Type.Array (Type.Struct sno); _ }
                  when sno = busho.id ->
                    Some (i, v)
                | _ -> None),
            Array.find_mapi wrapper.members ~f:(fun i v ->
                match v with
                | { name = "value"; type_ = Type.Ref (Type.Struct sno); _ }
                  when sno = busho.id ->
                    Some (i, v)
                | _ -> None) )
        with
        | Some (var_index, old_var), Some (value_index, _) ->
            let new_var =
              { old_var with type_ = Type.Array (Type.Struct wrapper.id) }
            in
            let is_old_var v = phys_equal v old_var || Poly.equal v old_var in
            let is_new_array = function
              | Load (Var (LocalPage, v)) -> phys_equal v new_var
              | _ -> false
            in
            let member_slot array index =
              Slot
                ( Load (Slot (array, index)),
                  Number (Int32.of_int_exn value_index) )
            in
            let rewrite_expr = function
              | Load (Var (LocalPage, v)) when is_old_var v ->
                  Load (Var (LocalPage, new_var))
              | RefTo (Var (LocalPage, v)) when is_old_var v ->
                  RefTo (Var (LocalPage, new_var))
              | Call (Builtin (op, Var (LocalPage, v)), args) when is_old_var v
                ->
                  Call (Builtin (op, Var (LocalPage, new_var)), args)
              | Load (Slot (array, index)) when is_new_array array ->
                  Load (member_slot array index)
              | RefTo (Slot (array, index)) when is_new_array array ->
                  RefTo (member_slot array index)
              | AssignOp (op, Slot (array, index), rhs) when is_new_array array
                ->
                  AssignOp (op, member_slot array index, rhs)
              | expr -> expr
            in
            let stmt = Ast.map_expr stmt ~f:rewrite_expr in
            let stmt =
              Ast.map_stmt stmt ~f:(function
                | VarDecl (v, init) when is_old_var v -> VarDecl (new_var, init)
                | stmt -> stmt)
            in
            f.func.vars.(var_index) <- new_var;
            Stdio.eprintf
              "Warning: Rewriting %s's array<tagBattleBusho> temporary as "
              f.func.name;
            Stdio.eprintf "array<RefTagBattleBusho>\n";
            stmt
        | _ -> stmt)
    | _ -> stmt

(* The compiler's <dummy> variables that are still read after the transforms:
   bytecode that the compiler did not generate (a hand-edited foreach loop,
   for example) uses them like ordinary variables. *)
let leaked_dummies body =
  let vars = ref [] in
  Ast.walk body ~lvalue_cb:(function
    | Var (LocalPage, v)
      when Ain.Variable.is_dummy v && not (Stdlib.List.memq v !vars) ->
        vars := v :: !vars
    | _ -> ());
  !vars

(* A goto without a label: hand-written bytecode jumps into the middle of
   what looks like an expression of the compiler (an arm of `c ? a : b`), and
   the blocks of the expression became one statement. That statement is
   decompiled again in spill mode. *)
let check_labels (body : Ast.statement loc) =
  let labels = ref [] and gotos = ref [] in
  Ast.walk_statement body ~f:(function
    | Label (Address a) -> labels := a :: !labels
    | Goto (a, _) -> gotos := a :: !gotos
    | _ -> ());
  (match
     List.find !gotos ~f:(fun a -> not (List.mem !labels a ~equal:( = )))
   with
  | None -> ()
  | Some target ->
      (* the innermost statement that contains the address *)
      let rec find (s : Ast.statement loc) =
        let inside (s : Ast.statement loc) =
          s.addr <= target && target < s.end_addr
        in
        let first l = List.find_map l ~f:find in
        let sub =
          match s.txt with
          | Block stmts -> first stmts
          | IfElse (_, a, b) -> first [ a; b ]
          | While (_, b) | DoWhile (b, _) | Switch (_, _, b) -> find b
          | For (i, _, _, b) -> first (Option.to_list i @ [ b ])
          | ForEach { body; _ } -> find body
          | _ -> None
        in
        match sub with
        | Some _ -> sub
        | None -> if inside s then Some (s.addr, s.end_addr) else None
      in
      let whole = (0, Int.max_value) in
      let mem r = List.mem !BasicBlock.spill_ranges r ~equal:Poly.equal in
      let range =
        match find body with Some r when not (mem r) -> r | _ -> whole
      in
      if not (mem whole) then raise (BlockEval.Need_spill (fst range, snd range)));
  body

(* Hand-written bytecode (ain v11+): the class of the object whose handle an
   int variable holds (see TypeAnalysis.handle_classes). Evidence, in the
   bytecode of each function:
     - a method called on the variable (`v; PUSH method; ... CALLMETHOD`),
     - a delegate called on a member of it (`v; PUSH k; REF; ... DG_CALLBEGIN`),
     - an object assigned to it (`PUSHLOCALPAGE; PUSH v; <NEW S | call returning
       S>; ASSIGN`), also the int result of a function that returns a handle,
     - for a parameter, the argument of a call (`v; CALLFUNC f`, `g(); CALLFUNC f`).
   Conflicting evidence leaves the variable without a class. *)
let find_handle_classes (funcs : CodeSection.function_t list) =
  let open Instructions in
  let tbl = TypeAnalysis.handle_classes in
  Hashtbl.clear tbl;
  let bad = Hash_set.Poly.create () in
  let changed = ref true in
  let note fid v s =
    if not (Hash_set.mem bad (fid, v)) then
      match Hashtbl.find tbl (fid, v) with
      | None ->
          Hashtbl.set tbl ~key:(fid, v) ~data:s;
          changed := true
      | Some s' when s' = s -> ()
      | Some _ ->
          Hashtbl.remove tbl (fid, v);
          Hash_set.add bad (fid, v);
          changed := true
  in
  let rets = Hashtbl.create (module Int) in   (* function -> struct of the returned handle *)
  let struct_of_type : Ain.type_t -> int option = function
    | Struct s | Ref (Struct s) when s >= 0 -> Some s
    | _ -> None
  in
  let is_int_var (f : Ain.Function.t) v =
    v >= 0 && v < Array.length f.vars && (match f.vars.(v).type_ with Int -> true | _ -> false)
  in
  let owner_of_dg dg =
    match String.rsplit2 Ain.ain.delg.(dg).name ~on:':' with
    | Some (prefix, _) ->
        Option.map
          (Hashtbl.find Ain.ain.struct_by_name (String.chop_suffix_if_exists prefix ~suffix:":"))
          ~f:(fun (s : Ain.Struct.t) -> s.id)
    | None -> None
  in
  let method_owner n =
    if n < 0 || n >= Array.length Ain.ain.func then None
    else
      let f = Ain.ain.func.(n) in
      match f.kind with
      | Lambda -> None
      | _ -> (
          match (Ain.Function.parse_name f).struct_name with
          | Some name -> Option.map (Hashtbl.find Ain.ain.struct_by_name name) ~f:(fun s -> s.id)
          | None -> None)
  in
  (* the struct of the value that the instructions before position j leave on
     the stack: a call result or a new object (after `SWAP; DELETE` pairs) *)
  let rec value_struct (fn : Ain.Function.t) (c : instruction array) j =
    if j < 0 then None
    else
      match c.(j) with
      | DELETE when j >= 1 && Poly.equal c.(j - 1) SWAP -> value_struct fn c (j - 2)
      (* `DUP; SP_INC`: the value keeps a reference of its own (`__sp_inc`) *)
      | SP_INC when j >= 1 && Poly.equal c.(j - 1) DUP -> value_struct fn c (j - 2)
      (* `PUSHLOCALPAGE; SWAP; PUSH v; SWAP; ASSIGN`: the value stored in the
         temporary v (sys4c's <dummy> of a call result) stays on the stack *)
      | ASSIGN when j >= 4 -> (
          match (c.(j - 4), c.(j - 3), c.(j - 2), c.(j - 1)) with
          | PUSHLOCALPAGE, SWAP, PUSH v, SWAP ->
              let v = Int32.to_int_exn v in
              if v >= 0 && v < Array.length fn.vars then struct_of_type fn.vars.(v).type_ else None
          | _ -> None)
      | NEW (s, _) -> Some s
      | CALLMETHOD _ -> None (* the method is not known here *)
      | CALLFUNC g -> (
          match struct_of_type Ain.ain.func.(g).return_type with
          | Some s -> Some s
          | None -> Hashtbl.find rets g)
      | REF when j >= 2 -> (
          match (c.(j - 2), c.(j - 1)) with
          | PUSHLOCALPAGE, PUSH v when is_int_var fn (Int32.to_int_exn v) ->
              Hashtbl.find tbl (fn.id, Int32.to_int_exn v)
          | _ -> None)
      | _ -> None
  in
  (* the method that a CALLMETHOD at position j calls: the nearest `PUSH n` of
     a method before it, at the same depth is not tracked; good enough for the
     return type *)
  let callmethod_struct (c : instruction array) j =
    let rec back k steps =
      if k < 0 || steps > 40 then None
      else
        match c.(k) with
        | PUSH n when (match method_owner (Int32.to_int_exn n) with Some _ -> true | None -> false)
                      && k + 1 < Array.length c
                      && not (Poly.equal c.(k + 1) REF) ->
            struct_of_type Ain.ain.func.(Int32.to_int_exn n).return_type
        | _ -> back (k - 1) (steps + 1)
    in
    back (j - 1) 0
  in
  let scan (f : CodeSection.function_t) =
    let fn = f.func in
    let c = Array.of_list (List.map f.code ~f:(fun (i : instruction Loc.loc) -> i.txt)) in
    let n = Array.length c in
    let last_lvalue = ref None in   (* the most recent `PUSHLOCALPAGE; PUSH v` not followed by REF *)
    for i = 0 to n - 1 do
      (match (c.(i), if i + 2 < n then Some (c.(i + 1), c.(i + 2)) else None) with
      | PUSHLOCALPAGE, Some (PUSH v, nxt) when is_int_var fn (Int32.to_int_exn v) -> (
          let v = Int32.to_int_exn v in
          match nxt with
          | REF -> (
              (* a load of v: what is done with it? *)
              if i + 3 < n then
                match c.(i + 3) with
                | PUSH k when i + 4 < n && Poly.equal c.(i + 4) REF ->
                    (* v.member: a delegate called on it? *)
                    let rec find_dg j =
                      if j < n && j < i + 14 then
                        match c.(j) with
                        | DG_CALLBEGIN dg -> Option.iter (owner_of_dg dg) ~f:(note fn.id v)
                        | _ -> find_dg (j + 1)
                    in
                    ignore k;
                    find_dg (i + 5)
                | PUSH m -> (
                    match method_owner (Int32.to_int_exn m) with
                    | Some s when i + 4 < n
                                  && (match c.(i + 4) with
                                      | ADD | SUB | MUL | DIV | MOD | EQUALE | NOTE | LT | GT | LTE | GTE
                                      | ASSIGN | AND | OR | XOR -> false
                                      | _ -> true) ->
                        note fn.id v s
                    | _ -> ())
                | CALLFUNC g -> (
                    (* passed as the last argument of g *)
                    let gf = Ain.ain.func.(g) in
                    let args = List.filter (Ain.Function.args gf) ~f:(fun (a : Ain.Variable.t) ->
                        match a.type_ with Void -> false | _ -> true) in
                    match List.last args, Hashtbl.find tbl (fn.id, v) with
                    | Some _, Some s ->
                        let idx = gf.nr_args - 1 in
                        if is_int_var gf idx then note gf.id idx s
                    | _ -> ())
                | _ -> ())
          | _ -> last_lvalue := Some v)
      | _ -> ());
      (match c.(i) with
      | ASSIGN -> (
          match !last_lvalue with
          | Some v -> (
              let s =
                match value_struct fn c (i - 1) with
                | Some s -> Some s
                | None -> (
                    match c.(i - 1) with
                    | CALLMETHOD _ -> callmethod_struct c (i - 1)
                    | DELETE when i >= 2 && Poly.equal c.(i - 2) SWAP ->
                        (* `...CALLMETHOD; SWAP; DELETE` *)
                        if i >= 3 then (match c.(i - 3) with CALLMETHOD _ -> callmethod_struct c (i - 3) | _ -> None)
                        else None
                    | _ -> None)
              in
              Option.iter s ~f:(note fn.id v);
              last_lvalue := None)
          | None -> ())
      | RETURN when (match fn.return_type with Int -> true | _ -> false) -> (
          let s =
            match value_struct fn c (i - 1) with
            | Some s -> Some s
            | None -> (
                match c.(i - 1) with
                | CALLMETHOD _ -> callmethod_struct c (i - 1)
                | DELETE when i >= 3 && Poly.equal c.(i - 2) SWAP -> (
                    match c.(i - 3) with CALLMETHOD _ -> callmethod_struct c (i - 3) | _ -> None)
                | _ -> None)
          in
          match s with
          | Some s -> (
              match Hashtbl.find rets fn.id with
              | None -> Hashtbl.set rets ~key:fn.id ~data:s; changed := true
              | Some s' when s' = s -> ()
              | Some _ -> ())
          | None -> ())
      | CALLFUNC f2 when i >= 1 -> (
          (* g(); CALLFUNC f2: the handle that g returns is the last argument *)
          match c.(i - 1) with
          | CALLFUNC g -> (
              match Hashtbl.find rets g with
              | Some s ->
                  let gf = Ain.ain.func.(f2) in
                  let idx = gf.nr_args - 1 in
                  if idx >= 0 && is_int_var gf idx then note gf.id idx s
              | None -> ())
          | _ -> ())
      | _ -> ())
    done
  in
  let rounds = ref 0 in
  while !changed && !rounds < 5 do
    changed := false;
    Int.incr rounds;
    List.iter funcs ~f:scan
  done

(* Hand-written bytecode (ain v11+) uses PUSHSTRUCTPAGE in a function that is
   not a method: the object of the calling method (code copied from a method
   into a function). Its class is not recorded anywhere; it is taken from a
   delegate member that the code calls (`this.<Event>()` names the delegate
   type Class::DG_...), or from the name of the function (Class::Name). All
   the members that the code uses must exist in the class. *)
let caller_this_class (f : CodeSection.function_t) : Ain.Struct.t option =
  match f.owner with
  | Some (Struct _) -> None
  | _ when Ain.ain.vers < 11 -> None
  | _ ->
      let members = ref [] and classes = ref [] in
      let class_of name =
        match String.rsplit2 name ~on:':' with
        | Some (prefix, _) ->
            Hashtbl.find Ain.ain.struct_by_name
              (String.chop_suffix_if_exists prefix ~suffix:":")
        | None -> None
      in
      let open Instructions in
      let rec scan = function
        | { txt = PUSHSTRUCTPAGE; _ } :: ({ txt = PUSH n; _ } :: rest as tl) ->
            members := Int32.to_int_exn n :: !members;
            (match rest with
            | { txt = REF; _ } :: { txt = DG_CALLBEGIN dg; _ } :: _ ->
                Option.iter (class_of Ain.ain.delg.(dg).name) ~f:(fun s ->
                    classes := s :: !classes)
            | _ -> ());
            scan tl
        | { txt = PUSHSTRUCTPAGE; _ } :: tl ->
            members := -1 :: !members;
            scan tl
        | _ :: tl -> scan tl
        | [] -> ()
      in
      scan f.code;
      (* a lambda: the function that encloses it *)
      let rec host (f : CodeSection.function_t) =
        match f.parent with Some p -> host p | None -> f
      in
      (* `PUSHSTRUCTPAGE; PUSH S@m; ...; CALLMETHOD`: a method of S called
         without an object (the original compiler, in a lambda of a function
         S::f) *)
      let is_method (s : Ain.Struct.t) n =
        n >= 0
        && n < Array.length Ain.ain.func
        && String.is_prefix Ain.ain.func.(n).name ~prefix:(s.name ^ "@")
      in
      if List.is_empty !members then None
      else
        let cls =
          match !classes with
          | s :: rest when List.for_all rest ~f:(fun s' -> phys_equal s s') ->
              Some s
          | _ :: _ -> None
          | [] -> class_of (host f).func.name
        in
        Option.filter cls ~f:(fun (s : Ain.Struct.t) ->
            List.for_all !members ~f:(fun n ->
                n < Array.length s.members || is_method s n))

let rec decompile_function ~lambdas (f : CodeSection.function_t) =
  let caller_this = caller_this_class f in
  BasicBlock.caller_this := caller_this;
  Option.iter caller_this ~f:(fun s ->
      Hashtbl.set CodeGen.caller_this ~key:f.func.id ~data:s.name);
  let struc =
    match f.owner with Some (Struct s) -> Some s | _ -> caller_this
  in
  BasicBlock.named_dummies := [];
  (* SYS4DC_SPILL_ALL=1: spill mode for whole functions from the start (for
     debugging) *)
  let spill_all = Option.is_some (Stdlib.Sys.getenv_opt "SYS4DC_SPILL_ALL") in
  BasicBlock.spill_ranges := (if spill_all then [ (0, Int.max_value) ] else []);
  BasicBlock.clear_seeds ();
  BlockEval.spill_enabled := spill_all;
  BlockEval.forced_temps := [];
  let run_once () =
    BlockEval.lint_buffer := [];
    BasicBlock.create f
    |> BasicBlock.generate_var_decls f.func
    |> ControlFlow.analyze
    |> (fun body -> if Ain.ain.vers >= 11 then check_labels body else body)
    |> BasicBlock.prepend_var_decls f.func
    |> BasicBlock.prepend_named_dummy_decls f.func
    |> rewrite_dhr_battle_busho_array f
    |> (new TypeAnalysis.analyzer f.func struc)#analyze_statement
    |> Transform.apply_all_transforms
    |> Transform.declare_undeclared_locals f.func
    |> Transform.rename_shadowing_vars f.func
  in
  (* Bytecode that the compiler did not generate is decompiled again in spill
     mode (see BlockEval), which the failures widen step by step. *)
  let trace = Option.is_some (Stdlib.Sys.getenv_opt "SYS4DC_TRACE_BB") in
  let rec run retries =
    try run_once () with
    | e when trace && retries > 0 && (
        Stdio.eprintf "RETRY %s: %s\n" f.func.name
          (String.prefix (String.tr ~target:'\n' ~replacement:' ' (Exn.to_string e)) 200);
        false) -> assert false
    | BlockEval.Need_spill (a, b) when retries > 0 ->
        BlockEval.spill_enabled := true;
        BasicBlock.spill_ranges :=
          (* a function that needs many ranges is hand-written as a whole *)
          (if List.length !BasicBlock.spill_ranges >= 80 then
             [ (0, Int.max_value) ]
           else (a, b) :: !BasicBlock.spill_ranges);
        run (retries - 1)
    | BlockEval.Need_force (target, pos) when retries > 0 ->
        BlockEval.spill_enabled := true;
        BlockEval.forced_temps := (target, pos) :: !BlockEval.forced_temps;
        run (retries - 1)
    (* any failure of the analysis (Option.value_exn, too) *)
    | e
      when (not !BlockEval.spill_enabled)
           && retries > 0
           && match e with Stack_overflow | Out_of_memory -> false | _ -> true
      ->
        BlockEval.spill_enabled := true;
        run (retries - 1)
  in
  let run () =
    try run 3000 with
    | Failure msg
      when Ain.ain.vers >= 11
           && (not !BasicBlock.tolerate_junk)
           && String.is_substring msg ~substring:"stack depth mismatch" ->
        (* hand-written bytecode that leaves a value on the stack (a missing
           POP): decompiled as if the value was dropped *)
        Stdio.eprintf
          "Warning: %s: a path leaves a value on the stack (%s); decompiled as \
           if it was dropped\n"
          f.func.name
          (String.tr ~target:'\n' ~replacement:' ' msg);
        BasicBlock.tolerate_junk := true;
        BasicBlock.spill_ranges := [];
        BasicBlock.clear_seeds ();
        BlockEval.spill_enabled := false;
        BlockEval.forced_temps := [];
        Exn.protect
          ~f:(fun () -> run 3000)
          ~finally:(fun () -> BasicBlock.tolerate_junk := false)
  in
  (* Leaked dummies get a name of their own and are decompiled as ordinary
     variables. *)
  let rec with_named_dummies retries =
    let body = run () in
    match leaked_dummies body with
    | _ :: _ as leaked when retries > 0 ->
        Array.iteri f.func.vars ~f:(fun i v ->
            if Stdlib.List.memq v leaked then (
              let v = { v with name = Printf.sprintf "_tmp%d" i } in
              f.func.vars.(i) <- v;
              BasicBlock.named_dummies := v :: !BasicBlock.named_dummies));
        with_named_dummies (retries - 1)
    | _ -> body
  in
  let body = with_named_dummies 3 in
  List.iter (List.rev !BlockEval.lint_buffer) ~f:(Stdio.eprintf "%s");
  BlockEval.lint_buffer := [];
  BasicBlock.named_dummies := [];
  BlockEval.spill_enabled := false;
  let lambdas =
    collect_lambdas lambdas f body |> List.map ~f:(decompile_function ~lambdas)
  in
  let struc = match f.owner with Some (Struct s) -> Some s | _ -> None in
  CodeGen.{ func = f.func; struc; name = f.name; body; lambdas }

let inspect_function (f : CodeSection.function_t) ~lambdas ~print_addr =
  (try
     Stdio.printf "BasicBlock representation:
%s

"
       ([%show: BasicBlock.t list] (BasicBlock.create f))
   with _ -> ());
  (* the same steps as the decompilation of the whole file, with the
     retries for hand-written bytecode *)
  let func = decompile_function ~lambdas f in
  let printer = new CodeGen.code_printer ~print_addr "" in
  printer#print_function func;
  Stdio.printf "
Decompiled code:
%s
" (Buffer.contents printer#get_buffer);
  func

let to_variable_list vars =
  List.map (Array.to_list vars) ~f:CodeGen.from_ain_variable

type analyzed_initializer_function = {
  is_empty : bool;
  vtable : int array option;
  vars : CodeGen.variable list;
}

let analyze_initializer_function stmt vars =
  let stmts =
    match stmt with
    | { txt = Ast.Block stmts; _ } -> List.rev stmts
    | _ -> [ stmt ]
  in
  let h_dims = Stdlib.Hashtbl.create (Array.length vars) in
  let h_initvals = Stdlib.Hashtbl.create (Array.length vars) in
  let vtable = ref [||] in
  List.iter stmts ~f:(function
    | {
        txt =
          Expression (Call (Builtin (Instructions.A_ALLOC, Var (_, v)), dims));
        _;
      } ->
        Stdlib.Hashtbl.add h_dims v dims
    | {
        txt =
          Expression
            (Call
               ( HllFunc ("Array", { name = "Alloc"; _ }),
                 Load (Var (_, v)) :: dims ));
        _;
      } -> (
        let dims =
          List.take_while dims ~f:(function Number -1l -> false | _ -> true)
        in
        match (v.name, dims) with
        | "<vtable>", [ Number len ] ->
            vtable := Array.create ~len:(Int32.to_int_exn len) (-1)
        | _ -> Stdlib.Hashtbl.add h_dims v dims)
    | {
        txt =
          Expression
            (AssignOp
               (ASSIGN, Elem (Load (Var (StructPage, v)), Number i), Number m));
        _;
      }
      when String.equal v.name "<vtable>" ->
        !vtable.(Int32.to_int_exn i) <- Int32.to_int_exn m
    | {
        txt = Expression (AssignOp (_, Var ((StructPage | GlobalPage), v), e));
        _;
      }
      when Ain.ain.vers >= 12 ->
        Stdlib.Hashtbl.add h_initvals v e
    | { txt = Expression (Call (Function f, [])); _ }
      when String.is_prefix f.name ~prefix:"__sys4c_patch_global_init_" ->
        ()
    | stmt ->
        Printf.failwithf "unexpected statement in initializer function: %s"
          (Ast.show_statement stmt.txt)
          ());
  {
    is_empty = List.is_empty stmts;
    vars =
      List.map (Array.to_list vars) ~f:(fun v ->
          let var = CodeGen.from_ain_variable v in
          {
            var with
            dims =
              (match Stdlib.Hashtbl.find_opt h_dims v with
              | None -> var.dims
              | Some dims -> dims);
            initval =
              Option.first_some
                (Stdlib.Hashtbl.find_opt h_initvals v)
                var.initval;
          });
    vtable = (if Array.is_empty !vtable then None else Some !vtable);
  }

let extract_enum_values = function
  | Ast.Return (Some e) ->
      let rec extract = function
        | Ast.TernaryOp (BinaryOp (EQUALE, _, EnumValue (_, n)), String s, rest)
          ->
            (s, n) :: extract rest
        | String "" -> []
        | _ -> failwith "unexpected expression in enum stringifier"
      in
      extract e
  | _ -> failwith "unexpected statement in enum stringifier"

type decompiled_ain = {
  structs : CodeGen.struct_t array;
  globals : CodeGen.variable list;
  global_lambdas : CodeGen.function_t list;
  enums : CodeGen.enum_t array;
  srcs : (string * CodeGen.function_t list) list;
  ain_minor_version : int;
}

(* Ain 6 minor versions:
   - 6.0: Alice 2010, Shaman's Sanctuary, Daiteikoku, Rance Quest
   - 6.10 (DELG introduced): Oyako Rankan, Pastel Chime 3, Drapeko, Rance 01
   - 6.20 (MSG1 introduced): Rance 9, Blade Briders
   - 6.30 (SH_LOCALREF and other instructions removed): Evenicle, Rance 03 *)
let determine_ain_minor_version code =
  let has_sh_localref code =
    List.exists code ~f:(function
      | { txt = Instructions.SH_LOCALREF _; _ } -> true
      | _ -> false)
  in
  if Ain.ain.vers <> 6 then 0
  else if Array.is_empty Ain.ain.delg then 0
  else if Option.is_none Ain.ain.msg1_uk then 10
  else if has_sh_localref code then 20
  else 30

let is_rance7_bad_function (f : CodeGen.function_t) =
  match f with
  | {
      struc = Some {name = "tagBusho"; _};
      name = "getSp";
      body = { txt = (Block [{txt = Return (Some (Load (Var (StructPage, {name = "m_sName"; _ })))); _ }]); _ }; _
    } -> true
  | _ -> false
[@@ocamlformat "disable"]

let process_generated_constructors (structs : CodeGen.struct_t array)
    (parsed : CodeSection.t) =
  {
    parsed with
    files =
      List.map parsed.files ~f:(fun (fname, funcs) ->
          let funcs =
            List.filter funcs ~f:(fun func ->
                match func with
                | {
                 CodeSection.owner = Some (Struct struc);
                 name = "0" | "2";
                 _;
                } -> (
                    try
                      let f = decompile_function ~lambdas:parsed.lambdas func in
                      let inits =
                        analyze_initializer_function f.body struc.members
                      in
                      if String.equal f.name "2" || not inits.is_empty then (
                        let s = structs.(struc.id) in
                        s.members <- inits.vars;
                        Option.iter inits.vtable ~f:(fun vt ->
                            Ain.ain.strt.(struc.id).vtable <- vt);
                        s.initval_lambdas <- f.lambdas;
                        (* a constructor that only initializes members is shown
                           as the initializers, but it is a function of the
                           class: keep its declaration (no body), so that
                           `new S()` finds it *)
                        if String.equal f.name "0" then
                          s.methods <-
                            {
                              f with
                              body = { txt = Block []; addr = -1; end_addr = -1 };
                              lambdas = [];
                            }
                            :: s.methods;
                        false)
                      else true
                    with _ -> true)
                | _ -> true)
          in
          (fname, funcs));
  }

(* Ain v1 scenario labels (SLBL section) are not recorded in the FUNC table.
   Each label points to bare code that is a single `CALLFUNC <func>` (no args),
   and the decompiler drops that bare code as junk. Here we synthesize a
   `#name() { Func(); }` label function directly from the SLBL entry and the one
   instruction it points to, then place it right before the called function in
   the same source file. *)
let synthesize_scenario_labels code srcs =
  if Array.is_empty Ain.ain.slbl then srcs
  else begin
    let addr_to_insn = Hashtbl.create (module Int) in
    List.iter code ~f:(fun (insn : Instructions.instruction loc) ->
        Hashtbl.set addr_to_insn ~key:insn.addr ~data:insn.txt);
    let labels_by_func = Hashtbl.create (module Int) in
    Array.iter Ain.ain.slbl ~f:(fun (sl : Ain.ScenarioLabel.t) ->
        let addr = Int32.to_int_exn sl.address in
        let func_id =
          match Hashtbl.find addr_to_insn addr with
          | Some (Instructions.CALLFUNC n) -> n
          | _ ->
              Printf.failwithf
                "scenario label \"%s\" at 0x%x is not a single CALLFUNC" sl.name
                addr ()
        in
        let called = Ain.ain.func.(func_id) in
        if called.nr_args <> 0 then
          Printf.failwithf
            "scenario label \"%s\" calls %s, which takes arguments" sl.name
            called.name ();
        let label_func : Ain.Function.t =
          {
            id = -1;
            address = addr;
            name = sl.name;
            kind = Label;
            capture = false;
            return_type = Void;
            vars = [||];
            nr_args = 0;
            crc = 0l;
          }
        in
        let call =
          {
            txt = Ast.Expression (Call (Function called, []));
            addr;
            end_addr = addr;
          }
        in
        let body = { txt = Ast.Block [ call ]; addr; end_addr = addr } in
        let f =
          CodeGen.
            {
              func = label_func;
              struc = None;
              name = sl.name;
              body;
              lambdas = [];
            }
        in
        Hashtbl.add_multi labels_by_func ~key:func_id ~data:f);
    let srcs =
      List.map srcs ~f:(fun (fname, funcs) ->
          let funcs =
            List.concat_map funcs ~f:(fun (func : CodeGen.function_t) ->
                match Hashtbl.find labels_by_func func.func.id with
                | Some labels ->
                    Hashtbl.remove labels_by_func func.func.id;
                    labels @ [ func ]
                | None -> [ func ])
          in
          (fname, funcs))
    in
    Hashtbl.iter_keys labels_by_func ~f:(fun func_id ->
        Stdio.eprintf
          "Warning: scenario label target function %s not found in output\n"
          Ain.ain.func.(func_id).name);
    srcs
  end

(* Hand-written bytecode: a function that is declared void but returns a
   value (`PUSH n; RETURN`), which its hand-written callers use. It is
   decompiled, with its callers, as a function that returns an int. *)
let fix_void_functions_returning_values (code : Instructions.instruction loc list)
    =
  let stack = ref [] in
  let prev = ref None in
  List.iter code ~f:(fun insn ->
      (match (insn.txt, !stack, !prev) with
      | FUNC n, _, _ -> stack := n :: !stack
      | ENDFUNC _, _ :: rest, _ -> stack := rest
      | RETURN, n :: _, Some ((Instructions.PUSH _ | S_PUSH _) as value) -> (
          let f = Ain.ain.func.(n) in
          match (f.return_type, value) with
          (* a string: only for a function that is not a method (the code of
             a method can have the RETURN of a string lambda) *)
          | Void, S_PUSH _ when String.mem f.name '@' -> ()
          | Void, _ ->
              let (t : Ain.type_t), tname =
                match value with
                | S_PUSH _ -> (String, "string")
                | _ -> (Int, "int")
              in
              Stdio.eprintf
                "Warning: %s is declared void but returns a value; treating it \
                 as %s\n"
                f.name tname;
              Ain.ain.func.(n) <- { f with return_type = t }
          | _ -> ())
      | _ -> ());
      prev := Some insn.txt)

(* Methods that the class declaration must show although they are not
   decompiled as methods (AIN v11+): a method without code although the
   function table gives it an address (the hand-edited AIN dropped the code;
   calls to it remain), and a lambda that hand-written bytecode calls directly
   (`this.<lambda : S@f()(20, 36)>()`, by its AIN name, in another function or
   outside the expression that defines it). [has_code]: the functions that
   the code section contains. *)
let declare_undecompiled_methods (structs : CodeGen.struct_t array) has_code
    srcs =
  let add (func : Ain.Function.t) =
    match CodeSection.parse_method_name func.name with
    | Some (Struct s), name ->
        let st = structs.(s.id) in
        if
          not
            (List.exists st.methods ~f:(fun (m : CodeGen.function_t) ->
                 m.func.id = func.id))
        then
          st.methods <-
            CodeGen.
              {
                func;
                struc = Some s;
                name;
                body = { txt = Block []; addr = -1; end_addr = -1 };
                lambdas = [];
              }
            :: st.methods
    | _ -> ()
  in
  Array.iter Ain.ain.func ~f:(fun (func : Ain.Function.t) ->
      if
        func.address > 0
        && (not (phys_equal func.kind Lambda))
        && not (Hash_set.mem has_code func.id)
      then add func);
  let rec called_lambdas (f : CodeGen.function_t) =
    Ast.walk f.body ~expr_cb:(function
      | Call ((Method (_, func) | Function func), _)
        when phys_equal func.kind Lambda ->
          add func
      | _ -> ());
    List.iter f.lambdas ~f:called_lambdas
  in
  List.iter srcs ~f:(fun (_, funcs) -> List.iter funcs ~f:called_lambdas)

let decompile ~move_to_original_file ~continue_on_error =
  let code = Instructions.decode Ain.ain.code in
  let code = CodeSection.preprocess_ain_v0 code in
  if Ain.ain.vers >= 11 then fix_void_functions_returning_values code;
  Ain.ain.ifthen_optimized <- Instructions.detect_ifthen_optimization code;
  let structs =
    Array.map Ain.ain.strt ~f:(fun struc ->
        CodeGen.
          {
            struc;
            members = to_variable_list struc.members;
            methods = [];
            initval_lambdas = [];
          })
  in
  let global_lambdas = ref [] in
  let has_code = Hash_set.create (module Int) in
  let CodeSection.{ files; lambdas } =
    let open CodeSection in
    let parsed = CodeSection.parse code in
    List.iter parsed.files ~f:(fun (_, funcs) ->
        List.iter funcs ~f:(fun f -> Hash_set.add has_code f.func.id));
    Hashtbl.iter_keys parsed.lambdas ~f:(Hash_set.add has_code);
    parsed
    |> remove_overridden_functions ~move_to_original_file
    |> fix_or_remove_known_broken_functions
    (* For vtable analysis, generated constructors need to be processed first. *)
    |> process_generated_constructors structs
  in
  if Ain.ain.vers >= 11 then
    find_handle_classes (List.concat_map files ~f:snd @ Hashtbl.data lambdas);
  let enums =
    Array.map Ain.ain.enum ~f:(fun name -> CodeGen.{ name; values = [] })
  in
  let globals = ref (to_variable_list Ain.ain.glob) in
  let srcs =
    List.map files ~f:(fun (fname, funcs) ->
        let decompiled_funcs = ref [] in
        let process_func func =
          try
            let f = decompile_function ~lambdas func in
            match func with
            | { owner = Some (Enum id); name = "String"; _ } ->
                enums.(id).values <- extract_enum_values f.body.txt
            | { owner = Some (Enum _); _ } -> () (* ignore *)
            | { owner = Some (Struct struc); _ } ->
                let s = structs.(struc.id) in
                let f =
                  if String.equal f.name "0" then
                    {
                      f with
                      body = Transform.remove_generated_initializer_call f.body;
                    }
                  else f
                in
                if is_rance7_bad_function f then
                  Stdio.eprintf
                    "Warning: Removing ill-typed tagBusho::getSp() function\n"
                else (
                  if not (phys_equal f.func.kind Lambda) then
                    s.methods <- f :: s.methods;
                  decompiled_funcs := f :: !decompiled_funcs)
            | { owner = None; name = "0"; _ } ->
                globals :=
                  (analyze_initializer_function f.body Ain.ain.glob).vars;
                global_lambdas := f.lambdas
            | { owner = None; name = "NULL"; _ } -> ()
            | _ -> decompiled_funcs := f :: !decompiled_funcs
          with e ->
            Stdio.eprintf "Error while decompiling function %s\n" func.func.name;
            if continue_on_error then (
              Stdio.eprintf "%s\n" (Exn.to_string e);
              (* Keep the prototype of the function. *)
              let stub struc =
                Hash_set.add CodeGen.stub_functions func.func.id;
                CodeGen.
                  {
                    func = func.func;
                    struc;
                    name = func.name;
                    body = { txt = Block []; addr = -1; end_addr = -1 };
                    lambdas = [];
                  }
              in
              match func with
              | { func = { kind = Lambda; _ }; _ } -> ()
              | { owner = Some (Enum _); _ } -> ()
              | { owner = Some (Struct struc); _ } ->
                  let f = stub (Some struc) in
                  let s = structs.(struc.id) in
                  s.methods <- f :: s.methods;
                  decompiled_funcs := f :: !decompiled_funcs
              | { owner = None; name = "0" | "NULL"; _ } -> ()
              | _ -> decompiled_funcs := stub None :: !decompiled_funcs)
            else raise e
        in
        List.iter funcs ~f:process_func;
        (fname, List.rev !decompiled_funcs))
  in
  let srcs = synthesize_scenario_labels code srcs in
  if Ain.ain.vers >= 11 then declare_undecompiled_methods structs has_code srcs;
  Array.iter structs ~f:(fun s -> s.methods <- List.rev s.methods);
  let ain_minor_version = determine_ain_minor_version code in
  {
    srcs;
    structs;
    globals = !globals;
    global_lambdas = !global_lambdas;
    enums;
    ain_minor_version;
  }

let inspect funcname ~print_addr =
  let code = Instructions.decode Ain.ain.code in
  let code = CodeSection.preprocess_ain_v0 code in
  if Ain.ain.vers >= 11 then fix_void_functions_returning_values code;
  Ain.ain.ifthen_optimized <- Instructions.detect_ifthen_optimization code;
  let structs =
    Array.map Ain.ain.strt ~f:(fun struc ->
        CodeGen.
          {
            struc;
            members = to_variable_list struc.members;
            methods = [];
            initval_lambdas = [];
          })
  in
  let CodeSection.{ files; lambdas } =
    CodeSection.parse code
    |> CodeSection.remove_overridden_functions ~move_to_original_file:false
    |> process_generated_constructors structs
  in
  if Ain.ain.vers >= 11 then
    find_handle_classes (List.concat_map files ~f:snd @ Hashtbl.data lambdas);
  match
    List.find_map files ~f:(fun (_, funcs) ->
        List.find funcs ~f:(fun f ->
            String.equal f.CodeSection.func.name funcname))
  with
  | None -> failwith ("cannot find function " ^ funcname)
  | Some f -> inspect_function f ~lambdas ~print_addr |> ignore

let export ~print_addr decompiled ain_path write_to_file =
  let sources = ref [] in
  let dbginfo = CodeGen.create_debug_info () in
  let generate ?(add_to_inc = true) fname f =
    if add_to_inc then sources := fname :: !sources;
    let fname_components = String.split fname ~on:'\\' in
    let unix_fname = String.concat ~sep:"/" fname_components in
    let pr =
      new CodeGen.code_printer
        ~print_addr ~dbginfo ~enums:decompiled.enums unix_fname
    in
    f pr;
    write_to_file unix_fname pr#get_buffer
  in
  generate "constants.jaf" (fun pr -> pr#print_constants);
  generate "classes.jaf" (fun pr ->
      Array.iter decompiled.structs ~f:(fun struc ->
          pr#print_struct_decl struc;
          pr#print_newline);
      Array.iter decompiled.enums ~f:(fun enum ->
          pr#print_enum_decl enum;
          if Ain.ain.vers >= 11 then pr#print_enum_functions enum;
          pr#print_newline);
      Array.iter Ain.ain.fnct ~f:(fun ft ->
          pr#print_functype_decl "functype" ft);
      Array.iter Ain.ain.delg ~f:(fun ft ->
          pr#print_functype_decl "delegate" ft));
  generate "globals.jaf" (fun pr ->
      pr#print_globals decompiled.globals decompiled.global_lambdas);
  Array.iter Ain.ain.hll0 ~f:(fun hll ->
      generate ~add_to_inc:false
        ("HLL/" ^ hll.name ^ ".hll")
        (fun pr -> pr#print_hll hll.functions));
  generate "HLL\\hll.inc" (fun pr -> pr#print_hll_inc);
  List.iter decompiled.srcs ~f:(fun (fname, funcs) ->
      if not (List.is_empty funcs) then
        generate fname (fun pr ->
            List.iter funcs ~f:(fun func ->
                pr#print_function func;
                pr#print_newline)));
  generate ~add_to_inc:false "main.inc" (fun pr ->
      pr#print_inc (List.rev !sources));
  let project : CodeGen.project_t =
    {
      name = Stdlib.Filename.(remove_extension @@ basename ain_path);
      output_dir = Stdlib.Filename.dirname ain_path;
      ain_minor_version = decompiled.ain_minor_version;
    }
  in
  generate ~add_to_inc:false (project.name ^ ".pje") (fun pr ->
      pr#print_pje project);
  generate ~add_to_inc:false "debug_info.json" (fun pr -> pr#print_debug_info)
