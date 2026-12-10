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

(* Symbolic evaluation of the instruction sequence of a single basic block.
   Instructions are decoded one by one, simulating their effect on the value
   stack with Ast.expr nodes; an instruction that consumes a whole statement
   emits an Ast.statement. Reconstruction of expressions that span multiple
   basic blocks is done by BasicBlock on top of this. *)

open Base
open Loc
open Ast
open Instructions

type terminator =
  | Seq
  | Jump of int (* addr *)
  | Branch of int * expr (* (addr, cond) - jumps if cond == 0 *)
  | Switch0 of int * expr
  | DoWhile0 of int (* addr of branching basic block *)
[@@deriving show { with_path = false }]

let seq_terminator = { txt = Seq; addr = -1; end_addr = -1 }
let ( == ) = phys_equal

type env = {
  func : Ain.Function.t;
  struc : Ain.Struct.t option;
  parent : CodeSection.function_t option;
}

type state = {
  condition : expr list;
  stack : expr list;
  stmts : statement loc list;
}

let empty_state = { condition = []; stack = []; stmts = [] }

(* The mutable working structure built by [analyze] to evaluate one basic block. *)
type context = {
  func : Ain.Function.t;
  struc : Ain.Struct.t option;
  parent : CodeSection.function_t option;
  mutable instructions : instruction loc list;
  mutable last_fetched : int; (* address of the instruction being evaluated *)
  mutable address : int;
  end_address : int;
  mutable stack : expr list;
  mutable stmts : statement loc list;
  condition : expr list;
  mutable kept : expr list;
      (* call results that stayed on the stack over a statement that uses
         them (see emit_expression) *)
}

let fetch_instruction ctx =
  match ctx.instructions with
  | [] -> failwith "unexpected end of basic block"
  | inst :: tl ->
      ctx.instructions <- tl;
      ctx.last_fetched <- inst.addr;
      inst.txt

let current_address ctx =
  match ctx.instructions with hd :: _ -> hd.addr | [] -> ctx.end_address

let push ctx expr = ctx.stack <- expr :: ctx.stack
let pushl ctx exprs = ctx.stack <- List.rev_append exprs ctx.stack

(* SYS4DC_LINT=1 (for finding the stack bugs of hand-written bytecode): a
   RETURN without a value in a function that returns one, and a pop of an
   empty stack, are reported on stderr as `LINT <function> <address> <what>`
   and decompiled as if a 0 was there, so that one run finds all of them. *)
let lint = Option.is_some (Stdlib.Sys.getenv_opt "SYS4DC_LINT")

(* the reports of the analysis pass in progress; Decompile prints those of
   the last pass, the one whose result is used *)
let lint_buffer : string list ref = ref []

let lint_report ctx what =
  lint_buffer :=
    Printf.sprintf "LINT %s 0x%x %s\n" ctx.func.name ctx.last_fetched what
    :: !lint_buffer

(* An int value that hand-written code passes to DELETE: a handle kept in an
   int variable, or one computed from it (`loan - 1`). *)
let is_int_handle (e : expr) =
  match e with
  | BinaryOp ((ADD | SUB | MUL | DIV | MOD | AND | OR | XOR | LSHIFT | RSHIFT), _, _) ->
      true
  | Load (Var (_, v)) -> ( match v.type_ with Type.Int -> true | _ -> false)
  | _ -> false

let pop ctx =
  match ctx.stack with
  | [] when lint ->
      lint_report ctx "underflow";
      Number 0l
  | [] -> failwith "stack underflow"
  | hd :: tl ->
      ctx.stack <- tl;
      hd

let pop2 ctx =
  match ctx.stack with
  | b :: a :: tl ->
      ctx.stack <- tl;
      (a, b)
  | [ b ] when lint ->
      lint_report ctx "underflow";
      ctx.stack <- [];
      (Number 0l, b)
  | [] when lint ->
      lint_report ctx "underflow";
      (Number 0l, Number 0l)
  | _ -> failwith "stack underflow"

let pop_n ctx n =
  let es, rest = List.split_n ctx.stack n in
  ctx.stack <- rest;
  List.rev es

let update_stack ctx f = ctx.stack <- f ctx.stack

(* True if [target] is physically [expr] or [expr] with Copy wrappers peeled off. *)
let rec is_copy_of target = function
  | e when phys_equal e target -> true
  | Copy e -> is_copy_of target e
  | _ -> false

(* A value that a bare POP can drop without emitting a statement. *)
let rec is_discardable_by_pop = function
  | Void | Number _ | Page _
  | BinaryOp (MUL, _, Number 2l) (* index to interface array *)
  | TernaryOp (_, (Void | Number _), (Void | Number _))
  | Load (Var _)
  | RefTo (Var _)
  | Option _ ->
      true
  | Copy e -> is_discardable_by_pop e
  | _ -> false

let rec is_discardable_by_delete = function
  | Load (Var _ | Slot _ | Pointee _)
  | RefTo (Var _ | Slot _ | Pointee _)
  | BoundMethod _ ->
      true
  | Copy e -> is_discardable_by_delete e
  | _ -> false

(* True if [e] is (physically) a part of [expr]: a value that DUP copied and
   that [expr] used. *)
let uses_value expr e =
  let exception Found in
  try
    walk_expr ~expr_cb:(fun x -> if phys_equal x e then raise Found) expr;
    false
  with Found -> true

(* Hand-written bytecode releases the object that a call returned by itself:
     <call>; DUP; <use>; SWAP; DELETE
   The value is not an operand of its own: it is used by the expression
   that is still on the stack, or by the statement that was just emitted. *)
let is_released_copy ctx e =
  (match e with Call _ | New _ -> true | _ -> false)
  && (List.exists ctx.stack ~f:(fun x -> uses_value x e)
     ||
     match ctx.stmts with
     | { txt = Expression s; _ } :: _ -> uses_value s e
     | _ -> false)

let take_stack ctx =
  let stack = ctx.stack in
  ctx.stack <- [];
  stack

let assert_stack_empty ctx =
  match take_stack ctx with
  | [] -> ()
  | stack ->
      Stdio.eprintf "0x%08x: Warning: Non-empty stack at statement end: %s\n"
        (current_address ctx)
        ([%show: expr list] stack)

(* Set by the spill machinery below: rewrites a statement that uses, for the
   second time, a call result that stayed on the stack over a statement. *)
let resolve_kept_hook : (context -> statement -> statement) ref =
  ref (fun _ s -> s)

let emit_statement ctx stmt =
  let stmt = !resolve_kept_hook ctx stmt in
  let end_addr = current_address ctx in
  ctx.stmts <- { addr = ctx.address; end_addr; txt = stmt } :: ctx.stmts;
  ctx.address <- end_addr

(* -------------------------------------------------------------------------
   Spill mode

   Compiler-generated code completes a statement with an empty stack, and
   leaves values on the stack over a branch only inside an expression
   (&&, ||, ?:, ?., ??). Hand-written bytecode does neither: it keeps values
   on the stack over whole statements and over arbitrary jumps. Such a
   function is decompiled again in spill mode (Decompile.decompile_function
   retries): a value that stays on the stack over a statement, or over the
   end of a basic block of a spill range (BasicBlock), moves into a
   temporary variable _stN, one per stack position and type.
   ------------------------------------------------------------------------- *)

(* (target address, stack position): the paths that reach the address leave
   different values at the position; all of them store the value into the
   temporary of the position. *)
exception Need_force of int * int

(* (first address, end address): the basic blocks in the range complete a
   statement at their end, whatever is on the stack. *)
exception Need_spill of int * int

let spill_enabled = ref false
let spill_vars : ((int * string) * Ain.Variable.t) list ref = ref []
let forced_temps : (int * int) list ref = ref []

(* The stacks that the last settled block (analyze ~settle:true) leaves to
   its successors. *)
let last_exits : (int * expr list) list ref = ref []

let is_spill_temp v =
  List.exists !spill_vars ~f:(fun (_, v') -> phys_equal v v')

let spill_temp pos (t : Ain.type_t) =
  let t : Ain.type_t = match t with Bool -> Int | t -> t in
  let key = (pos, Type.show_ain_type t) in
  match List.Assoc.find !spill_vars key ~equal:Poly.equal with
  | Some v -> v
  | None ->
      let v : Ain.Variable.t =
        {
          name = Printf.sprintf "_st%d" (List.length !spill_vars);
          name2 = "";
          type_ = t;
          init_val = None;
          group_index = -1;
        }
      in
      spill_vars := (key, v) :: !spill_vars;
      v

let expr_type ctx e : Ain.type_t =
  try snd ((new TypeAnalysis.analyzer ctx.func ctx.struc)#analyze_expr Any e)
  with _ -> Int

(* A value that no statement can change while it is on the stack at [pos]. *)
let is_stable_at pos = function
  | Page _ | Void | Number _ | Float _ | String _ | Null | Boolean _ -> true
  | RefTo (Var _) -> true
  | Load (Var (LocalPage, v)) when is_spill_temp v ->
      List.exists !spill_vars ~f:(fun ((p, _), v') -> phys_equal v v' && p = pos)
  | Load (Var (_, v)) -> (
      (* a variable that holds an object *)
      match v.type_ with
      | Struct _ | IFace _ | Ref _ | Array _ | Delegate _ | FatRef _ -> true
      | _ -> false)
  | _ -> false

let has_effects e =
  let exception Found in
  try
    walk_expr
      ~expr_cb:(function
        | Call _ | AssignOp _ | New _ | PropertySet _ | C_Assign _ ->
            raise Found
        | _ -> ())
      ~lvalue_cb:(function IncDec _ -> raise Found | _ -> ())
      e;
    false
  with Found -> true

(* The type of the temporary for the value [e], and the assignment to it. *)
let temp_type ctx e =
  let t = expr_type ctx e in
  let (t : Ain.type_t), op =
    match t with
    | Int | Bool | LongInt | Enum _ | Enum2 _ -> (t, ASSIGN)
    | Float -> (t, F_ASSIGN)
    | String -> (t, S_ASSIGN)
    (* an object: the temporary is a reference to it *)
    | Struct n | Ref (Struct n) -> (Ref (Struct n), ASSIGN)
    | Array _ -> (Ref t, ASSIGN)
    | Ref (Array _) -> (t, ASSIGN)
    | t ->
        Printf.failwithf "cannot keep a value of type %s in a temporary: %s"
          (Type.show_ain_type t) (show_expr e) ()
  in
  (t, op)

(* An array literal in progress: the Array.Free and Array.PushBack calls
   that the compiler chains on a copy of the array (DUP). Returns the array
   and the statements that do what the chain did: `a = [x, y];`, or
   `a.PushBack(x);` for a chain that continues one of them. *)
let array_chain e =
  let rec unfold pushes = function
    | Call ((HllFunc ("Array", { name = "PushBack"; _ }) as f), [ e; arg ]) ->
        unfold ((f, arg) :: pushes) e
    | Call (HllFunc ("Array", { name = "Free"; _ }), [ Load lval ]) as free ->
        Some
          ( lval,
            if List.is_empty pushes then [ free ]
            else
              [
                AssignOp
                  ( PSEUDO_ARRAY_ASSIGN,
                    lval,
                    ArrayLiteral (List.map pushes ~f:snd) );
              ] )
    | Load (Var (_, { type_ = Array _; _ }) as lval)
      when not (List.is_empty pushes) ->
        Some
          ( lval,
            List.map pushes ~f:(fun (f, arg) -> Call (f, [ Load lval; arg ])) )
    | _ -> None
  in
  match e with
  | Call (HllFunc ("Array", { name = "PushBack" | "Free"; _ }), _) ->
      unfold [] e
  (* a complete literal: `a = [x, y]` stays a statement *)
  | AssignOp (PSEUDO_ARRAY_ASSIGN, lval, ArrayLiteral _) -> Some (lval, [ e ])
  (* passed by reference (A_REF) *)
  | Copy (AssignOp (PSEUDO_ARRAY_ASSIGN, lval, ArrayLiteral _) as a) ->
      Some (lval, [ a ])
  | _ -> None

let spill_value ctx pos e =
  match array_chain e with
  | Some (lval, stmts) ->
      (* the array itself stays on the stack *)
      List.iter stmts ~f:(fun s -> emit_statement ctx (Expression s));
      Load lval
  | None ->
  let t, op = temp_type ctx e in
  let v = spill_temp pos t in
  (match e with
  | Load (Var (LocalPage, v')) when phys_equal v v' -> ()
  | _ -> emit_statement ctx (Expression (AssignOp (op, Var (LocalPage, v), e))));
  Load (Var (LocalPage, v))

(* Replaces the values that moved into temporaries. *)
let substitute moved e =
  if List.is_empty moved then e
  else
    let stmt =
      map_expr
        { txt = Expression e; addr = -1; end_addr = -1 }
        ~f:(fun x ->
          match List.find moved ~f:(fun (old, _) -> Poly.equal old x) with
          | Some (_, e') -> e'
          | None -> x)
    in
    match stmt.txt with Expression e -> e | _ -> e

let map_stmt_exprs (s : statement) ~f =
  match s with
  | Expression e -> Expression (f e)
  | VarDecl (v, Some (op, e)) -> VarDecl (v, Some (op, f e))
  | Return (Some e) -> Return (Some (f e))
  | Assert args -> Assert (List.map args ~f)
  | s -> s

let stmt_uses (s : statement) x =
  match s with
  | Expression e | VarDecl (_, Some (_, e)) | Return (Some e) ->
      uses_value e x
  | Assert args -> List.exists args ~f:(fun e -> uses_value e x)
  | _ -> false

(* The call result [x] stayed on the stack over a statement that uses it
   (ctx.kept) and is needed again. It moves into a temporary that is assigned
   before that statement, which then uses the temporary. Returns the
   substitution. *)
let hoist_kept ctx x =
  if not !spill_enabled then
    failwith "the result of a call is used by two statements";
  let t, op = temp_type ctx x in
  (* a temporary of its own: not the one of a stack position *)
  let v = spill_temp (1000 + List.length !spill_vars) t in
  let moved = [ (x, Load (Var (LocalPage, v))) ] in
  let assign (s : statement loc) =
    {
      s with
      txt = Expression (AssignOp (op, Var (LocalPage, v), x));
      end_addr = s.addr;
    }
  in
  (* statements are most recent first; rewrite from the oldest use on *)
  let rec rewrite = function
    | [] -> None
    | s :: older -> (
        let s' = { s with txt = map_stmt_exprs s.txt ~f:(substitute moved) } in
        match rewrite older with
        | Some older' -> Some (s' :: older')
        | None -> if stmt_uses s.txt x then Some (s' :: assign s :: older) else None)
  in
  (match rewrite ctx.stmts with
  | Some stmts -> ctx.stmts <- stmts
  | None -> ());
  ctx.stack <- List.map ctx.stack ~f:(substitute moved);
  ctx.kept <- List.filter ctx.kept ~f:(fun k -> not (phys_equal k x));
  moved

let () =
  resolve_kept_hook :=
    fun ctx stmt ->
      let again =
        List.filter ctx.kept ~f:(fun x -> stmt_uses stmt x)
      in
      List.fold again ~init:stmt ~f:(fun stmt x ->
          let moved = hoist_kept ctx x in
          map_stmt_exprs stmt ~f:(substitute moved))

(* Moves the values that a statement could change out of the stack, the
   oldest one first. Returns the (value, temporary) pairs. *)
let spill_stack ?(keep = fun _ -> false) ctx =
  let moved = ref [] in
  let entries = List.rev ctx.stack in
  let entries =
    List.mapi entries ~f:(fun pos e ->
        if is_stable_at pos e || keep e then e
        else if List.exists ctx.kept ~f:(fun k -> phys_equal k e) then (
          (* used by an earlier statement already: not evaluated again *)
          let m = hoist_kept ctx e in
          moved := m @ !moved;
          substitute m e)
        else
          match
            List.find !moved ~f:(fun (old, _) ->
                phys_equal old e && Option.is_some (array_chain e))
          with
          | Some (_, e') ->
              (* the copy (DUP) of an array literal in progress: the array *)
              e'
          | None ->
              let e' = spill_value ctx pos e in
              moved := (e, e') :: !moved;
              e')
  in
  ctx.stack <- List.rev entries;
  !moved

let settle_stack ctx =
  if List.is_empty ctx.stack then ()
  else if !spill_enabled then ignore (spill_stack ctx)
  else failwith "values left on the stack at the end of a statement"

(* The values of the statement that an instruction completes: the whole
   stack, or in spill mode its top [n] values. *)
let take_top ctx n =
  if !spill_enabled && List.length ctx.stack > n then (
    let top, rest = List.split_n ctx.stack n in
    ctx.stack <- rest;
    top)
  else take_stack ctx

let emit_expression ctx expr =
  if List.is_empty ctx.stack then emit_statement ctx (Expression expr)
  else (
    (* Hand-written bytecode keeps a copy of the receiver below a call, to
       release it afterwards (see is_released_copy). The call result is not
       evaluated again: it must not be used by a second statement. *)
    let is_call = function Call _ | New _ -> true | _ -> false in
    (* a second use: the value moves into a temporary *)
    let expr =
      List.fold
        (List.filter ctx.kept ~f:(fun x -> uses_value expr x))
        ~init:expr
        ~f:(fun expr x -> substitute (hoist_kept ctx x) expr)
    in
    let keep x = is_call x && uses_value expr x in
    let expr =
      if List.for_all ctx.stack ~f:keep then expr
      else if !spill_enabled then substitute (spill_stack ~keep ctx) expr
      else failwith "values left on the stack at the end of a statement"
    in
    let kept = List.filter ctx.stack ~f:keep in
    emit_statement ctx (Expression expr);
    ctx.kept <- kept @ ctx.kept)

let unexpected_stack name stack =
  Printf.failwithf "%s: unexpected stack structure %s" name
    ([%derive.show: expr list] stack)
    ()

let varref ctx page n =
  match page with
  | GlobalPage -> Ain.ain.glob.(n)
  | LocalPage -> ctx.func.vars.(n)
  | StructPage -> (Option.value_exn ctx.struc).members.(n)
  | ParentPage level ->
      let rec loop (f : CodeSection.function_t) = function
        | 0 -> f.func.vars.(n)
        | n -> loop (Option.value_exn f.parent) (n - 1)
      in
      loop (Option.value_exn ctx.parent) level

let page_var ctx page n = Var (page, varref ctx page n)

(* The SH_*_A_PUSHBACK_LOCAL_STRUCT shortcuts push a copy of a local struct. *)
let sh_local_struct_arg ctx local =
  let e = Load (page_var ctx LocalPage local) in
  match (varref ctx LocalPage local).type_ with
  | Struct _ | Ref (Struct _) -> Copy e
  | t ->
      Printf.failwithf "sh_local_struct_arg: expected struct local, got %s"
        (Type.show_ain_type t) ()

let lvalue ctx page slot =
  match (page, slot) with
  | Number -1l, Number 0l -> NullPlace
  | Page page, Number n -> page_var ctx page (Int32.to_int_exn n)
  | RefTo lval, Void -> Pointee (Load lval)
  | Load lval, Void -> lval
  | e, Void -> Pointee e
  | _, _ -> Slot (page, slot)

(* Reassemble a reference value carried on the stack as a (page, slot) pair
   into a single reference-typed expression node. *)
let ref_value ctx page slot =
  match (page, slot) with
  | RefTo lval, Void -> RefTo (Pointee (Load lval))
  | e, Void -> e
  | _, _ -> RefTo (lvalue ctx page slot)

let rec interface_value obj vofs =
  match (obj, vofs) with
  | TernaryOp (c1, a1, b1), TernaryOp (c2, a2, b2) when c1 == c2 ->
      TernaryOp (c1, interface_value a1 a2, interface_value b1 b2)
  | Number -1l, Number 0l -> RefTo NullPlace
  | _, Void -> RefTo (Pointee obj)
  | _, _ -> RefTo (Slot (obj, vofs))

let resolve_method ctx obj index =
  let fid =
    match
      (new TypeAnalysis.analyzer ctx.func ctx.struc)#analyze_expr Any obj
    with
    | _, (Struct s | Ref (Struct s)) -> Ain.ain.strt.(s).vtable.(index)
    | _, (IFace iface | Ref (IFace iface)) -> (
        match Ain.ain.strt.(iface).implementers with
        | [] -> Ain.ain.strt.(iface).vtable.(index)
        | implementer :: _ ->
            let index = implementer.vtable_offset + index in
            Ain.ain.strt.(implementer.struct_type).vtable.(index))
    | _, (Int | LongInt) when Option.is_some (TypeAnalysis.handle_class ctx.func obj) ->
        (* a virtual call on an int that holds the handle of an object *)
        let s = Option.value_exn (TypeAnalysis.handle_class ctx.func obj) in
        Ain.ain.strt.(s).vtable.(index)
    | _, t ->
        failwith
          ("resolve_method: non-struct/interface type " ^ Type.show_ain_type t)
  in
  Ain.ain.func.(fid)

let delegate_value ctx obj func =
  match (obj, func) with
  | _, Number func_no ->
      BoundMethod (obj, Ain.ain.func.(Int32.to_int_exn func_no))
  | Number -1l, DelegateCast _ -> func
  | ( _,
      Load
        (Slot (Load (Slot (obj', Number 0l)), BinaryOp (ADD, Void, Number index)))
    )
    when obj == obj' ->
      BoundMethod (obj, resolve_method ctx obj (Int32.to_int_exn index))
  | _, _ ->
      Printf.failwithf "cannot create delegate value:\nobj = %s\nfunc=%s"
        (show_expr obj) (show_expr func) ()

let convert_stack_top_to_delegate ctx =
  update_stack ctx (function
    | func :: obj :: stack -> delegate_value ctx obj func :: stack
    | stack -> unexpected_stack "convert_stack_top_to_delegate" stack)

let ref_ ctx =
  update_stack ctx (function
    | TernaryOp (cond, l12, l22) :: TernaryOp (cond', l11, l21) :: stack
      when cond == cond' ->
        TernaryOp (cond, Load (lvalue ctx l11 l12), Load (lvalue ctx l21 l22))
        :: stack
    | slot :: page :: stack -> Load (lvalue ctx page slot) :: stack
    | stack -> unexpected_stack "ref" stack)

let refref ctx =
  update_stack ctx (function
    | slot :: page :: stack -> Void :: RefTo (lvalue ctx page slot) :: stack
    | stack -> unexpected_stack "refref" stack)

let sr_ref ctx =
  update_stack ctx (function
    | slot :: page :: stack -> Copy (Load (lvalue ctx page slot)) :: stack
    | stack -> unexpected_stack "sr_ref" stack)

let sr_ref2 ctx =
  update_stack ctx (function
    | expr :: stack -> Copy expr :: stack
    | stack -> unexpected_stack "sr_ref2" stack)

let unary_op ctx op =
  update_stack ctx (function
    | v :: stack -> UnaryOp (op, v) :: stack
    | stack -> unexpected_stack (show_instruction op) stack)

let binary_op ctx op =
  update_stack ctx (function
    | rhs :: lhs :: stack -> BinaryOp (op, lhs, rhs) :: stack
    | stack -> unexpected_stack (show_instruction op) stack)

let lift_ternary_fatref ctx page slot =
  match (page, slot) with
  | TernaryOp (c, p1, p2), TernaryOp (c', s1, s2) when c == c' ->
      TernaryOp (c, RefTo (lvalue ctx p1 s1), RefTo (lvalue ctx p2 s2))
  | _ -> RefTo (lvalue ctx page slot)

let ref_binary_op ctx op =
  update_stack ctx (function
    | rslot :: rpage :: lslot :: lpage :: stack ->
        BinaryOp
          ( op,
            lift_ternary_fatref ctx lpage lslot,
            lift_ternary_fatref ctx rpage rslot )
        :: stack
    | stack -> unexpected_stack (show_instruction op) stack)

let assign_op ctx op =
  update_stack ctx (function
    | value :: slot :: page :: stack -> (
        let lhs = lvalue ctx page slot in
        match (op, lhs, slot, ctx.instructions) with
        | ( (ASSIGN | F_ASSIGN),
            Var (LocalPage, v),
            Number varno',
            { txt = POP; _ }
            :: { txt = PUSHLOCALPAGE; _ }
            :: { txt = PUSH varno; _ }
            :: rest )
          when Int32.(varno = varno')
               && Type.is_scalar v.type_
               && Ain.Variable.is_dummy v
               (* <dummy : 右辺値参照化用>; translations alter the name *)
               && String.is_substring v.name ~substring:"右辺" ->
            ctx.instructions <- rest;
            Void :: TempRef (v, value) :: stack
        | _ -> AssignOp (op, lhs, value) :: stack)
    | stack -> unexpected_stack (show_instruction op) stack)

let assign_op2 ctx op =
  update_stack ctx (function
    | value :: Load lvalue :: stack -> AssignOp (op, lvalue, value) :: stack
    | stack -> unexpected_stack (show_instruction op) stack)

let r_assign ctx =
  update_stack ctx (function
    | src_slot :: src_page :: dst_slot :: dst_page :: stack ->
        Void
        :: AssignOp
             ( R_ASSIGN,
               lvalue ctx dst_page dst_slot,
               RefTo (lvalue ctx src_page src_slot) )
        :: stack
    | stack -> unexpected_stack "R_ASSIGN" stack)

let builtin ctx insn nr_args =
  let args = pop_n ctx nr_args in
  update_stack ctx (function
    | slot :: page :: rest ->
        Call (Builtin (insn, lvalue ctx page slot), args) :: rest
    | stack -> unexpected_stack (show_instruction insn) (List.rev args @ stack))

let builtin2 ctx insn nr_args =
  let args = pop_n ctx nr_args in
  update_stack ctx (function
    | expr :: rest -> Call (Builtin2 (insn, expr), args) :: rest
    | stack -> unexpected_stack (show_instruction insn) (List.rev args @ stack))

let s_erase2 ctx =
  match take_stack ctx with
  | [ Number 1l; index; str ] ->
      emit_expression ctx (Call (Builtin2 (S_ERASE2, str), [ index ]))
  | stack -> unexpected_stack "S_ERASE2" stack

let ft_assigns ctx =
  update_stack ctx (function
    | Number functype :: str :: slot :: page :: stack ->
        AssignOp
          ( PSEUDO_FT_ASSIGNS (Int32.to_int_exn functype),
            lvalue ctx page slot,
            str )
        :: stack
    | stack -> unexpected_stack "FT_ASSIGNS" stack)

let c_ref ctx =
  update_stack ctx (function
    | i :: str :: stack -> C_Ref (str, i) :: stack
    | stack -> unexpected_stack "C_REF" stack)

let c_assign ctx =
  update_stack ctx (function
    | c :: i :: str :: stack -> C_Assign (str, i, c) :: stack
    | stack -> unexpected_stack "C_ASSIGN" stack)

let sr_assign ctx =
  if Ain.ain.vers <= 1 || Ain.ain.vers >= 11 then
    update_stack ctx (function
      | value :: Load lvalue :: stack ->
          AssignOp (SR_ASSIGN, lvalue, value) :: stack
      | value :: (AssignOp (ASSIGN, Var (LocalPage, v), _) as assign) :: stack
        when Ain.Variable.is_dummy v ->
          AssignOp (SR_ASSIGN, Pointee assign, value) :: stack
      | stack -> unexpected_stack "SR_ASSIGN" stack)
  else
    update_stack ctx (function
      | Number _struct_id :: value :: Load lvalue :: stack ->
          AssignOp (SR_ASSIGN, lvalue, value) :: stack
      | stack -> unexpected_stack "SR_ASSIGN" stack)

let a_alloc ctx insn =
  match take_stack ctx with
  | Number rank :: stack -> (
      match List.split_n stack (Int32.to_int_exn rank) with
      | dims, [ slot; page ] ->
          emit_expression ctx
            (Call (Builtin (insn, lvalue ctx page slot), List.rev dims))
      | _ -> unexpected_stack (show_instruction insn) (Number rank :: stack))
  | stack -> unexpected_stack (show_instruction insn) stack

let objswap ctx type_ =
  if Ain.ain.vers > 8 then
    match take_stack ctx with
    | [ slot2; page2; slot1; page1 ] ->
        BinaryOp
          ( OBJSWAP type_,
            Load (lvalue ctx page1 slot1),
            Load (lvalue ctx page2 slot2) )
    | stack -> unexpected_stack "OBJSWAP" stack
  else
    match take_stack ctx with
    | [ Number type_; slot2; page2; slot1; page1 ] ->
        BinaryOp
          ( OBJSWAP (Int32.to_int_exn type_),
            Load (lvalue ctx page1 slot1),
            Load (lvalue ctx page2 slot2) )
    | stack -> unexpected_stack "OBJSWAP" stack

let incdec ctx op =
  let consume_localref varno =
    match ctx.instructions with
    | { txt = PUSHLOCALPAGE; _ }
      :: { txt = PUSH varno'; _ }
      :: { txt = REF; _ }
      :: rest
      when Int32.equal varno varno' ->
        ctx.instructions <- rest;
        true
    | _ -> false
  in
  update_stack ctx (function
    | slot :: page :: slot' :: page' :: stack'
      when phys_equal page page' && phys_equal slot slot' ->
        Void :: Load (IncDec (Prefix, op, lvalue ctx page slot)) :: stack'
    (* Stack structure after the post-increment sequence (DUP2, REF, DUP_X2, POP, INC) *)
    | Number slot :: Page page :: Load (Var (_, var) as lval) :: stack'
      when phys_equal var (varref ctx page (Int32.to_int_exn slot)) ->
        Load (IncDec (Postfix, op, lval)) :: stack'
    | slot1 :: obj1 :: Load (Slot (obj2, slot2) as operand) :: stack'
      when phys_equal obj1 obj2 && phys_equal slot1 slot2 ->
        Load (IncDec (Postfix, op, operand)) :: stack'
    | Void :: RefTo lval :: Load (Pointee (Load lval')) :: stack'
      when phys_equal lval lval' ->
        Load (IncDec (Postfix, op, lval)) :: stack'
    (* index variable of foreach statement. `.LOCALINC var; .LOCALREF var` *)
    | [ Number slot; Page LocalPage ] when consume_localref slot ->
        [
          Load
            (IncDec (Prefix, op, page_var ctx LocalPage (Int32.to_int_exn slot)));
        ]
    | slot :: page :: stack' ->
        (* hand-written `<lvalue>; INC` *)
        emit_statement ctx
          (Expression (Load (IncDec (Prefix, op, lvalue ctx page slot))));
        stack'
    | stack -> unexpected_stack (show_incdec_op op) stack)

let pop_args ctx vartypes =
  let rec aux acc (vartypes : Ain.type_t list) =
    match vartypes with
    | [] -> acc
    | Void :: ts -> aux acc ts
    | t :: ts when Type.is_fat_reference t ->
        let page, slot = pop2 ctx in
        aux (ref_value ctx page slot :: acc) ts
    | IFace _ :: ts ->
        let obj, vofs = pop2 ctx in
        aux (interface_value obj vofs :: acc) ts
    | (HllFunc | HllFunc2) :: ts ->
        let obj, func = pop2 ctx in
        aux (delegate_value ctx obj func :: acc) ts
    | _ :: ts ->
        let arg = pop ctx in
        aux (arg :: acc) ts
  in
  aux [] (List.rev vartypes)

let new_ ctx struc func =
  if Ain.ain.vers < 11 then
    update_stack ctx (function
      | Number struc :: stack ->
          New { struc = Int32.to_int_exn struc; func = -1; args = [] } :: stack
      | stack -> unexpected_stack "NEW" stack)
  else if func = -1 then push ctx (New { struc; func = -1; args = [] })
  else
    let f = Ain.ain.func.(func) in
    let args = pop_args ctx (Ain.Function.arg_types f) in
    push ctx (New { struc; func; args })

let rec reshape_args ctx (vartypes : Ain.type_t list) args =
  match (vartypes, args) with
  | [], [] -> []
  | _ :: Void :: ts, page :: slot :: args ->
      ref_value ctx page slot :: reshape_args ctx ts args
  | _ :: ts, arg :: args -> arg :: reshape_args ctx ts args
  | _ -> failwith "reshape_args: argument count mismatch"

let determine_functype ctx = function
  | -1l ->
      let functype_name =
        match ctx.func.name with
        | "SP_SELECT" -> "select_callback_t"
        | "message" ->
            if Ain.ain.vers <= 5 then "sact_message_callback_t" else "FTMessage"
        | "tagScrollBar@scroll" -> "ftScrollCallback"
        | "tagScrollBar@checkWheel" -> "ftWheelCallback"
        | "tagBattleScroll@scroll" -> "ftScrollCallback"
        | "T_ScrollBar@scroll" -> "ftScrollCallback"
        | "T_ScrollBar@checkWheel" -> "ftWheelCallback"
        | "T_DragMouse@run" -> "ftDropCallback"
        | "T_DragMouse@setPos" -> "ftDragCallback"
        | "SYS_CallShowMessageWindowCallbackFuncList" ->
            "FTShowMessageWindowCallback"
        | "CMessageTextView@_DrawChar" -> "FTDrawMessageChar"
        | _ -> failwith ("Cannot determine functype in " ^ ctx.func.name)
      in
      Array.find_exn Ain.ain.fnct ~f:(fun f ->
          String.equal f.name functype_name)
  | n -> Ain.ain.fnct.(Int32.to_int_exn n)

let sh_apushback_localsref ctx page slot local =
  Call
    ( Builtin (A_PUSHBACK, page_var ctx page slot),
      [ Load (page_var ctx LocalPage local) ] )

let sh_sassign_sref ctx page slot =
  match take_stack ctx with
  | [ Load lval ] -> AssignOp (S_ASSIGN, lval, Load (page_var ctx page slot))
  | stack -> unexpected_stack "sh_sassign_sref" stack

let sh_sref_ne_str0 ctx page slot strno =
  push ctx
    (BinaryOp
       (S_NOTE, Load (page_var ctx page slot), String Ain.ain.str0.(strno)))

let is_null_in_this_branch ctx expr =
  List.exists ctx.condition ~f:(function
    | BinaryOp (EQUALE, (Option e | e), Number -1l) -> (
        contains_expr expr e
        || match e with Load l -> contains_expr expr (RefTo l) | _ -> false)
    | _ -> false)

let push_call_result ctx (return_type : Ain.type_t) e =
  match return_type with
  | Void -> emit_expression ctx e
  | Option _ -> pushl ctx [ e; Option e ]
  | t when Type.is_fat t -> pushl ctx [ e; Void ]
  | _ -> push ctx e

let x_icast ctx struc =
  let obj = pop ctx in
  let e = InterfaceCast (struc, obj) in
  pushl ctx [ e; Void; Option e ]

let array_literal expr =
  let rec unfold args = function
    | Call (HllFunc ("Array", { name = "PushBack"; _ }), [ e; arg ]) ->
        unfold (arg :: args) e
    | Call (HllFunc ("Array", { name = "Free"; _ }), [ Load lval ]) ->
        AssignOp (PSEUDO_ARRAY_ASSIGN, lval, ArrayLiteral args)
    | e ->
        Printf.failwithf "array_literal: unexpected expression %s" (show_expr e)
          ()
  in
  unfold [] expr

(* The getter calls of `obj.Prop op= rhs` (see DUP2 in [analyze]). *)
let compound_getters : expr list ref = ref []

(* The addresses of the getter calls (CALLMETHOD 0) of `iface.Prop op= rhs`
   (see DUP2 in [analyze]). *)
let compound_getter_addrs : int list ref = ref []

let ain11_callmethod ctx nr_args =
  let args = pop_n ctx nr_args in
  let obj, func_expr = pop2 ctx in
  let func =
    match func_expr with
    | Number fid -> Ain.ain.func.(Int32.to_int_exn fid)
    | Load (Slot (_, BinaryOp (ADD, (Number 0l | Void), Number index))) ->
        resolve_method ctx obj (Int32.to_int_exn index)
    | _ -> unexpected_stack "CALLMETHOD" (func_expr :: obj :: ctx.stack)
  in
  let e =
    Call
      (Method (obj, func), reshape_args ctx (Ain.Function.arg_types func) args)
  in
  (match func.kind with
  | Getter _ when List.mem !compound_getter_addrs ctx.last_fetched ~equal:Int.equal ->
      compound_getters := e :: List.take !compound_getters 16
  | _ -> ());
  match (func, ctx.stack) with
  | { kind = Setter prop; _ }, Number 0l :: obj' :: stack when obj == obj' -> (
      match (ctx.instructions, List.hd_exn args) with
      | ( { txt = POP; _ }
          :: { txt = PUSH fid; _ }
          :: { txt = CALLMETHOD 0; _ }
          :: insns,
          BinaryOp
            ( insn,
              Call (Method (obj', { id = fid'; kind = Getter prop'; _ }), []),
              rhs ) )
        when obj == obj'
             && Int32.to_int_exn fid = fid'
             && String.equal prop prop' ->
          ctx.instructions <- insns;
          ctx.stack <- stack;
          let op = Instructions.to_assign_op insn in
          push ctx (PropertySet { obj; op; func; rhs })
      | _ -> emit_expression ctx e)
  | { kind = Setter _; _ }, e :: stack when is_copy_of e (List.hd_exn args) -> (
      ctx.stack <- stack;
      let plain () =
        push ctx (PropertySet { obj; op = ASSIGN; func; rhs = List.hd_exn args })
      in
      match List.hd_exn args with
      | BinaryOp (insn, getter_call, rhs)
        when List.exists !compound_getters ~f:(fun g -> g == getter_call) -> (
          match Instructions.to_assign_op insn with
          | op -> push ctx (PropertySet { obj; op; func; rhs })
          | exception _ -> plain ())
      (* a string property: the value is passed as a copy (A_REF), `+=` is
         S_ADD (activityeditor::detail::CAEInfoForm@Add:
         `(this.Activity?.GetText("...")?.Text += text) ?? text`) *)
      | Copy (BinaryOp (S_ADD, getter_call, rhs))
        when List.exists !compound_getters ~f:(fun g -> g == getter_call) ->
          push ctx (PropertySet { obj; op = S_PLUSA; func; rhs })
      | _ -> plain ())
  | { return_type = Void; _ }, _ -> emit_expression ctx e
  | _, _ -> push_call_result ctx func.return_type e

(* Analyzes a basic block. *)
let analyze ?(settle = false) (env : env) ~address ~end_address ~instructions
    (state : state) =
  let ctx =
    {
      func = env.func;
      struc = env.struc;
      parent = env.parent;
      instructions;
      last_fetched = address;
      address;
      end_address;
      stack = state.stack;
      stmts = state.stmts;
      condition = state.condition;
      kept = [];
    }
  in
  let terminator = ref None in
  let set_terminator term =
    assert (List.is_empty ctx.instructions);
    terminator :=
      Some { txt = term; addr = ctx.address; end_addr = current_address ctx }
  in
  let step () =
    match fetch_instruction ctx with
    (* --- Stack Management --- *)
    | PUSH n -> push ctx (Number n)
    | POP | DG_POP -> (
        match pop ctx with
        | AssignOp
            ( ASSIGN,
              Var (LocalPage, ({ type_ = Ref (Struct _ | Array _); _ } as v)),
              Number -1l )
          when Ain.ain.vers >= 12
               && List.is_empty ctx.stack
               && not (Ain.Variable.is_dummy v) ->
            (* .LOCALDELETE of a variable. If this is the first use of the
               variable, it is its declaration (`ref S x;`);
               BasicBlock.generate_var_decls decides. *)
            emit_statement ctx
              (Expression (AssignOp (ASSIGN, Var (LocalPage, v), Null)))
        | AssignOp
            ( ASSIGN,
              Var (LocalPage, { type_ = Struct _ | Ref _ | IFace _; _ }),
              Number -1l )
          when Ain.ain.vers >= 12 ->
            (* .LOCALDELETE, ignore *) ()
        (* `x?.M();` where M returns a value: the value and the flag are
           dropped, `POP; POP` (BasicBlock.nullable_member_value left
           [Option x; value]); the value gets the `?` of x *)
        | Option o
          when Ain.ain.vers >= 11
               &&
               match (ctx.stack, ctx.instructions) with
               | e :: _, { txt = POP; _ } :: _ ->
                   (match e with Void | Number _ -> false | _ -> true)
                   && not (Poly.equal (insert_option e o) e)
               | _ -> false -> (
            match ctx.stack with
            | e :: rest -> ctx.stack <- insert_option e o :: rest
            | [] -> ())
        | e when is_discardable_by_pop e || is_null_in_this_branch ctx e -> ()
        | e when List.is_empty ctx.stack -> emit_expression ctx e
        | e when !spill_enabled ->
            if has_effects e then emit_expression ctx e
        | (AssignOp _ | Call _) as e ->
            (* Occurs during assignment to a reference *)
            emit_statement ctx (Expression e)
        | e -> unexpected_stack "POP" (e :: ctx.stack))
    | DELETE -> (
        match pop ctx with
        (* the compiler deletes objects and strings, never an int: a handle
           that hand-written code keeps in an int *)
        | e when is_int_handle e ->
            emit_statement ctx (Expression (Call (Intrinsic "__delete", [ e ])))
        | e when is_discardable_by_delete e || is_null_in_this_branch ctx e ->
            ()
        | e when is_released_copy ctx e -> ()
        | e when List.is_empty ctx.stack -> emit_expression ctx e
        | e when !spill_enabled -> if has_effects e then emit_expression ctx e
        | e -> unexpected_stack "DELETE" (e :: ctx.stack))
    | SP_INC -> (
        match pop ctx with
        | AssignOp _ as e when List.is_empty ctx.stack -> emit_expression ctx e
        | e -> (
            (* `DUP; SP_INC` is the compiler's before RETURN and before
               `PUSH -1; NOTE`; elsewhere hand-written code keeps a handle
               alive: `__sp_inc(h)` *)
            match (ctx.stack, ctx.instructions) with
            | top :: _, { txt = PUSH -1l; _ } :: { txt = NOTE; _ } :: _
              when phys_equal top e ->
                ()
            (* before RETURN only in a function that returns a reference: one
               that returns an int (a handle, RSatellaGroup) keeps it *)
            | top :: _, { txt = RETURN; _ } :: _
              when phys_equal top e
                   && not
                        (match ctx.func.return_type with
                        | Int | LongInt -> true
                        | _ -> false) ->
                ()
            | top :: rest, _ when phys_equal top e ->
                ctx.stack <- Call (Intrinsic "__sp_inc", [ e ]) :: rest
            | _ -> () (* reference counting is implicit *)))
    | CHECKUDO -> (
        match pop ctx with
        | Load (Var (LocalPage, _)) -> ()
        | e -> unexpected_stack "CHECKUDO" (e :: ctx.stack))
    | F_PUSH f -> push ctx (Float f)
    | REF -> ref_ ctx
    | REFREF -> refref ctx
    | DUP ->
        update_stack ctx (function
          | x :: stack -> x :: x :: stack
          | stack -> unexpected_stack "DUP" stack)
    | DUP2 -> (
        match (ctx.stack, ctx.instructions) with
        | ( Number 0l :: obj :: stack,
            { txt = POP; _ }
            :: { txt = PUSH setter; _ }
            :: { txt = DUP_X2; _ }
            :: { txt = POP; _ }
            :: { txt = SWAP; _ }
            :: { txt = POP; _ }
            :: { txt = PUSH getter; _ }
            :: { txt = CALLMETHOD 0; _ }
            :: rest )
          when Ain.ain.vers >= 11 ->
            (* `obj.Prop op= rhs`: obj; setter; obj.getter() *)
            ctx.instructions <- rest;
            let call =
              Call (Method (obj, Ain.ain.func.(Int32.to_int_exn getter)), [])
            in
            compound_getters := call :: List.take !compound_getters 16;
            ctx.stack <- call :: Number setter :: obj :: stack
        | ( _ :: _ :: _,
            { txt = DUP_U2; _ }
            :: { txt = PUSH 0l; _ }
            :: { txt = REF; _ }
            :: { txt = SWAP; _ }
            :: { txt = PUSH _; _ }
            :: { txt = ADD; _ }
            :: { txt = REF; _ }
            :: { txt = DUP_X2; _ }
            :: { txt = POP; _ }
            :: { txt = SWAP; _ }
            :: { txt = DUP_U2; _ }
            :: { txt = PUSH 0l; _ }
            :: { txt = REF; _ }
            :: { txt = SWAP; _ }
            :: { txt = PUSH _; _ }
            :: { txt = ADD; _ }
            :: { txt = REF; _ }
            :: ({ txt = CALLMETHOD 0; _ } as getter)
            :: _ )
          when Ain.ain.vers >= 11 ->
            (* `iface.Prop op= rhs`: (obj, offset); DUP2; the setter from the
               table; DUP_X2; POP; SWAP; the getter from the table;
               CALLMETHOD 0. The code is evaluated as it is; the getter call
               is marked (ain11_callmethod). *)
            compound_getter_addrs :=
              getter.addr :: List.take !compound_getter_addrs 16;
            update_stack ctx (function
              | a :: b :: stack -> a :: b :: a :: b :: stack
              | stack -> unexpected_stack "DUP2" stack)
        | _ ->
            update_stack ctx (function
              | a :: b :: stack -> a :: b :: a :: b :: stack
              | stack -> unexpected_stack "DUP2" stack))
    | DUP_X2 -> (
        match (ctx.stack, ctx.instructions) with
        | ( value :: slot :: page :: stack,
            { txt = POP; _ }
            :: { txt = SWAP; _ }
            :: { txt = DUP_X2; _ }
            :: { txt = SWAP; _ }
            :: { txt = DUP_X2; _ }
            :: { txt = REF; _ }
            :: { txt = ITOF; _ }
            :: { txt = SWAP; _ }
            :: { txt = (F_ADD | F_SUB | F_MUL | F_DIV) as op; _ }
            :: { txt = FTOI; _ }
            :: { txt = ASSIGN; _ }
            :: rest )
          when Ain.ain.vers >= 11 ->
            (* `x op= v` with x an int and v a float: (page, slot); v;
               DUP_X2; POP; SWAP; DUP_X2; SWAP; DUP_X2; REF; ITOF; SWAP; F_op;
               FTOI; ASSIGN, i.e. x = int(float(x) op v)
               (activityeditor::detail::CGridView@Draw) *)
            ctx.instructions <- rest;
            ctx.stack <-
              AssignOp (Instructions.to_assign_op op, lvalue ctx page slot, value)
              :: stack
        | _ -> (
        match List.hd ctx.instructions with
        | Some { txt = POP; _ } ->
            fetch_instruction ctx |> ignore;
            update_stack ctx (function
              | a :: b :: c :: stack -> b :: c :: a :: stack
              | stack -> unexpected_stack "DUP_X2; POP" stack)
        | _ ->
            update_stack ctx (function
              | a :: b :: c :: stack -> a :: b :: c :: a :: stack
              | stack -> unexpected_stack "DUP_X2" stack)))
    | DUP2_X1 ->
        update_stack ctx (function
          | a :: b :: c :: stack -> a :: b :: c :: a :: b :: stack
          | stack -> unexpected_stack "DUP2_X1" stack)
    | DUP_U2 ->
        update_stack ctx (function
          | a :: b :: stack -> b :: a :: b :: stack
          | stack -> unexpected_stack "DUP_U2" stack)
    | SWAP -> (
        match ctx.instructions with
        | { txt = ITOF; _ } :: { txt = SWAP; _ } :: rest when Ain.ain.vers >= 11
          ->
            (* `a; b; SWAP; ITOF; SWAP`: the implicit conversion of the left
               operand of `int op float`. A conversion written in the source
               is `a; ITOF; b`. *)
            ctx.instructions <- rest;
            update_stack ctx (function
              | b :: a :: stack -> b :: UnaryOp (PSEUDO_IMPLICIT_ITOF, a) :: stack
              | stack -> unexpected_stack "SWAP; ITOF; SWAP" stack)
        | _ ->
            update_stack ctx (function
              | a :: b :: stack -> b :: a :: stack
              | stack -> unexpected_stack "SWAP" stack))
    (* --- Variables --- *)
    | PUSHGLOBALPAGE -> push ctx (Page GlobalPage)
    | PUSHLOCALPAGE -> push ctx (Page LocalPage)
    | PUSHSTRUCTPAGE -> push ctx (Page StructPage)
    | X_GETENV -> (
        match pop ctx with
        | Page (ParentPage level) -> push ctx (Page (ParentPage (level + 1)))
        | Page LocalPage -> push ctx (Page (ParentPage 0))
        | e -> unexpected_stack "X_GETENV" (e :: ctx.stack))
    | (S_ASSIGN | DG_ASSIGN) as op -> assign_op2 ctx op
    | SH_GLOBALREF n -> push ctx (Load (page_var ctx GlobalPage n))
    | SH_LOCALREF n -> push ctx (Load (page_var ctx LocalPage n))
    | SH_STRUCTREF n -> push ctx (Load (page_var ctx StructPage n))
    | SH_LOCALASSIGN (var, value) ->
        emit_expression ctx
          (AssignOp (ASSIGN, Var (LocalPage, ctx.func.vars.(var)), Number value))
    | SH_LOCALINC var ->
        emit_expression ctx
          (Load
             (IncDec (Prefix, Increment, Var (LocalPage, ctx.func.vars.(var)))))
    | SH_LOCALDEC var ->
        emit_expression ctx
          (Load
             (IncDec (Prefix, Decrement, Var (LocalPage, ctx.func.vars.(var)))))
    | SH_LOCALDELETE _slot -> (* ignore *) ()
    | SH_LOCALCREATE (var, _struct) ->
        settle_stack ctx;
        emit_statement ctx (VarDecl (ctx.func.vars.(var), None))
    | R_ASSIGN -> r_assign ctx
    | NEW (struc, func) -> new_ ctx struc func
    | OBJSWAP type_ -> emit_expression ctx (objswap ctx type_)
    (* --- Control Flow --- *)
    | CALLFUNC n ->
        let func = Ain.ain.func.(n) in
        let args = pop_args ctx (Ain.Function.arg_types func) in
        push_call_result ctx func.return_type (Call (Function func, args))
    | CALLFUNC2 -> (
        match pop2 ctx with
        | func, Number fnct ->
            let functype = determine_functype ctx fnct in
            let args = pop_args ctx (Ain.FuncType.arg_types functype) in
            let e = Call (FuncPtr (functype, func), args) in
            push_call_result ctx functype.return_type e
        | a, b -> unexpected_stack "CALLFUNC2" (a :: b :: ctx.stack))
    | PSEUDO_DG_CALL n ->
        let dg_type = Ain.ain.delg.(n) in
        let args = pop_args ctx (Ain.FuncType.arg_types dg_type) in
        let delg = pop ctx in
        push_call_result ctx dg_type.return_type
          (Call (Delegate (dg_type, delg), args))
    | CALLMETHOD n ->
        if Ain.ain.vers >= 11 then ain11_callmethod ctx n
        else
          let func = Ain.ain.func.(n) in
          let args = pop_args ctx (Ain.Function.arg_types func) in
          let this = pop ctx in
          let e = Call (Method (this, func), args) in
          push_call_result ctx func.return_type e
    | CALLHLL (lib_id, func_id, type_param) -> (
        let lib = Ain.ain.hll0.(lib_id) in
        let func = lib.functions.(func_id) in
        let args =
          pop_args ctx
            (Ain.HLL.arg_types func
            |> List.map ~f:(Type.replace_hll_param type_param))
        in
        let e = Call (HllFunc (lib.name, func), args) in
        match (lib.name, func.name, ctx.stack) with
        | "Array", ("Free" | "PushBack"), array :: stack
          when List.hd_exn args == array -> (
            match ctx.instructions with
            | next
              when !spill_enabled
                   && (match next with { txt = DUP; _ } :: _ -> false | _ -> true)
                   && (match array_chain e with
                      | Some (_, Call (_, [ Load _; _ ]) :: _) -> true
                      | _ -> false) -> (
                (* the end of a literal that spill mode made into statements
                   on the array (spill_value): the rest of it *)
                ctx.stack <- stack;
                ignore (spill_stack ctx);
                match array_chain e with
                | Some (lval, stmts) ->
                    List.iter stmts ~f:(fun s ->
                        emit_statement ctx (Expression s));
                    ctx.stack <- Load lval :: ctx.stack
                | None -> ())
            | { txt = DUP; _ } :: { txt = SP_INC; _ } :: _ ->
                ctx.stack <- array_literal e :: stack
            | { txt = DUP; _ } :: _ -> ctx.stack <- e :: stack
            | _ -> ctx.stack <- array_literal e :: stack)
        | _ ->
            push_call_result ctx
              (Type.replace_hll_param type_param func.return_type)
              e)
    | RETURN -> (
        let values =
          (* the values below the returned one are dropped by the return *)
          let n =
            match ctx.func.return_type with
            | Void -> 0
            | t when Type.is_fat_reference t -> 2
            | IFace _ -> 2
            | _ -> 1
          in
          let stack = take_stack ctx in
          if lint && !spill_enabled && List.length stack > n then
            lint_report ctx
              (Printf.sprintf "return-with-%d-extra-values %s" (List.length stack - n)
                 (String.prefix
                    (String.tr ~target:'\n' ~replacement:' '
                       ([%derive.show: expr list] (List.drop stack n)))
                    300));
          if !spill_enabled then List.take stack n else stack
        in
        match (ctx.func.return_type, values) with
        | Void, [] -> emit_statement ctx (Return None)
        | _, [ v ] -> emit_statement ctx (Return (Some v))
        | t, [ slot; obj ] when Type.is_fat_reference t ->
            emit_statement ctx
              (Return (Some (lift_ternary_fatref ctx obj slot)))
        | IFace _, [ vofs; obj ] ->
            emit_statement ctx (Return (Some (interface_value obj vofs)))
        | _, []
          when match ctx.stmts with
               | { txt = Return _; _ } :: _ -> true
               | _ -> false ->
            (* a RETURN without a value after a return: dead code of
               hand-edited bytecode *)
            ()
        | _, [] when lint ->
            lint_report ctx "return-without-value";
            emit_statement ctx (Return (Some (Number 0l)))
        | _, stack -> unexpected_stack "RETURN" stack);
        (* Spill mode: what follows a RETURN in the same block is dead code,
           and nothing says what is on the stack there. *)
        if !spill_enabled then ctx.instructions <- []
    | CALLSYS n ->
        let syscall = syscalls.(n) in
        let args = pop_args ctx syscall.arg_types in
        let e = Call (SysCall n, args) in
        push_call_result ctx syscall.return_type e
    | CALLONJUMP -> ()
    | SJUMP -> (
        match take_stack ctx with
        | [ String s ] -> emit_statement ctx (ScenarioJump s)
        | stack -> unexpected_stack "SJUMP" stack)
    | MSG n ->
        settle_stack ctx;
        emit_statement ctx (Msg (Ain.ain.msg.(n), None))
    | JUMP addr -> set_terminator (Jump addr)
    | IFZ addr -> set_terminator (Branch (addr, pop ctx))
    | IFNZ addr -> set_terminator (Branch (addr, negate (pop ctx)))
    | SH_IF_LOC_LT_IMM (local, imm, addr) ->
        let e =
          BinaryOp (GTE, Load (page_var ctx LocalPage local), Number imm)
        in
        set_terminator (Branch (addr, e))
    | SH_IF_LOC_GT_IMM (local, imm, addr) ->
        let e =
          BinaryOp (LTE, Load (page_var ctx LocalPage local), Number imm)
        in
        set_terminator (Branch (addr, e))
    | SH_IF_LOC_GE_IMM (local, imm, addr) ->
        let e =
          BinaryOp (LT, Load (page_var ctx LocalPage local), Number imm)
        in
        set_terminator (Branch (addr, e))
    | SH_IF_LOC_NE_IMM (local, imm, addr) ->
        let e =
          BinaryOp (EQUALE, Load (page_var ctx LocalPage local), Number imm)
        in
        set_terminator (Branch (addr, e))
    | SH_IF_STRUCTREF_Z (memb, addr) ->
        let e =
          BinaryOp (NOTE, Load (page_var ctx StructPage memb), Number 0l)
        in
        set_terminator (Branch (addr, e))
    | SH_IF_STRUCT_A_NOT_EMPTY (memb, addr) ->
        let e = Call (Builtin (A_EMPTY, page_var ctx StructPage memb), []) in
        set_terminator (Branch (addr, e))
    | SH_IF_SREF_NE_STR0 (strno, addr) ->
        update_stack ctx (function
          | slot :: page :: stack ->
              BinaryOp
                ( S_EQUALE,
                  Load (lvalue ctx page slot),
                  String Ain.ain.str0.(strno) )
              :: stack
          | stack -> unexpected_stack "SH_IF_SREF_NE_STR0" stack);
        set_terminator (Branch (addr, pop ctx))
    | SH_IF_STRUCTREF_GT_IMM (memb, imm, addr) ->
        let e =
          BinaryOp (LTE, Load (page_var ctx StructPage memb), Number imm)
        in
        set_terminator (Branch (addr, e))
    | SH_IF_STRUCTREF_NE_IMM (memb, imm, addr) ->
        let e =
          BinaryOp (EQUALE, Load (page_var ctx StructPage memb), Number imm)
        in
        set_terminator (Branch (addr, e))
    | SH_IF_STRUCTREF_EQ_IMM (memb, imm, addr) ->
        let e =
          BinaryOp (NOTE, Load (page_var ctx StructPage memb), Number imm)
        in
        set_terminator (Branch (addr, e))
    | SH_IF_STRUCTREF_NE_LOCALREF (memb, local, addr) ->
        let e =
          BinaryOp
            ( EQUALE,
              Load (page_var ctx StructPage memb),
              Load (page_var ctx LocalPage local) )
        in
        set_terminator (Branch (addr, e))
    | SWITCH id -> set_terminator (Switch0 (id, pop ctx))
    | STRSWITCH id -> set_terminator (Switch0 (id, pop ctx))
    | ASSERT -> (
        match take_top ctx 4 with
        | [ line; file; text; expr ] ->
            (* kept: the original compiler writes the text of the statement
               and the file and line of the source, which sys4c cannot
               reconstruct *)
            settle_stack ctx;
            emit_statement ctx (Assert [ expr; text; file; line ])
        | stack -> unexpected_stack "ASSERT" stack)
    (* --- Arithmetic --- *)
    | (INV | NOT | COMPL | ITOB | ITOF | ITOLI | FTOI | F_INV | I_STRING | STOI)
      as op ->
        unary_op ctx op
    | ( ADD | SUB | MUL | DIV | MOD | LT | GT | LTE | GTE | NOTE | EQUALE | AND
      | OR | XOR | LSHIFT | RSHIFT | F_ADD | F_SUB | F_MUL | F_DIV | F_LT | F_GT
      | F_LTE | F_GTE | F_EQUALE | F_NOTE | LI_ADD | LI_SUB | LI_MUL | LI_DIV
      | LI_MOD | S_PLUSA | S_PLUSA2 | S_ADD | S_LT | S_GT | S_LTE | S_GTE
      | S_NOTE | S_EQUALE | DG_PLUSA | DG_MINUSA | PSEUDO_NULL_COALESCE ) as op
      ->
        binary_op ctx op
    | ( ASSIGN | F_ASSIGN | LI_ASSIGN | PLUSA | MINUSA | MULA | DIVA | MODA
      | ANDA | ORA | XORA | LSHIFTA | RSHIFTA | F_PLUSA | F_MINUSA | F_MULA
      | F_DIVA | LI_PLUSA | LI_MINUSA | LI_MULA | LI_DIVA | LI_MODA | LI_ANDA
      | LI_ORA | LI_XORA | LI_LSHIFTA | LI_RSHIFTA ) as op ->
        assign_op ctx op
    | INC | LI_INC -> incdec ctx Increment
    | DEC | LI_DEC -> incdec ctx Decrement
    | (R_EQUALE | R_NOTE) as op -> ref_binary_op ctx op
    (* --- Strings --- *)
    | S_PUSH n ->
        let tbl = if Ain.ain.vers = 0 then Ain.ain.msg else Ain.ain.str0 in
        push ctx (String tbl.(n))
    | S_POP -> emit_expression ctx (pop ctx)
    | S_REF -> ref_ ctx
    | S_MOD t ->
        let t =
          if Ain.ain.vers <= 8 then
            match pop ctx with
            | Number t -> Int32.to_int_exn t
            | e ->
                Printf.failwithf "S_MOD: unexpected argument %s" (show_expr e)
                  ()
          else t
        in
        binary_op ctx (S_MOD t)
    | S_LENGTH -> builtin ctx S_LENGTH 0
    | S_LENGTH2 -> builtin2 ctx S_LENGTH2 0
    | S_LENGTHBYTE -> builtin ctx S_LENGTHBYTE 0
    | S_EMPTY -> builtin2 ctx S_EMPTY 0
    | S_FIND -> builtin2 ctx S_FIND 1
    | S_GETPART -> builtin2 ctx S_GETPART 2
    | S_PUSHBACK2 ->
        builtin2 ctx S_PUSHBACK2 1;
        emit_expression ctx (pop ctx)
    | S_POPBACK2 ->
        builtin2 ctx S_POPBACK2 0;
        emit_expression ctx (pop ctx)
    | S_ERASE2 -> s_erase2 ctx
    | FTOS -> builtin2 ctx FTOS 1
    | FT_ASSIGNS -> ft_assigns ctx
    | C_REF -> c_ref ctx
    | C_ASSIGN -> c_assign ctx
    (* --- Structs --- *)
    | SR_REF _ -> sr_ref ctx
    | SR_REF2 _ -> sr_ref2 ctx
    | SR_POP -> emit_expression ctx (pop ctx)
    | SR_ASSIGN -> sr_assign ctx
    (* --- Arrays --- *)
    | A_NUMOF -> builtin ctx A_NUMOF 1
    | A_ALLOC -> a_alloc ctx A_ALLOC
    | A_REALLOC -> a_alloc ctx A_REALLOC
    | A_FREE ->
        builtin ctx A_FREE 0;
        emit_expression ctx (pop ctx)
    | A_REF ->
        update_stack ctx (function
          | x :: stack -> Copy x :: stack
          | stack -> unexpected_stack "A_REF" stack)
    | A_EMPTY -> builtin ctx A_EMPTY 0
    | A_COPY -> builtin ctx A_COPY 4
    | A_FILL -> builtin ctx A_FILL 3
    | A_PUSHBACK ->
        builtin ctx A_PUSHBACK 1;
        emit_expression ctx (pop ctx)
    | A_POPBACK ->
        builtin ctx A_POPBACK 0;
        emit_expression ctx (pop ctx)
    | A_INSERT ->
        builtin ctx A_INSERT 2;
        emit_expression ctx (pop ctx)
    | A_ERASE -> builtin ctx A_ERASE 1
    | A_SORT ->
        if Ain.ain.vers >= 8 then convert_stack_top_to_delegate ctx;
        builtin ctx A_SORT 1;
        emit_expression ctx (pop ctx)
    | A_SORT_MEM ->
        builtin ctx A_SORT_MEM 1;
        emit_expression ctx (pop ctx)
    | A_FIND ->
        if Ain.ain.vers >= 8 then convert_stack_top_to_delegate ctx;
        builtin ctx A_FIND 4
    | A_REVERSE ->
        builtin ctx A_REVERSE 0;
        emit_expression ctx (pop ctx)
    | SH_SR_ASSIGN -> (
        match take_stack ctx with
        | [ slot; page; Load lval ] ->
            emit_expression ctx
              (AssignOp (SR_ASSIGN, lval, Load (lvalue ctx page slot)))
        | stack -> unexpected_stack "SH_SR_ASSIGN" stack)
    | SH_MEM_ASSIGN_LOCAL (memb, local) ->
        emit_expression ctx
          (AssignOp
             ( ASSIGN,
               Var (StructPage, (Option.value_exn ctx.struc).members.(memb)),
               Load (page_var ctx LocalPage local) ))
    | A_NUMOF_GLOB_1 var ->
        push ctx
          (Call (Builtin (A_NUMOF, page_var ctx GlobalPage var), [ Number 1l ]))
    | A_NUMOF_STRUCT_1 var ->
        push ctx
          (Call (Builtin (A_NUMOF, page_var ctx StructPage var), [ Number 1l ]))
    | X_SET ->
        let src = pop ctx in
        update_stack ctx (function
          | Load lval :: rest -> AssignOp (X_SET, lval, src) :: rest
          | stack -> unexpected_stack "X_SET" (src :: stack))
    | DG_COPY ->
        update_stack ctx (function
          | x :: stack -> Copy x :: stack
          | stack -> unexpected_stack "DG_COPY" stack)
    | DG_NEW -> push ctx Null
    | DG_CLEAR ->
        builtin2 ctx DG_CLEAR 0;
        emit_expression ctx (pop ctx)
    | DG_NUMOF -> builtin2 ctx DG_NUMOF 0
    | DG_NEW_FROM_METHOD -> convert_stack_top_to_delegate ctx
    | (DG_SET | DG_ADD) as op -> (
        match take_top ctx 3 with
        | [ func; obj; Load lvalue ] ->
            emit_expression ctx
              (AssignOp (op, lvalue, delegate_value ctx obj func))
        | stack -> unexpected_stack (show_instruction op) stack)
    | DG_ERASE -> (
        match take_top ctx 3 with
        | [ func; obj; Load lvalue ] ->
            emit_expression ctx
              (Call (Builtin (DG_ERASE, lvalue), [ delegate_value ctx obj func ]))
        | stack -> unexpected_stack "DG_ERASE" stack)
    | DG_EXIST ->
        update_stack ctx (function
          | Number func_no :: obj :: delg :: stack ->
              let arg =
                BoundMethod (obj, Ain.ain.func.(Int32.to_int_exn func_no))
              in
              Call (Builtin2 (DG_EXIST, delg), [ arg ]) :: stack
          | stack -> unexpected_stack "DG_EXIST" stack)
    | DG_STR_TO_METHOD dg_type ->
        if Ain.ain.vers > 8 then
          update_stack ctx (function
            | str :: stack -> DelegateCast (str, dg_type) :: stack
            | stack -> unexpected_stack "DG_STR_TO_METHOD" stack)
        else
          update_stack ctx (function
            | Number dg_type :: str :: stack ->
                DelegateCast (str, Int32.to_int_exn dg_type) :: stack
            | stack -> unexpected_stack "DG_STR_TO_METHOD" stack)
    | SH_MEM_ASSIGN_IMM (slot, value) ->
        emit_expression ctx
          (AssignOp
             ( ASSIGN,
               Var (StructPage, (Option.value_exn ctx.struc).members.(slot)),
               Number value ))
    | SH_LOCALREFREF var ->
        pushl ctx [ RefTo (page_var ctx LocalPage var); Void ]
    | SH_LOCALASSIGN_SUB_IMM (local, imm) ->
        emit_expression ctx
          (AssignOp (MINUSA, page_var ctx LocalPage local, Number imm))
    | SH_LOCREF_ASSIGN_MEM (local, memb) ->
        assert_stack_empty ctx;
        emit_expression ctx
          (AssignOp
             ( ASSIGN,
               Pointee (Load (page_var ctx LocalPage local)),
               Load (page_var ctx StructPage memb) ))
    | PAGE_REF slot ->
        push ctx (Number slot);
        ref_ ctx
    | SH_GLOBAL_ASSIGN_LOCAL (glob, local) ->
        emit_expression ctx
          (AssignOp
             ( ASSIGN,
               page_var ctx GlobalPage glob,
               Load (page_var ctx LocalPage local) ))
    | SH_LOCAL_ASSIGN_STRUCTREF (local, memb) ->
        emit_expression ctx
          (AssignOp
             ( ASSIGN,
               page_var ctx LocalPage local,
               Load (page_var ctx StructPage memb) ))
    | SH_STRUCTREF_CALLMETHOD_NO_PARAM (memb, func) ->
        let func = Ain.ain.func.(func) in
        let e = Call (Method (Load (page_var ctx StructPage memb), func), []) in
        push_call_result ctx func.return_type e
    | SH_STRUCTREF2 (memb, slot) ->
        push ctx
          (Load (lvalue ctx (Load (page_var ctx StructPage memb)) (Number slot)))
    | SH_REF_LOCAL_ASSIGN_STRUCTREF2 (memb, ref_local, slot) ->
        let rhs =
          Load (lvalue ctx (Load (page_var ctx StructPage memb)) (Number slot))
        in
        emit_expression ctx
          (AssignOp
             (ASSIGN, Pointee (Load (page_var ctx LocalPage ref_local)), rhs))
    | SH_REF_STRUCTREF2 (slot1, slot2) ->
        update_stack ctx (function
          | page :: stack' ->
              let e = Load (lvalue ctx page (Number slot1)) in
              let e = Load (lvalue ctx e (Number slot2)) in
              e :: stack'
          | stack -> unexpected_stack "SH_REF_STRUCTREF2" stack)
    | SH_STRUCTREF3 (memb, slot1, slot2) ->
        let e = Load (page_var ctx StructPage memb) in
        let e = Load (lvalue ctx e (Number slot1)) in
        let e = Load (lvalue ctx e (Number slot2)) in
        push ctx e
    | SH_STRUCTREF2_CALLMETHOD_NO_PARAM (memb, slot, func) ->
        let func = Ain.ain.func.(func) in
        let lhs =
          lvalue ctx (Load (page_var ctx StructPage memb)) (Number slot)
        in
        let e = Call (Method (Load lhs, func), []) in
        push_call_result ctx func.return_type e
    | THISCALLMETHOD_NOPARAM n ->
        let func = Ain.ain.func.(n) in
        let e = Call (Method (Page StructPage, func), []) in
        push_call_result ctx func.return_type e
    | SH_GLOBAL_ASSIGN_IMM (var, value) ->
        let e = AssignOp (ASSIGN, page_var ctx GlobalPage var, Number value) in
        emit_expression ctx e
    | SH_LOCALSTRUCT_ASSIGN_IMM (local, slot, imm) ->
        let e = Load (page_var ctx LocalPage local) in
        let e = AssignOp (ASSIGN, lvalue ctx e (Number slot), Number imm) in
        emit_expression ctx e
    | SH_STRUCT_A_PUSHBACK_LOCAL_STRUCT (memb, local) ->
        emit_expression ctx
          (Call
             ( Builtin (A_PUSHBACK, page_var ctx StructPage memb),
               [ sh_local_struct_arg ctx local ] ))
    | SH_GLOBAL_A_PUSHBACK_LOCAL_STRUCT (glob, local) ->
        emit_expression ctx
          (Call
             ( Builtin (A_PUSHBACK, page_var ctx GlobalPage glob),
               [ sh_local_struct_arg ctx local ] ))
    | SH_LOCAL_A_PUSHBACK_LOCAL_STRUCT (arrayvar, structvar) ->
        emit_expression ctx
          (Call
             ( Builtin (A_PUSHBACK, page_var ctx LocalPage arrayvar),
               [ sh_local_struct_arg ctx structvar ] ))
    | SH_S_ASSIGN_REF -> (
        match take_stack ctx with
        | [ slot; page; Load lval ] ->
            let e = AssignOp (S_ASSIGN, lval, Load (lvalue ctx page slot)) in
            emit_expression ctx e
        | stack -> unexpected_stack "SH_S_ASSIGN_REF" stack)
    | SH_A_FIND_SREF ->
        update_stack ctx (function
          | slot :: page :: stack ->
              Number 0l :: Load (lvalue ctx page slot) :: stack
          | stack -> unexpected_stack "SH_A_FIND_SREF" stack);
        builtin ctx A_FIND 4
    | SH_SREF_EMPTY -> builtin ctx S_EMPTY 0
    | SH_STRUCTSREF_EQ_LOCALSREF (memb, local) ->
        push ctx
          (BinaryOp
             ( S_EQUALE,
               Load (page_var ctx StructPage memb),
               Load (page_var ctx LocalPage local) ))
    | SH_STRUCTSREF_NE_LOCALSREF (memb, local) ->
        push ctx
          (BinaryOp
             ( S_NOTE,
               Load (page_var ctx StructPage memb),
               Load (page_var ctx LocalPage local) ))
    | SH_LOCALSREF_EQ_STR0 (local, strno) ->
        push ctx
          (BinaryOp
             ( S_EQUALE,
               Load (page_var ctx LocalPage local),
               String Ain.ain.str0.(strno) ))
    | SH_LOCALSREF_NE_STR0 (local, strno) ->
        sh_sref_ne_str0 ctx LocalPage local strno
    | SH_STRUCTSREF_NE_STR0 (memb, strno) ->
        sh_sref_ne_str0 ctx StructPage memb strno
    | SH_GLOBALSREF_NE_STR0 (glob, strno) ->
        sh_sref_ne_str0 ctx GlobalPage glob strno
    | SH_STRUCTREF_GT_IMM (memb, imm) ->
        push ctx
          (BinaryOp (GT, Load (page_var ctx StructPage memb), Number imm))
    | SH_STRUCT_ASSIGN_LOCALREF_ITOB (memb, local) ->
        emit_expression ctx
          (AssignOp
             ( ASSIGN,
               page_var ctx StructPage memb,
               UnaryOp (ITOB, Load (page_var ctx LocalPage local)) ))
    | SH_STRUCT_SR_REF (memb, _struc) ->
        push ctx (Copy (Load (page_var ctx StructPage memb)))
    | SH_STRUCT_S_REF slot -> push ctx (Load (page_var ctx StructPage slot))
    | S_REF2 slot ->
        push ctx (Number slot);
        ref_ ctx
    | SH_GLOBAL_S_REF var -> push ctx (Load (page_var ctx GlobalPage var))
    | SH_LOCAL_S_REF var -> push ctx (Load (page_var ctx LocalPage var))
    | SH_LOCALREF_SASSIGN_LOCALSREF (lvar, rvar) ->
        emit_expression ctx
          (AssignOp
             ( S_ASSIGN,
               page_var ctx LocalPage lvar,
               Load (page_var ctx LocalPage rvar) ))
    | SH_LOCAL_APUSHBACK_LOCALSREF (arrayvar, strvar) ->
        emit_expression ctx
          (sh_apushback_localsref ctx LocalPage arrayvar strvar)
    | SH_GLOBAL_APUSHBACK_LOCALSREF (glob, local) ->
        emit_expression ctx (sh_apushback_localsref ctx GlobalPage glob local)
    | SH_STRUCT_APUSHBACK_LOCALSREF (memb, local) ->
        emit_expression ctx (sh_apushback_localsref ctx StructPage memb local)
    | SH_S_ASSIGN_CALLSYS19 -> (
        match take_stack ctx with
        | [ expr; Load lval ] ->
            emit_expression ctx
              (AssignOp (S_ASSIGN, lval, Call (SysCall 19, [ expr ])))
        | stack -> unexpected_stack "SH_S_ASSIGN_CALLSYS19" stack)
    | SH_S_ASSIGN_STR0 n -> (
        match take_stack ctx with
        | [ Load lval ] ->
            emit_expression ctx
              (AssignOp (S_ASSIGN, lval, String Ain.ain.str0.(n)))
        | stack -> unexpected_stack "SH_S_ASSIGN_STR0" stack)
    | SH_SASSIGN_LOCALSREF local ->
        emit_expression ctx (sh_sassign_sref ctx LocalPage local)
    | SH_SASSIGN_STRUCTSREF memb ->
        emit_expression ctx (sh_sassign_sref ctx StructPage memb)
    | SH_SASSIGN_GLOBALSREF glob ->
        emit_expression ctx (sh_sassign_sref ctx GlobalPage glob)
    | SH_STRUCTREF_SASSIGN_LOCALSREF (memb, local) ->
        emit_expression ctx
          (AssignOp
             ( S_ASSIGN,
               page_var ctx StructPage memb,
               Load (page_var ctx LocalPage local) ))
    | SH_LOCALSREF_EMPTY var ->
        push ctx
          (Call (Builtin2 (S_EMPTY, Load (page_var ctx LocalPage var)), []))
    | SH_STRUCTSREF_EMPTY memb ->
        push ctx
          (Call (Builtin2 (S_EMPTY, Load (page_var ctx StructPage memb)), []))
    | SH_GLOBALSREF_EMPTY var ->
        push ctx
          (Call (Builtin2 (S_EMPTY, Load (page_var ctx GlobalPage var)), []))
    | SH_LOC_LT_IMM_OR_LOC_GE_IMM (local, imm1, imm2) ->
        let v = Load (page_var ctx LocalPage local) in
        push ctx
          (BinaryOp
             ( PSEUDO_LOGOR,
               BinaryOp (LT, v, Number imm1),
               BinaryOp (GTE, v, Number imm2) ))
    | X_ICAST sno -> x_icast ctx sno
    | insn ->
        Printf.failwithf "Unknown instruction %s" (show_instruction insn) ()
  in
  while not (List.is_empty ctx.instructions) do
    try step ()
    with Failure msg when not (String.is_prefix msg ~prefix:"0x") ->
      Printf.failwithf "0x%x: %s" ctx.last_fetched msg ()
  done;
  let term = Option.value !terminator ~default:seq_terminator in
  last_exits := [];
  (* A kept call result that is used by the branch condition, or that stays
     on the stack when the block ends, is not evaluated again. *)
  let term =
    match term.txt with
    | Branch (a, cond) ->
        let cond =
          List.fold
            (List.filter ctx.kept ~f:(fun x -> uses_value cond x))
            ~init:cond
            ~f:(fun cond x -> substitute (hoist_kept ctx x) cond)
        in
        { term with txt = Branch (a, cond) }
    | _ -> term
  in
  if
    (not settle)
    && List.exists ctx.stack ~f:(fun e ->
        List.exists ctx.kept ~f:(fun k -> phys_equal k e))
  then raise (Need_spill (address, end_address));
  let term =
    if not settle then term
    else
      (* The block completes a statement: nothing stays on the stack but
         stable values, which the successors start with. *)
      let moved = spill_stack ctx in
      let targets =
        match term.txt with
        | Jump a -> [ a ]
        | Branch (a, _) -> [ a; end_address ]
        | Seq -> (
            match ctx.stmts with
            | { txt = Return _ | ScenarioJump _; _ } :: _ -> []
            | _ -> [ end_address ])
        | Switch0 _ | DoWhile0 _ ->
            if not (List.is_empty ctx.stack) then
              failwith "values left on the stack at a switch";
            []
      in
      last_exits :=
        List.map targets ~f:(fun target ->
            let entries =
              List.mapi (List.rev ctx.stack) ~f:(fun pos e ->
                  if List.mem !forced_temps (target, pos) ~equal:Poly.equal then
                    match e with
                    | Page _ | Void ->
                        failwith "cannot merge the stacks of two paths"
                    | _ -> spill_value ctx pos e
                  else e)
            in
            (target, List.rev entries));
      match term.txt with
      | Branch (a, cond) -> { term with txt = Branch (a, substitute moved cond) }
      | Switch0 (id, e) -> { term with txt = Switch0 (id, substitute moved e) }
      | _ -> term
  in
  (term, { condition = ctx.condition; stack = ctx.stack; stmts = ctx.stmts })
