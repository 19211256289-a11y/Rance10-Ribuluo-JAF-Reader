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
open Ast
open Loc

type ast_transform = statement loc -> statement loc

(* Rewrites
      if (cond) { /*empty*/ } else {
        <else-body>
      }
   to
      if (cond)
        goto label;
      <else-body>
      label:
   if <else-body> contains declarations for variables used in the rest of the function. *)
let expand_else_scope stmt =
  let live_vars = ref Set.Poly.empty in
  let process_expr =
    walk_expr ~lvalue_cb:(function
      | Var (LocalPage, v) -> live_vars := Set.Poly.add !live_vars v
      | _ -> ())
  in
  let process_expr_opt = Option.iter ~f:process_expr in
  let rec process_stmt stmt =
    let return txt = [ { stmt with txt } ] in
    match stmt.txt with
    | VarDecl (_, None) -> [ stmt ]
    | VarDecl (_, Some (_, e)) ->
        process_expr e;
        [ stmt ]
    | Expression e ->
        process_expr e;
        [ stmt ]
    | Label _ -> [ stmt ]
    | IfElse (e, ({ txt = Block []; _ } as stmt1), stmt2) -> (
        let live_vars_after_else = !live_vars in
        let has_decls_for_live_vars { txt; _ } =
          match txt with
          | VarDecl (v, _) ->
              if Set.Poly.mem live_vars_after_else v then true else false
          | _ -> false
        in
        match rec_stmt stmt2 with
        | { txt = Block stmts; _ } as stmt2
          when List.exists stmts ~f:has_decls_for_live_vars ->
            let goto_stmt = { stmt1 with txt = Goto (stmt2.end_addr, -1) } in
            let else_block = { stmt1 with txt = Block [] } in
            let label =
              {
                txt = Label (Address stmt2.end_addr);
                addr = stmt2.end_addr;
                end_addr = stmt2.end_addr;
              }
            in
            let if_stmt =
              { stmt with txt = IfElse (e, goto_stmt, else_block) }
            in
            (label :: stmts) @ [ if_stmt ]
        | _ -> return (IfElse (e, stmt1, stmt2)))
    | IfElse (e, stmt1, stmt2) ->
        let stmt1 = rec_stmt stmt1 in
        let stmt2 = rec_stmt stmt2 in
        return @@ IfElse (e, stmt1, stmt2)
    | While (cond, body) ->
        let body = rec_stmt body in
        process_expr cond;
        return @@ While (cond, body)
    | DoWhile (body, cond) ->
        process_expr cond.txt;
        let body = rec_stmt body in
        return @@ DoWhile (body, cond)
    | For (init, cond, inc, body) ->
        let init = Option.map ~f:rec_stmt init in
        let body = rec_stmt body in
        process_expr_opt cond;
        process_expr_opt inc;
        return @@ For (init, cond, inc, body)
    | ForEach r ->
        let body = rec_stmt r.body in
        process_expr r.array;
        return @@ ForEach { r with body }
    | Break -> [ stmt ]
    | Continue -> [ stmt ]
    | Goto _ -> [ stmt ]
    | Return e ->
        process_expr_opt e;
        [ stmt ]
    | ScenarioJump _ -> [ stmt ]
    | Msg (_, e) ->
        process_expr_opt e;
        [ stmt ]
    | Assert args ->
        List.iter args ~f:process_expr;
        [ stmt ]
    | Block stmts ->
        return @@ Block (List.concat (List.map stmts ~f:process_stmt))
        (* reversed order *)
    | Switch (id, e, stmt) ->
        let stmt = rec_stmt stmt in
        process_expr e;
        return @@ Switch (id, e, stmt)
  and rec_stmt stmt = make_block (process_stmt stmt) in
  if Ain.ain.ifthen_optimized then rec_stmt stmt else stmt

let rename_labels stmt =
  let targets = ref [] in
  walk_statement stmt ~f:(function
    | Goto (addr, _) when not (List.mem !targets addr ~equal:( = )) ->
        targets := addr :: !targets
    | _ -> ());
  let targets =
    List.rev !targets
    |> List.mapi ~f:(fun i addr -> (addr, i))
    |> Hashtbl.of_alist_exn (module Int)
  in
  let last_label_addr = ref (-1) in
  let rec update stmt =
    let txt =
      match stmt.txt with
      | Label (Address addr) -> (
          match Hashtbl.find targets addr with
          | Some i when addr <> !last_label_addr ->
              last_label_addr := addr;
              Label (Address i)
          | _ -> Block [] (* remove unused or duplicate labels *))
      | IfElse (e, stmt1, stmt2) -> IfElse (e, update stmt1, update stmt2)
      | While (cond, body) -> While (cond, update body)
      | DoWhile (body, cond) -> DoWhile (update body, cond)
      | For (init, cond, inc, body) -> For (init, cond, inc, update body)
      | Block stmts ->
          (List.map stmts ~f:update
          |> List.filter ~f:(function
            | { txt = Block []; _ } -> false
            | _ -> true)
          |> make_block)
            .txt
      | Switch (id, e, stmt) -> Switch (id, e, update stmt)
      | Goto (addr, x) -> Goto (Hashtbl.find_exn targets addr, x)
      | stmt -> stmt
    in
    { stmt with txt }
  in
  update stmt

let recover_loop_initializer stmt =
  let rec reduce left = function
    | [] -> left
    | s1 :: ({ txt = For (None, None, None, _); _ } as s2) :: right ->
        (* Do not transform loops where both cond and inc are empty. *)
        reduce (s2 :: s1 :: left) right
    | ({ txt = Expression (AssignOp _) | VarDecl (_, Some _); addr; _ } as init)
      :: { txt = For (None, cond, inc, body); end_addr; _ }
      :: right ->
        (* Move the preceding assignment or declaration into the for-init clause. *)
        reduce
          ({ txt = For (Some init, cond, inc, body); addr; end_addr } :: left)
          right
    | stmt :: right -> reduce (stmt :: left) right
  in
  map_block stmt ~f:(fun stmts -> reduce [] (List.rev stmts))

let remove_redundant_return stmt =
  {
    stmt with
    txt =
      (match stmt.txt with
      | Return None -> Block []
      | Block ({ txt = Return None; _ } :: stmts) -> Block stmts
      | Block ({ txt = Return _; _ } :: ({ txt = Return _; _ } :: _ as stmts))
        ->
          Block stmts
      | stmt -> stmt);
  }

let remove_implicit_array_free stmt =
  let process_block stmts =
    let vars =
      List.rev_filter_map stmts ~f:(function
        | { txt = VarDecl (({ type_ = Array _; _ } as var), _); _ } -> Some var
        | _ -> None)
    in
    let remove_free vars stmts =
      List.drop_while stmts ~f:(function
        | {
            txt =
              Expression
                ( Call (Builtin (A_FREE, Var (LocalPage, v)), [])
                | Call
                    ( HllFunc ("Array", { name = "Free"; _ }),
                      [ Load (Var (_, v)) ] ) );
            _;
          } ->
            List.exists vars ~f:(fun var -> phys_equal var v)
        | _ -> false)
    in
    let rec walk vars stmts =
      match stmts with
      | [] -> []
      | ({ txt = Goto _ | Break | Continue; _ } as stmt) :: stmts ->
          stmt :: walk vars (remove_free vars stmts)
      | ({ txt = IfElse (e, stmt1, stmt2); _ } as stmt) :: stmts ->
          {
            stmt with
            txt = IfElse (e, walk_stmt vars stmt1, walk_stmt vars stmt2);
          }
          :: walk vars stmts
      | stmt :: stmts -> stmt :: walk vars stmts
    and walk_stmt vars = function
      | { txt = Block stmts; _ } as stmt ->
          { stmt with txt = Block (walk vars stmts) }
      | { txt = IfElse (e, stmt1, stmt2); _ } as stmt ->
          {
            stmt with
            txt = IfElse (e, walk_stmt vars stmt1, walk_stmt vars stmt2);
          }
      | stmt -> stmt
    in
    if List.is_empty vars then stmts else walk vars (remove_free vars stmts)
  in
  match stmt with
  | { txt = Block stmts; _ } ->
      { stmt with txt = Block (List.map stmts ~f:(map_block ~f:process_block)) }
  | stmt -> map_block stmt ~f:process_block

(* Some functions in Rance 6 and Tsuma Shibori have Array.free for out-of-scope
   variables. This transform removes them. *)
let remove_array_free_for_dead_arrays stmt =
  let dead_arrays = ref [] in
  let process_block stmts =
    let arrays =
      List.filter_map stmts ~f:(function
        | { txt = VarDecl (({ type_ = Array _; _ } as var), _); _ } -> Some var
        | _ -> None)
    in
    let rec remove_free = function
      | {
          txt = Expression (Call (Builtin (A_FREE, Var (LocalPage, v)), []));
          _;
        }
        :: stmts
        when List.exists !dead_arrays ~f:(fun var -> phys_equal var v) ->
          Stdio.eprintf
            "Warning: Removing Array.free for out-of-scope variable %s\n" v.name;
          remove_free stmts
      | ({ txt = Break | Goto _; _ } as stmt) :: stmts ->
          stmt :: remove_free stmts
      | stmts -> stmts
    in
    let stmts = remove_free stmts in
    dead_arrays := List.append arrays !dead_arrays;
    stmts
  in
  map_block stmt ~f:process_block

(* Removes Array.Free() for temporary arrays for array literals. *)
let remove_array_free_for_temporary_arrays stmt =
  if Ain.ain.vers < 12 then stmt
  else
    let process_block =
      List.filter ~f:(function
        | {
            txt =
              Expression
                (Call
                   ( HllFunc ("Array", { name = "Free"; _ }),
                     [ Load (Var (_, v)) ] ));
            _;
          } ->
            not (String.is_prefix v.name ~prefix:"<dummy : new array")
        | _ -> true)
    in
    map_block stmt ~f:process_block

let remove_generated_initializer_call = function
  | { txt = Block stmts; _ } as stmt -> (
      (* The `<struct>@2();` call is the first statement of the constructor, but
         in ain v0/v1 local variable declarations are hoisted ahead of it, so
         skip any leading declarations before looking for the call. *)
      let decls, rest =
        List.split_while (List.rev stmts) ~f:(fun s ->
            match s.txt with VarDecl _ -> true | _ -> false)
      in
      match rest with
      | { txt = Expression (Call (Method (Page StructPage, f), [])); _ } :: rest
        when String.is_suffix f.name ~suffix:"@2" ->
          { stmt with txt = Block (List.rev (decls @ rest)) }
      | _ -> stmt)
  | stmt -> stmt

let remove_dummy_variable_assignment stmt =
  let strip_dummy_assignment = function
    | AssignOp (_, Var (LocalPage, v), expr) when Ain.Variable.is_dummy v ->
        expr
    | expr -> expr
  in
  map_expr ~f:strip_dummy_assignment stmt
  |> map_stmt ~f:(function
    | VarDecl (v, Some (_, e)) when Ain.Variable.is_dummy v -> Expression e
    | stmt -> stmt)

let remove_generated_lockpeek stmt =
  let rec reduce left = function
    | [] -> left
    | ({ txt = Expression (Call (SysCall 4, [])); _ } as unlockpeek) :: right
      -> (
        match left with
        | (( { txt = VarDecl ({ type_ = Ref _; _ }, Some _); _ }
           | { txt = Expression (AssignOp (PSEUDO_REF_ASSIGN, _, _)); _ } ) as
           stmt)
          :: { txt = Expression (Call (SysCall 3, [])); _ }
          :: left ->
            reduce (stmt :: left) right
        | { txt = Expression (Call (SysCall 3, [])); _ } :: left ->
            reduce left right
        | _ -> reduce (unlockpeek :: left) right)
    | stmt :: right -> reduce (stmt :: left) right
  in
  map_block stmt ~f:(fun stmts -> reduce [] (List.rev stmts))

let remove_vardecl_default_rhs stmt =
  map_stmt stmt ~f:(function
    | VarDecl
        ( v,
          Some (_, (Null | RefTo NullPlace | Number 0l | Float 0.0 | String ""))
        ) ->
        VarDecl (v, None)
    | s -> s)

let fold_newline_func_to_msg stmt =
  let rec reduce left = function
    | [] -> left
    | { txt = Msg (m, None); addr; _ }
      :: { txt = Expression (Call _ as e); end_addr; _ }
      :: right ->
        reduce ({ txt = Msg (m, Some e); addr; end_addr } :: left) right
    | stmt :: right -> reduce (stmt :: left) right
  in
  map_block stmt ~f:(fun stmts -> reduce [] (List.rev stmts))

let is_default_arg (param : Ain.Variable.t) arg =
  match (param.init_val, arg) with
  | Some (Ain.Variable.Int n), (Number m | EnumValue (_, m)) -> Int32.equal n m
  | Some (Ain.Variable.Int n), Boolean b -> Int32.equal n (if b then 1l else 0l)
  | Some (Ain.Variable.Float f), Float f' ->
      Int64.equal (Int64.bits_of_float f) (Int64.bits_of_float f')
  | Some (Ain.Variable.String s), String s' -> String.equal s s'
  | ( Some Ain.Variable.Void,
      (Null | RefTo NullPlace | BoundMethod (Number -1l, { name = "NULL"; _ }))
    ) ->
      true
  | _ -> false

let omit_default_args (func : Ain.Function.t) args =
  let params =
    List.filter (Ain.Function.args func) ~f:(fun v ->
        match v.type_ with Type.Void -> false | _ -> true)
  in
  match
    List.map2 args params ~f:(fun arg param ->
        if is_default_arg param arg then OmittedArg else arg)
  with
  | Unequal_lengths -> args
  | Ok args ->
      List.rev
        (List.drop_while (List.rev args) ~f:(function
          | OmittedArg -> true
          | _ -> false))

let implements_interface (func : Ain.Function.t) =
  match (Ain.Function.parse_name func).struct_name with
  | None -> false
  | Some name -> (
      match Hashtbl.find Ain.ain.struct_by_name name with
      | Some struc -> not (Array.is_empty struc.interfaces)
      | None -> false)

let remove_optional_arguments =
  map_expr ~f:(function
    | Call ((Function func as f), args) -> Call (f, omit_default_args func args)
    (* sys4c resolves a call through an interface to the method declaration of
       the interface, which has no default arguments. *)
    | Call ((Method (_, func) as f), args) when not (implements_interface func)
      ->
        Call (f, omit_default_args func args)
    | Call ((Builtin (PSEUDO_A_NUMOF1, _) as f), [ Number 1l ]) -> Call (f, [])
    | Call
        ( (Builtin (A_SORT, _) as f),
          [ (Null | BoundMethod (Number -1l, { name = "NULL"; _ })) ] ) ->
        Call (f, [])
    | Call
        ( (Builtin (A_FIND, _) as f),
          [ a; b; c; (Null | BoundMethod (Number -1l, { name = "NULL"; _ })) ]
        ) ->
        Call (f, [ a; b; c ])
    | Call ((Builtin2 (FTOS, _) as f), [ Number -1l ]) -> Call (f, [])
    | expr -> expr)

(** Rewrites
    {[
      ref array@T dummy2 = array_expr;
      int dummy1 = -1;
      while (++dummy1 < Array.Numof(dummy2)) {
        ref T var = dummy2[dummy1];
        body;
      }
    ]}
    to
    {[
      foreach (var : array_expr) { body }
    ]}

    and
    {[
      ref array@T dummy2 = array_expr;
      int dummy1 = Array.Numof(dummy2);
      while (--dummy1 >= 0) {
        ref T var = dummy2[dummy1];
        body;
      }
    ]}
    to
    {[
      foreach_r (var : array_expr) { body }
    ]} *)
let recognize_foreach stmt =
  let maybe_match_foreach i_assign arr_assign while_stmt =
    match (i_assign, arr_assign, while_stmt) with
    | ( { txt = VarDecl (arr_dummy, Some (ASSIGN, array_expr)); _ },
        { txt = VarDecl (i_var, Some (ASSIGN, i_init)); _ },
        { txt = While (while_cond, while_body); addr; end_addr } ) -> (
        match (i_init, while_cond) with
        | ( Number -1l,
            BinaryOp
              ( LT,
                Load (IncDec (Prefix, Increment, Var (LocalPage, i_var'))),
                Call
                  ( HllFunc ("Array", { name = "Numof"; _ }),
                    [ Load (Var (LocalPage, arr_var)) ] ) ) )
        | ( Call
              ( HllFunc ("Array", { name = "Numof"; _ }),
                [ Load (Var (LocalPage, arr_var)) ] ),
            BinaryOp
              ( GTE,
                Load (IncDec (Prefix, Decrement, Var (LocalPage, i_var'))),
                Number 0l ) )
          when phys_equal i_var i_var'
               && phys_equal arr_dummy arr_var
               && Ain.Variable.is_dummy arr_dummy -> (
            let body_stmts =
              match while_body.txt with
              | Block stmts -> stmts
              | s -> [ { while_body with txt = s } ]
            in
            match List.rev body_stmts with
            | {
                txt =
                  VarDecl
                    ( loop_var,
                      Some
                        ( R_ASSIGN,
                          RefTo
                            (Elem
                               ( Load (Var (LocalPage, arr_var'')),
                                 Load (Var (LocalPage, i_var'')) )) ) );
                _;
              }
              :: body_rest ->
                (* a loop variable that the body binds to something else
                   (hand-written `R_ASSIGN` to it) stays a while loop:
                   `var <- e` on a foreach variable is an assignment to the
                   element *)
                let rebound = ref false in
                List.iter body_rest ~f:(fun s ->
                    walk s ~expr_cb:(function
                      | AssignOp (R_ASSIGN, Var (LocalPage, v), _)
                        when phys_equal v loop_var ->
                          rebound := true
                      | _ -> ()));
                if phys_equal arr_var arr_var'' && phys_equal i_var i_var''
                   && not !rebound
                then
                  let new_body = make_block (List.rev body_rest) in
                  let foreach_stmt =
                    {
                      txt =
                        ForEach
                          {
                            rev = not Poly.(i_init = Number (-1l));
                            var = loop_var;
                            ivar =
                              (if Ain.Variable.is_dummy i_var then None
                               else Some i_var);
                            array = array_expr;
                            body = new_body;
                          };
                      addr;
                      end_addr;
                    }
                  in
                  Some foreach_stmt
                else None
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  let rec reduce acc stmts =
    match stmts with
    | s3 :: s2 :: s1 :: tail -> (
        match maybe_match_foreach s1 s2 s3 with
        | Some new_stmt -> reduce (new_stmt :: acc) tail
        | None -> reduce (s3 :: acc) (s2 :: s1 :: tail))
    | s :: tail -> reduce (s :: acc) tail
    | [] -> List.rev acc
  in
  map_block stmt ~f:(fun stmts -> reduce [] stmts)

let simplify_boolean_expr stmt =
  if Ain.ain.vers < 6 then stmt
  else
    map_expr stmt ~f:(function
      | UnaryOp (NOT, BinaryOp (GT, e1, e2)) -> BinaryOp (LTE, e1, e2)
      | UnaryOp (NOT, BinaryOp (LT, e1, e2)) -> BinaryOp (GTE, e1, e2)
      | UnaryOp (NOT, BinaryOp (GTE, e1, e2)) -> BinaryOp (LT, e1, e2)
      | UnaryOp (NOT, BinaryOp (LTE, e1, e2)) -> BinaryOp (GT, e1, e2)
      | UnaryOp (NOT, BinaryOp (EQUALE, e1, e2)) -> BinaryOp (NOTE, e1, e2)
      | UnaryOp (NOT, BinaryOp (NOTE, e1, e2)) -> BinaryOp (EQUALE, e1, e2)
      | BinaryOp (NOTE, e, Boolean false) -> e
      | expr -> expr)

let strip_option = function Option obj -> obj | obj -> obj

let convert_ternary_op_to_null_coalescing stmt =
  if Ain.ain.vers < 11 then stmt
  else
    map_expr stmt ~f:(function
      | TernaryOp
          ( UnaryOp
              (NOT, BinaryOp ((EQUALE | R_EQUALE), obj, (Null | Number -1l))),
            e1,
            e2 )
        when contains_expr e1 (strip_option obj) ->
          BinaryOp
            (PSEUDO_NULL_COALESCE, insert_option e1 (strip_option obj), e2)
      | TernaryOp
          (BinaryOp ((EQUALE | R_EQUALE), obj, (Null | Number -1l)), e1, e2)
        when contains_expr e2 (strip_option obj) ->
          BinaryOp
            (PSEUDO_NULL_COALESCE, insert_option e2 (strip_option obj), e1)
      | expr -> expr)

let simplify_null_coalescing stmt =
  if Ain.ain.vers < 11 then stmt
  else
    map_expr stmt ~f:(function
      (* expr? ?? NULL | expr ?? NULL => expr *)
      | BinaryOp (PSEUDO_NULL_COALESCE, (Option e1 | e1), Null) -> e1
      (* expr1? ?? expr2 => expr1 ?? expr2 *)
      | BinaryOp (PSEUDO_NULL_COALESCE, Option e1, e2) ->
          BinaryOp (PSEUDO_NULL_COALESCE, e1, e2)
      (* Same, with the option marker inside the deref of a nullable *)
      | BinaryOp (PSEUDO_NULL_COALESCE, Load (Pointee (Option e1)), e2) ->
          BinaryOp (PSEUDO_NULL_COALESCE, Load (Pointee e1), e2)
      (* SceneTitle@0 and SceneLoad@0 in Rance10. Conversion from option<enum> to ref<enum> *)
      | BinaryOp
          (PSEUDO_NULL_COALESCE, RefTo (Pointee (TempRef (_, Option e1))), e2)
        ->
          BinaryOp (PSEUDO_NULL_COALESCE, e1, e2)
      | expr -> expr)

(* `(tmp <- f()).m(); ... tmp ...` => `tmp <- f(); tmp.m(); ... tmp ...`
   for a named dummy (see BasicBlock.named_dummies): the assignment that the
   statement evaluates first becomes a statement of its own. Hand-written
   bytecode keeps the objects that calls return in named variables
   (`f(); PUSHLOCALPAGE; PUSH v; REF; DELETE; PUSHLOCALPAGE; SWAP; PUSH v;
   SWAP; ASSIGN`, the store of a temporary): the assignments are hoisted in
   the order of evaluation, also from the arguments of a call after values
   that cannot change (`scene.F(x <- new S(a <- f(), b <- g()))`), and also
   in a statement that is not in a block (the body of an `if`). *)
let hoist_named_dummy_assignments stmt =
  if Ain.ain.vers < 11 then stmt
  else
    (* also for a reference variable: sys4c has no `(x <- e).m` *)
    let hoistable (v : Ain.Variable.t) =
      BasicBlock.is_named_dummy v
      || match v.type_ with Ref _ -> true | _ -> false
    in
    (* values whose evaluation can move after the hoisted assignment (the
       variables that they read are checked in [split]) *)
    let skippable = function
      | Load (Var _) | Page _ | Number _ | Boolean _ | Character _ | Float _
      | EnumValue _ | String _ | Null ->
          true
      | _ -> false
    in
    let rec first skipped = function
      | AssignOp (_, Var (LocalPage, v), _) as e when hoistable v -> Some e
      | Call (Method (obj, _), args) -> first_in skipped (obj :: args)
      | Call (Delegate (_, dg), args) -> first_in skipped (dg :: args)
      | PropertySet { obj; _ } -> first skipped obj
      | Load (Slot (obj, _) | Member (obj, _) | Elem (obj, _))
      | RefTo (Slot (obj, _) | Member (obj, _) | Elem (obj, _)) ->
          first skipped obj
      | Load (Pointee e) | RefTo (Pointee e) -> first skipped e
      | AssignOp (_, (Slot (obj, _) | Member (obj, _) | Elem (obj, _)), _) ->
          first skipped obj
      | AssignOp (_, Pointee e, _) -> first skipped e
      | BinaryOp (_, l, _) -> first skipped l
      | UnaryOp (_, e) -> first skipped e
      | Call ((Function _ | HllFunc _), args) -> first_in skipped args
      | New { args; _ } -> first_in skipped args
      | Copy e -> first skipped e
      | _ -> None
    (* the first of [es] that is evaluated, after values that are skipped *)
    and first_in skipped = function
      | [] -> None
      | e :: rest -> (
          match first skipped e with
          | Some _ as a -> a
          | None when skippable e ->
              skipped := e :: !skipped;
              first_in skipped rest
          | None -> None)
    in
    let reads (v : Ain.Variable.t) e =
      let exception Found in
      try
        walk_expr
          ~lvalue_cb:(function
            | Var (_, v') when phys_equal v v' -> raise Found
            | _ -> ())
          e;
        false
      with Found -> true
    in
    let rec pure_lvalue = function
      | Var _ -> true
      | Member (e, _) | Slot (e, _) -> pure_expr e
      | Elem (arr, idx) -> pure_expr arr && pure_expr idx
      | _ -> false
    and pure_expr = function
      | Page _ | Number _ | Boolean _ | Character _ | Float _ | EnumValue _
      | String _ | Null ->
          true
      | Load lv | RefTo lv -> pure_lvalue lv
      | _ -> false
    in
    (* [top]: e is the expression of an expression statement, so that an
       assignment there is the statement itself *)
    let rec split ~top e =
      let skipped = ref [] in
      match first skipped e with
      | Some (AssignOp (_, (Var (_, v) as lhs), _) as a)
        when (not (phys_equal a e)) || not top ->
          if List.exists !skipped ~f:(reads v) then None
          else
            let e' =
              map_expr
                { txt = Expression e; addr = -1; end_addr = -1 }
                ~f:(fun x -> if Poly.equal x a then Load lhs else x)
            in
            (match e'.txt with Expression e' -> Some (a, e') | _ -> None)
      | Some (AssignOp (op, (Var (_, v) as lhs), rhs)) -> (
          match rhs with
          | AssignOp (_, (Var (LocalPage, v') as lhs'), _)
            when hoistable v' && not (reads v rhs) ->
              (* x <- (y <- e): y <- e; x <- y *)
              Some (rhs, AssignOp (op, lhs, Load lhs'))
          | _ ->
              (* the statement is the assignment: look into its right side *)
              Option.map (split ~top:false rhs) ~f:(fun (a, rhs') ->
                  (a, AssignOp (op, lhs, rhs'))))
      | None when top -> (
          match e with
          | AssignOp (op, lhs, rhs) when pure_lvalue lhs -> (
              match rhs with
              | AssignOp (_, (Var (LocalPage, v') as lhs'), _)
                when hoistable v' && not (reads v' (Load lhs)) ->
                  (* lhs = (y <- e): y <- e; lhs = y *)
                  Some (rhs, AssignOp (op, lhs, Load lhs'))
              | _ -> (
                  match split ~top:false rhs with
                  | Some ((AssignOp (_, Var (_, v'), _) as a), rhs')
                    when not (reads v' (Load lhs)) ->
                      Some (a, AssignOp (op, lhs, rhs'))
                  | _ -> None))
          | _ -> None)
      | _ -> None
    in
    (* the assignments of [e] in the order of evaluation, then what is left
       of e *)
    let rec flatten ~top e =
      match split ~top e with
      | Some (a, e') -> flatten ~top:true a @ flatten ~top e'
      | None -> [ e ]
    in
    (* statements in reverse order *)
    let hoist_list stmts =
      List.concat_map stmts ~f:(fun s ->
          let hoisted e (txt : expr -> statement) =
            match List.rev (flatten ~top:false e) with
            | [] | [ _ ] -> [ s ]
            | last :: assignments ->
                { s with txt = txt last }
                :: List.map assignments ~f:(fun a ->
                    { s with txt = Expression a; end_addr = s.addr })
          in
          match s.txt with
          | Expression e -> (
              match List.rev (flatten ~top:true e) with
              | [] | [ _ ] -> [ s ]
              | last :: assignments ->
                  { s with txt = Expression last }
                  :: List.map assignments ~f:(fun a ->
                      { s with txt = Expression a; end_addr = s.addr }))
          | VarDecl (v, Some (op, e)) ->
              hoisted e (fun e' -> VarDecl (v, Some (op, e')))
          | Return (Some e) -> hoisted e (fun e' -> Return (Some e'))
          | IfElse (e, s1, s2) -> hoisted e (fun e' -> IfElse (e', s1, s2))
          | _ -> [ s ])
    in
    let rec go (s : statement loc) =
      let txt =
        match s.txt with
        | IfElse (e, s1, s2) -> IfElse (e, go_alone s1, go_alone s2)
        | While (c, b) -> While (c, go_alone b)
        | DoWhile (b, c) -> DoWhile (go_alone b, c)
        | For (i, c, inc, b) -> For (i, c, inc, go_alone b)
        | ForEach r -> ForEach { r with body = go_alone r.body }
        | Switch (id, e, b) -> Switch (id, e, go_alone b)
        | Block stmts -> Block (hoist_list (List.map stmts ~f:go))
        | txt -> txt
      in
      { s with txt }
    (* a statement that is not in a block: a block if something is hoisted *)
    and go_alone (s : statement loc) =
      let s = go s in
      match s.txt with
      | Block _ -> s
      | _ -> (
          match hoist_list [ s ] with
          | [ s' ] -> s'
          | stmts -> { s with txt = Block stmts })
    in
    go_alone stmt

(* A variable that is used outside the block that declares it, or before
   the declaration (code with gotos into and out of blocks; hand-written
   bytecode has no blocks at all): the declaration moves to the top of the
   function, and an initializer becomes an assignment. *)
let hoist_escaping_decls (body : statement loc) =
  let seq = ref 0 in
  let decls = ref [] in
  let uses = ref [] in
  let note_expr e =
    walk_expr
      ~lvalue_cb:(function
        | Var (LocalPage, v) -> uses := (v, !seq) :: !uses | _ -> ())
      e
  in
  let rec scan scope_end (s : statement loc) =
    Int.incr seq;
    match s.txt with
    | VarDecl (_, Some (_, Call (Builtin (A_ALLOC, _), _))) -> ()
    | VarDecl (v, init) ->
        Option.iter init ~f:(fun (_, e) -> note_expr e);
        decls := (v, !seq, scope_end, Option.is_some init) :: !decls
    | Expression e -> note_expr e
    | Assert args -> List.iter args ~f:note_expr
    | Return e | Msg (_, e) -> Option.iter e ~f:note_expr
    | IfElse (e, s1, s2) ->
        note_expr e;
        scope s1;
        scope s2
    | While (e, b) ->
        note_expr e;
        scope b
    | DoWhile (b, e) ->
        scope b;
        note_expr e.txt
    | Switch (_, e, b) ->
        note_expr e;
        scope b
    | For (init, cond, inc, b) ->
        (* sys4c lets the variable of the init clause be used after the
           loop, to the end of the enclosing block *)
        Option.iter init ~f:(fun s ->
            match s.txt with
            | VarDecl (v, init) ->
                Option.iter init ~f:(fun (_, e) -> note_expr e);
                decls := (v, !seq, scope_end, Option.is_some init) :: !decls
            | Expression e -> note_expr e
            | _ -> ());
        Option.iter cond ~f:note_expr;
        Option.iter inc ~f:note_expr;
        scope b
    | ForEach { array; body; _ } ->
        note_expr array;
        scope body
    | Block _ -> scope s
    | Label _ | Break | Continue | Goto _ | ScenarioJump _ -> ()
  and scope (s : statement loc) =
    let end_ = ref Int.max_value in
    (match s.txt with
    | Block stmts -> List.iter (List.rev stmts) ~f:(scan end_)
    | _ -> scan end_ s);
    end_ := !seq
  in
  scope body;
  let cast_vars = ref [] in
  walk body ~expr_cb:(function
    | AssignOp (_, Var (LocalPage, v), InterfaceCast _) ->
        cast_vars := v :: !cast_vars
    | _ -> ());
  let escaping =
    List.filter_map !decls ~f:(fun ((v : Ain.Variable.t), d, end_, has_init) ->
        (* `T x;` after the uses of an object variable is where the compiler
           released it: `(x = T(e))` declared it. *)
        let marker = (not has_init) && Stdlib.List.memq v !cast_vars in
        if
          List.exists !uses ~f:(fun (v', u) ->
              phys_equal v v' && ((u < d && not marker) || u > !end_))
        then Some v
        else None)
  in
  if List.is_empty escaping then body
  else
    let escapes v = Stdlib.List.memq v escaping in
    let assignment (v : Ain.Variable.t) op e =
      (* `ref T x = e;` becomes `x <- e;` *)
      let op =
        match (v.type_, op) with
        | (Ref _ | FatRef _), Instructions.(ASSIGN | R_ASSIGN) -> Instructions.PSEUDO_REF_ASSIGN
        | _ -> op
      in
      AssignOp (op, Var (LocalPage, v), e)
    in
    let body =
      map_stmt body ~f:(function
        | VarDecl (v, Some (op, e)) when escapes v ->
            Expression (assignment v op e)
        (* `for (int i = 0; ...)`: `for (i = 0; ...)` *)
        | For (Some ({ txt = VarDecl (v, init); _ } as s), cond, inc, b)
          when escapes v ->
            let init =
              Option.map init ~f:(fun (op, e) ->
                  { s with txt = Expression (assignment v op e) })
            in
            For (init, cond, inc, b)
        | stmt -> stmt)
      |> map_block ~f:(fun stmts ->
          List.filter stmts ~f:(function
            | { txt = VarDecl (v, None); _ } -> not (escapes v)
            | _ -> true))
    in
    let decls =
      List.map escaping ~f:(fun v ->
          { txt = VarDecl (v, None); addr = body.addr; end_addr = body.addr })
    in
    match body.txt with
    | Block stmts -> { body with txt = Block (stmts @ decls) }
    | _ -> { body with txt = Block (body :: decls) }

(* Local variables printed under another name than their AIN name: the
   variable records, by identity (see rename_shadowing_vars). *)
let renamed_vars : (Ain.Variable.t * string) list ref = ref []

let var_name (v : Ain.Variable.t) =
  match List.find !renamed_vars ~f:(fun (v', _) -> phys_equal v v') with
  | Some (_, n) -> n
  | None -> v.name

(* Two local variables with the same name, the second one declared where the
   first one is still used (AssistantButtonCollection@Init: the index of a
   first foreach, used after it, and the index of a second foreach, both
   `index`, both used in the second loop). The second one is printed as
   `name_N`. Scopes as in sys4c: a declaration (also the variables of a
   foreach and the for-init declaration) is visible to the end of the
   enclosing block. *)
let rename_shadowing_vars (func : Ain.Function.t) (body : statement loc) =
  let seq = ref 0 in
  let decls = ref [] in
  let uses = ref [] in
  let note_expr e =
    walk_expr
      ~lvalue_cb:(function
        | Var (LocalPage, v) -> uses := (v, !seq) :: !uses | _ -> ())
      e
  in
  let decl scope_end v = decls := (v, !seq, scope_end) :: !decls in
  let rec scan scope_end (s : statement loc) =
    Int.incr seq;
    match s.txt with
    | VarDecl (v, init) ->
        Option.iter init ~f:(fun (_, e) -> note_expr e);
        decl scope_end v
    | Expression e -> note_expr e
    | Assert args -> List.iter args ~f:note_expr
    | Return e | Msg (_, e) -> Option.iter e ~f:note_expr
    | IfElse (e, s1, s2) ->
        note_expr e;
        scope s1;
        scope s2
    | While (e, b) ->
        note_expr e;
        scope b
    | DoWhile (b, e) ->
        scope b;
        note_expr e.txt
    | Switch (_, e, b) ->
        note_expr e;
        scope b
    | For (init, cond, inc, b) ->
        Option.iter init ~f:(fun s ->
            match s.txt with
            | VarDecl (v, init) ->
                Option.iter init ~f:(fun (_, e) -> note_expr e);
                decl scope_end v
            | Expression e -> note_expr e
            | _ -> ());
        Option.iter cond ~f:note_expr;
        Option.iter inc ~f:note_expr;
        scope b
    | ForEach { var; ivar; array; body; _ } ->
        note_expr array;
        decl scope_end var;
        Option.iter ivar ~f:(decl scope_end);
        scope body
    | Block _ -> scope s
    | Label _ | Break | Continue | Goto _ | ScenarioJump _ -> ()
  and scope (s : statement loc) =
    let end_ = ref Int.max_value in
    (match s.txt with
    | Block stmts -> List.iter (List.rev stmts) ~f:(scan end_)
    | _ -> scan end_ s);
    end_ := !seq
  in
  scope body;
  let taken = Hash_set.create (module String) in
  Array.iter func.vars ~f:(fun (v : Ain.Variable.t) -> Hash_set.add taken v.name);
  (* the other variable must be visible already: a parameter, or declared
     before (one declared later inside the scope just shadows this one) *)
  let declared_before (v' : Ain.Variable.t) d =
    List.for_all !decls ~f:(fun (v'', d'', _) -> not (phys_equal v' v'') || d'' < d)
  in
  List.iter (List.rev !decls) ~f:(fun ((v : Ain.Variable.t), d, end_) ->
      if
        List.exists !uses ~f:(fun ((v' : Ain.Variable.t), u) ->
            (not (phys_equal v v'))
            && String.equal v.name v'.name
            && u > d && u <= !end_
            && declared_before v' d)
        && not (List.exists !renamed_vars ~f:(fun (v', _) -> phys_equal v v'))
      then (
        let rec fresh k =
          let n = Printf.sprintf "%s_%d" v.name k in
          if Hash_set.mem taken n then fresh (k + 1) else n
        in
        let n = fresh 1 in
        Hash_set.add taken n;
        renamed_vars := (v, n) :: !renamed_vars));
  body

(* Declares, at the top of the function, the local variables that are used
   but never declared: the first use of the variable is an assignment
   inside an expression (hand-written bytecode). A variable that `x = T(e)`
   assigns is declared by that expression. *)
let declare_undeclared_locals (func : Ain.Function.t) (body : statement loc) =
  let declared = ref [] and used = ref [] and cast = ref [] in
  walk body
    ~stmt_cb:(function
      | VarDecl (v, _) -> declared := v :: !declared
      | ForEach { var; ivar; _ } ->
          declared := var :: (Option.to_list ivar @ !declared)
      | _ -> ())
    ~expr_cb:(function
      | AssignOp (_, Var (LocalPage, v), InterfaceCast _) -> cast := v :: !cast
      | _ -> ())
    ~lvalue_cb:(function
      | Var (LocalPage, v) -> used := v :: !used | _ -> ());
  let mem l v = Stdlib.List.memq v l in
  let missing =
    List.drop (Array.to_list func.vars) func.nr_args
    |> List.filter ~f:(fun (v : Ain.Variable.t) ->
        mem !used v
        && (not (mem !declared v))
        && (not (mem !cast v))
        && (not (Ain.Variable.is_dummy v))
        && match v.type_ with Void -> false | _ -> true)
  in
  if List.is_empty missing then body
  else
    let decls =
      List.rev_map missing ~f:(fun v ->
          { txt = VarDecl (v, None); addr = body.addr; end_addr = body.addr })
    in
    match body.txt with
    | Block stmts -> { body with txt = Block (stmts @ decls) }
    | _ -> { body with txt = Block (body :: decls) }

let apply_all_transforms stmt =
  stmt |> convert_ternary_op_to_null_coalescing |> simplify_null_coalescing
  |> expand_else_scope |> rename_labels |> recover_loop_initializer
  |> recognize_foreach |> remove_implicit_array_free
  |> remove_array_free_for_dead_arrays |> remove_array_free_for_temporary_arrays
  |> remove_generated_lockpeek |> remove_redundant_return
  |> remove_dummy_variable_assignment |> hoist_named_dummy_assignments
  |> remove_vardecl_default_rhs
  |> fold_newline_func_to_msg |> remove_optional_arguments
  |> simplify_boolean_expr |> hoist_escaping_decls
