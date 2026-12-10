(* Copyright (C) 2021 Nunuhara Cabbage <nunuhara@haniwa.technology>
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

open Common
open Base
open Jaf
open CompileError

type scope_kind = ScopeAnon | ScopeLoop | ScopeSwitch

(* Local variables of a function, ordered by index. *)
module Var = struct
  module T = struct
    type t = variable

    let compare (a : t) (b : t) = Option.compare Int.compare a.index b.index
    let sexp_of_t (v : t) = Sexp.Atom v.name
  end

  include T
  include Comparator.Make (T)
end

type var_set = (variable, Var.comparator_witness) Set.t

type scope = {
  (* variables allocated before entering the scope *)
  initial_vars : var_set;
  (* list of unresolved break statements *)
  mutable breaks : (statement * var_set) list;
  (* list of unresolved continue statements *)
  mutable continues : (statement * var_set) list;
}

type label_data = {
  (* list of variables allocated at the label *)
  mutable live_vars : var_set option;
  (* list of goto statements to the label *)
  mutable gotos : (statement * var_set) list;
}

let dummy_var_seqno = ref 0

(* The temporary that makes a reference to a value has the name that the original compiler
   gives it: sys4dc recognizes it by the name (BlockEval, `?? d` on a reference to a number) *)
let rvalue_dummy_name = "<dummy : 右辺値参照化用>"

(* `c ? obj.Prop : b` where the getter of Prop returns an interface and obj is
   a simple receiver: compiled as `c; IFZ F; obj; PUSH 0; JUMP M; F: b; JUMP E;
   M: getter; E:` (Codegen12) *)
let is_then_property (g : fundecl) (obj : expression) =
  String.is_suffix g.name ~suffix:"::get"
  && (match g.return.ty with IFace _ -> true | _ -> false)
  && (match obj.node with
     | This | Ident _ | Member (_, _, ClassVariable _) -> true
     | _ -> false)
  && match obj.ty with IFace _ | Ref (IFace _) | Wrap (IFace _) -> false | _ -> true

class variable_alloc_visitor ctx =
  object (self)
    inherit ivisitor as super
    val func_vars : variable list Stack.t = Stack.create ()
    val scopes = Stack.create ()
    val mutable labels = Hashtbl.create (module String)

    method start_scope =
      Stack.push scopes
        { initial_vars = self#current_var_set; breaks = []; continues = [] }

    method end_scope kind =
      let scope = Stack.pop_exn scopes in
      let update_break_continue (stmt, vars) =
        stmt.delete_vars <- Set.elements (Set.diff vars scope.initial_vars)
      in
      (* function to transfer breaks to parent scope *)
      let carry_breaks () =
        match Stack.top scopes with
        | None -> (
            match scope.breaks with
            | [] -> ()
            | (stmt, _) :: _ ->
                compile_error "Unresolved break statement" (ASTStatement stmt))
        | Some parent -> parent.breaks <- List.append parent.breaks scope.breaks
      in
      (* function to transfer continues to parent scope *)
      let carry_continues () =
        match Stack.top scopes with
        | None -> (
            match scope.continues with
            | [] -> ()
            | (stmt, _) :: _ ->
                compile_error "Unresolved continue statement"
                  (ASTStatement stmt))
        | Some parent ->
            parent.continues <- List.append parent.continues scope.continues
      in
      match kind with
      | ScopeLoop ->
          List.iter scope.breaks ~f:update_break_continue;
          List.iter scope.continues ~f:update_break_continue
      | ScopeSwitch ->
          List.iter scope.breaks ~f:update_break_continue;
          carry_continues ()
      | ScopeAnon ->
          carry_breaks ();
          carry_continues ()

    method resolve_gotos =
      Hashtbl.iter labels ~f:(fun { live_vars; gotos } ->
          match live_vars with
          | Some label_vars ->
              List.iter gotos ~f:(fun (stmt, goto_vars) ->
                  (* variables which aren't in-scope at the target label should be deleted *)
                  stmt.delete_vars <-
                    Set.elements (Set.diff goto_vars label_vars))
          | None ->
              compile_error "Unresolved label"
                (ASTStatement (fst (List.last_exn gotos))));
      Hashtbl.clear labels

    method current_var_set =
      Set.of_list
        (module Var)
        (List.filter self#env#var_list ~f:(fun v -> Option.is_some v.index))

    method add_continue stmt =
      let scope = Stack.top_exn scopes in
      scope.continues <- (stmt, self#current_var_set) :: scope.continues

    method add_break stmt =
      let scope = Stack.top_exn scopes in
      scope.breaks <- (stmt, self#current_var_set) :: scope.breaks

    method add_label name stmt =
      Hashtbl.update labels name ~f:(function
        | None -> { live_vars = Some self#current_var_set; gotos = [] }
        | Some { live_vars = None; gotos } ->
            { live_vars = Some self#current_var_set; gotos }
        | Some _ -> compile_error "Duplicate label" (ASTStatement stmt))

    method add_goto name stmt =
      let d =
        Hashtbl.find_or_add labels name ~default:(fun _ ->
            { live_vars = None; gotos = [] })
      in
      d.gotos <- (stmt, self#current_var_set) :: d.gotos

    method add_var (v : variable) =
      let vars = Stack.pop_exn func_vars in
      let i = List.length vars in
      v.index <- Some i;
      Stack.push func_vars
        (if is_two_slot v.type_spec.ty || Poly.equal v.kind CastVar then
           let void =
             {
               name = "<void>";
               location = v.location;
               array_dim = [];
               is_const = false;
               is_private = false;
               kind = v.kind;
               type_spec = { ty = Void; location = v.type_spec.location };
               initval = None;
               index = Some (i + 1);
             }
           in
           void :: v :: vars
         else v :: vars)

    method create_dummy_var name ty =
      (* create dummy ref variable to store object for extent of statement *)
      let v =
        {
          name = Printf.sprintf "<dummy : %s : %d>" name !dummy_var_seqno;
          location = dummy_location;
          array_dim = [];
          is_const = false;
          is_private = false;
          kind = LocalVar;
          type_spec = { ty; location = dummy_location };
          initval = None;
          index = None;
        }
      in
      self#add_var v;
      self#env#push_var v;
      dummy_var_seqno := !dummy_var_seqno + 1;
      v

    (* Call results that keep no temporary: the receiver of Delegate.Clear
       (`this.SendEnquete.Clear()`: getter; CALLHLL Delegate Clear, while
       `this.SendEnquete.Empty()` keeps the result of the getter in one;
       enquate::detail::CEnqueteView@Unprepare / @ClickSendButton) *)
    val mutable no_temporary : expression list = []

    (* AIN v11+: the name and the type of the temporary that holds the value
       of [expr] until the end of the statement, if it needs one:
       - the object that a call returns by reference,
       - a new object,
       - a value that is passed by reference. *)
    method private v11_dummy (expr : expression) : (string * jaf_type) option =
      if List.mem no_temporary expr ~equal:phys_equal then None
      else
      let ref_like : jaf_type -> bool = function
        (* a getter of a delegate property returns `ref delegate`: one slot,
           like an object *)
        | Ref (Struct _ | String | Array _ | Delegate _)
        | IFace _
        | Ref (Int | Bool | Float | LongInt | Enum _ | IFace _) ->
            true
        | _ -> false
      in
      match expr.node with
      | Call (_, _, (FunctionCall f | MethodCall f | DelegateCall f | FuncTypeCall f))
        when ref_like f.return.ty ->
          Some
            ( Printf.sprintf
                "<dummy : %s\xe3\x81\xae\xe6\x88\xbb\xe3\x82\x8a\xe5\x80\xa4>"
                (mangled_name f),
              f.return.ty )
      | Call (_, args, HLLCall (_, f)) ->
          (* The generic parameter of an Array function is the type of the
             elements. *)
          let elem =
            match args with
            | Some obj :: _ -> (
                match obj.ty with
                | Array t | Ref (Array t) | Wrap (Array t) -> Some t
                | _ -> None)
            | _ -> None
          in
          let rec subst (t : jaf_type) : jaf_type =
            match (t, elem) with
            | HLLParam, Some e -> e
            | Ref t', _ -> ( match subst t' with Ref _ as r -> r | r -> Ref r)
            (* `ref array` (Sort, QuickSort, Remain, ...): the array itself *)
            | Array t', _ -> Array (subst t')
            | t, _ -> t
          in
          (* an element of an array of interfaces: the temporary holds the
             interface value (two slots), as in the original
             (elkeditor::detail::CAlphaKeyFrameProperty@SetEmitterNumber) *)
          let ty =
            match subst f.return.ty with Ref (IFace _ as t) -> t | t -> t
          in
          (* named like the temporaries of method calls ("<dummy : At" + the
             suffix of the original compiler, as for FunctionCall above) *)
          if ref_like ty then
            Some
              ( Printf.sprintf
                  "<dummy : %s\xe3\x81\xae\xe6\x88\xbb\xe3\x82\x8a\xe5\x80\xa4>"
                  f.name,
                ty )
          else None
      | New ts ->
          Some
            ( Printf.sprintf "<dummy : new %s>" (jaf_type_to_string ts.ty),
              Ref ts.ty )
      | RvalueRef e -> (
          match self#v11_dummy e with
          | Some _ -> None (* the value has a temporary of its own *)
          | None ->
              let ty : jaf_type =
                match e.ty with
                | (Int | Bool | Float | LongInt | Enum _) as t -> t
                | Ref _ as t -> t
                | t -> Ref t
              in
              Some (rvalue_dummy_name, ty))
      | _ -> None

    (* The receiver of a method call. A receiver that a call returned by
       value is kept in a temporary. *)
    method private visit_receiver (obj : expression) =
      self#visit_expression obj;
      match (obj.node, obj.ty) with
      | Call _, Struct _ ->
          let v = self#v11_new_dummy ("<dummy : receiver>", Ref obj.ty) in
          obj.node <- DummyRef (v, clone_expr obj)
      | _ -> ()

    method private v11_new_dummy (name, ty) : variable =
      let v =
        {
          name;
          location = dummy_location;
          array_dim = [];
          is_const = false;
          is_private = false;
          kind = LocalVar;
          type_spec = { ty; location = dummy_location };
          initval = None;
          index = None;
        }
      in
      self#add_var v;
      (* `break` and `continue` release the temporaries of the blocks that
         they leave *)
      self#env#push_var v;
      v

    method! visit_expression expr =
      if ctx.version >= 1100 then
        match expr.node with
        | DummyRef _ ->
            (* Visited already: the receiver of a built-in method is also the
               first argument of the library call. *)
            ()
        (* int(new S(args)): the int owns the new object, no temporary
           (Codegen12, hand-written code that keeps a handle in an int) *)
        | Cast (Int, { node = Call ({ node = New _; _ }, args, _); _ }) ->
            List.iter args ~f:(Option.iter ~f:self#visit_expression)
        | Cast (Int, { node = New _; _ }) -> ()
        | Call
            ( { node = Member (obj, "Clear", BuiltinHLL { hll_name = "Delegate"; _ }); _ },
              _,
              HLLCall _ )
          when not (List.mem no_temporary obj ~equal:phys_equal) ->
            no_temporary <- obj :: no_temporary;
            self#visit_expression expr
        | Assign
            ( _,
              {
                node =
                  Call
                    ( { node = Member (obj, _, ClassMethod acc); _ },
                      [],
                      MethodCall _ );
                _;
              },
              rhs )
          when String.is_suffix acc.name ~suffix:"::get"
               && not (getter_only_struct ctx acc) ->
            (* obj.Prop = rhs: the setter is called, not the getter *)
            self#visit_expression obj;
            self#visit_expression rhs
        | _ -> (
            (* The temporaries are allocated in the order of evaluation: the
               ones of the arguments, then the one of the call. *)
            let needed = self#v11_dummy expr in
            (match expr.node with
            | Call
                ( { node = Member (obj, _, ClassMethod _); _ },
                  args,
                  MethodCall _ ) ->
                (* The receiver, then the arguments. *)
                self#visit_receiver obj;
                List.iter args ~f:(Option.iter ~f:self#visit_expression)
            (* `c ? obj.Prop : b` with Prop an interface: the original
               compiler calls the getter after the code of b (Codegen12), so
               the temporaries of b come first
               (debug::detail::CDebugSelectFile@GetScrollBar) *)
            | Ternary
                ( test,
                  ({
                     node =
                       Call
                         ( { node = Member (obj, _, ClassMethod g); _ },
                           [],
                           MethodCall _ );
                     _;
                   } as con),
                  alt )
              when is_then_property g obj ->
                self#visit_expression test;
                self#visit_expression obj;
                self#visit_expression alt;
                Option.iter (self#v11_dummy con) ~f:(fun d ->
                    let v = self#v11_new_dummy d in
                    con.node <- DummyRef (v, clone_expr con))
            (* `c ? obj.P : b`, P a property of an object type: the getter
               of P is called after b (Codegen12.compile_object_ternary), its
               temporary is allocated after the ones of b
               (PlayerDetailCardList@InitCardParts) *)
            | Ternary (test, con, alt)
              when Option.is_some (object_property_getter con) ->
                self#visit_expression test;
                (match object_property_getter con with
                | Some (obj, _) -> self#visit_receiver obj
                | None -> ());
                self#visit_expression alt;
                Option.iter (self#v11_dummy con) ~f:(fun d ->
                    let v = self#v11_new_dummy d in
                    con.node <- DummyRef (v, clone_expr con))
            (* `(a?.b = v) ?? v`: the statement `a?.b = v`, which evaluates v
               on both paths. The original compiler uses the same temporaries
               for the two copies of v (infoview::detail::CInfoText@SetPos:
               `(this.m_sLayoutBox?.Core.Pos = new CASPosF(x, y)) ?? new
               CASPosF(x, y)`). *)
            | Binary
                (NullCoalesce, ({ node = Assign (EqAssign, _, r1); _ } as lhs), r2)
              when String.equal (expr_to_string r1) (expr_to_string r2) ->
                self#visit_expression lhs;
                r2.node <- (clone_expr r1).node
            | _ -> super#visit_expression expr);
            (* `x = T(e)` declares x: allocated when it is assigned *)
            (match expr.node with
            | Assign (EqAssign, { node = Ident (_, LocalVariable v); _ }, _)
              when Poly.equal v.kind CastVar && Option.is_none v.index ->
                self#add_var v;
                self#env#push_var v
            | _ -> ());
            (* an array literal is built in a local array *)
            (match expr.node with
            | ArrayLiteral _ -> (
                match expr.ty with
                | Array _ as t ->
                    let v = self#v11_new_dummy ("<dummy : new array>", t) in
                    expr.node <- DummyRef (v, clone_expr expr)
                | _ -> ())
            | _ -> ());
            let dummy = Option.map needed ~f:self#v11_new_dummy in
            (match (dummy, expr.node) with
            | Some v, RvalueRef e -> expr.node <- DummyRef (v, e)
            | Some v, _ -> expr.node <- DummyRef (v, clone_expr expr)
            | None, RvalueRef e -> expr.node <- e.node
            | None, _ -> ());
            (* `ref ?? value`: the value is kept in a temporary, to make a
               reference to it *)
            match expr.node with
            | Binary
                ( NullCoalesce,
                  { node = DummyRef ({ type_spec = { ty = Ref t; _ }; _ }, _); _ },
                  rhs )
              when (match t with String | Struct _ | Array _ -> true | _ -> false)
                   && (match rhs.node with
                      | DummyRef _ | Ident _ | Member _ | Subscript _ | Null ->
                          false
                      | _ -> true) ->
                let v = self#v11_new_dummy (rvalue_dummy_name, Ref t) in
                rhs.node <- DummyRef (v, clone_expr rhs)
            (* a reference to a number: the temporary holds the value *)
            | Binary
                ( NullCoalesce,
                  { node = DummyRef ({ type_spec = { ty = Ref t; _ }; _ }, _); _ },
                  rhs )
              when (match t with
                   | Int | Bool | Float | LongInt | Enum _ -> true
                   | _ -> false)
                   && (match rhs.node with
                      | DummyRef _ | Ident _ | Member _ | Subscript _ -> false
                      | _ -> true) ->
                let v = self#v11_new_dummy (rvalue_dummy_name, t) in
                rhs.node <- DummyRef (v, clone_expr rhs)
            (* `E::Parse(s) ?? NULL`, a reference (TypeAnalysis): the value
               is kept in a temporary *)
            | Binary
                ( NullCoalesce,
                  ({ node = Call _; ty = Option t; _ } as lhs),
                  { node = Null; _ } )
              when match expr.ty with Ref _ -> true | _ -> false ->
                let v = self#v11_new_dummy (rvalue_dummy_name, t) in
                lhs.node <- DummyRef (v, clone_expr lhs)
            (* x?...m ?? value, m a member variable that is a string *)
            | Binary
                ( NullCoalesce,
                  { node = Member (obj, _, ClassVariable m); _ },
                  rhs )
              when spine_has_null_cond obj
                   && (match m.type_spec.ty with String -> true | _ -> false)
                   && (match rhs.node with
                      | DummyRef _ | Ident _ | Member _ | Subscript _ | Null ->
                          false
                      | _ -> true) ->
                let v = self#v11_new_dummy (rvalue_dummy_name, Ref String) in
                rhs.node <- DummyRef (v, clone_expr rhs)
            (* x?...m ?? value, m a member variable that is a number: the
               result is a reference too (Codegen12.compile_null_coalesce) *)
            | Binary
                ( NullCoalesce,
                  { node = Member (obj, _, ClassVariable m); _ },
                  rhs )
              when spine_has_null_cond obj
                   && (match m.type_spec.ty with
                      | Int | Bool | Float | LongInt | Enum _ -> true
                      | _ -> false)
                   && (match rhs.node with
                      | DummyRef _ | Ident _ | Member _ | Subscript _ | Null ->
                          false
                      | _ -> true) ->
                let v = self#v11_new_dummy (rvalue_dummy_name, m.type_spec.ty) in
                rhs.node <- DummyRef (v, clone_expr rhs)
            | _ -> ())
      else (
        super#visit_expression expr;
        match expr.node with
        | Call (_, _, calltype) -> (
            match expr.ty with
            | Ref _ ->
                let varname =
                  match calltype with
                  | FunctionCall f | MethodCall f -> mangled_name f
                  | _ ->
                      compiler_bug
                        "variable_alloc_visitor: unexpected call type"
                        (Some (ASTExpression expr))
                in
                let v = self#create_dummy_var varname expr.ty in
                expr.node <- DummyRef (v, clone_expr expr)
            | _ -> ())
        | New ts ->
            let varname =
              match ts.ty with
              | Struct (name, _) -> name
              | _ ->
                  compiler_bug "Non-struct type in new expression"
                    (Some (ASTExpression expr))
            in
            let v = self#create_dummy_var varname (Ref ts.ty) in
            expr.node <- DummyRef (v, clone_expr expr)
        | _ -> ())

    (* AIN v11+: the index, the element and the array of a foreach statement
       are variables, in this order. *)
    method! visit_foreach_vars fe =
      (if ctx.version >= 1100 then
         let mk name ty : variable =
           {
             name;
             location = dummy_location;
             array_dim = [];
             is_const = false;
             is_private = false;
             kind = LocalVar;
             type_spec = { ty; location = dummy_location };
             initval = None;
             index = None;
           }
         in
         (* the index is allocated in visit_statement, before the temporaries
            of the array expression *)
         let elem =
           match fe.fe_array.ty with
           | Array t | Ref (Array t) | Wrap (Array t) -> t
           | t -> t
         in
         (* `foreach (c : x?.f() ?? [])`, f returning an array by value: the
            container is a reference to the array of either side; the array
            that f returned is kept in a temporary, allocated after the
            literal (Codegen12.compile_foreach_coalesce,
            PlayerCardCollection@ForeachOrganization) *)
         (match fe.fe_array.node with
         | Binary
             ( NullCoalesce,
               ({ node = Call (_, _, MethodCall f); _ } as l),
               { node = DummyRef (_, { node = ArrayLiteral _; _ }); _ } )
           when spine_has_null_cond l
                && match f.return.ty with Array _ -> true | _ -> false ->
             let v = self#v11_new_dummy (rvalue_dummy_name, Ref (Array elem)) in
             l.node <- DummyRef (v, clone_expr l)
         | _ -> ());
         Option.iter fe.fe_var_decl ~f:self#add_var;
         let container = mk "<dummy : foreach container>" (Ref (Array elem)) in
         self#add_var container;
         fe.fe_container <- Some container);
      super#visit_foreach_vars fe

    method! visit_statement stmt =
      (match stmt.node with
      | Compound _ -> self#start_scope
      | ForEach fe ->
          self#start_scope;
          if ctx.version >= 1100 then (
            let index =
              match fe.fe_index_decl with
              | Some v -> v
              | None ->
                  let v : variable =
                    {
                      name = "<dummy : foreach index>";
                      location = dummy_location;
                      array_dim = [];
                      is_const = false;
                      is_private = false;
                      kind = LocalVar;
                      type_spec = { ty = Int; location = dummy_location };
                      initval = None;
                      index = None;
                    }
                  in
                  fe.fe_index_decl <- Some v;
                  v
            in
            if Option.is_none index.index then self#add_var index)
      | While (_, _) | DoWhile (_, _) -> self#start_scope
      | For (_, _, _, _) -> self#start_scope
      | Switch (_, _) -> self#start_scope
      | Label name -> self#add_label name stmt
      | Goto name -> self#add_goto name stmt
      | Continue -> self#add_continue stmt
      | Break -> self#add_break stmt
      | _ -> ());
      (* AIN v11+: an object that is returned by reference is kept in a
         temporary, if it is the result of a call that returns a value. *)
      (* `return [];` : the type of the array is the return type *)
      (match (stmt.node, self#env#current_function) with
      | ( Return (Some ({ node = ArrayLiteral []; _ } as e)),
          Some { return = { ty = Array t | Ref (Array t); _ }; _ } )
        when ctx.version >= 1100 ->
          e.ty <- Array t
      | _ -> ());
      let return_dummy =
        match (stmt.node, self#env#current_function) with
        | ( Return (Some ({ node = Call _; _ } as e)),
            Some { return = { ty = Ref (Struct _ | Array _ | String); _ }; _ } )
          when ctx.version >= 1100 && Option.is_none (self#v11_dummy e) -> (
            match e.ty with
            | (Struct _ | Array _ | String) as t -> Some (e, (Ref t : jaf_type))
            | _ -> None)
        | _ -> None
      in
      super#visit_statement stmt;
      Option.iter return_dummy ~f:(fun (e, ty) ->
          let v = self#v11_new_dummy ("<dummy : return>", ty) in
          e.node <- DummyRef (v, clone_expr e));
      match stmt.node with
      | Compound _ -> self#end_scope ScopeAnon
      | ForEach _ -> self#end_scope ScopeLoop
      | While (_, _) | DoWhile (_, _) -> self#end_scope ScopeLoop
      | For (_, _, _, _) -> self#end_scope ScopeLoop
      | Switch (_, _) -> self#end_scope ScopeSwitch
      | _ -> ()

    method! visit_variable v =
      (match (v.kind, v.type_spec.ty, v.initval) with
      | LocalVar, Struct _, Some { node = Cast (Struct _, _); _ }
        when ctx.version >= 1100 ->
          v.kind <- CastVar
      | _ -> ());
      (match v.kind with
      | (Parameter | LocalVar | CastVar) when not v.is_const -> self#add_var v
      | _ -> ());
      match (v.type_spec.ty, v.initval) with
      | Struct _, Some { node = New _; _ } when ctx.version >= 1100 ->
          (* `S x = new S;` creates the object in the variable itself *)
          ()
      | Array _, Some { node = ArrayLiteral elems; _ } when ctx.version >= 1100
        ->
          (* `array@T x = [...]` builds the array in the variable itself *)
          List.iter elems ~f:self#visit_expression
      | ( Ref (Array _),
          Some ({ node = ArrayLiteral elems; ty = Array _ as t; _ } as e) )
        when ctx.version >= 1100 ->
          (* `ref array@T x = [...]`: the temporary array of the literal is
             allocated before the temporaries of its elements
             (AssistantMessageView@GetColorInfo) *)
          let d = self#v11_new_dummy ("<dummy : new array>", t) in
          List.iter elems ~f:self#visit_expression;
          e.node <- DummyRef (d, clone_expr e)
      | _ -> super#visit_variable v

    method! visit_fundecl f =
      if Option.is_some f.body then (
        let parent_labels = labels in
        labels <- Hashtbl.create (module String);
        Stack.push func_vars [];
        let conv_var (base_vars : Ain.Variable.t list) index (v : variable) =
          let initval =
            match (v.kind, v.initval) with
            | Parameter, Some e -> (
                match e.node with
                | ConstInt i -> Some (Ain.Variable.Int (Int32.of_int_exn i))
                | ConstFloat f -> Some (Ain.Variable.Float f)
                | ConstString s -> Some (Ain.Variable.String s)
                | ConstChar s -> (
                    match Sjis.char_code s with
                    | Some c -> Some (Ain.Variable.Int (Int32.of_int_exn c))
                    | None ->
                        compile_error "Invalid character constant"
                          (ASTExpression e))
                | Null -> Some Ain.Variable.Void
                | _ ->
                    compiler_bug "non-constant default argument"
                      (Some (ASTVariable v)))
            | _ -> None
          in
          (* AIN v11+: a variable that `x = T(e)` declares has the type of an
             interface value (object, vtable offset), also for a class T. *)
          let ty : jaf_type =
            match (v.kind, v.type_spec.ty) with
            | CastVar, Struct (name, i) -> IFace (name, i)
            | _, t -> t
          in
          (* The placeholder types of the HLL declarations are not types of
             variables. *)
          let rec has_placeholder : jaf_type -> bool = function
            | HLLParam | HLLFunc | HLLFunc2 -> true
            | Ref t | Array t | Wrap t | Option t -> has_placeholder t
            | _ -> false
          in
          let ain_type =
            if ctx.version >= 1100 && has_placeholder ty then
              (* A library function returns an array without an element
                 type. The variable keeps the type that it has in the
                 function being replaced: the variable of the same name, or
                 for a temporary the temporary at the same position. *)
              let is_dummy name = String.is_prefix name ~prefix:"<dummy" in
              match
                match
                  List.find base_vars ~f:(fun (b : Ain.Variable.t) ->
                      String.equal b.name v.name)
                with
                | Some b -> Some b
                | None -> (
                    match List.nth base_vars index with
                    | Some b when is_dummy b.name && is_dummy v.name -> Some b
                    | _ -> None)
              with
              | Some b -> b.value_type
              | None ->
                  compile_error
                    (Printf.sprintf
                       "cannot determine the type of the variable %s" v.name)
                    (ASTVariable v)
            else jaf_to_ain_type ty
          in
          let var = Ain.Variable.make ~index v.name ain_type in
          {
            var with
            initval;
            (* AIN v12 has a second name: the same, or empty for the second
               slot of a variable *)
            name2 =
              (if ctx.version >= 1200 && not (String.equal v.name "<void>") then
                 Some v.name
               else var.name2);
          }
        in
        let add_vars base_vars vars (a_f : Ain.Function.t) =
          { a_f with vars = List.mapi vars ~f:(conv_var base_vars) }
        in
        self#start_scope;
        super#visit_fundecl f;
        self#end_scope ScopeAnon;
        self#resolve_gotos;

        (* write updated fundecl to ain file *)
        let vars = List.rev (Stack.pop_exn func_vars) in
        (if not (f.is_label && Ain.version ctx.ain = 1) then
           match f.index with
           | Some index ->
               let base = Ain.get_function_by_index ctx.ain index in
               base
               |> Layout.jaf_to_ain_function f
               |> add_vars base.vars vars |> Ain.write_function ctx.ain
           | None ->
               compiler_bug "Undefined function"
                 (Some (ASTDeclaration (Function f))));
        labels <- parent_labels)
  end

let allocate_variables ctx decls =
  (new variable_alloc_visitor ctx)#visit_toplevel decls
