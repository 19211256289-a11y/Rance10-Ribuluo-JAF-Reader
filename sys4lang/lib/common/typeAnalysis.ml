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

open Base
open Jaf
open CompileError
open TypeRules
open NameResolution

let sprintf = Printf.sprintf

(* AIN v11+: an array literal has the type of the array it is built for (the
   parameter, the return value, the variable): [this] for an array@ref S
   holds references, [0, 1] for an array of an enum holds enum values. The
   elements alone would give array@S and array@int. *)
let rec retype_array_literal ctx (target : jaf_type) (e : expression) =
  if ctx.version >= 1100 then
    match target with
    | (Array t | Ref (Array t) | Wrap (Array t))
      when not (Poly.equal t HLLParam) -> (
        match e.node with
        | ArrayLiteral _ -> e.ty <- Array t
        | Binary (NullCoalesce, _, b) -> (
            retype_array_literal ctx target b;
            match b.node with ArrayLiteral _ -> e.ty <- b.ty | _ -> ())
        | Ternary (_, a, b) ->
            retype_array_literal ctx target a;
            retype_array_literal ctx target b
        | _ -> ())
    | _ -> ()

class type_analyze_visitor ctx =
  object (self)
    inherit ivisitor as super
    val mutable errors : compile_error list = []

    (* unreachable `return c;` statements (see visit_statement) *)
    val mutable dead_returns : statement list = []
    method errors = List.rev errors

    method catch_errors f =
      try f () with Compile_error e -> errors <- e :: errors

    (* Makes [expr] the access to the member [m] of [obj]. *)
    method private set_member (expr : expression) obj name m =
      match m with
      | MemberVar v ->
          expr.node <-
            Member
              (obj, name, if v.is_const then ClassConst v else ClassVariable v);
          expr.ty <- v.type_spec.ty
      | MemberFunctions fs ->
          let f = List.hd_exn fs in
          expr.node <- Member (obj, name, ClassMethod f);
          expr.ty <- TyMethod (ft_of_fundecl f)

    (* Checks the arguments of a call of the function [name], and returns
       them with the default values of the omitted arguments. *)
    method private check_arguments (expr : expression) name params args =
      let node = ASTExpression expr in
      let nr_params = List.length params in
      let nr_args = List.length args in
      if nr_args > nr_params then arity_error name nr_params args node;
      let check_arg i a v =
        match (a, v.initval) with
        | Some a, _ ->
            retype_array_literal ctx v.type_spec.ty a;
            (match v.type_spec.ty with
            | Ref ty ->
                (* AIN v11+ makes a temporary for a value that is passed by
                   reference. *)
                if ctx.version >= 1100 then insert_rvalue_ref a
                else check_referenceable a (ASTExpression a);
                ref_type_check (ASTExpression a) ty a
            | _ -> check_funarg_or_return ctx (ASTExpression a) v.type_spec.ty a);
            Some a
        | None, Some e ->
            (* NOTE: `e` may be from another file that has not yet been type-checked. *)
            Some e
        | None, None ->
            if i < nr_args then
              compile_error (sprintf "Missing argument #%d" i) node
            else arity_error name nr_params args node
      in
      let args = args @ List.init (nr_params - nr_args) ~f:(fun _ -> None) in
      List.map3_exn
        (List.init nr_params ~f:(fun i -> i))
        args params ~f:check_arg

    method private type_ident (expr : expression) name =
      match resolve ctx self#env name with
      | ResolvedLocal v ->
          expr.node <- Ident (name, LocalVariable v);
          expr.ty <- v.type_spec.ty
      | ResolvedGlobal g ->
          let ident_type =
            if g.is_const then GlobalConstant g else GlobalVariable g
          in
          expr.node <- Ident (name, ident_type);
          expr.ty <- g.type_spec.ty
      | ResolvedFunction f ->
          expr.node <- Ident (name, FunctionName name);
          expr.ty <- TyFunction (ft_of_fundecl f)
      | ResolvedMember (s, m) ->
          let this = make_expr ~ty:(Struct (s.name, s.index)) This in
          self#set_member expr this name m
      | ResolvedLibrary l ->
          expr.node <- Ident (name, HLLName l);
          expr.ty <- Void
      | ResolvedSystem ->
          expr.node <- Ident ("system", System);
          expr.ty <- Void
      | ResolvedBuiltin builtin ->
          expr.node <- Ident (name, BuiltinFunction builtin);
          expr.ty <- Void
      | UnresolvedName -> (
          (* `EnumName::Value` *)
          let enum_value =
            match Util.parse_qualified_name name with
            | Some qual, value ->
                Option.bind (Hashtbl.find ctx.enums qual) ~f:(fun e ->
                    Option.map
                      (List.Assoc.find e.values ~equal:String.equal value)
                      ~f:(fun v -> (e, v)))
            | None, _ -> None
          in
          match enum_value with
          | Some (e, v) ->
              expr.node <- ConstInt v;
              expr.ty <- Enum (e.enum_name, e.enum_index)
          | None -> undefined_variable_error name (ASTExpression expr))

    method private type_func_addr (expr : expression) name =
      match find_function ctx name with
      | Some f ->
          expr.node <- FuncAddr (name, Some f);
          expr.ty <- TyFunction (ft_of_fundecl f)
      | None -> (
          match Util.parse_qualified_name name with
          | None, name -> undefined_variable_error name (ASTExpression expr)
          | Some sname, name -> (
              match
                Option.bind (Hashtbl.find ctx.structs sname) ~f:(fun s ->
                    find_member ctx s name)
              with
              | Some (MemberVar v) ->
                  expr.node <- MemberAddr (sname, v);
                  expr.ty <- MemberPtr (sname, v.type_spec.ty)
              | Some (MemberFunctions _) | None ->
                  undefined_variable_error
                    (sname ^ "::" ^ name)
                    (ASTExpression expr)))

    method private type_unary (expr : expression) op (e : expression) =
      match op with
      | UPlus | UMinus | PreInc | PreDec | PostInc | PostDec ->
          type_check_numeric (ASTExpression expr) e;
          expr.ty <- e.ty
      | LogNot | BitNot ->
          type_check (ASTExpression expr) Int e;
          expr.ty <- Int
      | NullCond -> expr.ty <- e.ty

    method private type_binary (expr : expression) op (a : expression)
        (b : expression) =
      let node = ASTExpression expr in
      let check = type_check node in
      let coerce_numerics = type_coerce_numerics node in
      match op with
      | Plus -> (
          maybe_deref a;
          maybe_deref b;
          match a.ty with
          | String ->
              check String b;
              expr.ty <- a.ty
          | _ -> expr.ty <- coerce_numerics op a b)
      | Minus | Times | Divide -> expr.ty <- coerce_numerics op a b
      | LogOr | LogAnd | BitOr | BitXor | BitAnd | LShift | RShift ->
          maybe_deref a;
          maybe_deref b;
          check Int a;
          check Int b;
          expr.ty <- a.ty
      | Modulo ->
          maybe_deref a;
          maybe_deref b;
          (match a.ty with
          | String -> (
              (* TODO: check type matches format specifier if format string is a literal *)
              match b.ty with
              | Int | Float | Bool | LongInt | String -> ()
              | _ -> type_error Int (Some b) node)
          | Int | Bool | LongInt -> check Int b
          | _ -> type_error Int (Some a) node);
          expr.ty <- a.ty
      | Equal | NEqual ->
          maybe_deref a;
          maybe_deref b;
          (* NOTE: NULL is not allowed on lhs *)
          (match (a.ty, b.ty) with
          | ( ( NullType | Struct _ | IFace _ | Option _ | Wrap _ | Array _
              | Delegate _
              | Ref (Struct _ | IFace _) ),
              _ )
          | ( _,
              ( NullType | Struct _ | IFace _ | Option _ | Wrap _
              | Ref (Struct _ | IFace _) ) )
            when ctx.version >= 1100 ->
              ()
          | String, _ -> check String b
          | FuncType (Some (_, ft_i)), FuncType (Some (_, ft_j)) ->
              if ft_i <> ft_j then type_error a.ty (Some b) node
          | FuncType (Some (ft_name, _)), TyFunction f ->
              let ft = Hashtbl.find_exn ctx.functypes ft_name in
              if not (ft_compatible (ft_of_fundecl ft) f) then
                type_error a.ty (Some b) node
          | FuncType _, NullType -> b.ty <- a.ty
          | _ -> coerce_numerics op a b |> ignore);
          expr.ty <- Int
      | LT | GT | LTE | GTE ->
          maybe_deref a;
          maybe_deref b;
          (match a.ty with
          | String -> check String b
          | _ -> coerce_numerics op a b |> ignore);
          expr.ty <- Int
      | (RefEqual | RefNEqual)
        when ctx.version >= 1100
             && (match (a.ty, b.ty) with
                | (IFace _ | Struct _ | Option _ | Wrap _ | Array _), _
                | _, (IFace _ | Struct _ | Option _ | Wrap _ | Array _) ->
                    true
                | _ -> false) ->
          (* AIN v11+: objects and interface values are references *)
          expr.ty <- Int
      | RefEqual | RefNEqual ->
          (match a.node with
          | Ident _ | Member (_, _, ClassVariable _) ->
              check_ref_assign node a b
          | This -> not_an_lvalue_error a node
          | _ -> (
              check_referenceable b node;
              match a.ty with
              | Ref t -> ref_type_check node t b
              | _ -> not_an_lvalue_error a node));
          expr.ty <- Int
      | NullCoalesce -> (
          maybe_deref b;
          (* `x?.f() ?? []` without a target (a foreach): the literal has the
             type of the array on the left *)
          retype_array_literal ctx a.ty b;
          match (a, b.node) with
          (* AIN v11+: `E::Parse(s) ?? NULL`, an option of a number with
             NULL, is a reference: to the value, kept in a temporary, or
             NULL (SceneTitle@0: `(TitleMenu::Parse(PartsName) ?? NULL) !==
             NULL`) *)
          | ( {
                node = Call _;
                ty = Option ((Int | Bool | Float | LongInt | Enum _) as t);
                _;
              },
              Null )
            when ctx.version >= 1100 ->
              expr.ty <- Ref t
          | _ -> expr.ty <- b.ty)

    method private type_assign (expr : expression) op (lhs : expression)
        (rhs : expression) =
      let node = ASTExpression expr in
      let check = type_check node in
      (* AIN v11+: an assignment to `obj.Prop` calls the setter. The code
         generator recognizes the getter call on the left side. *)
      if not (self#is_property_get lhs) then check_lvalue lhs node;
      maybe_deref lhs;
      maybe_deref rhs;
      let lhs_ty =
        match lhs.ty with
        | Ref t when self#is_property_get lhs -> t
        | t -> t
      in
      (match (lhs_ty, op) with
      | _, EqAssign -> (
          retype_array_literal ctx lhs_ty rhs;
          check_assign ctx node lhs_ty rhs;
          (* If lhs is a string subscript access, change the operator to CharAssign *)
          match lhs.node with
          | Subscript ({ ty = String; _ }, _) ->
              expr.node <- Assign (CharAssign, lhs, rhs)
          | _ -> ())
      | String, PlusAssign -> check String rhs
      | Delegate dg, (PlusAssign | MinusAssign) ->
          check_delegate_compatible ctx node dg rhs
      | _, (PlusAssign | MinusAssign | TimesAssign | DivideAssign) ->
          type_check_numeric node lhs;
          type_check_numeric node rhs;
          insert_cast lhs.ty rhs;
          check lhs.ty rhs
      | ( _,
          ( ModuloAssign | OrAssign | XorAssign | AndAssign | LShiftAssign
          | RShiftAssign ) ) ->
          check Int lhs;
          check Int rhs
      | _, CharAssign -> compiler_bug "unexpected CharAssign" (Some node));
      (* XXX: Nothing is left on stack after assigning method to delegate *)
      match (lhs.ty, rhs.ty) with
      | Delegate _, (TyMethod _ | String) -> expr.ty <- Void
      | _ -> expr.ty <- rhs.ty

    method private type_member (expr : expression) (obj : expression) name =
      let node = ASTExpression expr in
      (* AIN v11+: a reference to an element of an array (the variable of a
         foreach statement) has the built-in methods of the element. *)
      (match obj.ty with
      | Wrap ((Int | Float | String | Array _ | Delegate _) as t)
        when ctx.version >= 1100 ->
          obj.ty <- t
      | _ -> ());
      match obj.node with
      (* system function *)
      | Ident (_, System) -> (
          match Bytecode.syscall_of_string name with
          | Some sys ->
              expr.node <- Member (obj, name, SystemFunction sys);
              expr.ty <- TyFunction ([], Void)
          | None ->
              (* TODO: separate error type for this? *)
              undefined_variable_error ("system." ^ name) node)
      (* HLL function *)
      | Ident (lib_name, HLLName lib) -> (
          match find_hll_function lib name with
          | Some _ ->
              expr.node <- Member (obj, name, HLLFunction (lib, name));
              expr.ty <- TyFunction ([], Void)
          | None ->
              (* TODO: separate error type for this? *)
              undefined_variable_error (lib_name ^ "." ^ name) node)
      (* built-in methods *)
      | _ when is_builtin obj.ty -> (
          match resolve_builtin ctx obj name with
          | Some builtin ->
              expr.node <- Member (obj, name, builtin);
              expr.ty <- TyFunction ([], Void)
          | None ->
              (* TODO: separate error type for this? *)
              undefined_variable_error name node)
      (* member variable OR method *)
      | _ -> (
          let struc =
            Hashtbl.find_exn ctx.structs (type_check_member_lhs node obj)
          in
          let access_check () =
            match self#env#current_class with
            | Some (Struct (_, i)) when i = struc.index -> ()
            | _ ->
                compile_error
                  (sprintf "%s::%s is not public" struc.name name)
                  node
          in
          match find_member ctx struc name with
          | Some m ->
              let is_private =
                match m with
                | MemberVar v -> v.is_private
                | MemberFunctions fs -> (List.hd_exn fs).is_private
              in
              if is_private && ctx.version < 1100 then access_check ();
              self#set_member expr obj name m
          | None -> (
              (* AIN v11+: `obj.Prop` calls the getter of the property. *)
              match
                if ctx.version >= 1100 then
                  find_member ctx struc (name ^ "::get")
                else None
              with
              | Some (MemberFunctions (getter :: rest)) ->
                  (* An auto-property has two getters. The first one is called
                     on [this], the second one on other objects. `S(int(this))`
                     (a method of S called on this, in hand-written bytecode)
                     is the struct page too. *)
                  let rec struct_page (e : expression) =
                    match e.node with
                    | This -> true
                    | Cast (Struct _, ({ ty = Int; _ } as e))
                    | Cast (Int, ({ ty = Struct _ | Ref (Struct _); _ } as e)) ->
                        struct_page e
                    | _ -> false
                  in
                  let getter =
                    match rest with
                    | [] -> getter
                    | _ when struct_page obj -> getter
                    | second :: _ -> second
                  in
                  let callee =
                    make_expr ~loc:expr.loc
                      ~ty:(TyMethod (ft_of_fundecl getter))
                      (Member (obj, name ^ "::get", ClassMethod getter))
                  in
                  expr.node <- Call (callee, [], MethodCall getter);
                  expr.ty <- getter.return.ty
              | _ -> (
                  (* A property with only a setter. *)
                  match
                    if ctx.version >= 1100 then
                      find_member ctx struc (name ^ "::set")
                    else None
                  with
                  | Some (MemberFunctions (setter :: _)) ->
                      expr.node <-
                        Member (obj, name ^ "::set", ClassMethod setter);
                      expr.ty <-
                        (match setter.params with
                        | p :: _ -> p.type_spec.ty
                        | [] -> Void)
                  | _ ->
                      (* TODO: separate error type for this? *)
                      undefined_variable_error (struc.name ^ "." ^ name) node))
          )

    method private is_property_get (e : expression) =
      match e.node with
      | Call ({ node = Member (_, name, ClassMethod _); _ }, [], MethodCall _)
        ->
          ctx.version >= 1100 && String.is_suffix name ~suffix:"::get"
      | Member (_, name, ClassMethod _) ->
          ctx.version >= 1100 && String.is_suffix name ~suffix:"::set"
      | _ -> false

    (* The parameter and return types of a built-in HLL method of AIN v11+,
       with hll_param replaced by the element type of the array [obj]. *)
    method private subst_hll_param (obj : expression) =
      let elem =
        match obj.ty with
        | Array t | Ref (Array t) | Wrap (Array t) -> Some t
        (* the String library: `array Split(...)` is an array of strings *)
        | String | Ref String | Wrap String -> Some String
        | _ -> None
      in
      let rec subst = function
        | HLLParam -> ( match elem with Some t -> t | None -> HLLParam)
        | Ref t -> (
            match subst t with Ref _ as t' -> t' | t' -> Ref t')
        | Array t -> Array (subst t)
        | t -> t
      in
      subst

    (* The function of an overload set that the arguments select: one that
       takes that many arguments, and of those, one whose parameter types the
       arguments have. *)
    method private select_overload ?(strict = false) (fs : fundecl list) args =
      let nr_args = List.length args in
      let arity_ok (f : fundecl) =
        let nr_params = List.length f.params in
        nr_args <= nr_params
        && List.for_all (List.drop f.params nr_args) ~f:(fun p ->
            Option.is_some p.initval)
      in
      let types_ok ~exact_enum (f : fundecl) =
        List.for_all2_exn args (List.take f.params nr_args) ~f:(fun a p ->
            match a with
            | None -> true
            | Some (a : expression) -> (
                (* the variable of a foreach loop is the element it refers
                   to (wrap<ref S> is an S) *)
                let strip = function Ref t | Wrap (Ref t) | Wrap t -> t | t -> t in
                match (strip p.type_spec.ty, strip a.ty) with
                (* NULL is not a number or a string (LeaderCardCollection@Unset:
                   `Init(NULL, index)` is Init(ref PlayerCard, int), not
                   Init(string, int)) *)
                | (Int | Bool | Float | LongInt | String), NullType
                  when ctx.version >= 1100
                       && match p.type_spec.ty with Ref _ -> false | _ -> true
                  ->
                    false
                | _, (Untyped | NullType) -> true
                | (Delegate _ | FuncType _ | HLLFunc | HLLFunc2),
                  (TyMethod _ | TyFunction _) ->
                    true
                | (Struct _ | IFace _ | HLLParam | Int | Bool | Float | String),
                  (TyMethod _ | TyFunction _) ->
                    (* a lambda is not a value of the array *)
                    false
                | (HLLFunc | HLLFunc2), Array _ ->
                    (* an array is not a function: `a.Erase(b)` is
                       Erase(ref array Src), not Erase(hll_func) *)
                    false
                | HLLParam, _ | _, HLLParam when ctx.version >= 1100 -> true
                | IFace (_, ino), Struct (_, sno) when ino >= 0 && sno >= 0 -> (
                    (* a class converts only to an interface that it
                       implements (the overloads `f(ITrophy)` and
                       `f(ref TrophyInfo)`) *)
                    match Ain.get_struct_by_index ctx.ain sno with
                    | s ->
                        List.exists s.interfaces
                          ~f:(fun (i : Ain.Struct.interface) ->
                            i.struct_type = ino)
                    | exception _ -> true)
                | Enum (_, a), Enum (_, b) when exact_enum -> a = b
                | (Enum _, _ | _, Enum _) when exact_enum -> false
                | pt, at -> ( try type_equal pt at with _ -> false)))
      in
      (* The number of arguments that lose their fraction: a float value for
         an integer parameter. None if an argument is not a number where the
         parameter is one. *)
      let narrowing (f : fundecl) =
        let is_int : jaf_type -> bool = function
          | Int | Bool | LongInt | Enum _ -> true
          | _ -> false
        in
        (* the same strip as types_ok: a foreach variable is its element *)
        let strip = function Ref t | Wrap (Ref t) | Wrap t -> t | t -> t in
        List.fold2_exn args (List.take f.params nr_args) ~init:(Some 0)
          ~f:(fun acc a p ->
            match (acc, a) with
            | None, _ -> None
            | Some n, None -> Some n
            | Some n, Some (a : expression) -> (
                match (strip p.type_spec.ty, strip a.ty) with
                | _, (Untyped | NullType) -> Some n
                | pt, Float when is_int pt -> Some (n + 1)
                | Float, at when is_int at -> Some n
                | pt, at -> (
                    match type_equal pt at with
                    | true -> Some n
                    | false -> None
                    | exception _ -> None)))
      in
      match List.filter fs ~f:arity_ok with
      | [] -> None
      | [ f ] when strict ->
          if types_ok ~exact_enum:false f then Some f else None
      | [ f ] -> Some f
      | candidates -> (
          match List.find candidates ~f:(types_ok ~exact_enum:true) with
          | Some f -> Some f
          | None -> (
              match List.find candidates ~f:(types_ok ~exact_enum:false) with
              | Some f -> Some f
              | None -> (
                  (* with conversions between numbers: the one that keeps the
                     most fractions *)
                  let scored =
                    List.filter_map candidates ~f:(fun f ->
                        Option.map (narrowing f) ~f:(fun n -> (n, f)))
                  in
                  match
                    List.min_elt scored ~compare:(fun (a, _) (b, _) ->
                        Int.compare a b)
                  with
                  | Some (_, f) -> Some f
                  | None -> List.hd candidates)))

    method private type_call (expr : expression) (e : expression) args =
      let node = ASTExpression expr in
      let set_call (f : fundecl) params call_type =
        let args = self#check_arguments expr f.name params args in
        (args, call_type, f.return.ty)
      in
      let args, call_type, ty =
        match e.node with
        (* regular function call *)
        | Ident (_, FunctionName name) ->
            let f =
              match self#select_overload (find_functions ctx name) args with
              | Some f -> f
              | None -> Option.value_exn (find_function ctx name)
            in
            set_call f f.params (FunctionCall f)
        (* built-in function call *)
        | Ident (_, BuiltinFunction builtin) ->
            let f = Builtin.fundecl_of_builtin ctx builtin Void (Some node) in
            set_call f f.params (BuiltinCall builtin)
        (* method call *)
        | Member (_, _, ClassMethod f) ->
            let f =
              match
                self#select_overload
                  (find_functions ctx (mangled_name f))
                  args
              with
              | Some f' when ctx.version >= 1100 -> f'
              | _ -> f
            in
            set_call f f.params (MethodCall f)
        (* HLL call *)
        | Member (_, _, HLLFunction (lib, fun_name)) ->
            let first = Option.value_exn (find_hll_function lib fun_name) in
            let f =
              (* AIN v11+: a library can have several functions with one
                 name *)
              if ctx.version >= 1100 then
                match
                  self#select_overload
                    (Hashtbl.find_multi lib.functions fun_name)
                    args
                with
                | Some f -> f
                | None -> first
              else first
            in
            set_call f f.params (HLLCall (lib, f))
        (* system call *)
        | Member (_, _, SystemFunction sys) ->
            let f = Builtin.fundecl_of_syscall sys in
            set_call f f.params (SystemCall sys)
        (* built-in method call *)
        | Member (obj, _, BuiltinMethod builtin) ->
            let f = Builtin.fundecl_of_builtin ctx builtin obj.ty (Some node) in
            set_call f f.params (BuiltinCall builtin)
        (* built-in method call via HLL *)
        | Member (obj, fun_name, BuiltinHLL lib) when ctx.version >= 1100 ->
            (* The library can overload the name, and hll_param stands for the
               element type of the array. *)
            let overloads = Hashtbl.find_multi lib.functions fun_name in
            let without_self (f : fundecl) =
              { f with params = List.tl_exn f.params }
            in
            let find ~strict =
              List.find overloads ~f:(fun f ->
                  Option.is_some
                    (self#select_overload ~strict [ without_self f ] args))
            in
            let f =
              match find ~strict:true with
              | Some f -> f
              | None -> (
                  match find ~strict:false with
                  | Some f -> f
                  | None -> List.hd_exn overloads)
            in
            (* A library can declare a function twice with the same
               parameters (Array.At, First, Last, ShallowCopy, ...). The
               original compiler always calls the second one. *)
            let f =
              let ty (t : type_specifier) = jaf_type_to_string t.ty in
              let twin (g : fundecl) =
                String.equal (ty g.return) (ty f.return)
                && List.equal String.equal
                     (List.map g.params ~f:(fun p -> ty p.type_spec))
                     (List.map f.params ~f:(fun p -> ty p.type_spec))
              in
              match List.rev (List.filter overloads ~f:twin) with
              | g :: _ -> g
              | [] -> f
            in
            let subst = self#subst_hll_param obj in
            let params =
              List.map (List.tl_exn f.params) ~f:(fun p ->
                  {
                    p with
                    type_spec = { p.type_spec with ty = subst p.type_spec.ty };
                  })
            in
            let args, call_type, ty = set_call f params (HLLCall (lib, f)) in
            (* a string value is kept in a temporary, to call the function on
               a reference to it *)
            (match (lib.hll_name, obj.ty) with
            | "String", String -> insert_rvalue_ref obj
            (* an array that a call returned by value (`s.Split(...).At(0)`)
               is kept in a temporary too; a call that returns a reference has
               a temporary of its own (VariableAlloc.v11_dummy) *)
            | "Array", Array _ when ctx.version >= 1100 -> (
                match obj.node with
                | Call _ -> insert_rvalue_ref obj
                | _ -> ())
            (* a number that is not a variable (`round.Value.String()`, a
               getter): kept in a temporary, the function gets a reference to
               it (BattleLog@0) *)
            | _, (Int | Bool | Float | LongInt | Enum _) when ctx.version >= 1100 ->
                insert_rvalue_ref obj
            | _ -> ());
            (* ShallowCopy of an array of objects gives references to them
               (array@S -> array@ref S) *)
            let ty =
              match (lib.hll_name, f.name, subst ty) with
              | "Array", "ShallowCopy", Array (Struct _ as t)
                when ctx.version >= 1100 ->
                  Array (Ref t)
              | _, _, t -> t
            in
            (Some obj :: args, call_type, ty)
        | Member (obj, fun_name, BuiltinHLL lib) ->
            let f = Option.value_exn (find_hll_function lib fun_name) in
            let args, call_type, ty =
              set_call f (List.tl_exn f.params) (HLLCall (lib, f))
            in
            insert_rvalue_ref obj;
            (Some obj :: args, call_type, ty)
        (* constructor call: new S(args) *)
        | New { ty = Struct (sname, _); _ } -> (
            let ctors = find_functions ctx (sname ^ "@0") in
            match self#select_overload ctors args with
            | Some f ->
                let args, call_type, _ = set_call f f.params (MethodCall f) in
                (args, call_type, e.ty)
            | None ->
                compile_error
                  (sprintf "No constructor of %s takes %d arguments" sname
                     (List.length args))
                  node)
        (* functype/delegate call *)
        | _ -> (
            match e.ty with
            | FuncType (Some (name, _)) ->
                let f = Hashtbl.find_exn ctx.functypes name in
                set_call f f.params (FuncTypeCall f)
            (* `this.Prop(args)`: the getter of a delegate property returns
               `ref delegate` *)
            | Delegate (Some (name, _)) | Ref (Delegate (Some (name, _))) ->
                let f = Hashtbl.find_exn ctx.delegates name in
                set_call f f.params (DelegateCall f)
            | _ -> type_error (FuncType None) (Some e) node)
      in
      expr.node <- Call (e, args, call_type);
      expr.ty <- ty

    (* A struct, interface, or enum name that is not hidden by a variable or a
       function. *)
    method private type_of_name name =
      if ctx.version < 1100 then None
      else
        match Hashtbl.find ctx.structs name with
        | Some s -> (
            match resolve ctx self#env name with
            | UnresolvedName ->
                Some
                  (if s.is_interface then IFace (name, s.index)
                   else Struct (name, s.index))
            | _ -> None)
        | None -> (
            match Hashtbl.find ctx.enums name with
            | Some e -> (
                match resolve ctx self#env name with
                | UnresolvedName -> Some (Enum (e.enum_name, e.enum_index))
                | _ -> None)
            | None -> None)

    (* AIN v11+: `T(e)` casts an object to the class or the interface T (or
       casts an integer/enum to the enum T), and `x = T(e)` declares x if it is
       not declared (sys4dc prints the pattern `if ((x = T(e)) != NULL)` this
       way). *)
    method private rewrite_casts (expr : expression) =
      let cast_type (e : expression) =
        match e.node with
        | Call ({ node = Ident (tname, UnresolvedIdent); _ }, [ Some _ ], _) ->
            self#type_of_name tname
        | _ -> None
      in
      match expr.node with
      | Call ({ node = Ident (_, UnresolvedIdent); _ }, [ Some arg ], _) -> (
          match cast_type expr with
          | Some t -> expr.node <- Cast (t, arg)
          | None -> ())
      | Assign
          (EqAssign, { node = Ident (name, UnresolvedIdent); loc; _ }, rhs) -> (
          match (cast_type rhs, resolve ctx self#env name) with
          | Some ((Struct _ | IFace _) as t), UnresolvedName ->
              self#env#push_var
                {
                  name;
                  location = loc;
                  array_dim = [];
                  is_const = false;
                  is_private = false;
                  kind = CastVar;
                  type_spec = { ty = t; location = loc };
                  initval = None;
                  index = None;
                }
          | _ -> ())
      | _ -> ()

    method! visit_expression expr =
      self#rewrite_casts expr;
      super#visit_expression expr;
      let node = ASTExpression expr in
      match expr.node with
      | ConstInt _ -> expr.ty <- Int
      | ConstFloat _ -> expr.ty <- Float
      | ConstChar _ -> expr.ty <- Int
      | ConstString _ -> expr.ty <- String
      | Ident (name, _) -> self#type_ident expr name
      | FuncAddr (name, _) -> self#type_func_addr expr name
      | MemberAddr _ -> compiler_bug "unexpected MemberAddr" (Some node)
      | Unary (op, e) -> self#type_unary expr op e
      | Binary (op, a, b) -> self#type_binary expr op a b
      | Assign (op, lhs, rhs) -> self#type_assign expr op lhs rhs
      | Seq (e1, e2) ->
          check_not_array e1;
          expr.ty <- e2.ty
      | Ternary (test, con, alt) ->
          type_check node Int test;
          (match (con.ty, alt.ty) with
          | Ref _, Ref _ -> ()
          | Ref _, _ -> maybe_deref con
          | _, Ref _ -> maybe_deref alt
          | _, _ -> ());
          (match (con.ty, alt.ty) with
          (* `c ? this.Method : dg`: the method converts to the delegate type
             of the other arm *)
          | TyMethod _, Delegate dg ->
              check_delegate_compatible ctx node dg con;
              expr.ty <- alt.ty
          | Delegate dg, TyMethod _ ->
              check_delegate_compatible ctx node dg alt;
              expr.ty <- con.ty
          (* `c ? this.M : NULL` for a delegate (FormationView@SetCardId) *)
          | (TyMethod _ | TyFunction _), NullType when ctx.version >= 1100 ->
              expr.ty <- con.ty
          | _ ->
              type_check node con.ty alt;
              expr.ty <- con.ty)
      | Cast (t, e) ->
          maybe_deref e;
          (* AIN v11+: `int(obj)` is the handle of the object (hand-written
             bytecode stores objects in int variables) *)
          let is_handle =
            ctx.version >= 1100
            &&
            match (t, e.ty) with
            | Int, (Struct _ | Ref (Struct _) | String | Ref String) -> true
            (* the handle of an array (フラグ确認: an array that a method
               returns compared with a number) *)
            | Int, (Array _ | Ref (Array _)) -> true
            (* `T(n)`: the object with the handle n *)
            | Struct _, (Int | LongInt | Bool) -> true
            | _ -> false
          in
          if (not is_handle) && not (type_castable t e.ty) then
            type_error t (Some e) node;
          expr.ty <- t
      | Subscript (obj, i) -> (
          maybe_deref obj;
          type_check node Int i;
          match obj.ty with
          | Array t -> expr.ty <- t
          | String -> expr.ty <- Int
          | _ ->
              (* FIXME: Expected type here is array<?>|string *)
              let expected = Array Void in
              type_error expected (Some obj) node)
      | Member (obj, name, _) -> self#type_member expr obj name
      | Call (e, args, _) -> self#type_call expr e args
      | New { ty; _ } -> (
          match ty with
          | Struct _ -> expr.ty <- Ref ty
          | _ -> type_error (Struct ("", -1)) None node)
      | DummyRef _ -> compiler_bug "DummyRef in type checker" (Some node)
      | RvalueRef _ -> compiler_bug "RvalueRef in type checker" (Some node)
      | This -> (
          match self#env#current_class with
          | Some ty -> expr.ty <- ty
          | None when ctx.version >= 1100 ->
              (* Outside a class: the handle of the object of the calling
                 method (hand-written bytecode uses it; `T(this)` is that
                 object). *)
              expr.ty <- Int
          | None ->
              (* TODO: separate error type for this? *)
              undefined_variable_error "this" node)
      | Null -> expr.ty <- NullType
      | Lambda f -> expr.ty <- TyMethod (ft_of_fundecl f)
      | RefAssignExpr (lhs, rhs) ->
          check_ref_assign node lhs rhs;
          expr.ty <- lhs.ty
      | ArrayLiteral es ->
          List.iter es ~f:maybe_deref;
          expr.ty <-
            Array (match es with e :: _ -> e.ty | [] -> HLLParam)

    method! visit_statement stmt =
      self#catch_errors (fun () ->
          (* `return c;` right after a return, c an int constant, cannot be
             reached: hand-written bytecode leaves `PUSH -1; RETURN` there in
             a function that returns a string or an array
             (QuestMapSystemEvent::Convert). Its type is not checked; it is
             compiled as it is (`PUSH c; RETURN`). *)
          (match stmt.node with
          | Compound stmts ->
              ignore
                (List.fold stmts ~init:false ~f:(fun after_return (s : statement) ->
                     (match s.node with
                     | Return
                         (Some
                           { node = ConstInt _ | Unary (UMinus, { node = ConstInt _; _ }); _ })
                       when after_return ->
                         dead_returns <- s :: dead_returns
                     | _ -> ());
                     match s.node with Return _ -> true | _ -> false)
                  : bool)
          | _ -> ());
          super#visit_statement stmt;
          match stmt.node with
          | EmptyStatement -> ()
          | Declarations _ -> ()
          | Expression ({ node = Ident (_, FunctionName _); _ } as e) ->
              (* rewrite bare function names at statement-level as function calls *)
              let expr =
                {
                  node = Call (e, [], UnresolvedCall);
                  ty = Untyped;
                  loc = e.loc;
                }
              in
              self#visit_expression expr;
              stmt.node <- Expression expr
          | Expression e -> if ctx.version < 1100 then check_not_array e
          | Compound _ -> ()
          | Label _ -> ()
          | If (test, _, _) | While (test, _) | DoWhile (test, _) ->
              type_check (ASTStatement stmt) Int test
          | For (_, test, inc, _) ->
              Option.iter ~f:(type_check (ASTStatement stmt) Int) test;
              Option.iter ~f:check_not_array inc
          | Goto _ -> ()
          | Continue -> ()
          | Break -> ()
          | Switch (expr, _) | Case expr -> (
              maybe_deref expr;
              match expr.ty with
              | String -> ()
              | _ -> type_check (ASTStatement stmt) Int expr)
          | Default -> ()
          | Return (Some _) when List.mem dead_returns stmt ~equal:phys_equal -> ()
          | Return (Some e) -> (
              match self#env#current_function with
              | None ->
                  compiler_bug "return statement outside of function"
                    (Some (ASTStatement stmt))
              | Some f -> (
                  if f.is_label then
                    compile_error "cannot return from scenario function"
                      (ASTStatement stmt);
                  retype_array_literal ctx f.return.ty e;
                  match f.return.ty with
                  | Ref ty ->
                      (* AIN v11+ keeps a value in a temporary to return a
                         reference to it *)
                      if ctx.version < 1100 then
                        check_referenceable e (ASTExpression e);
                      ref_type_check (ASTStatement stmt) ty e
                  | _ ->
                      check_funarg_or_return ctx (ASTStatement stmt) f.return.ty
                        e))
          | Return None -> (
              match self#env#current_function with
              | None ->
                  compiler_bug "return statement outside of function"
                    (Some (ASTStatement stmt))
              | Some f -> (
                  if f.is_label then
                    compile_error "cannot return from scenario function"
                      (ASTStatement stmt);
                  match f.return.ty with
                  | Void -> ()
                  | _ -> type_error f.return.ty None (ASTStatement stmt)))
          | Jump name -> (
              match find_function ctx name with
              | Some f when f.is_label -> ()
              | _ ->
                  compile_error
                    (name ^ " is not a scenario function")
                    (ASTStatement stmt))
          | Jumps e -> type_check (ASTExpression e) String e
          | Message _ -> ()
          | RefAssign (lhs, rhs) -> check_ref_assign (ASTStatement stmt) lhs rhs
          | ObjSwap (lhs, rhs) ->
              check_lvalue lhs (ASTStatement stmt);
              check_lvalue rhs (ASTStatement stmt);
              (* FIXME: error if the type is ref or unsupported type *)
              type_check (ASTStatement stmt) lhs.ty rhs
          | ForEach _ -> ())

    method! visit_variable var =
      super#visit_variable var;
      let nr_dims = List.length var.array_dim in
      (* Check that there is no initializer if array has explicit dimensions *)
      if nr_dims > 0 && Option.is_some var.initval then
        compile_error "Initializer provided for array with explicit dimensions"
          (ASTVariable var);
      (* Check that number of dims matches rank of array *)
      if nr_dims > 0 && not (nr_dims = array_rank var.type_spec.ty) then
        compile_error "Number of array dimensions does not match array rank"
          (ASTVariable var);
      (* Check that array dims are integers *)
      List.iter var.array_dim ~f:(fun e -> type_check (ASTVariable var) Int e);
      (* Check initval matches declared type *)
      match var.initval with
      | Some expr -> (
          retype_array_literal ctx var.type_spec.ty expr;
          match var.type_spec.ty with
          | Ref ty ->
              (* AIN v11+: `ref S x = c ? obj.P : b` refers to a temporary
                 that holds the copy (TypeRules.is_referenceable) *)
              (match expr.node with
              | Ternary _
                when ctx.version >= 1100 && not (is_referenceable expr) ->
                  maybe_deref expr;
                  insert_rvalue_ref expr
              | _ -> ());
              check_ref_initializer expr (ASTVariable var);
              maybe_deref expr;
              ref_type_check (ASTVariable var) ty expr
          | t -> check_assign ctx (ASTVariable var) t expr)
      | None -> ()

    (* Declares the loop variables of a foreach statement: the element and
       the optional index. *)
    method! visit_foreach_vars fe =
      let node = ASTExpression fe.fe_array in
      let elem =
        match fe.fe_array.ty with
        | Array t | Ref (Array t) | Wrap (Array t) -> t
        | _ -> type_error (Array HLLParam) (Some fe.fe_array) node
      in
      (* `foreach (T var : array)`: the array that an HLL function declares
         without an element type (FileOperation.GetFileList) is an array of
         T; the original compiler makes the container a ref array@T and
         calls Array.Numof with the type of T. *)
      let elem =
        match fe.fe_var_type with
        | None -> elem
        | Some ts -> (
            match (elem, fe.fe_array.ty) with
            | HLLParam, Array _ ->
                fe.fe_array.ty <- Array ts.ty;
                ts.ty
            | HLLParam, Ref (Array _) ->
                fe.fe_array.ty <- Ref (Array ts.ty);
                ts.ty
            | HLLParam, Wrap (Array _) ->
                fe.fe_array.ty <- Wrap (Array ts.ty);
                ts.ty
            | _ ->
                (* a declared type of a typed array is exactly its element
                   type (type_equal would also accept bool for int, a class
                   for an interface ... and then ignore the declaration) *)
                if not (jaf_type_equal elem ts.ty) then
                  type_error (Array ts.ty) (Some fe.fe_array) node;
                elem)
      in
      let var name ty : variable =
        {
          name;
          location = fe.fe_array.loc;
          array_dim = [];
          is_const = false;
          is_private = false;
          kind = LocalVar;
          type_spec = { ty; location = fe.fe_array.loc };
          initval = None;
          index = None;
        }
      in
      (* The variable is a reference to the element of the array. *)
      if Option.is_none fe.fe_var_decl then
        fe.fe_var_decl <- Some (var fe.fe_var (Wrap elem));
      (match (fe.fe_index, fe.fe_index_decl) with
      | Some name, None -> fe.fe_index_decl <- Some (var name Int)
      | _ -> ());
      super#visit_foreach_vars fe

    (* In AIN v11+ a member initializer can hold a lambda that uses [this];
       it is analyzed as a part of the generated initializer function. *)
    method! visit_struct_declaration d =
      match d with
      | MemberDecl _ when ctx.version >= 1100 -> ()
      | _ -> super#visit_struct_declaration d

    method! visit_declaration decl =
      self#catch_errors (fun () ->
          (match decl with
          | FuncTypeDef _ when Ain.version_gte ctx.ain (6, 20) ->
              compile_error
                "functype is not supported in AIN version 6.20 or later"
                (ASTDeclaration decl)
          | DelegateDef _ when Ain.version_lt ctx.ain (6, 10) ->
              compile_error "delegate requires AIN version 6.10 or later"
                (ASTDeclaration decl)
          | _ -> ());
          super#visit_declaration decl)

    method! visit_fundecl f =
      super#visit_fundecl f;
      if String.equal f.name "main" then
        match (f.return.ty, f.params) with
        | Int, [] -> ()
        | _ ->
            compile_error "Invalid declaration of 'main' function"
              (ASTDeclaration (Function f))
      else if String.equal f.name "message" then
        match f.return.ty with
        | Void -> (
            match List.map f.params ~f:(fun v -> v.type_spec.ty) with
            | [ Int; Int; String ] -> ()
            | _ ->
                compile_error "Invalid declaration of 'message' function"
                  (ASTDeclaration (Function f)))
        | _ ->
            compile_error "invalid declaration of 'message' function"
              (ASTDeclaration (Function f))
  end

let check_types ctx decls =
  v11_rules := ctx.version >= 1100;
  let visitor = new type_analyze_visitor ctx in
  visitor#visit_toplevel decls;
  visitor#errors

let check_types_exn ctx decls =
  let errors = check_types ctx decls in
  if not (List.is_empty errors) then raise_list errors
