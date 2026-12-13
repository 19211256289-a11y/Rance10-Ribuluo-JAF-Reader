(* Copyright (C) 2026 kichikuou <KichikuouChrome@gmail.com>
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

(* A patch does not change the existing bytecode or table entries of the base
   AIN. It appends new code to the end of the CODE section, and appends new
   entries to the end of each table. A replaced function keeps its FUNC index,
   and only its address, variables, and CRC change. Thus the existing
   CALLFUNC and CALLMETHOD instructions, function pointer values, and struct
   constructors and destructors call the new body.

   The appended code has no EOF instruction and no FNAM entry. sys4dc
   (CodeSection.remove_overridden_functions) uses the last code of each
   function, and decompiles the code after the last EOF to remaining.jaf.

   The base AIN gives the indices and types of the existing entries. The project
   and the --source files give the declarations that the selected code uses.
   Declarations are bound to the base AIN entries by name. The bodies that are
   not selected are removed before registration, so the usual passes run on
   all declarations but check and compile only the selected bodies. *)

type source = {
  path : string;
  debug_path : string;
  origin : [ `Project | `Project_selected | `Extra ];
  kind : [ `Jaf | `Hll of string ];
}

let sprintf = Printf.sprintf

(* [src_no] is the index of [src] in the source list, and [ord] is the position
   of [decl] in that source. *)
type entry = { decl : declaration; src : source; src_no : int; ord : int }

let is_selected_source src =
  match src.origin with `Extra | `Project_selected -> true | `Project -> false

(* AIN v11+ has overloaded functions, so a mangled name can stand for several
   functions. The patch tables identify a function by its key: the mangled name,
   followed in AIN v11+ by the parameter types as they are written. *)
let overloads_enabled = ref false

let function_key mangled (fd : fundecl) =
  if not !overloads_enabled then mangled
  else
    let param (p : variable) =
      jaf_type_to_string (Declarations.source_type p.type_spec.ty)
    in
    sprintf "%s(%s)%s" mangled
      (String.concat ~sep:"," (List.map fd.params ~f:param))
      (if fd.overload_no > 0 then sprintf "#%d" fd.overload_no else "")

(* The mangled names of the methods that the classes declare. In AIN v11+,
   `S::f` is a method of S only if S declares it; otherwise it is a function
   in the namespace of S. *)
let declared_methods : string Hash_set.t = Hash_set.create (module String)

let is_method_of struct_names qual name =
  Hash_set.mem struct_names qual
  && ((not !overloads_enabled)
     || Hash_set.mem declared_methods (method_mangled_name qual name))

(* The class and the method name of an out-of-class method definition. *)
let method_split struct_names name =
  if !overloads_enabled then
    List.find (Util.qualified_splits name) ~f:(fun (qual, name) ->
        is_method_of struct_names qual name)
  else
    match Util.parse_qualified_name name with
    | Some qual, name when Hash_set.mem struct_names qual -> Some (qual, name)
    | _ -> None

let function_mangled_name struct_names (fd : fundecl) =
  match method_split struct_names fd.name with
  | Some (qual, name) -> method_mangled_name qual name
  | None -> fd.name

let collect_struct_names entries =
  let names = Hash_set.create (module String) in
  List.iter entries ~f:(fun e ->
      match e.decl with StructDef s -> Hash_set.add names s.name | _ -> ());
  names

(* Calls [f] for every function and method declaration in [entries], with its
   key and the name to show in messages. *)
let iter_fundecls struct_names entries ~f =
  List.iter entries ~f:(fun e ->
      match e.decl with
      | Function fd ->
          f e
            (function_key (function_mangled_name struct_names fd) fd)
            fd.name fd
      | StructDef s ->
          List.iter s.decls ~f:(function
            | Constructor fd | Destructor fd | Method fd ->
                f e
                  (function_key (method_mangled_name s.name fd.name) fd)
                  (s.name ^ "::" ^ fd.name)
                  fd
            | AccessSpecifier _ | MemberDecl _ -> ())
      | _ -> ())

let is_out_of_class_method struct_names (fd : fundecl) =
  Option.is_some (method_split struct_names fd.name)

let global_vars_with_group decl =
  match decl with
  | Global ds -> List.map ds.vars ~f:(fun v -> (v, None))
  | GlobalGroup gg ->
      List.concat_map gg.vardecls ~f:(fun ds ->
          List.map ds.vars ~f:(fun v -> (v, Some gg.name)))
  | _ -> []

(* A class in a --source that declares only methods (no member variables, no
   constructor or destructor) adds those methods to the class of the same name
   in the project, instead of replacing the class. The class itself is not
   selected, so its table entry and its initializer stay as they are; a new
   method gets a new function when its out-of-class definition is selected.
   A method that the project class already declares with the same parameters
   is not declared again. Bodies must be out of the class: the merged class is
   a project declaration, whose bodies are not compiled. *)
let adds_methods_only (s : structdecl) =
  (not s.is_interface)
  && List.is_empty s.implements
  && List.for_all s.decls ~f:(function
    | AccessSpecifier _ | Method _ -> true
    | MemberDecl _ | Constructor _ | Destructor _ -> false)

let merge_methods (project_s : structdecl) (ext : structdecl) =
  let key (fd : fundecl) =
    function_key (method_mangled_name project_s.name fd.name) fd
  in
  let existing =
    Hash_set.of_list
      (module String)
      (List.filter_map project_s.decls ~f:(function
        | Method fd -> Some (key fd)
        | _ -> None))
  in
  let added =
    List.filter_map ext.decls ~f:(function
      | AccessSpecifier _ as d -> Some d
      | Method fd ->
          if Option.is_some fd.body then
            compile_error
              (sprintf
                 "A class in a patch source that adds methods to %s only \
                  declares them; define the method outside the class: %s \
                  %s::%s(...) { ... }"
                 project_s.name
                 (jaf_type_to_string fd.return.ty)
                 project_s.name fd.name)
              (ASTDeclaration (StructDef ext));
          if Hash_set.mem existing (key fd) then None else Some (Method fd)
      | MemberDecl _ | Constructor _ | Destructor _ -> None)
  in
  {
    project_s with
    decls =
      project_s.decls
      @ (AccessSpecifier (if ext.is_class then Private else Public) :: added);
  }

(* Replaces each declaration in [project] with the declaration of the same kind
   and name in [extras], and returns [project] followed by the remaining
   [extras]. Functions match by mangled name, and globals match by variable.
   Declarations in [extras] do not replace other declarations in [extras]; a
   class that only declares methods is merged instead (see [merge_methods]). *)
let replace_declarations project extras =
  let struct_names = collect_struct_names (project @ extras) in
  (* Collect the declarations in [extras] by kind and name. *)
  let ext_structs = Hashtbl.create (module String) in
  let ext_funcs = Hash_set.create (module String) in
  let ext_functypes = Hash_set.create (module String) in
  let ext_delegates = Hash_set.create (module String) in
  let ext_globals = Hashtbl.create (module String) in
  List.iter extras ~f:(fun e ->
      match e.decl with
      | StructDef s -> (
          match Hashtbl.add ext_structs ~key:s.name ~data:e with
          | `Duplicate ->
              compile_error "duplicate struct definition"
                (ASTDeclaration e.decl)
          | `Ok -> ())
      | Function fd ->
          Hash_set.add ext_funcs
            (function_key (function_mangled_name struct_names fd) fd)
      | FuncTypeDef fd -> Hash_set.add ext_functypes fd.name
      | DelegateDef fd -> Hash_set.add ext_delegates fd.name
      | Global _ | GlobalGroup _ ->
          List.iter (global_vars_with_group e.decl) ~f:(fun (v, group) ->
              match Hashtbl.add ext_globals ~key:v.name ~data:(v, group) with
              | `Duplicate ->
                  compile_error "duplicate global definition" (ASTVariable v)
              | `Ok -> ())
      | Enum _ -> ());
  (* Remove the project declarations that [extras] replace. Replacement structs
     and globals go to the position of the project declaration, because
     out-of-class method definitions must come after their class, and global
     indices follow the declaration order. *)
  let project_struct_names = Hash_set.create (module String) in
  let moved_globals = Hash_set.create (module String) in
  let replace_vars group (ds : vardecls) =
    let vars =
      List.map ds.vars ~f:(fun v ->
          match Hashtbl.find ext_globals v.name with
          | None -> v
          | Some (ext_v, ext_group) ->
              if not (Option.equal String.equal group ext_group) then
                compile_error
                  (sprintf
                     "Global %s must be declared in the same group as in the \
                      project"
                     v.name)
                  (ASTVariable ext_v);
              Hash_set.add moved_globals v.name;
              ext_v)
    in
    { ds with vars }
  in
  let project =
    List.filter_map project ~f:(fun e ->
        match e.decl with
        | StructDef s -> (
            Hash_set.add project_struct_names s.name;
            match Hashtbl.find ext_structs s.name with
            | Some { decl = StructDef ext_s; _ } when adds_methods_only ext_s
              ->
                Some { e with decl = StructDef (merge_methods s ext_s) }
            | Some ext -> Some ext
            | None -> Some e)
        | Function fd ->
            if
              Hash_set.mem ext_funcs
                (function_key (function_mangled_name struct_names fd) fd)
            then None
            else Some e
        | FuncTypeDef fd ->
            if Hash_set.mem ext_functypes fd.name then None else Some e
        | DelegateDef fd ->
            if Hash_set.mem ext_delegates fd.name then None else Some e
        | Global ds -> Some { e with decl = Global (replace_vars None ds) }
        | GlobalGroup gg ->
            Some
              {
                e with
                decl =
                  GlobalGroup
                    {
                      gg with
                      vardecls =
                        List.map gg.vardecls ~f:(replace_vars (Some gg.name));
                    };
              }
        | Enum _ -> Some e)
  in
  (* Remove the structs and globals that moved into [project]. *)
  let remove_moved_vars (ds : vardecls) =
    {
      ds with
      vars =
        List.filter ds.vars ~f:(fun v ->
            not (Hash_set.mem moved_globals v.name));
    }
  in
  let extras =
    List.filter_map extras ~f:(fun e ->
        match e.decl with
        | StructDef s when Hash_set.mem project_struct_names s.name -> None
        | Global ds -> Some { e with decl = Global (remove_moved_vars ds) }
        | GlobalGroup gg ->
            Some
              {
                e with
                decl =
                  GlobalGroup
                    {
                      gg with
                      vardecls = List.map gg.vardecls ~f:remove_moved_vars;
                    };
              }
        | _ -> Some e)
  in
  project @ extras

(* The declarations that the patch compiles or adds. [functions] maps mangled
   names to the declarations whose bodies are compiled. *)
type selection = {
  functions : (string, fundecl * source) Hashtbl.t;
  (* The selected functions by mangled name. *)
  function_names : (string, fundecl list) Hashtbl.t;
  structs : string Hash_set.t;
  functypes : string Hash_set.t;
  delegates : string Hash_set.t;
  enums : string Hash_set.t;
  rebuild_globals : bool;
}

let declares_globals decl =
  match decl with
  | GlobalGroup _ -> true
  | Global ds -> List.exists ds.vars ~f:(fun v -> not v.is_const)
  | _ -> false

let defined_twice display (a : source) (b : source) =
  raise_message
    (sprintf "Function %s is defined in both %s and %s" display a.path b.path)

(* The mangled name of a key. *)
let name_of_key key =
  if not !overloads_enabled then key
  else
    (* A lambda name has parentheses of its own, so cut at the last one that
       opens the parameter list. *)
    let rec find i depth =
      if i < 0 then key
      else
        match key.[i] with
        | ')' -> find (i - 1) (depth + 1)
        | '(' ->
            if depth = 1 then String.prefix key i else find (i - 1) (depth - 1)
        | _ -> find (i - 1) depth
    in
    let last =
      match String.rindex key ')' with
      | Some i -> i
      | None -> String.length key - 1
    in
    find last 0

(* Numbers the functions that have the same name and parameter types, in
   declaration order. The declarations in a class body and the definitions are
   numbered separately, so that the n-th declaration and the n-th definition
   get the same number. *)
let number_overloads ?(source_ordinals = []) struct_names entries =
  if !overloads_enabled then (
    let ord_of_src path =
      List.Assoc.find source_ordinals path ~equal:String.equal
    in
    let counts = Hashtbl.create (module String) in
    let number category mangled (fd : fundecl) explicit_ord =
      fd.overload_no <- 0;
      match explicit_ord with
      | Some n -> fd.overload_no <- n
      | None ->
          let key = category ^ function_key mangled fd in
          let n = Option.value (Hashtbl.find counts key) ~default:0 in
          Hashtbl.set counts ~key ~data:(n + 1);
          fd.overload_no <- n
    in
    List.iter entries ~f:(fun e ->
        let explicit = ord_of_src e.src.path in
        match e.decl with
        | Function fd ->
            number "def:" (function_mangled_name struct_names fd) fd explicit
        | StructDef s ->
            List.iter s.decls ~f:(function
              | Constructor fd | Destructor fd | Method fd ->
                  number
                    (if Option.is_some fd.body then "def:" else "decl:")
                    (method_mangled_name s.name fd.name)
                    fd explicit
              | AccessSpecifier _ | MemberDecl _ -> ())
        | _ -> ()))

let add_selected (sel : selection) key (fd : fundecl) src =
  Hashtbl.set sel.functions ~key ~data:(fd, src);
  Hashtbl.add_multi sel.function_names ~key:(name_of_key key) ~data:fd

let select_function (sel : selection) mangled display (fd : fundecl) src =
  match Hashtbl.find sel.functions mangled with
  | Some (_, prev_src) -> defined_twice display prev_src src
  | None -> add_selected sel mangled fd src

let select_from_sources (sel : selection) struct_names entries =
  iter_fundecls struct_names entries ~f:(fun e mangled display fd ->
      if is_selected_source e.src && Option.is_some fd.body then
        select_function sel mangled display fd e.src);
  List.iter entries ~f:(fun e ->
      if is_selected_source e.src then
        match e.decl with
        | StructDef s -> Hash_set.add sel.structs s.name
        | FuncTypeDef fd -> Hash_set.add sel.functypes fd.name
        | DelegateDef fd -> Hash_set.add sel.delegates fd.name
        | Enum { name = Some name; _ } -> Hash_set.add sel.enums name
        | _ -> ())

(* The names of all declarations, used to resolve target names. A [funcs] value
   is [None] if no declaration of the function has a body. *)
type name_index = {
  funcs : (string, (fundecl * source) option) Hashtbl.t;
  (* The keys of each mangled name. *)
  keys : (string, string list) Hashtbl.t;
  struct_decls : (string, structdecl) Hashtbl.t;
  functype_names : string Hash_set.t;
  delegate_names : string Hash_set.t;
  global_names : string Hash_set.t;
  class_consts : string Hash_set.t;
  enum_names : string Hash_set.t;
}

let build_name_index (sel : selection) struct_names entries =
  let idx =
    {
      funcs = Hashtbl.create (module String);
      keys = Hashtbl.create (module String);
      struct_decls = Hashtbl.create (module String);
      functype_names = Hash_set.create (module String);
      delegate_names = Hash_set.create (module String);
      global_names = Hash_set.create (module String);
      class_consts = Hash_set.create (module String);
      enum_names = Hash_set.create (module String);
    }
  in
  (* A function can have only one body, but a body in a selected source
     overrides the other bodies. *)
  iter_fundecls struct_names entries ~f:(fun e mangled display fd ->
      if not (Hashtbl.mem idx.funcs mangled) then
        Hashtbl.add_multi idx.keys ~key:(name_of_key mangled) ~data:mangled;
      Hashtbl.update idx.funcs mangled ~f:(fun prev ->
          match (Option.join prev, fd.body) with
          | Some (_, src), Some _ when not (Hashtbl.mem sel.functions mangled)
            ->
              defined_twice display src e.src
          | None, Some _ -> Some (fd, e.src)
          | def, _ -> def));
  List.iter entries ~f:(fun e ->
      match e.decl with
      | StructDef s ->
          Hashtbl.set idx.struct_decls ~key:s.name ~data:s;
          List.iter s.decls ~f:(function
            | MemberDecl ds when ds.is_const_decls ->
                List.iter ds.vars ~f:(fun v ->
                    Hash_set.add idx.class_consts (s.name ^ "::" ^ v.name))
            | _ -> ())
      | FuncTypeDef fd -> Hash_set.add idx.functype_names fd.name
      | DelegateDef fd -> Hash_set.add idx.delegate_names fd.name
      | Global _ -> ()
      | GlobalGroup gg -> Hash_set.add idx.global_names gg.name
      | Enum { name = Some name; _ } -> Hash_set.add idx.enum_names name
      | Enum { name = None; _ } | Function _ -> ());
  List.iter entries ~f:(fun e ->
      List.iter (global_vars_with_group e.decl) ~f:(fun (v, _) ->
          Hash_set.add idx.global_names v.name));
  idx

let select_target (sel : selection) idx target =
  let select_key key =
    if Hashtbl.mem sel.functions key then `Selected
    else
      match Hashtbl.find idx.funcs key with
      | None -> `Unknown
      | Some None -> `No_definition
      | Some (Some (fd, src)) ->
          add_selected sel key fd src;
          `Selected
  in
  (* A name selects all its overloads. *)
  let select_function_by_name mangled =
    match Hashtbl.find_multi idx.keys mangled with
    | [] -> `Unknown
    | keys ->
        let results = List.map keys ~f:select_key in
        if List.exists results ~f:(function `Selected -> true | _ -> false)
        then `Selected
        else `No_definition
  in
  let no_definition () =
    raise_message (sprintf "No definition of %s found" target)
  in
  let unknown () =
    if Hash_set.mem idx.global_names target then
      raise_message
        (sprintf "Globals cannot be selected by name; use --globals: %s" target)
    else if Hash_set.mem idx.class_consts target then
      raise_message (sprintf "Constants cannot be patch targets: %s" target)
    else if Hash_set.mem idx.enum_names target then
      raise_message "Enum types are not supported"
    else raise_message (sprintf "Unknown patch target: %s" target)
  in
  match Util.parse_qualified_name target with
  | Some qual, name when Hashtbl.mem idx.struct_decls qual -> (
      match select_function_by_name (method_mangled_name qual name) with
      | `Selected -> ()
      | `No_definition -> no_definition ()
      | `Unknown -> unknown ())
  | _ -> (
      let func = select_function_by_name target in
      let others =
        List.filter_map
          [
            (Hashtbl.mem idx.struct_decls target, sel.structs);
            (Hash_set.mem idx.functype_names target, sel.functypes);
            (Hash_set.mem idx.delegate_names target, sel.delegates);
            (Hash_set.mem idx.enum_names target, sel.enums);
          ]
          ~f:(fun (found, set) -> if found then Some set else None)
      in
      List.iter others ~f:(fun set -> Hash_set.add set target);
      match func with
      | `Selected -> ()
      | `No_definition when List.is_empty others -> no_definition ()
      | `Unknown when List.is_empty others -> unknown ()
      | `No_definition | `Unknown -> ())

let strip_bodies ~base (sel : selection) struct_names entries =
  iter_fundecls struct_names entries ~f:(fun _ mangled _ fd ->
      if Option.is_some fd.body then
        match Hashtbl.find sel.functions mangled with
        | Some (selected, _) when phys_equal selected fd -> ()
        | _ -> fd.body <- None);
  (* In AIN v11+ the initializer of a member or a global can be any
     expression, with lambdas and calls. It is compiled into the initializer
     function of the class or of the globals; without that function, drop
     it. For AIN v11+ append-only globals, existing base globals keep their
     original FUNC 0 bytecode, so strip their initializers and keep only
     initializers of newly appended globals. *)
  if !overloads_enabled then (
    let strip ~only_base (ds : vardecls) =
      List.iter ds.vars ~f:(fun v ->
          if
            (not v.is_const)
            && ((not only_base) || Option.is_some (Ain.get_global base v.name))
          then v.initval <- None)
    in
    List.iter entries ~f:(fun e ->
        match e.decl with
        | StructDef s when not (Hash_set.mem sel.structs s.name) ->
            List.iter s.decls ~f:(function
              | MemberDecl ds -> strip ~only_base:false ds
              | _ -> ())
        | Global ds -> strip ~only_base:sel.rebuild_globals ds
        | GlobalGroup gg ->
            List.iter gg.vardecls ~f:(strip ~only_base:sel.rebuild_globals)
        | _ -> ()));
  (* Remove the out-of-class method definitions that have no body. Such a
     definition only repeats the in-class declaration, and causes an error if a
     replacement class does not declare the method. *)
  List.filter entries ~f:(fun e ->
      match e.decl with
      | Function fd ->
          Option.is_some fd.body || not (is_out_of_class_method struct_names fd)
      | _ -> true)

class jump_check_visitor =
  object
    inherit ivisitor as super

    method! visit_statement stmt =
      (match stmt.node with
      | Jump _ | Jumps _ ->
          compile_error "Scenario labels cannot be patched in AIN version 1"
            (ASTStatement stmt)
      | _ -> ());
      super#visit_statement stmt
  end

(* In AIN version 1, scenario labels are in SLBL instead of FUNC, and jump uses
   the SLBL address. Appended code cannot change these addresses. *)
let check_v1_restrictions (sel : selection) =
  Hashtbl.iter sel.functions ~f:(fun (fd, _) ->
      if fd.is_label then
        compile_error "Scenario labels cannot be patched in AIN version 1"
          (ASTDeclaration (Function fd));
      (new jump_check_visitor)#visit_fundecl fd)

(* The table sizes of the base AIN before the patch. An index below the size
   refers to an existing entry, and other indices refer to entries that the
   patch adds. *)
type base_info = Layout.table_sizes

let in_base nr i = Option.filter i ~f:(fun i -> i < nr)

let find_base_function ain (base : base_info) name =
  Ain.get_function ain name
  |> Option.map ~f:(fun (f : Ain.Function.t) -> f.index)
  |> in_base base.nr_functions

(* The AIN that is patched. *)
let base_ain : Ain.t option ref = ref None

(* Delegate types of the same signature are interchangeable: sys4dc cannot
   always tell which one a variable has. *)
let same_delegate a b =
  a = b
  ||
  match !base_ain with
  | Some ain
    when a >= 0 && b >= 0
         && a < Ain.nr_delegates ain
         && b < Ain.nr_delegates ain ->
      let da = Ain.get_delegate_by_index ain a in
      let db = Ain.get_delegate_by_index ain b in
      Poly.equal da.return_type db.return_type
      && List.equal
           (fun (x : Ain.Variable.t) (y : Ain.Variable.t) ->
             Poly.equal x.value_type y.value_type)
           da.variables db.variables
  | _ -> false

(* The base AIN can record a function type or delegate type without its
   index. Such a type matches any function type or delegate type. *)
let rec type_matches ~(base : Ain.Type.t) (t : Ain.Type.t) =
  match (base, t) with
  | FuncType -1, FuncType _ | Delegate -1, Delegate _ -> true
  | Delegate _, Delegate -1 when !overloads_enabled -> true
  | Delegate a, Delegate b when !overloads_enabled -> same_delegate a b
  | Ref b, Ref t | Array b, Array t | Wrap b, Wrap t | Option b, Option t ->
      type_matches ~base:b t
  (* the AIN v11+ compiler records the enum of option<E> (the result of the
     generated E::Parse) as type 91; a declaration has type 92 *)
  | Enum2 a, Enum b -> a = b
  | _ -> Poly.equal base t

let types_match ~(base : Ain.Variable.t list) (vars : Ain.Variable.t list) =
  List.equal
    (fun (b : Ain.Variable.t) (v : Ain.Variable.t) ->
      type_matches ~base:b.value_type v.value_type)
    base vars

(* The base AIN function that the declaration [f] of an overloaded name stands
   for: the unbound overload with the same parameter types, else the first
   unbound one with the same number of parameters. *)
let find_base_overload ain (base : base_info) bound name (f : fundecl) =
  match
    List.filter (Ain.get_functions ain name) ~f:(fun (b : Ain.Function.t) ->
        b.index < base.nr_functions)
  with
  | [] -> None
  | candidates ->
      let unbound =
        List.filter candidates ~f:(fun (b : Ain.Function.t) ->
            not (Hash_set.mem bound b.index))
      in
      if List.is_empty unbound then None
      else
        let vars = Layout.jaf_to_ain_variables f.params in
        let exact (b : Ain.Function.t) =
          b.nr_args = List.length vars
          && types_match ~base:(List.take b.vars b.nr_args) vars
        in
        let same_arity (b : Ain.Function.t) = b.nr_args = List.length vars in
        let exact_matches = List.filter candidates ~f:exact in
        let pick =
          match List.nth exact_matches f.overload_no with
          | Some b when not (Hash_set.mem bound b.index) -> Some b
          | _ -> (
              match List.find unbound ~f:exact with
              | Some b -> Some b
              | None -> (
                  match List.find unbound ~f:same_arity with
                  | Some b -> Some b
                  | None -> List.hd unbound))
        in
        Option.map pick ~f:(fun b ->
            Hash_set.add bound b.index;
            b.index)

(* Binds declarations to the base AIN entries of the same name, and adds new
   entries only for selected declarations. *)
(* The lambdas in the code of the function [index] of the base AIN, in AST
   pre-order (outer lambda before its inner lambdas, matching Layout's
   index_visitor traversal). The original compiler sometimes emits an inner
   lambda's FUNC block before its enclosing lambda's FUNC block, so bytecode
   address order does not match pre-order. *)
let base_lambda_cache : (int, int list) Hashtbl.t = Hashtbl.create (module Int)
let base_code_cache : bytes option ref = ref None

let base_lambdas ain index =
  Hashtbl.find_or_add base_lambda_cache index ~default:(fun () ->
      let code =
        match !base_code_cache with
        | Some c -> c
        | None ->
            let c = Ain.get_code ain in
            base_code_cache := Some c;
            c
      in
      let f = Ain.get_function_by_index ain index in
      if f.address <= 0 || f.address >= Bytes.length code then []
      else
        let insns =
          Verify12.function_code ain code ~index ~address:f.address
            ~limit:(Bytes.length code)
        in
        let all_lambdas =
          List.filter_map insns ~f:(fun (i : Verify12.insn) ->
              match (i.op, i.args) with
              | Bytecode.FUNC, [ n ] -> Some n
              | _ -> None)
        in
        match all_lambdas with
        | [] | [ _ ] -> all_lambdas
        | _ ->
            let lam_set = Hash_set.of_list (module Int) all_lambdas in
            let children : (int, int list) Hashtbl.t =
              Hashtbl.create (module Int)
            in
            let add_child parent child =
              let prev = Hashtbl.find children parent |> Option.value ~default:[] in
              if not (List.mem prev child ~equal:Int.equal) then
                Hashtbl.set children ~key:parent ~data:(child :: prev)
            in
            let rec pop_to n = function
              | [] -> [ index ]
              | x :: xs ->
                  if x = n then if List.is_empty xs then [ index ] else xs
                  else pop_to n xs
            in
            let stack = ref [ index ] in
            List.iter insns ~f:(fun (i : Verify12.insn) ->
                match (i.op, i.args) with
                | Bytecode.FUNC, [ n ] when Hash_set.mem lam_set n ->
                    stack := n :: !stack
                | Bytecode.ENDFUNC, [ n ] when Hash_set.mem lam_set n ->
                    if List.mem !stack n ~equal:Int.equal then
                      stack := pop_to n !stack
                | Bytecode.PUSH, [ k ] when Hash_set.mem lam_set k ->
                    let cur = List.hd_exn !stack in
                    if k <> cur then add_child cur k
                | _ -> ());
            let visited = Hash_set.create (module Int) in
            let ordered = ref [] in
            let rec dfs cur =
              let kids =
                Hashtbl.find children cur |> Option.value ~default:[] |> List.rev
              in
              List.iter kids ~f:(fun c ->
                  if not (Hash_set.mem visited c) then (
                    Hash_set.add visited c;
                    ordered := c :: !ordered;
                    dfs c))
            in
            dfs index;
            List.iter all_lambdas ~f:(fun n ->
                if not (Hash_set.mem visited n) then (
                  Hash_set.add visited n;
                  ordered := n :: !ordered));
            List.rev !ordered)

let patch_allocator ain (base : base_info) (sel : selection) : Layout.allocator
    =
  let next_global = ref 0 in
  let added = Hashtbl.create (module String) in
  let bound = Hash_set.create (module Int) in
  let bound_decls = Hashtbl.create (module String) in
  let memoize name f =
    match Hashtbl.find added name with
    | Some i -> i
    | None ->
        let i = f () in
        Hashtbl.set added ~key:name ~data:i;
        i
  in
  object
    method function_index (f : fundecl) name =
      let key = function_key name f in
      (* The declaration and the definition of a function are bound to the
         same entry. *)
      let base_index =
        match Hashtbl.find bound_decls key with
        | Some i -> i
        | None ->
            let i =
              if !overloads_enabled then
                find_base_overload ain base bound name f
              else find_base_function ain base name
            in
            Hashtbl.set bound_decls ~key ~data:i;
            i
      in
      match base_index with
      | Some i -> Some i
      | None ->
          if Hashtbl.mem sel.functions key || Option.is_some f.body then
            Some (memoize key (fun () -> (Ain.add_function ain name).index))
          else None

    (* The lambdas of a function of the base AIN keep their functions: the
       n-th lambda in the source is the n-th lambda in the code of the
       function. A lambda beyond those is a new function. *)
    method lambda_index ~(host : fundecl) ~ordinal name =
      let reuse =
        match host.index with
        | Some hi when hi < base.nr_functions && Ain.version_gte ain (11, 0) ->
            List.nth (base_lambdas ain hi) ordinal
        | _ -> None
      in
      match reuse with
      | Some i -> (i, (Ain.get_function_by_index ain i).name)
      | None -> ((Ain.add_function ain name).index, name)

    (* Globals are bound by declaration order. define_globals checks the
       names. In AIN v11+, a newly appended two-slot global also reserves its
       trailing <void> slot. *)
    method global_index (g : variable) ~group =
      let i = !next_global in
      Int.incr next_global;
      if i < base.nr_globals then i
      else if sel.rebuild_globals then (
        let idx = Ain.add_global ain g.name group in
        if !overloads_enabled && is_two_slot g.type_spec.ty then (
          Int.incr next_global;
          ignore (Ain.add_global ain "<void>" group));
        idx)
      else
        compile_error
          (sprintf "New global %s requires --globals" g.name)
          (ASTVariable g)

    method global_group_index (gg : global_group) =
      let rec find i =
        if i >= Ain.nr_global_groups ain then None
        else if String.equal (Ain.get_global_group_name ain i) gg.name then
          Some i
        else find (i + 1)
      in
      match find 0 with
      | Some i -> i
      | None ->
          if sel.rebuild_globals then Ain.add_global_group ain gg.name
          else
            compile_error
              (sprintf "New global group %s requires --globals" gg.name)
              (ASTDeclaration (GlobalGroup gg))
  end

(* Gives the types of the base AIN their indices. *)
let number_base_types (ctx : context) (base : base_info) =
  let number (numbering : numbering) nr name_of_index =
    for i = 0 to nr - 1 do
      Hashtbl.add_exn numbering.numbers ~key:(name_of_index i) ~data:i
    done;
    numbering.next <- nr
  in
  number ctx.struct_numbers base.nr_structs (fun i ->
      (Ain.get_struct_by_index ctx.ain i).name);
  number ctx.functype_numbers base.nr_functypes (fun i ->
      (Ain.get_functype_by_index ctx.ain i).name);
  number ctx.delegate_numbers base.nr_delegates (fun i ->
      (Ain.get_delegate_by_index ctx.ain i).name);
  number ctx.enum_numbers base.nr_enums (Ain.get_enum_name ctx.ain)

(* A type that is not in the base AIN must be selected. *)
let check_new_types (ctx : context) (base : base_info) (sel : selection) decls =
  let check kind index nr selected name decl =
    if index >= nr && not (Hash_set.mem selected name) then
      compile_error
        (sprintf "New %s %s must be selected" kind name)
        (ASTDeclaration decl)
  in
  List.iter decls ~f:(function
    | StructDef s as d ->
        check "struct" (Hashtbl.find_exn ctx.structs s.name).index
          base.nr_structs sel.structs s.name d
    | FuncTypeDef f as d ->
        let idx = Option.value_exn f.index in
        if idx >= base.nr_functypes && Ain.version ctx.ain >= 11 then
          compile_error
            "AIN v11+ does not support functype; use delegate instead"
            (ASTDeclaration d);
        check "functype" idx base.nr_functypes sel.functypes f.name d
    | DelegateDef f as d ->
        check "delegate" (Option.value_exn f.index) base.nr_delegates
          sel.delegates f.name d
    | Enum { name = Some name; _ } as d ->
        check "enum" (Hashtbl.find_exn ctx.enums name).enum_index
          base.nr_enums sel.enums name d
    | _ -> ())

(* Removes the functions that have no index, and records in [unavailable] the
   hints that [add_hints] adds to errors about them. The functions are also
   removed from [decls], so that type analysis does not check their default
   argument values. *)
let remove_unbound (ctx : context) unavailable decls =
  let is_bound entry =
    let f = entry_fundecl entry in
    match f.index with
    | Some _ -> true
    | None ->
        let display, keys =
          match f.class_name with
          | Some c -> (c ^ "::" ^ f.name, [ c ^ "." ^ f.name; f.name ])
          | None -> (f.name, [ f.name ])
        in
        let message =
          sprintf
            "%s is declared in the project but is not in the base AIN. Select \
             it to add it."
            display
        in
        List.iter keys ~f:(fun key ->
            Hashtbl.set unavailable ~key ~data:message);
        false
  in
  Hashtbl.filter_map_inplace ctx.functions ~f:(fun entries ->
      match List.filter entries ~f:is_bound with [] -> None | es -> Some es);
  List.filter decls ~f:(function
    | Function { index = None; _ } -> false
    | _ -> true)

let rec add_hints unavailable = function
  | Error (msg, loc) -> (
      match String.chop_prefix msg ~prefix:"Undefined variable: " with
      | Some name -> (
          match Hashtbl.find unavailable name with
          | Some hint -> Error (msg ^ "\n" ^ hint, loc)
          | None -> Error (msg, loc))
      | None -> Error (msg, loc))
  | Message msg -> Message msg
  | ErrorList es -> ErrorList (List.map es ~f:(add_hints unavailable))

(* Development aid: with SYS4C_VERIFY_REPORT set, a declaration that does not
   match the base AIN is reported and the patch goes on. *)
let report_only = Option.is_some (Sys.getenv "SYS4C_VERIFY_REPORT")

let mismatch_hll msg node =
  if report_only then Stdio.eprintf "MISMATCH %s\n  base:    ?\n  project: ?\n" msg
  else compile_error msg node

let bind_library (ctx : context) decls hll_name import_name =
  let library =
    Declarations.register_library ctx decls ~hll_name ~import_name
  in
  let functions =
    List.filter_map decls ~f:(function Function f -> Some f | _ -> None)
  in
  let lib_no =
    match Ain.get_library_index ctx.ain hll_name with
    | Some i -> i
    | None -> raise_message ("HLL libraries cannot be added: " ^ hll_name)
  in
  let lib = Ain.get_library_by_index ctx.ain lib_no in
  let version = Ain.version ctx.ain in
  let data_type t = Ain.Type.int_of_data_type version t in
  List.iteri functions ~f:(fun pos f ->
      let display = hll_name ^ "." ^ f.name in
      match
        if !overloads_enabled then
          (* The names can be overloaded; the declarations are in the order of
             the library. *)
          if
            pos < Array.length lib.functions
            && String.equal lib.functions.(pos).name f.name
          then Some (pos, lib.functions.(pos))
          else None
        else
          Array.findi lib.functions ~f:(fun _ (bf : Ain.Library.Function.t) ->
              String.equal bf.name f.name)
      with
      | None -> raise_message ("HLL functions cannot be added: " ^ display)
      | Some (i, bf) ->
          f.index <- Some i;
          let pf = Layout.jaf_to_ain_hll_function f in
          let same_types =
            data_type pf.return_type = data_type bf.return_type
            && List.equal
                 (fun (a : Ain.Library.Argument.t) (b : Ain.Library.Argument.t)
                    -> data_type a.value_type = data_type b.value_type)
                 pf.arguments bf.arguments
          in
          if not same_types then
            mismatch_hll
              (sprintf "Signature of %s does not match the base AIN" display)
              (ASTDeclaration (Function f)));
  library.index <- Some lib_no

let show_vars (vars : Ain.Variable.t list) =
  String.concat ~sep:", "
    (List.map vars ~f:(fun v -> Ain.Type.to_string v.value_type))

let mismatch msg node ~base ~project =
  if report_only then
    Stdio.eprintf "MISMATCH %s\n  base:    %s\n  project: %s\n" msg base project
  else compile_error msg node

(* Checks also the functions that are not selected, because the code for calls
   uses the project declarations. Default argument values are not compared,
   because the existing code passes all arguments. *)
let verify_functions (ctx : context) (base : base_info) struct_names entries =
  iter_fundecls struct_names entries ~f:(fun _ _ display fd ->
      match fd.index with
      | Some i when i >= 0 && i < base.nr_functions ->
          let b = Ain.get_function_by_index ctx.ain i in
          let p = Layout.jaf_to_ain_function fd b in
          if
            not
              ((type_matches ~base:b.return_type p.return_type
               ||
               (* AIN v11+: a function of hand-written bytecode that is
                  declared void but returns a value; sys4dc declares it
                  int *)
               Ain.version ctx.ain >= 11
               &&
               match (b.return_type, p.return_type) with
               | Void, (Int | String) -> true
               | _ -> false)
              && p.nr_args = b.nr_args
              && types_match ~base:(List.take b.vars b.nr_args) p.vars
              && Bool.equal p.is_label b.is_label)
          then
            mismatch
              (sprintf "Signature of %s does not match the base AIN" display)
              (ASTDeclaration (Function fd))
              ~base:
                (sprintf "%s (%s)"
                   (Ain.Type.to_string b.return_type)
                   (show_vars (List.take b.vars b.nr_args)))
              ~project:
                (sprintf "%s (%s)"
                   (Ain.Type.to_string p.return_type)
                   (show_vars p.vars))
      | _ -> ())

let verify_functypes (ctx : context) (base : base_info) decls =
  let verify get nr (f : fundecl) node =
    let p = Layout.jaf_to_ain_functype f in
    if p.index < nr then
      let b : Ain.FunctionType.t = get ctx.ain p.index in
      if
        not
          (type_matches ~base:b.return_type p.return_type
          && p.nr_arguments = b.nr_arguments
          && types_match ~base:b.variables p.variables)
      then
        mismatch
          (sprintf "Signature of %s does not match the base AIN" f.name)
          node
          ~base:
            (sprintf "%s (%s)"
               (Ain.Type.to_string b.return_type)
               (show_vars b.variables))
          ~project:
            (sprintf "%s (%s)"
               (Ain.Type.to_string p.return_type)
               (show_vars p.variables))
  in
  List.iter decls ~f:(function
    | FuncTypeDef f as d ->
        verify Ain.get_functype_by_index base.nr_functypes f (ASTDeclaration d)
    | DelegateDef f as d ->
        verify Ain.get_delegate_by_index base.nr_delegates f (ASTDeclaration d)
    | _ -> ())

let update_structs (ctx : context) (base : base_info) (sel : selection) decls =
  let selected_function name =
    Option.map
      (List.last (Hashtbl.find_multi sel.function_names name))
      ~f:(fun fd -> Option.value_exn fd.index)
  in
  List.iter decls ~f:(function
    | StructDef s ->
        let index = (Hashtbl.find_exn ctx.structs s.name).index in
        let b = Ain.get_struct_by_index ctx.ain index in
        let has_ctor =
          List.exists s.decls ~f:(function Constructor _ -> true | _ -> false)
        in
        let ctor_selected = Hashtbl.mem sel.function_names (s.name ^ "@0") in
        let struct_selected = Hash_set.mem sel.structs s.name in
        if index < base.nr_structs then (
          let project_members =
            List.concat_map s.decls ~f:(function
              | MemberDecl ds when not ds.is_const_decls -> ds.vars
              | _ -> [])
            |> Layout.jaf_to_ain_variables
          in
          let nb = List.length b.members in
          let keeps_base_members =
            List.length project_members >= nb
            && List.for_all2_exn (List.take project_members nb) b.members
                 ~f:(fun (x : Ain.Variable.t) y ->
                   String.equal x.name y.name
                   && type_matches ~base:y.value_type x.value_type)
          in
          if not keeps_base_members then
            mismatch
              (sprintf
                 "Existing members of %s must keep their name, type, and order"
                 s.name)
              (ASTDeclaration (StructDef s))
              ~base:(show_vars b.members) ~project:(show_vars project_members);
          if List.length project_members > nb && not struct_selected then
            compile_error
              (sprintf "New members of %s require selecting %s" s.name s.name)
              (ASTDeclaration (StructDef s));
          let members = b.members @ List.drop project_members nb in
          (* AIN version 1 has no S@2. The constructor body allocates the
              member arrays. *)
          if
            Ain.version ctx.ain >= 2
            && Option.is_some (find_base_function ctx.ain base (s.name ^ "@2"))
            && not has_ctor
          then
            mismatch
              (sprintf "Constructor of %s cannot be removed" s.name)
              (ASTDeclaration (StructDef s))
              ~base:"" ~project:"";
          (* the original compiler registers only a constructor without
             parameters as the constructor of the struct (the one that the VM
             calls when it creates an object by itself); a constructor with
             parameters is called by NEW (SceneBattle@0, SceneTitle@0, ...) *)
          let constructor =
            match
              List.last (Hashtbl.find_multi sel.function_names (s.name ^ "@0"))
            with
            | Some fd when List.is_empty fd.params -> Option.value_exn fd.index
            | _ -> b.constructor
          in
          let destructor =
            Option.value
              (selected_function (s.name ^ "@1"))
              ~default:b.destructor
          in
          Ain.write_struct ctx.ain { b with members; constructor; destructor });
        (* Without S@2 in the base AIN, the new S@2 and the call to it in the
           constructor must be compiled together. *)
        if
          has_ctor
          && Option.is_none (find_base_function ctx.ain base (s.name ^ "@2"))
          && not (Bool.equal struct_selected ctor_selected)
        then
          let _, name = Util.parse_qualified_name s.name in
          compile_error
            (sprintf "%s and %s::%s must be selected together" s.name s.name
               name)
            (ASTDeclaration (StructDef s))
    | _ -> ())

let base_group_name ain (g : Ain.Global.t) =
  if Ain.version ain < 5 || g.group_index < 0 then None
  else Some (Ain.get_global_group_name ain g.group_index)

let verify_globals (ctx : context) (base : base_info) decls =
  let project_globals =
    List.concat_map decls ~f:global_vars_with_group
    |> List.filter ~f:(fun ((v : variable), _) -> not v.is_const)
  in
  List.iter project_globals ~f:(fun (v, group) ->
      let i = Option.value_exn v.index in
      if i < base.nr_globals then
        let b = Ain.get_global_entry ctx.ain i in
        if
          not
            (String.equal v.name b.variable.name
            && type_matches ~base:b.variable.value_type
                 (jaf_to_ain_type v.type_spec.ty)
            && Option.equal String.equal group (base_group_name ctx.ain b))
        then
          mismatch
            (sprintf "Global %s does not match the base AIN" v.name)
            (ASTVariable v)
            ~base:
              (sprintf "%s %s" b.variable.name
                 (Ain.Type.to_string b.variable.value_type))
            ~project:
              (sprintf "%s %s" v.name
                 (Ain.Type.to_string (jaf_to_ain_type v.type_spec.ty))));
  if List.length project_globals < base.nr_globals then
    raise_message
      "Existing globals must keep their name, type, order, and group"

(* The code generator selects instructions by the minor version, and the base
   AIN gives only its lower limit. *)
let set_minor_version base (pje : Pje.t) =
  if pje.ain_version <> Ain.version base then
    raise_message
      (sprintf "_AINVERSION %d does not match the base AIN version %d"
         pje.ain_version (Ain.version base));
  if pje.ain_minor_version < Ain.minor_version base then
    raise_message
      (sprintf "_AINMINORVERSION %d is lower than the base AIN version %d.%d"
         pje.ain_minor_version (Ain.version base) (Ain.minor_version base));
  Ain.set_minor_version base pje.ain_minor_version

let parse_source read_file src =
  let parser =
    match src.kind with `Jaf -> Parser.jaf | `Hll _ -> Parser.hll
  in
  Compile.parse_file Lexer.token parser src.path (fun _ -> read_file src)

(* Groups the function bodies by source, in source order. *)
let selected_bodies entries =
  List.concat_map entries ~f:(fun e ->
      match e.decl with
      | Function fd when Option.is_some fd.body -> [ (e, fd) ]
      | StructDef s ->
          List.filter_map s.decls ~f:(function
            | (Constructor fd | Destructor fd | Method fd)
              when Option.is_some fd.body ->
                Some (e, fd)
            | _ -> None)
      | _ -> [])
  |> List.stable_sort ~compare:(fun (a, _) (b, _) ->
      Poly.compare (a.src_no, a.ord) (b.src_no, b.ord))
  |> List.group ~break:(fun (a, _) (b, _) -> a.src_no <> b.src_no)
  |> List.map ~f:(fun group ->
      let e, _ = List.hd_exn group in
      (e.src, List.map group ~f:(fun (_, fd) -> Function fd)))

let apply ~base ~pje ~sources ~source_ordinals ~targets ~globals ~keep_crc
    ~read_file ~debug_info =
  (* Validate the base AIN and the options. *)
  let version = Ain.version base in
  if version < 1 || (version > 8 && version <> 12) then
    raise_message (sprintf "AIN version %d is not supported" version);
  if
    List.is_empty targets && (not globals)
    && not (List.exists sources ~f:is_selected_source)
  then raise_message "No patch targets specified";
  set_minor_version base pje;
  overloads_enabled := version >= 11;
  base_ain := Some base;
  Option.iter debug_info ~f:(fun di ->
      match DebugInfo.last_address di with
      | Some addr when addr >= Ain.code_size base ->
          raise_message
            "debug_info.json has mappings past the end of the base AIN code"
      | _ -> ());
  let ctx = create_context base in
  let base_info = Layout.table_sizes base in
  (* Parse the sources. *)
  let jafs, hlls =
    List.partition_map
      (List.mapi sources ~f:(fun src_no src ->
           (src_no, src, parse_source read_file src)))
      ~f:(fun (src_no, src, decls) ->
        match src.kind with
        | `Jaf ->
            First
              (List.mapi decls ~f:(fun ord decl -> { decl; src; src_no; ord }))
        | `Hll import_name ->
            let hll_name =
              Stdlib.Filename.(chop_extension (basename src.path))
            in
            Second (hll_name, import_name, decls))
  in
  let project, extras =
    List.partition_tf (List.concat jafs) ~f:(fun e ->
        match e.src.origin with
        | `Project | `Project_selected -> true
        | `Extra -> false)
  in
  Hash_set.clear declared_methods;
  List.iter (project @ extras) ~f:(fun e ->
      match e.decl with
      | StructDef s ->
          List.iter s.decls ~f:(function
            | Constructor fd | Destructor fd | Method fd ->
                Hash_set.add declared_methods
                  (method_mangled_name s.name fd.name)
            | AccessSpecifier _ | MemberDecl _ -> ())
      | _ -> ());
  number_overloads (collect_struct_names (project @ extras)) project;
  number_overloads ~source_ordinals
    (collect_struct_names (project @ extras))
    extras;
  (* Replace the project declarations with the --source declarations. *)
  let entries = replace_declarations project extras in
  (* Select the patch targets. *)
  let sel =
    {
      functions = Hashtbl.create (module String);
      function_names = Hashtbl.create (module String);
      structs = Hash_set.create (module String);
      functypes = Hash_set.create (module String);
      delegates = Hash_set.create (module String);
      enums = Hash_set.create (module String);
      rebuild_globals =
        globals
        || List.exists (project @ extras) ~f:(fun e ->
            is_selected_source e.src && declares_globals e.decl);
    }
  in
  (* AIN v11+: new globals are appended to GLOB without rebuilding the base
     globals' initializer function `0`. Any new global initializers or array
     dimensions are compiled into a helper function chained at the end of `0`. *)
  let struct_names = collect_struct_names entries in
  select_from_sources sel struct_names entries;
  let idx = build_name_index sel struct_names entries in
  List.iter targets ~f:(select_target sel idx);
  (* Development aid: with SYS4C_CHECK_ONLY set, the bodies of all functions are
     analyzed, and no code is generated. *)
  let check_only = Option.is_some (Sys.getenv "SYS4C_CHECK_ONLY") in
  (* Development aid: with SYS4C_COMPARE set, every function is compiled by
     itself and its code is compared with the code in the base AIN. Nothing
     useful is written. *)
  let compare_mode = Option.is_some (Sys.getenv "SYS4C_COMPARE") in
  let base_addresses =
    Array.init (Ain.nr_functions base) ~f:(fun i ->
        (Ain.get_function_by_index base i).address)
  in
  let base_code_size = Ain.code_size base in
  if check_only || compare_mode then
    Hashtbl.iteri idx.funcs ~f:(fun ~key ~data ->
        match data with
        | Some (fd, src) when not (Hashtbl.mem sel.functions key) ->
            add_selected sel key fd src
        | _ -> ());
  (* Remove the bodies that are not selected. *)
  let entries = strip_bodies ~base sel struct_names entries in
  if version = 1 then check_v1_restrictions sel;
  (* Register the declarations. The types get the indices of the base AIN. *)
  number_base_types ctx base_info;
  let decls = List.map entries ~f:(fun e -> e.decl) in
  Declarations.register ctx decls;
  check_new_types ctx base_info sel decls;
  Declarations.resolve ctx decls;
  (* Bind the declarations to the base AIN entries, and write the new
     entries. *)
  let unavailable = Hashtbl.create (module String) in
  let allocator = patch_allocator base base_info sel in
  Layout.layout ~allocator ctx decls;
  let decls = remove_unbound ctx unavailable decls in
  List.iter hlls ~f:(fun (hll_name, import_name, hll) ->
      Declarations.resolve_hll ctx hll;
      bind_library ctx hll hll_name import_name);
  (* Verify the declarations against the base AIN. *)
  verify_functions ctx base_info struct_names entries;
  verify_functypes ctx base_info decls;
  update_structs ctx base_info sel decls;
  verify_globals ctx base_info decls;
  (* Generate the initializers and analyze the declarations. *)
  Initializers.insert_initializer_calls decls;
  let in_base (f : fundecl) =
    Option.is_some (find_base_function base base_info (mangled_name f))
  in
  let make_v11_array_alloc ~is_member (v : variable) =
    let dims =
      let n = List.length v.array_dim in
      if n > 4 then
        compile_error "Array variable cannot have more than 4 dimensions"
          (ASTVariable v);
      let pad = List.init (4 - n) ~f:(fun _ -> make_expr (ConstInt (-1))) in
      List.map (v.array_dim @ pad) ~f:Option.some
    in
    let var =
      if is_member then
        make_expr (Member (make_expr This, v.name, UnresolvedMember))
      else make_expr (Ident (v.name, UnresolvedIdent))
    in
    let func = make_expr (Member (var, "Alloc", UnresolvedMember)) in
    let call = make_expr (Call (func, dims, UnresolvedCall)) in
    Initializers.make_stmt (Expression call)
  in
  let make_v11_init_stmts ~is_member vars =
    List.concat_map vars ~f:(fun (v : variable) ->
        if v.is_const then []
        else
          let alloc =
            if List.is_empty v.array_dim then []
            else [ make_v11_array_alloc ~is_member v ]
          in
          let assign =
            match v.initval with
            | None -> []
            | Some e ->
                v.initval <- None;
                let lhs =
                  if is_member then
                    make_expr
                      (Member (make_expr This, v.name, UnresolvedMember))
                  else make_expr (Ident (v.name, UnresolvedIdent))
                in
                let stmt =
                  match v.type_spec.ty with
                  | Ref _ -> Initializers.make_stmt (RefAssign (lhs, e))
                  | _ ->
                      Initializers.make_stmt
                        (Expression (make_expr (Assign (EqAssign, lhs, e))))
                in
                [ stmt ]
          in
          alloc @ assign)
  in
  let struct_initializers =
    List.filter_map decls ~f:(function
      | StructDef s ->
          let f =
            if version >= 11 && Hash_set.mem sel.structs s.name then
              let members =
                List.concat_map s.decls ~f:(function
                  | MemberDecl ds when not ds.is_const_decls -> ds.vars
                  | _ -> [])
              in
              let stmts = make_v11_init_stmts ~is_member:true members in
              Initializers.make_function ~class_name:s.name
                ~class_index:(Hashtbl.find_exn ctx.structs s.name).index
                (if Initializers.has_constructor s then "2" else "0")
                stmts
            else Initializers.struct_initializer ctx s
          in
          if
            Hash_set.mem sel.structs s.name
            && ((not (Initializers.is_empty_constructor f)) || in_base f)
          then Some f
          else if String.equal f.name "2" && in_base f then (
            (* The constructor calls the S@2 of the base AIN. *)
            f.body <- None;
            Some f)
          else None
      | _ -> None)
  in
  let global_initializer, v11_global_init_chain =
    if version >= 11 then
      if not sel.rebuild_globals then ([], None)
      else
        let new_globals =
          List.concat_map decls ~f:global_vars_with_group
          |> List.filter_map ~f:(fun ((v : variable), _) ->
                 match (v.is_const, v.index) with
                 | false, Some i when i >= base_info.nr_globals -> Some v
                 | _ -> None)
        in
        let init_stmts = make_v11_init_stmts ~is_member:false new_globals in
        if List.is_empty init_stmts then ([], None)
        else
          match Ain.get_function base "0" with
          | Some orig0 ->
              let rec pick_name k =
                let name = sprintf "__sys4c_patch_global_init_%d" k in
                if Option.is_some (Ain.get_function base name) then
                  pick_name (k + 1)
                else name
              in
              let helper = Initializers.make_function (pick_name 0) init_stmts in
              ([ helper ], Some (orig0, helper))
          | None -> ([ Initializers.make_function "0" init_stmts ], None)
    else
      let f = Initializers.global_initializer decls in
      if
        sel.rebuild_globals
        && ((not (Option.exists f.body ~f:List.is_empty)) || in_base f)
      then ([ f ], None)
      else ([], None)
  in
  let generated =
    List.map (struct_initializers @ global_initializer) ~f:(fun f -> Function f)
  in
  Declarations.register ctx generated;
  Declarations.resolve ctx generated;
  Layout.layout ~allocator ctx generated;
  let initializers =
    List.filter_map (global_initializer @ struct_initializers) ~f:(fun f ->
        Option.map f.body ~f:(fun _ -> Function f))
  in
  let all_decls = decls @ initializers in
  (* In the compare mode a function with a type error is reported as a
     failure, like in a real patch; the other functions are still compared. *)
  let type_errors : (string * int * string) list ref = ref [] in
  (try TypeAnalysis.check_types_exn ctx all_decls
   with Compile_error e ->
     if not compare_mode then
       Base.raise (Compile_error (add_hints unavailable e))
     else
       let rec collect = function
         | ErrorList es -> List.iter es ~f:collect
         | Error (msg, ((s : Lexing.position), _)) ->
             let msg =
               (* SYS4C_ERR_LOC=1: where the error is *)
               if Option.is_some (Stdlib.Sys.getenv_opt "SYS4C_ERR_LOC") then
                 Printf.sprintf "%s  @%s:%d" msg
                   (Stdlib.Filename.basename s.pos_fname)
                   s.pos_lnum
               else msg
             in
             type_errors := (s.pos_fname, s.pos_cnum, msg) :: !type_errors
         | Message _ -> ()
       in
       collect e);
  let type_error_in (fd : fundecl) =
    let (s : Lexing.position), (e : Lexing.position) = fd.loc in
    List.find_map !type_errors ~f:(fun (fname, cnum, msg) ->
        if String.equal fname s.pos_fname && cnum >= s.pos_cnum
           && cnum <= e.pos_cnum
        then Some msg
        else None)
  in
  if check_only then (
    Stdio.print_endline "type check: no errors";
    Stdlib.exit 0);
  if compare_mode then (
    (* Optional identity for each comparison, including exact matches. Keep
       the legacy DIFF/FAIL lines unchanged for command line consumers. *)
    let report_index = Option.is_some (Sys.getenv "SYS4C_COMPARE_INDEX") in
    let nr_match = ref 0
    and nr_norm = ref 0
    and nr_rel = ref 0
    and nr_diff = ref 0
    and nr_fail = ref 0 in
    (try
       ConstEval.evaluate_constant_expressions ctx
         (List.filter all_decls ~f:(function Function _ -> false | _ -> true))
     with _ -> ());
    let base_code = Ain.get_code base in
    let fail name reason =
      Int.incr nr_fail;
      Stdio.printf "FAIL\t%s\t%s\n" name
        (String.tr ~target:'\n' ~replacement:' ' (String.prefix reason 400))
    in
    List.iter (selected_bodies entries) ~f:(fun (_, block) ->
        List.iter block ~f:(fun decl ->
            match decl with
            | Function fd -> (
                let name = mangled_name fd in
                if report_index then
                  Stdio.printf "INDEX\t%d\t%s\n"
                    (Option.value fd.index ~default:(-1)) name;
                let start = ref (Ain.code_size base) in
                let generate () =
                  start := Ain.code_size base;
                  Hashtbl.clear Verify12.twin_alternatives;
                  Codegen12.compile ~eof:false ctx "" [ decl ]
                    (DebugInfo.create ())
                in
                match
                  Option.iter (type_error_in fd) ~f:(fun msg ->
                      raise_message ("type: " ^ msg));
                  ConstEval.evaluate_constant_expressions ctx [ decl ];
                  VariableAlloc.allocate_variables ctx [ decl ];
                  Codegen12.ifnz_jump_style := true;
                  Codegen12.const_receiver := false;
                  Codegen12.not_branch_style := false;
                  Codegen12.ternary_ifnz_style := false;
                  generate ()
                with
                | exception Codegen12.Unsupported reason ->
                    fail name ("unsupported: " ^ reason)
                | exception Compile_error e ->
                    fail name
                      (match e with
                      | Error (msg, _) -> "error: " ^ msg
                      | Message msg -> "error: " ^ msg
                      | ErrorList _ -> "errors")
                | exception e ->
                    let bt =
                      Stdlib.Printexc.get_backtrace ()
                      |> String.split_lines
                      |> List.filter ~f:(fun l ->
                          String.is_substring l ~substring:"odegen12"
                          || String.is_substring l ~substring:"ariableAlloc")
                      |> (fun l -> List.take l 2)
                      |> String.concat ~sep:" | "
                    in
                    fail name ("exception: " ^ Exn.to_string e ^ " " ^ bt)
                | () -> (
                    let index = Option.value_exn fd.index in
                    if index >= Array.length base_addresses then
                      fail name "not in the base AIN"
                    else
                      let orig_addr = base_addresses.(index) in
                      let orig =
                        Verify12.function_code base base_code ~index
                          ~address:orig_addr ~limit:base_code_size
                      in
                      let compare () =
                        let len = Ain.code_size base - !start in
                        let gen_code = Ain.get_code_sub base !start len in
                        let gen =
                          Verify12.function_code base gen_code ~index
                            ~address:6 ~limit:len
                        in
                        Verify12.compare
                          ~func:(Ain.get_function_by_index base index)
                          base ~base_a:orig_addr orig ~base_b:(!start + 6) gen
                      in
                      match compare () with
                      | Match -> Int.incr nr_match
                      | first -> (
                          (* Try the other form of `if` and the other getter
                             of the properties. *)
                          let best = ref first in
                          let norm =
                            ref (match first with Norm_match -> true | _ -> false)
                          and rel =
                            ref
                              (match first with
                              | Release_match -> true
                              | _ -> false)
                          in
                          let retry (style, const, nots, tern) =
                            Codegen12.ifnz_jump_style := style;
                            Codegen12.const_receiver := const;
                            Codegen12.not_branch_style := nots;
                            Codegen12.ternary_ifnz_style := tern;
                            match
                              generate ();
                              compare ()
                            with
                            | Match -> true
                            | exception _ -> false
                            | Norm_match ->
                                norm := true;
                                false
                            | Release_match ->
                                rel := true;
                                false
                            | Diff (i, _, _) as d ->
                                (match !best with
                                | Diff (j, _, _) when i > j -> best := d
                                | _ -> ());
                                false
                          in
                          let styles =
                            [
                              (false, false, false);
                              (true, true, false);
                              (false, true, false);
                              (true, false, true);
                              (false, false, true);
                              (true, true, true);
                              (false, true, true);
                            ]
                          in
                          let found =
                            List.exists
                              (List.map styles ~f:(fun (a, b, c) -> (a, b, c, false))
                              @ List.map
                                  ((true, false, false) :: styles)
                                  ~f:(fun (a, b, c) -> (a, b, c, true)))
                              ~f:retry
                          in
                          Codegen12.ternary_ifnz_style := false;
                          if found then Int.incr nr_match
                          else if !norm then Int.incr nr_norm
                          else if !rel then (
                            Int.incr nr_rel;
                            Stdio.printf "REL\t%s\n" name)
                          else
                            match !best with
                            | Diff (i, a, b) ->
                                Int.incr nr_diff;
                                Stdio.printf "DIFF\t%s\t%d\t%s\t%s\n" name i
                                  (String.concat ~sep:"; " a)
                                  (String.concat ~sep:"; " b)
                            | Match | Norm_match | Release_match -> ())))
            | _ -> ()));
    Stdio.printf "SUMMARY\tmatch=%d\tequiv=%d\trelease=%d\tdiff=%d\tfail=%d\n"
      !nr_match !nr_norm !nr_rel !nr_diff !nr_fail;
    Stdlib.exit 0);
  ConstEval.evaluate_constant_expressions ctx all_decls;
  VariableAlloc.allocate_variables ctx all_decls;
  if sel.rebuild_globals && version < 11 then (
    Ain.clear_global_initvals base;
    GlobalInit.write_initvals ctx decls);
  (* Generate the code. *)
  let base_crcs =
    Array.init base_info.nr_functions ~f:(fun i ->
        (Ain.get_function_by_index base i).crc)
  in
  let debug_info = Option.value debug_info ~default:(DebugInfo.create ()) in
  let compile_block debug_path block =
    if not (List.is_empty block) then (
      SanityCheck.check_invariants ctx block;
      DebugInfo.begin_source debug_info debug_path;
      if version >= 11 then
        try Codegen12.compile ~eof:false ctx "" block debug_info
        with Codegen12.Unsupported reason ->
          raise_message
            ("The AIN v11+ code generator does not support this yet: " ^ reason)
      else Codegen.compile ~eof:false ctx "" block debug_info)
  in
  List.iter (selected_bodies entries) ~f:(fun (src, block) ->
      compile_block src.debug_path block);
  compile_block "" initializers;
  (* AIN v12: emit `<Enum>@String` metadata stringifier for each newly added
     enum so both runtime stringification and sys4dc roundtrip recovery work
     losslessly. *)
  if version >= 12 then
    List.iter decls ~f:(function
      | Enum { name = Some ename; _ } -> (
          match Hashtbl.find ctx.enums ename with
          | Some je when je.enum_index >= base_info.nr_enums ->
              let fn_name = ename ^ "@String" in
              if Option.is_none (Ain.get_function base fn_name) then (
                let f = Ain.add_function base fn_name in
                let buf = CBuffer.create 128 in
                let emit0 op =
                  CBuffer.write_int16 buf (Bytecode.int_of_opcode op)
                in
                let emit1 op a =
                  CBuffer.write_int16 buf (Bytecode.int_of_opcode op);
                  CBuffer.write_int32 buf a
                in
                let base_pos = Ain.code_size base in
                emit1 Bytecode.FUNC f.index;
                let addr = base_pos + 6 in
                emit0 Bytecode.PUSHLOCALPAGE;
                emit1 Bytecode.PUSH 0;
                emit0 Bytecode.REF;
                List.iter je.values ~f:(fun (vname, vval) ->
                    emit0 Bytecode.DUP;
                    emit1 Bytecode.PUSH vval;
                    emit0 Bytecode.EQUALE;
                    let next_addr = base_pos + buf.pos + 16 in
                    emit1 Bytecode.IFZ next_addr;
                    emit0 Bytecode.POP;
                    emit1 Bytecode.S_PUSH (Ain.add_string base vname);
                    emit0 Bytecode.RETURN);
                emit0 Bytecode.POP;
                emit1 Bytecode.S_PUSH (Ain.add_string base "");
                emit0 Bytecode.RETURN;
                emit1 Bytecode.ENDFUNC f.index;
                Ain.append_bytecode base buf;
                Ain.write_function base
                  {
                    f with
                    address = addr;
                    return_type = Ain.Type.String;
                    nr_args = 1;
                    vars =
                      [
                        Ain.Variable.make ~index:0 "value"
                          (Ain.Type.Enum je.enum_index);
                      ];
                  })
          | _ -> ())
      | _ -> ());
  Option.iter v11_global_init_chain ~f:(fun (orig0, helper) ->
      let helper_idx = Option.value_exn helper.index in
      let code = Ain.get_code base in
      let insns =
        Verify12.function_code base code ~index:orig0.index
          ~address:orig0.address ~limit:(Bytes.length code)
      in
      let strip_endfunc = function
        | { Verify12.op = Bytecode.ENDFUNC; args = [ n ]; _ } :: rest
          when n = orig0.index ->
            rest
        | xs -> xs
      in
      let strip_return = function
        | { Verify12.op = Bytecode.RETURN; _ } :: rest -> rest
        | xs -> xs
      in
      let body_insns =
        insns |> List.rev |> strip_endfunc |> strip_return |> List.rev
      in
      List.iter body_insns ~f:(fun (i : Verify12.insn) ->
          match i.op with
          | Bytecode.SWITCH | Bytecode.STRSWITCH ->
              raise_message
                "AIN v11+: cannot chain global initializer `0` containing SWITCH"
          | Bytecode.RETURN ->
              raise_message
                "AIN v11+: cannot chain global initializer `0` with early RETURN"
          | _ -> ());
      let buf = CBuffer.create 1024 in
      let emit0 op = CBuffer.write_int16 buf (Bytecode.int_of_opcode op) in
      let emit1 op a =
        CBuffer.write_int16 buf (Bytecode.int_of_opcode op);
        CBuffer.write_int32 buf a
      in
      emit1 Bytecode.FUNC orig0.index;
      let new_addr = Ain.code_size base + 6 in
      let delta = new_addr - orig0.address in
      let is_addr_arg (op : Bytecode.opcode) k =
        match (op, k) with
        | (Bytecode.JUMP | Bytecode.IFZ | Bytecode.IFNZ), 0 -> true
        | Bytecode.DG_CALL, 1 -> true
        | _ -> false
      in
      List.iter body_insns ~f:(fun (i : Verify12.insn) ->
          emit0 i.op;
          List.iteri i.args ~f:(fun k a ->
              CBuffer.write_int32 buf
                (if is_addr_arg i.op k then a + delta else a)));
      emit1 Bytecode.CALLFUNC helper_idx;
      emit0 Bytecode.RETURN;
      emit1 Bytecode.ENDFUNC orig0.index;
      Ain.append_bytecode base buf;
      Ain.write_function base { orig0 with address = new_addr });
  if keep_crc then
    Array.iteri base_crcs ~f:(fun i crc ->
        let f = Ain.get_function_by_index base i in
        if not (Int32.equal f.crc crc) then
          Ain.write_function base { f with crc })
