(* Copyright (C) 2026 sys4lang contributors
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

(* Code generator for AIN v11+ (written against Rance 10, AIN v12).

   The value model differs from the earlier versions:
   - a string, an array, a class object and a delegate are pages; a variable
     holds a reference to the page. REF loads the reference, A_REF copies the
     page, DELETE frees a temporary.
   - a method call is `obj; PUSH funcno; args; CALLMETHOD nr_slots`.
   - `ref int` and other references to scalars are (page, slot) pairs.

   A construct that this generator does not handle raises [Unsupported]. *)

open Common
open Base
open Jaf
open Bytecode
open CompileError

exception Unsupported of string

(* Raised after an assignment that already popped its value. *)
exception Accessor_assigned

let unsupported fmt =
  Printf.ksprintf (fun s -> Stdlib.raise (Unsupported s)) fmt
let var_index (v : variable) = Option.value_exn v.index
let fun_index (f : fundecl) = Option.value_exn f.index

(* The type of the value that an expression of type [t] denotes. *)
let value_type : jaf_type -> jaf_type = function
  | Ref t | Wrap t -> t
  | t -> t

let is_scalar_value t =
  match value_type t with
  | Int | Bool | Float | LongInt | Enum _ | FuncType _ -> true
  | _ -> false

(* Enum values are integers in the bytecode. *)
let arith_type t : jaf_type =
  match value_type t with Enum _ -> Int | t -> t

(* A property has two getters with the same code: one for a const receiver and
   one for a non-const receiver. The source does not tell which one a call
   uses; this chooses the const one. The compare mode tries both. *)
let const_receiver = ref false

(* The slot of each virtual method in the virtual method table of a class.
   The original compiler writes the table in the generated function S@2:
   `this.<vtable>.Alloc(n); this.<vtable>[i] = funcno; ...` *)
let vtable_cache : (string, (int, int) Hashtbl.t) Hashtbl.t =
  Hashtbl.create (module String)

let code_snapshot : bytes option ref = ref None

let vtable_slots ain sname =
  Hashtbl.find_or_add vtable_cache sname ~default:(fun () ->
      let slots = Hashtbl.create (module Int) in
      (* the vtable is filled in S@2, or in the constructor S@0 when the class
         has no S@2 (NewMarkView and others) *)
      List.iter [ sname ^ "@2"; sname ^ "@0" ] ~f:(fun fname ->
      match Ain.get_function ain fname with
      | None -> ()
      | Some f ->
          let code =
            match !code_snapshot with
            | Some c -> c
            | None ->
                let c = Ain.get_code ain in
                code_snapshot := Some c;
                c
          in
          let limit = Bytes.length code in
          let rec read addr acc =
            if addr < 0 || addr >= limit then List.rev acc
            else
              match Verify12.decode_at code addr with
              | exception _ -> List.rev acc
              | insn, next -> (
                  match insn.op with
                  | FUNC | ENDFUNC | EOF | RETURN -> List.rev acc
                  | _ -> read next (insn :: acc))
          in
          let rec scan (insns : Verify12.insn list) =
            match insns with
            | { op = DUP; _ }
              :: { op = PUSH; args = [ slot ]; _ }
              :: { op = PUSH; args = [ funcno ]; _ }
              :: { op = ASSIGN; _ }
              :: { op = POP; _ }
              :: rest ->
                Hashtbl.set slots ~key:funcno ~data:slot;
                scan rest
            | _ :: rest -> scan rest
            | [] -> ()
          in
          if Hashtbl.is_empty slots then scan (read f.address []));
      slots)

(* The AIN of Rance 10 has code from two compiler settings. One compiles
   `if (c) S` to `c; IFZ end; S; end:`, the other to
   `c; IFNZ then; JUMP end; then: S; end:`. The behaviour is the same; this
   chooses the form. The compare mode tries both. *)
let ifnz_jump_style = ref true

(* `if (!c) S` is compiled with or without a NOT instruction:
   `c; NOT; IFNZ then; JUMP end` or `c; IFZ then; JUMP end`. The compare mode
   tries both. *)
let not_branch_style = ref false

(* `c ? a : b` is compiled as `c; IFZ F; a; JUMP E; F: b; E:` or, by some
   functions of the original (PlayerCard@IsGenerated::get), as
   `c; IFNZ T; b; JUMP E; T: a; E:`. The compare mode tries both. *)
let ternary_ifnz_style = ref false

class jaf_compiler12 ctx debug_info =
  object (self)
    inherit CodeWriter.code_writer ctx debug_info

    (* The temporaries that hold the object that a call returned. They are
       deleted at the end of the statement. *)
    val mutable temporaries : variable list = []

    (* True in a generated accessor of an auto-property. *)
    val mutable in_auto_accessor = false

    (* True in the add/remove accessor of an event. *)
    val mutable in_event_accessor = false

    (* The expression `x?` that is being compiled as the receiver of calls;
       true if (page, slot) of x is on the stack, false if x itself is. *)
    val mutable null_hole : (expression * bool) option = None

    (* True while the value of `x <- S(e)` is compiled: there a `?.` chain
       continues through a subscript (`a?.L[i].M()`); elsewhere it ends
       before it (see the RefAssign statement). *)
    val mutable chain_subscripts = false

    (* True when the hole is `T(e)?` with T a class and its (object, vtable
       offset) is on the stack: the virtual method called on it goes through
       that offset. *)
    val mutable hole_vtable_offset = false

    (* The variables declared so far in the functions that are being
       compiled: the current function first, then the functions that enclose
       it (a lambda reads their variables through X_GETENV). *)
    val mutable frames : variable list ref list = []

    method private declare_var (v : variable) =
      self#note_allocated v;
      match frames with f :: _ -> f := v :: !f | [] -> ()

    (* The variables and the temporaries of the current function, in the
       order in which their code is written; the last one first. *)
    val mutable allocated : variable list = []

    (* The value of [allocated] at the start of the body of each enclosing
       loop (true) or switch (false). *)
    val mutable marks : (bool * variable list) list = []

    method private note_allocated (v : variable) =
      if not (List.exists allocated ~f:(fun x -> phys_equal x v)) then
        allocated <- v :: allocated

    (* The variables that were allocated after [mark]. *)
    method private allocated_since (mark : variable list) =
      let rec take acc l =
        if phys_equal l mark then acc
        else match l with [] -> acc | v :: rest -> take (v :: acc) rest
      in
      take [] allocated

    (* Release the objects and references in [vars]: the last variable
       first. *)
    method private release_vars (vars : variable list) =
      List.sort vars ~compare:(fun (a : variable) (b : variable) ->
          Int.compare (var_index b) (var_index a))
      |> List.iter ~f:self#compile_delete_var

    method private release_since mark =
      self#release_vars (self#allocated_since mark)

    (* The number of functions between the current one and the one that
       declares [v]. *)
    method private var_depth (v : variable) =
      let rec find d = function
        | [] -> 0
        | f :: rest ->
            if List.exists !f ~f:(fun x -> phys_equal x v) then d
            else find (d + 1) rest
      in
      find 0 frames

    (* The object that a lambda or a function is bound to. *)
    method private compile_this_or_null =
      match current_function with
      | Some { class_name = Some _; _ } -> self#write_instruction0 PUSHSTRUCTPAGE
      | _ -> self#write_instruction1 PUSH (-1)

    (* TODO: deletion of references and objects at the end of a scope *)
    (* At the end of a block, the temporaries that were created in it are
       released (again: the end of each statement releases its own), and the
       arrays are freed. The variables keep their objects until the function
       returns. *)
    method compile_delete_var (v : variable) =
      let is_dummy =
        String.is_prefix v.name ~prefix:"<dummy" || Poly.equal v.kind CastVar
      in
      match v.type_spec.ty with
      | Struct _ | IFace _ | Ref (Struct _ | Array _ | String | IFace _) ->
          (* a temporary, or a variable of the block *)
          self#compile_local_delete v
      | Ref (Delegate _) when is_dummy ->
          (* the result of a getter of a delegate property *)
          self#compile_local_delete v
      | Array t when not is_dummy ->
          let lib, free = self#array_hll "Free" in
          self#write_instruction0 PUSHLOCALPAGE;
          self#write_instruction1 PUSH (var_index v);
          self#write_instruction0 REF;
          self#write_instruction3 CALLHLL lib free (self#array_type_code t)
      | Ref (Int | Bool | Float | LongInt | Enum _) when is_dummy ->
          self#compile_local_delete v
      | _ -> ()

    method private add_scope_var (v : variable) =
      if not (Stack.is_empty scopes) then self#scope_add_var v

    (* .LOCALDELETE of alice-tools *)
    method private compile_local_delete (v : variable) =
      self#write_instruction0 PUSHLOCALPAGE;
      self#write_instruction1 PUSH (var_index v);
      self#write_instruction0 DUP2;
      self#write_instruction0 REF;
      self#write_instruction0 DELETE;
      self#write_instruction1 PUSH (-1);
      self#write_instruction0 ASSIGN;
      self#write_instruction0 POP

    (* .STACK_LOCALASSIGN of alice-tools: store the object on the stack top in
       the local [v], and leave it on the stack. *)
    method private compile_stack_local_assign (v : variable) =
      self#write_instruction0 PUSHLOCALPAGE;
      self#write_instruction1 PUSH (var_index v);
      self#write_instruction0 REF;
      self#write_instruction0 DELETE;
      self#write_instruction0 PUSHLOCALPAGE;
      self#write_instruction0 SWAP;
      self#write_instruction1 PUSH (var_index v);
      self#write_instruction0 SWAP;
      self#write_instruction0 ASSIGN

    (* The same for a value of two slots (an interface or a reference to a
       scalar): store it in the local [v], and leave it on the stack. *)
    method private compile_stack_local_assign2 (v : variable) =
      self#write_instruction0 PUSHLOCALPAGE;
      self#write_instruction1 PUSH (var_index v);
      self#write_instruction0 REF;
      self#write_instruction0 DELETE;
      self#write_instruction0 PUSHLOCALPAGE;
      self#write_instruction0 DUP_X2;
      self#write_instruction0 POP;
      self#write_instruction1 PUSH (var_index v);
      self#write_instruction0 DUP_X2;
      self#write_instruction0 POP;
      self#write_instruction0 R_ASSIGN

    (* A call whose result is kept in the temporary [v] until the end of the
       statement. The result stays on the stack. *)
    method private compile_dummy_ref (v : variable) (call : expression) =
      self#compile_expression call;
      self#keep_in_temporary v

    (* Store the value on the stack in the temporary [v] (it stays on the
       stack). *)
    method private keep_in_temporary (v : variable) =
      if is_two_slot v.type_spec.ty then self#compile_stack_local_assign2 v
      else self#compile_stack_local_assign v;
      self#note_allocated v;
      (* a temporary can be used twice in a statement (`(a?.b = v) ?? v`,
         VariableAlloc): it is released once *)
      if not (List.mem temporaries v ~equal:phys_equal) then (
        self#add_scope_var v;
        temporaries <- v :: temporaries)

    (* The temporaries of the expressions of the current statement, in
       pre-order: the one of a call, then the ones of its receiver and of its
       arguments. They are deleted in this order. *)
    val mutable temp_order : variable list = []

    method private delete_temporaries =
      let position (v : variable) =
        match List.findi temp_order ~f:(fun _ x -> phys_equal x v) with
        | Some (i, _) -> i
        | None -> Int.max_value
      in
      List.rev temporaries
      |> List.stable_sort ~compare:(fun a b ->
          Int.compare (position a) (position b))
      |> List.iter ~f:(fun (v : variable) ->
          match v.type_spec.ty with
          | Array t ->
              (* the local array of an array literal *)
              let lib, free = self#array_hll "Free" in
              self#write_instruction0 PUSHLOCALPAGE;
              self#write_instruction1 PUSH (var_index v);
              self#write_instruction0 REF;
              self#write_instruction3 CALLHLL lib free (self#array_type_code t)
          | _ -> self#compile_local_delete v);
      temporaries <- []

    method private page_of_ident = function
      | LocalVariable _ -> PUSHLOCALPAGE
      | GlobalVariable _ -> PUSHGLOBALPAGE
      | _ -> unsupported "identifier kind"

    (* Emit (page, slot) of a variable, a member or an array element. *)
    method compile_slot (e : expression) =
      match e.node with
      | Ident (_, LocalVariable v) ->
          self#write_instruction0 PUSHLOCALPAGE;
          for _ = 1 to self#var_depth v do
            self#write_instruction0 X_GETENV
          done;
          self#write_instruction1 PUSH (var_index v)
      | Ident (_, ((GlobalVariable v) as id)) ->
          self#write_instruction0 (self#page_of_ident id);
          self#write_instruction1 PUSH (var_index v)
      | Member (obj, _, ClassVariable v) ->
          self#no_option_member_receiver obj;
          self#compile_object obj;
          self#write_instruction1 PUSH (var_index v)
      | Subscript (obj, index) ->
          self#no_option_member_receiver obj;
          self#compile_object obj;
          self#compile_array_index
            (match value_type obj.ty with Array t -> t | t -> t)
            index
      | _ -> unsupported "slot of %s" (expr_to_string e)

    (* `x?...m` (m a member variable) as the object of a further member
       access or subscript (`x?.a.b`, `x?.a[i]`): compile_object would give
       `(x?.a ?? NULL).b`, a read through NULL when x is NULL. Not
       supported (no original has it). *)
    method private no_option_member_receiver (obj : expression) =
      match obj.node with
      | Member (_, _, ClassVariable _) -> (
          match self#member_null_cond obj with
          | Some h when not (self#is_hole h) ->
              unsupported "member of an option member %s" (expr_to_string obj)
          | _ -> ())
      | _ -> ()

    (* The slot of the element [index] of an array of [elem]: an interface
       value takes two slots (the object and the offset of its methods), so
       the index is doubled, as the original compiler does
       (`a; i; PUSH 2; MUL`, a constant index as `PUSH 2n`) *)
    method private compile_array_index (elem : jaf_type) (index : expression) =
      match (value_type elem, index.node) with
      | IFace _, ConstInt n -> self#write_instruction1 PUSH (2 * n)
      | IFace _, _ ->
          self#compile_expression index;
          self#write_instruction1 PUSH 2;
          self#write_instruction0 MUL
      | _ -> self#compile_expression index

    (* Emit the reference to the page of an object: the receiver of a member
       access or a method call. *)
    method compile_object (e : expression) =
      match e.node with
      | Unary (NullCond, _) when self#is_hole e -> (
          (* (page, slot) of the variable, or the object, is on the stack *)
          match null_hole with
          | Some (_, true) -> self#write_instruction0 REF
          | _ -> ())
      | _
        when match self#spine_null_cond e with
             | Some h -> not (self#is_hole h)
             | None -> false ->
          self#compile_option_object e
      | Member (_, _, ClassVariable m)
        when (match self#member_null_cond e with
             | Some h -> not (self#is_hole h)
             | None -> false)
             (* objects only: the value of a string member without a value
                has not been checked against an original *)
             && match value_type m.type_spec.ty with
                | Struct _ | Array _ -> true
                | _ -> false ->
          (* x?...m with m an object: the member is tested again after the
             chain (see compile_option), then the object or NULL *)
          self#compile_option_object e
      | This -> self#write_instruction0 PUSHSTRUCTPAGE
      | Cast (Struct _, arg)
        when match value_type arg.ty with
             | Int | LongInt | Bool -> true
             | _ -> false ->
          (* T(n): the object with the handle n *)
          self#compile_expression arg
      | Cast (((Struct _ | IFace _) as t), arg) ->
          (* T(e): the object, or NULL *)
          self#compile_cast_option t arg;
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 EQUALE;
          let null_addr = current_address + 2 in
          self#write_instruction1 IFNZ 0;
          self#write_instruction0 POP;
          let end_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at null_addr current_address;
          self#write_instruction0 POP;
          self#write_instruction0 POP;
          self#write_instruction1 PUSH (-1);
          self#write_address_at end_addr current_address
      | Assign (EqAssign, { node = Ident (_, LocalVariable v); _ }, _)
        when Poly.equal v.kind CastVar ->
          self#compile_expression e
      | Ident (_, LocalVariable v)
        when Poly.equal v.kind CastVar
             && match v.type_spec.ty with Struct _ -> true | _ -> false ->
          (* (object, vtable offset) *)
          self#compile_slot e;
          self#write_instruction0 REFREF;
          self#write_instruction0 POP
      | Ident (_, (LocalVariable v | GlobalVariable v)) -> (
          match v.type_spec.ty with
          | Wrap _ ->
              self#compile_slot e;
              self#write_instruction0 REFREF;
              self#write_instruction0 REF
          | _ ->
              self#compile_slot e;
              self#write_instruction0 REF)
      | Member (_, _, ClassVariable _) | Subscript _ ->
          self#compile_slot e;
          self#write_instruction0 REF
      | Ternary (test, con, { node = Null; _ })
        when match con.node with
             | Ident (_, (LocalVariable v | GlobalVariable v))
             | Member (_, _, ClassVariable v) -> (
                 match v.type_spec.ty with
                 | Struct _ | Ref (Struct _) -> true
                 | _ -> false)
             | _ -> false ->
          (* c ? variable : NULL, as `c ? variable : value` of numbers:
             c; IFZ L; slot; JUMP M; L: PUSH -1; JUMP E; M: REF; E: *)
          self#compile_expression test;
          let ifz_addr = current_address + 2 in
          self#write_instruction1 IFZ 0;
          self#compile_slot con;
          let m_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at ifz_addr current_address;
          self#write_instruction1 PUSH (-1);
          let e_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at m_addr current_address;
          self#write_instruction0 REF;
          self#write_address_at e_addr current_address
      | Call _ -> self#compile_expression e
      | Binary (NullCoalesce, lhs, rhs) ->
          self#compile_null_coalesce ~as_object:true lhs rhs
      | Null -> self#write_instruction1 PUSH (-1)
      | DummyRef (v, { node = New ts; _ }) -> self#compile_new v ts [] None
      | DummyRef (v, { node = ArrayLiteral elems; _ }) ->
          (* [a, b, ...]: built in the local array [v], which is freed at the
             end of the statement *)
          self#note_allocated v;
          temporaries <- v :: temporaries;
          self#compile_array_literal v elems
      | DummyRef (v, call) ->
          if is_two_slot v.type_spec.ty then
            unsupported "object %s" (expr_to_string e);
          self#compile_dummy_ref v call
      (* `x = []` used as a value (hand-written `return this.a = [];`): the
         array, emptied: x; DUP; CALLHLL Array Free
         (AegisEffectGroup@AddBySkillId) *)
      | Assign
          ( EqAssign,
            lhs,
            {
              node =
                ( ArrayLiteral []
                | DummyRef (_, { node = ArrayLiteral []; _ }) );
              _;
            } )
        when match value_type (self#lvalue_type lhs) with
             | Array _ -> true
             | _ -> false ->
          let t =
            match value_type (self#lvalue_type lhs) with
            | Array t -> t
            | _ -> assert false
          in
          self#compile_object lhs;
          self#write_instruction0 DUP;
          let lib, free = self#array_hll "Free" in
          self#write_instruction3 CALLHLL lib free (self#array_type_code t)
      | Ternary (test, con, alt)
        when match value_type e.ty with
             | Struct _ | Array _ | NullType -> true
             | _ -> false ->
          self#compile_object_ternary test con alt
      | _ -> unsupported "object %s" (expr_to_string e)

    (* `E::Parse(s) ?? NULL`: an option of a number as a reference
       (TypeAnalysis) *)
    method private is_option_ref (e : expression) =
      match e.node with
      | Binary (NullCoalesce, { node = DummyRef (d, _); _ }, { node = Null; _ })
        ->
          is_scalar_value d.type_spec.ty
      | _ -> false

    (* Emit a reference of two slots (page, slot) to a scalar. *)
    method private compile_fat_ref (e : expression) =
      match e.node with
      | Null ->
          self#write_instruction1 PUSH (-1);
          self#write_instruction1 PUSH 0
      | Binary (NullCoalesce, { node = DummyRef (d, opt); _ }, _)
        when self#is_option_ref e ->
          (* opt; PUSH -1; EQUALE; IFNZ null; <the value in its temporary
             d>; PUSHLOCALPAGE; PUSH d; JUMP end; null: POP; PUSH -1;
             PUSH 0; end: *)
          self#compile_expression opt;
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 EQUALE;
          let null_addr = current_address + 2 in
          self#write_instruction1 IFNZ 0;
          self#write_instruction0 PUSHLOCALPAGE;
          self#write_instruction0 SWAP;
          self#write_instruction1 PUSH (var_index d);
          self#write_instruction0 SWAP;
          self#write_instruction0
            (match d.type_spec.ty with Float -> F_ASSIGN | _ -> ASSIGN);
          self#write_instruction0 POP;
          self#write_instruction0 PUSHLOCALPAGE;
          self#write_instruction1 PUSH (var_index d);
          let end_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at null_addr current_address;
          self#write_instruction0 POP;
          self#write_instruction1 PUSH (-1);
          self#write_instruction1 PUSH 0;
          self#write_address_at end_addr current_address
      | DummyRef (v, call) when is_two_slot v.type_spec.ty ->
          self#compile_dummy_ref v call
      | DummyRef (v, e) when is_scalar_value v.type_spec.ty ->
          (* a value passed by reference: stored in a temporary *)
          let assign = match v.type_spec.ty with Float -> F_ASSIGN | _ -> ASSIGN in
          (match self#spine_null_cond e with
          | Some h when self#is_hole h ->
              (* the receiver chain of the value starts at the tested object
                 that is on the stack (`x?.N.String()`): the value first,
                 then stored, as the original compiler *)
              self#compile_expression e;
              self#write_instruction0 PUSHLOCALPAGE;
              self#write_instruction0 SWAP;
              self#write_instruction1 PUSH (var_index v);
              self#write_instruction0 SWAP;
              self#write_instruction0 assign
          | _ ->
              self#write_instruction0 PUSHLOCALPAGE;
              self#write_instruction1 PUSH (var_index v);
              self#compile_expression e;
              self#write_instruction0 assign);
          self#write_instruction0 POP;
          self#write_instruction0 PUSHLOCALPAGE;
          self#write_instruction1 PUSH (var_index v)
      | Ident (_, (LocalVariable v | GlobalVariable v))
      | Member (_, _, ClassVariable v) -> (
          self#compile_slot e;
          match v.type_spec.ty with
          | Ref _ | Wrap _ -> self#write_instruction0 REFREF
          | _ -> ())
      | Subscript (obj, _)
        when match value_type obj.ty with String -> true | _ -> false ->
          (* a character of a string is read with C_REF and written with
             C_ASSIGN only: there is no reference to it *)
          unsupported "reference to a character of a string"
      | _ -> self#compile_slot e

    (* The offset of the methods of the interface [ino] in the virtual method
       table of the class [cno]. *)
    method private interface_offset cno ino =
      let s = Ain.get_struct_by_index ctx.ain cno in
      match
        List.find s.interfaces ~f:(fun (i : Ain.Struct.interface) ->
            i.struct_type = ino)
      with
      | Some i -> i.vtable_offset
      | None -> unsupported "class %s does not implement the interface" s.name

    (* [a, b, ...] in the local array [v]. The array stays on the stack. *)
    method private compile_array_literal (v : variable) elems =
      let elem =
        match v.type_spec.ty with
        | Array t -> t
        | t -> unsupported "array literal of type %s" (jaf_type_to_string t)
      in
      let code = self#array_type_code elem in
      let lib, free = self#array_hll "Free" in
      let _, push_back = self#array_hll "PushBack" in
      self#write_instruction0 PUSHLOCALPAGE;
      self#write_instruction1 PUSH (var_index v);
      self#write_instruction0 REF;
      self#write_instruction0 DUP;
      self#write_instruction3 CALLHLL lib free code;
      List.iter elems ~f:(fun el ->
          self#write_instruction0 DUP;
          self#compile_argument (Some el)
            {
              name = "";
              location = dummy_location;
              array_dim = [];
              is_const = false;
              is_private = false;
              kind = Parameter;
              type_spec = { ty = elem; location = dummy_location };
              initval = None;
              index = None;
            };
          self#write_instruction3 CALLHLL lib push_back code)

    (* T(e): the object e, then X_ICAST. The result is (object, vtable
       offset, flag): the flag is -1 if e is not a T. *)
    method private compile_cast_option (t : jaf_type) (arg : expression) =
      let no =
        match t with
        | Struct (_, no) | IFace (_, no) -> no
        | t -> unsupported "cast to %s" (jaf_type_to_string t)
      in
      let declared_iface =
        match arg.node with
        | Ident (_, (LocalVariable v | GlobalVariable v))
        | Member (_, _, ClassVariable v) -> (
            match v.type_spec.ty with
            | IFace _ | Ref (IFace _) -> true
            | _ -> false)
        | DummyRef (v, _) -> (
            match v.type_spec.ty with
            | IFace _ | Ref (IFace _) -> true
            | _ -> false)
        | _ -> ( match value_type arg.ty with IFace _ -> true | _ -> false)
      in
      (if declared_iface then
         match arg.node with
         | Ident _ | Member _ | Subscript _ ->
             (* the object of the interface value (of an element of an
                array of interfaces: `a; i; PUSH 2; MUL; REF`) *)
             self#compile_slot arg;
             self#write_instruction0 REF
         | _
           when chain_subscripts
                && match self#spine_null_cond arg with
                   | Some h -> not (self#is_hole h)
                   | None -> false ->
             (* an option of an interface value: its object, or NULL
                (opt; PUSH -1; EQUALE; IFNZ n; POP; JUMP e; n: POP; POP;
                PUSH -1; e:) *)
             if self#compile_option arg <> 2 then
               unsupported "option as an object %s" (expr_to_string arg);
             self#write_instruction1 PUSH (-1);
             self#write_instruction0 EQUALE;
             let null_addr = current_address + 2 in
             self#write_instruction1 IFNZ 0;
             self#write_instruction0 POP;
             let end_addr = current_address + 2 in
             self#write_instruction1 JUMP 0;
             self#write_address_at null_addr current_address;
             self#write_instruction0 POP;
             self#write_instruction0 POP;
             self#write_instruction1 PUSH (-1);
             self#write_address_at end_addr current_address
         | _ ->
             self#compile_interface_value arg;
             self#write_instruction0 POP
       else self#compile_object arg);
      self#write_instruction1 X_ICAST no

    (* `new S(args)`: the object is kept in the temporary [v] until the end of
       the statement. *)
    method private compile_new (v : variable) (ts : type_specifier) args
        (ctor : fundecl option) =
      let sno =
        match ts.ty with
        | Struct (_, no) -> no
        | t -> unsupported "new %s" (jaf_type_to_string t)
      in
      self#write_instruction0 PUSHLOCALPAGE;
      self#write_instruction1 PUSH (var_index v);
      self#write_instruction0 REF;
      self#write_instruction0 DELETE;
      self#write_instruction0 PUSHLOCALPAGE;
      self#write_instruction1 PUSH (var_index v);
      (match ctor with
      | Some f ->
          self#compile_arguments ~plain_cast_var:true args f.params;
          self#write_instruction2 NEW sno (fun_index f)
      | None -> self#write_instruction2 NEW sno (-1));
      self#write_instruction0 ASSIGN;
      self#note_allocated v;
      self#add_scope_var v;
      temporaries <- v :: temporaries

    (* The declared type of a variable, a member or an array element. *)
    method private lvalue_type (e : expression) =
      match e.node with
      | Ident (_, (LocalVariable v | GlobalVariable v))
      | Member (_, _, ClassVariable v) ->
          v.type_spec.ty
      | Subscript (obj, _) -> (
          match value_type obj.ty with Array t -> t | _ -> e.ty)
      | _ -> e.ty

    (* The index of a function of the HLL library `Array`. *)
    method private array_hll name =
      match Hashtbl.find ctx.libraries "Array" with
      | Some ({ index = Some lib_no; _ } as lib) -> (
          match Hashtbl.find lib.functions name with
          | Some (f :: _) -> (lib_no, fun_index f)
          | _ -> unsupported "Array.%s" name)
      | _ -> unsupported "library Array"

    method private array_type_code (t : jaf_type) =
      Ain.Type.int_of_data_type (Ain.version ctx.ain) (jaf_to_ain_type t)

    (* Emit the value of a variable, a member or an array element. *)
    method private compile_load (e : expression) (t : jaf_type) =
      match t with
      | Int | Bool | Float | LongInt | Enum _ | FuncType _ ->
          self#compile_slot e;
          self#write_instruction0 REF
      | Ref (Int | Bool | Float | LongInt | Enum _ | FuncType _) ->
          self#compile_slot e;
          self#write_instruction0 REFREF;
          self#write_instruction0 REF
      | String | Ref String ->
          self#compile_slot e;
          self#write_instruction0 REF;
          self#write_instruction0 A_REF
      | Struct _ | Ref (Struct _) | Array _ | Ref (Array _) ->
          self#compile_slot e;
          self#write_instruction0 REF
      | Delegate _ | Ref (Delegate _) ->
          self#compile_slot e;
          self#write_instruction0 REF;
          self#write_instruction0 A_REF
      | Wrap t -> (
          (* a reference to an element of an array *)
          self#compile_slot e;
          self#write_instruction0 REFREF;
          self#write_instruction0 REF;
          match t with
          | String -> self#write_instruction0 A_REF
          | Int | Bool | Float | LongInt | Enum _ | Struct _ | Ref (Struct _)
          | Array _ | Ref (Array _) ->
              ()
          | t -> unsupported "load of type wrap<%s>" (jaf_type_to_string t))
      | t -> unsupported "load of type %s" (jaf_type_to_string t)

    method private is_lvalue (e : expression) =
      match e.node with
      | Ident (_, (LocalVariable _ | GlobalVariable _))
      | Member (_, _, ClassVariable _)
      | Subscript _ | DummyRef _ | This ->
          true
      (* new S(args): the object is in a temporary *)
      | Call ({ node = DummyRef (_, { node = New _; _ }); _ }, _, _) -> true
      (* c ? a : b of two objects that are not copies yet (the branches of
         `c ? obj.P : b` are copies, see compile_object_ternary) *)
      | Ternary (_, con, alt) ->
          Option.is_none (self#object_property_ternary con)
          && self#is_lvalue con && self#is_lvalue alt
      | _ -> false

    (* `c ? obj.P : b`, P a property of an object type
       (Jaf.object_property_getter): the temporary of the value of P, the
       object and the getter. *)
    method private object_property_ternary (con : expression) =
      match con.node with
      | DummyRef (v, call) -> (
          match object_property_getter call with
          | Some (obj, g) -> Some (v, obj, g)
          | None -> None)
      | _ -> None

    (* The object [e] as a value of its own, for a parameter or a variable
       that holds an object by value: a copy of a variable (A_REF), or the
       temporary object itself. *)
    method private compile_object_copy (e : expression) =
      match e.node with
      | Ternary (test, con, alt)
        when Option.is_none (self#object_property_ternary con)
             && Bool.( <> ) (self#is_lvalue con) (self#is_lvalue alt) ->
          (* one branch is a variable or a temporary (copied with A_REF),
             the other a value of its own or NULL: each branch makes its
             value *)
          self#compile_ternary_branches test
            (fun () -> self#compile_object_copy con)
            (fun () -> self#compile_object_copy alt)
      | _ ->
          self#compile_object e;
          if self#is_lvalue e then self#write_instruction0 A_REF

    (* c ? a : b with the code of the branches written by [con] and [alt]:
       c; IFZ F; a; JUMP E; F: b; E:  or, with ternary_ifnz_style,
       c; IFNZ T; b; JUMP E; T: a; E: *)
    method private compile_ternary_branches (test : expression) con alt =
      self#compile_expression test;
      let first, second = if !ternary_ifnz_style then (alt, con) else (con, alt) in
      let else_addr = current_address + 2 in
      self#write_instruction1 (if !ternary_ifnz_style then IFNZ else IFZ) 0;
      first ();
      let end_addr = current_address + 2 in
      self#write_instruction1 JUMP 0;
      self#write_address_at else_addr current_address;
      second ();
      self#write_address_at end_addr current_address

    (* `c ? a : b` of objects, as the original compiler writes it:
       - a and b variables: the slot is chosen, then loaded
         (elkeditor::detail::CEmitter@DragMark::set)
         c; IFZ F; slot a; JUMP E; F: slot b; E: REF
       - a a variable (elkeditor::detail::CEmitterProperty@SetEnable)
         c; IFZ F; slot a; JUMP M; F: b; JUMP E; M: REF; E:
       - a the value of a property of an object type
         (PlayerDetailCardList@InitCardParts): the getter is called after b,
         and the value of each branch is a copy
         c; IFZ F; obj; PUSH 0; JUMP M; F: b; A_REF; JUMP E;
         M: getter; A_REF; E:
       - otherwise c; IFZ F; a; JUMP E; F: b; E: *)
    method private compile_object_ternary (test : expression)
        (con : expression) (alt : expression) =
      let simple (e : expression) =
        match e.node with
        | Ident (_, (LocalVariable v | GlobalVariable v)) -> (
            (not (Poly.equal v.kind CastVar))
            && match v.type_spec.ty with Wrap _ -> false | _ -> true)
        | Member (_, _, ClassVariable _) -> true
        | _ -> false
      in
      let jump_here addr = self#write_address_at addr current_address in
      match self#object_property_ternary con with
      | Some (_, _, _) when !ternary_ifnz_style ->
          self#compile_ternary_branches test
            (fun () ->
              self#compile_object con;
              self#write_instruction0 A_REF)
            (fun () -> self#compile_object_copy alt)
      | Some (v, obj, g) ->
          let g = self#getter_twin g in
          self#compile_expression test;
          let else_addr = current_address + 2 in
          self#write_instruction1 IFZ 0;
          self#compile_object obj;
          self#write_instruction1 PUSH 0;
          let getter_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          jump_here else_addr;
          self#compile_object_copy alt;
          let end_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          jump_here getter_addr;
          (match self#virtual_slot g with
          | Some slot ->
              self#note_twin_slot (self#twin_virtual_slot g);
              self#compile_push_vmethod slot
          | None ->
              self#write_instruction0 POP;
              self#write_instruction1 PUSH (fun_index g));
          self#write_instruction1 CALLMETHOD 0;
          self#compile_stack_local_assign v;
          self#note_allocated v;
          if not (List.mem temporaries v ~equal:phys_equal) then (
            self#add_scope_var v;
            temporaries <- v :: temporaries);
          self#write_instruction0 A_REF;
          jump_here end_addr
      | None when !ternary_ifnz_style ->
          self#compile_ternary_branches test
            (fun () -> self#compile_object con)
            (fun () -> self#compile_object alt)
      | None when simple con ->
          self#compile_expression test;
          let else_addr = current_address + 2 in
          self#write_instruction1 IFZ 0;
          self#compile_slot con;
          if simple alt then (
            let end_addr = current_address + 2 in
            self#write_instruction1 JUMP 0;
            jump_here else_addr;
            self#compile_slot alt;
            jump_here end_addr;
            self#write_instruction0 REF)
          else
            let load_addr = current_address + 2 in
            self#write_instruction1 JUMP 0;
            jump_here else_addr;
            self#compile_object alt;
            let end_addr = current_address + 2 in
            self#write_instruction1 JUMP 0;
            jump_here load_addr;
            self#write_instruction0 REF;
            jump_here end_addr
      | None ->
          self#compile_ternary_branches test
            (fun () -> self#compile_object con)
            (fun () -> self#compile_object alt)

    (* Emit a delegate value. *)
    method private compile_delegate_value (e : expression) =
      match e.node with
      | Null -> self#write_instruction0 DG_NEW
      | Lambda f ->
          self#compile_this_or_null;
          self#write_instruction1 PUSH (fun_index f);
          self#write_instruction0 DG_NEW_FROM_METHOD
      | Member (obj, _, ClassMethod f) ->
          self#compile_object obj;
          self#write_instruction1 PUSH (fun_index f);
          self#write_instruction0 DG_NEW_FROM_METHOD
      | FuncAddr (_, Some f) ->
          self#write_instruction1 PUSH (-1);
          self#write_instruction1 PUSH (fun_index f);
          self#write_instruction0 DG_NEW_FROM_METHOD
      (* `&f` converted to the delegate type (an initializer, an argument):
         the same code as `&f` *)
      | Cast (_, ({ node = FuncAddr (_, Some _); _ } as inner)) ->
          self#compile_delegate_value inner
      (* the name of a function converted to the delegate type
         (`DG_Event fn = name;`): name; PUSH -1; SWAP; DG_STR_TO_METHOD t;
         DG_NEW_FROM_METHOD *)
      | Cast (Delegate (Some (_, no)), inner)
        when match value_type inner.ty with String -> true | _ -> false ->
          self#compile_expression inner;
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 SWAP;
          self#write_instruction1 DG_STR_TO_METHOD no;
          self#write_instruction0 DG_NEW_FROM_METHOD
      (* c ? obj.Method : dg, like `c ? obj.Prop : value` (sealtool::detail::
         CCamera@0): c; IFZ L; obj; PUSH 0; JUMP M; L: dg; JUMP E;
         M: POP; PUSH f; DG_NEW_FROM_METHOD; E: *)
      | Ternary (test, { node = Member (obj, _, ClassMethod f); _ }, alt) ->
          self#compile_expression test;
          let ifz_addr = current_address + 2 in
          self#write_instruction1 IFZ 0;
          self#compile_object obj;
          self#write_instruction1 PUSH 0;
          let m_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at ifz_addr current_address;
          self#compile_delegate_value alt;
          let e_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at m_addr current_address;
          self#write_instruction0 POP;
          self#write_instruction1 PUSH (fun_index f);
          self#write_instruction0 DG_NEW_FROM_METHOD;
          self#write_address_at e_addr current_address
      | _ when self#is_lvalue e ->
          self#compile_object e;
          self#write_instruction0 A_REF
      | Call _ -> self#compile_expression e
      | _ -> unsupported "delegate value %s" (expr_to_string e)

    (* Emit (object, function) for a parameter of an HLL function that takes a
       function. *)
    method private compile_hll_func_value (e : expression) =
      match e.node with
      | Lambda f ->
          self#compile_this_or_null;
          self#write_instruction1 PUSH (fun_index f)
      | Member (obj, _, ClassMethod f) ->
          self#compile_object obj;
          self#write_instruction1 PUSH (fun_index f)
      | FuncAddr (_, Some f) ->
          self#write_instruction1 PUSH (-1);
          self#write_instruction1 PUSH (fun_index f)
      | _ -> unsupported "function value %s" (expr_to_string e)

    method compile_argument ?(plain_cast_var = false) (arg : expression option)
        (param : variable) =
      match arg with
      | None -> unsupported "omitted argument"
      | Some arg -> (
          match (param.type_spec.ty, arg.node) with
          | Ref (Struct _), Ident (_, LocalVariable v)
            when plain_cast_var && Poly.equal v.kind CastVar
                 && match v.type_spec.ty with Struct _ -> true | _ -> false ->
              (* a variable declared by a cast, passed to a constructor or
                 to a generic method: the object slot alone (`PUSH x; REF`;
                 elsewhere `REFREF; POP`) *)
              self#compile_slot arg;
              self#write_instruction0 REF
          | _ -> (
          match param.type_spec.ty with
          | Ref (Int | Bool | Float | LongInt | Enum _ | FuncType _) | Wrap _ ->
              (* (page, slot) *)
              self#compile_fat_ref arg
          | IFace (_, ino) | Ref (IFace (_, ino)) ->
              self#compile_interface_value ~target:ino arg
          | Ref (String | Struct _ | Array _ | Delegate _) ->
              self#compile_object arg
          | Int | Bool | Float | LongInt | Enum _ | String ->
              self#compile_expression arg
          | Struct _ | Array _ ->
              (* by value: a copy of a variable, or the temporary object *)
              self#compile_object_copy arg
          | Delegate _ -> self#compile_delegate_value arg
          | HLLFunc | HLLFunc2 -> self#compile_hll_func_value arg
          | t -> unsupported "argument of type %s" (jaf_type_to_string t)))

    method private compile_arguments ?plain_cast_var args
        (params : variable list) =
      match
        List.iter2 args params ~f:(self#compile_argument ?plain_cast_var)
      with
      | Ok () -> ()
      | Unequal_lengths -> unsupported "argument count"

    (* The number of stack slots of the arguments of [f]. *)
    method private nr_arg_slots (f : fundecl) =
      List.sum
        (module Int)
        f.params
        ~f:(fun p -> if is_two_slot p.type_spec.ty then 2 else 1)

    (* A method can have two versions with the same name and parameters: one
       for a const receiver and one for a non-const receiver. This is the one
       that a call uses. *)
    method private getter_twin (f : fundecl) =
      if Option.is_none f.class_name then f
      else
        let same_signature (g : fundecl) =
          List.length f.params = List.length g.params
          && List.for_all2_exn f.params g.params ~f:(fun p q ->
              jaf_type_equal p.type_spec.ty q.type_spec.ty)
        in
        match
          List.filter (find_functions ctx (mangled_name f)) ~f:same_signature
        with
        | [ first; second ] -> if !const_receiver then second else first
        | _ -> f

    (* .PUSHVMETHOD of alice-tools: with (object, vtable offset) on the stack,
       replace the offset with the function in slot [offset + slot] of the
       virtual method table of the object. *)
    (* The other version (const / non-const receiver) of the method [f]. *)
    method private twin_of (f : fundecl) =
      if Option.is_none f.class_name then None
      else
        let same_signature (g : fundecl) =
          List.length f.params = List.length g.params
          && List.for_all2_exn f.params g.params ~f:(fun p q ->
              jaf_type_equal p.type_spec.ty q.type_spec.ty)
        in
        match
          List.filter (find_functions ctx (mangled_name f)) ~f:same_signature
        with
        | [ first; second ] ->
            Some (if phys_equal first f then second else first)
        | _ -> None

    (* Record the slot of the other version of the method, for the virtual
       call that is written next (see Verify12.twin_alternatives). *)
    method private note_twin_slot (alt : int option) =
      Option.iter alt ~f:(fun alt ->
          (* DUP_U2; PUSH 0; REF; SWAP; then PUSH slot *)
          Hashtbl.set Verify12.twin_alternatives ~key:(current_address + 12)
            ~data:alt)

    method private twin_interface_slot iname (f : fundecl) =
      Option.bind (self#twin_of f) ~f:(fun t ->
          match self#interface_slot iname t with
          | slot -> Some slot
          | exception _ -> None)

    method private twin_virtual_slot (f : fundecl) =
      Option.bind (self#twin_of f) ~f:self#virtual_slot

    method private compile_push_vmethod slot =
      self#write_instruction0 DUP_U2;
      self#write_instruction1 PUSH 0;
      self#write_instruction0 REF;
      self#write_instruction0 SWAP;
      self#write_instruction1 PUSH slot;
      self#write_instruction0 ADD;
      self#write_instruction0 REF

    (* The slot of the method [f] in the table of the interface [iname]. *)
    method private interface_slot iname (f : fundecl) =
      match Hashtbl.find ctx.structs iname with
      | None -> unsupported "unknown interface %s" iname
      | Some s -> (
          match
            List.findi s.method_order ~f:(fun _ m ->
                phys_equal m f
                || String.equal m.name f.name
                   && m.overload_no = f.overload_no
                   && List.length m.params = List.length f.params)
          with
          | Some (i, _) -> i
          | None -> unsupported "method %s is not in interface %s" f.name iname)

    (* Emit an interface value: (object, vtable offset). [target] is the
       interface that an object of a class is converted to. *)
    method private compile_interface_value ?target (e : expression) =
      let declared =
        match e.node with
        | Ident (_, (LocalVariable v | GlobalVariable v))
        | Member (_, _, ClassVariable v) ->
            Some v.type_spec.ty
        | DummyRef (v, _) -> Some v.type_spec.ty
        | _ -> None
      in
      match (e.node, declared, value_type e.ty, target) with
      | _
        when match self#spine_null_cond e with
             | Some h -> not (self#is_hole h)
             | None -> false ->
          (* an option: the interface value, or NULL *)
          if self#compile_option e <> 2 then
            unsupported "option as an interface value %s" (expr_to_string e);
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 EQUALE;
          let have_addr = current_address + 2 in
          self#write_instruction1 IFZ 0;
          self#write_instruction0 POP;
          self#write_instruction0 POP;
          self#write_instruction1 PUSH (-1);
          self#write_instruction1 PUSH 0;
          self#write_address_at have_addr current_address
      | _
        when Option.is_none (self#spine_null_cond e)
             && match self#member_null_cond e with
                | Some h -> not (self#is_hole h)
                | None -> false ->
          (* x?...m, m a member variable that is an interface: the value,
             or NULL (`IFNZ n; JUMP e; n: POP; POP; PUSH -1; PUSH 0; e:`,
             activity::detail::CActivityWrap@GetUserComponent) *)
          if self#compile_option e <> 2 then
            unsupported "option as an interface value %s" (expr_to_string e);
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 EQUALE;
          let null_addr = current_address + 2 in
          self#write_instruction1 IFNZ 0;
          let end_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at null_addr current_address;
          self#write_instruction0 POP;
          self#write_instruction0 POP;
          self#write_instruction1 PUSH (-1);
          self#write_instruction1 PUSH 0;
          self#write_address_at end_addr current_address
      | Cast (((IFace _ | Struct _) as t), arg), _, _, _ ->
          (* T(e): the interface value, or NULL *)
          self#compile_cast_option t arg;
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 EQUALE;
          let null_addr = current_address + 2 in
          self#write_instruction1 IFNZ 0;
          let end_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at null_addr current_address;
          self#write_instruction0 POP;
          self#write_instruction0 POP;
          self#write_instruction1 PUSH (-1);
          self#write_instruction1 PUSH 0;
          self#write_address_at end_addr current_address
      | Unary (NullCond, _), _, _, _ when self#is_hole e -> (
          (* (page, slot) of the variable, or the value, is on the stack *)
          match null_hole with
          | Some (_, true) -> self#write_instruction0 REFREF
          | _ -> ())
      | Null, _, _, _ ->
          self#write_instruction1 PUSH (-1);
          self#write_instruction1 PUSH 0
      | DummyRef (v, call), Some (IFace _ | Ref (IFace _)), _, _ ->
          self#compile_dummy_ref v call
      | _, Some (IFace _ | Ref (IFace _)), _, _ ->
          self#compile_slot e;
          self#write_instruction0 REFREF
      | _, Some (Wrap (IFace _)), _, _ ->
          (* a foreach variable: (page, slot) of the element, then the
             element: `slot; REFREF; REFREF` *)
          self#compile_slot e;
          self#write_instruction0 REFREF;
          self#write_instruction0 REFREF
      | Subscript (obj, _), _, _, _
        when match value_type obj.ty with
             | Array t -> ( match value_type t with IFace _ -> true | _ -> false)
             | _ -> false ->
          (* an element of an array of interfaces: `a; 2i; REFREF` *)
          self#compile_slot e;
          self#write_instruction0 REFREF
      | ( Ternary
            ( test,
              {
                node =
                  DummyRef
                    ( v,
                      {
                        node =
                          Call
                            ( { node = Member (obj, _, ClassMethod g); _ },
                              [],
                              MethodCall _ );
                        _;
                      } );
                _;
              },
              alt ),
          _,
          _,
          _ )
        when VariableAlloc.is_then_property g obj ->
          (* c ? obj.Prop : b, the getter after the code of b:
             c; IFZ F; obj; PUSH 0; JUMP M; F: b; JUMP E; M: getter; E: *)
          let g = self#getter_twin g in
          self#compile_expression test;
          let ifz_addr = current_address + 2 in
          self#write_instruction1 IFZ 0;
          self#compile_object obj;
          self#write_instruction1 PUSH 0;
          let m_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at ifz_addr current_address;
          self#compile_interface_value ?target alt;
          let e_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at m_addr current_address;
          (match self#virtual_slot g with
          | Some slot ->
              self#note_twin_slot (self#twin_virtual_slot g);
              self#compile_push_vmethod slot
          | None ->
              self#write_instruction0 POP;
              self#write_instruction1 PUSH (fun_index g));
          self#write_instruction1 CALLMETHOD 0;
          self#keep_in_temporary v;
          self#write_address_at e_addr current_address
      | Ternary (test, con, alt), _, _, _ when !ternary_ifnz_style ->
          (* c ? a : b: c; IFNZ T; b; JUMP E; T: a; E: *)
          self#compile_expression test;
          let ifnz_addr = current_address + 2 in
          self#write_instruction1 IFNZ 0;
          self#compile_interface_value ?target alt;
          let jump_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at ifnz_addr current_address;
          self#compile_interface_value ?target con;
          self#write_address_at jump_addr current_address
      | Ternary (test, con, alt), _, _, _ ->
          (* c ? a : b: c; IFZ F; a; JUMP E; F: b; E: *)
          self#compile_expression test;
          let ifz_addr = current_address + 2 in
          self#write_instruction1 IFZ 0;
          self#compile_interface_value ?target con;
          let jump_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at ifz_addr current_address;
          self#compile_interface_value ?target alt;
          self#write_address_at jump_addr current_address
      | Call _, _, IFace _, _ -> self#compile_expression e
      | _, _, Struct (_, cno), Some ino ->
          (* an object of a class that implements the interface *)
          self#compile_object e;
          self#write_instruction1 PUSH (self#interface_offset cno ino)
      | _ -> unsupported "interface value %s" (expr_to_string e)

    method private hll_type_param (lib : library) (obj : expression option) =
      match (lib.hll_name, obj) with
      | "Array", Some obj -> (
          match value_type obj.ty with
          | Array t ->
              Ain.Type.int_of_data_type (Ain.version ctx.ain)
                (jaf_to_ain_type t)
          | _ -> unsupported "Array HLL call on a non-array")
      | _ -> -1

    (* ------------------------------------------------------------------
       `x?.m` and `a ?? b`

       `x?` makes an optional value: the value, then a flag (0, or -1 if
       there is no value; the value is then -1 in each of its slots).
       - `x?.M(args)...`: the null check of x and the calls that follow are
         compiled together; the value is the result of the calls.
       - `x?` alone: the value is x as (object, vtable offset).
       `opt ?? d` takes the value or d. In `opt.Prop ?? d`, the getter of the
       property is called on the value when there is one.
       An option that is used as an object is the object or NULL. *)

    (* The `x?` at the start of the receiver chain of [e]. *)
    method private spine_null_cond (e : expression) : expression option =
      match e.node with
      | Unary (NullCond, _) -> Some e
      | DummyRef (_, e') -> self#spine_null_cond e'
      | Call ({ node = Member (obj, _, ClassMethod _); _ }, _, MethodCall _) ->
          self#spine_null_cond_receiver obj
      (* a method of the Array, String, Int or Float library: the receiver
         is the first argument *)
      | Call (_, Some obj :: _, HLLCall (lib, _))
        when List.mem [ "Array"; "String"; "Int"; "Float" ] lib.hll_name
               ~equal:String.equal ->
          self#spine_null_cond_receiver obj
      | _ -> None

    (* The receiver of a call in the chain can be a member variable of the
       value: `x?.m.F()`. *)
    method private spine_null_cond_receiver (e : expression) =
      match e.node with
      | Member (obj, _, ClassVariable _) -> self#spine_null_cond_receiver obj
      | Subscript (obj, _) when chain_subscripts ->
          self#spine_null_cond_receiver obj
      | _ -> self#spine_null_cond e

    (* `x?...m` for a member variable m: the `x?` of the receiver chain of
       the object. spine_null_cond does not go through member variables, so
       that `x?.m` stays a plain member access everywhere else. *)
    method private member_null_cond (e : expression) : expression option =
      match e.node with
      | Member (obj, _, ClassVariable _) -> self#spine_null_cond obj
      | _ -> None

    method private is_hole (e : expression) =
      match null_hole with Some (h, _) -> phys_equal h e | None -> false

    method private is_simple_lvalue (e : expression) =
      match e.node with
      | Ident (_, (LocalVariable _ | GlobalVariable _))
      | Member (_, _, ClassVariable _)
      | Subscript _ ->
          true
      | _ -> false

    (* The number of stack slots of a value of type [t]. *)
    method private value_slots (t : jaf_type) =
      match t with
      | Void -> 0
      | IFace _ | Ref (IFace _) | Ref (Int | Bool | Float | LongInt | Enum _)
        ->
          2
      | _ -> 1

    (* The type of the value of the option expression [e]. *)
    method private option_value_type (e : expression) : jaf_type =
      let rec strip : jaf_type -> jaf_type = function
        | Option t | Wrap t -> strip t
        | t -> t
      in
      match e.node with
      | DummyRef (v, _) -> strip v.type_spec.ty
      | Unary (NullCond, x) -> (
          match x.node with
          | DummyRef (v, _) -> strip v.type_spec.ty
          | _ -> strip (self#lvalue_type x))
      | Call (_, _, MethodCall f) -> strip f.return.ty
      | _ -> strip e.ty

    (* The number of slots of the value of the option [e]. *)
    method private option_slots (e : expression) =
      match e.node with
      | Unary (NullCond, _) -> 2
      | _ -> self#value_slots (self#option_value_type e)

    (* Emit the option value of [e]: the value, then the flag. Returns the
       number of slots of the value. With [receiver], an object is left as
       (object, 0), to call a method on it.

       Each `x?` in the receiver chain of [e] is a test that leaves the chain
       when x is NULL; the result of the chain is tested too when it is an
       object. The exits are written after the chain, the last test first:
         PUSH 0; JUMP e1; exit1: POP..; PUSH -1..; e1: JUMP e2; exit2: ...; e2: *)
    method private compile_option ?(receiver = false) (e : expression) : int =
      let hole =
        match self#spine_null_cond e with
        | Some h -> h
        | None -> (
            match self#member_null_cond e with
            | Some h -> h
            | None -> unsupported "option %s" (expr_to_string e))
      in
      (* (location of the address of the IFNZ, slots to drop), last first *)
      let exits = ref [] in
      let test ?dup ~pops () =
        Option.iter dup ~f:self#write_instruction0;
        self#write_instruction1 PUSH (-1);
        self#write_instruction0 EQUALE;
        exits := (current_address + 2, pops) :: !exits;
        self#write_instruction1 IFNZ 0
      in
      let is_iface_value (h : expression) =
        match value_type (self#option_value_type h) with
        | IFace _ -> true
        | _ -> false
      in
      (* Emit x of the hole `x?` and its test. Returns true if (page, slot) of
         x is left on the stack, false if the value of x is. *)
      let rec guard (h : expression) : bool =
        let x = match h.node with Unary (NullCond, x) -> x | _ -> assert false in
        match x.node with
        | Cast (((Struct _ | IFace _) as t), arg) ->
            (* (object, vtable offset, flag) *)
            self#compile_cast_option t arg;
            test ~pops:2 ();
            false
        | _ when self#is_simple_lvalue x ->
            self#compile_slot x;
            (match self#lvalue_type x with
            | Wrap _ -> self#write_instruction0 REFREF
            | _ -> ());
            self#write_instruction0 DUP2;
            self#write_instruction0 REF;
            test ~pops:2 ();
            true
        | _ ->
            (match self#spine_null_cond x with
            | Some inner ->
                (* x is a chain on another `y?` *)
                let mode = guard inner in
                let saved = null_hole in
                null_hole <- Some (inner, mode);
                if is_iface_value h then self#compile_interface_value x
                else self#compile_object x;
                null_hole <- saved
            | None ->
                if is_iface_value h then self#compile_interface_value x
                else self#compile_object x);
            if is_iface_value h then test ~dup:DUP_U2 ~pops:2 ()
            else test ~dup:DUP ~pops:1 ();
            false
      in
      let slot_mode = guard hole in
      let x = match hole.node with Unary (NullCond, x) -> x | _ -> assert false in
      let cast =
        match x.node with Cast ((Struct _ | IFace _), _) -> true | _ -> false
      in
      let slots =
        if phys_equal hole e then (
          (* x? : the value is (object, vtable offset) *)
          if slot_mode then
            if is_iface_value hole then self#write_instruction0 REFREF
            else (
              self#write_instruction0 REF;
              self#write_instruction1 PUSH 0)
          else if not (is_iface_value hole || cast) then
            self#write_instruction1 PUSH 0;
          2)
        else if
          Option.is_none (self#spine_null_cond e)
          && Option.is_some (self#member_null_cond e)
        then (
          (* x?...m, m a member variable: the object is tested again after
             the chain. A number is (object, member) and tested with
             DUP_U2; an object is read and tested with DUP. *)
          (* T(e)?.m with T a class: (object, vtable offset) is on the
             stack; the member is of the object *)
          if cast && is_iface_value hole then
            unsupported "option chain on a cast %s" (expr_to_string x);
          if cast then self#write_instruction0 POP;
          let v =
            match e.node with
            | Member (_, _, ClassVariable v) -> v
            | _ -> assert false
          in
          let saved = null_hole in
          null_hole <- Some (hole, slot_mode);
          self#compile_slot e;
          null_hole <- saved;
          match value_type v.type_spec.ty with
          | Int | Bool | Float | LongInt | Enum _ ->
              test ~dup:DUP_U2 ~pops:2 ();
              2
          | Struct _ | Array _ when receiver ->
              (* the receiver of a call: (object, 0), not tested *)
              self#write_instruction0 REF;
              self#write_instruction1 PUSH 0;
              2
          | Struct _ | Array _ | String ->
              self#write_instruction0 REF;
              test ~dup:DUP ~pops:1 ();
              1
          | IFace _ ->
              (* an interface: (object, member) tested on the object, then
                 the value (object, vtable offset) *)
              self#write_instruction0 DUP2;
              self#write_instruction0 REF;
              test ~pops:2 ();
              self#write_instruction0 REFREF;
              2
          | _ -> unsupported "option member %s" (expr_to_string e))
        else (
          (* T(e)?.M() with T a class: drop the vtable offset, the method is
             called on the object. A virtual M is called through the offset
             that X_ICAST left (`DUP_U2; PUSH 0; REF; SWAP; PUSH slot; ADD;
             REF`), as on a variable declared by a cast. *)
          let vtable_offset =
            cast
            && (not (is_iface_value hole))
            &&
            let rec first_call (c : expression) =
              match c.node with
              | Call ({ node = Member (obj, _, ClassMethod _); _ }, _, MethodCall f)
                ->
                  if phys_equal obj hole then Some f else first_call obj
              | DummyRef (_, c') -> first_call c'
              | Member (obj, _, ClassVariable _) -> first_call obj
              | _ -> None
            in
            match first_call e with
            | Some f -> Option.is_some (self#virtual_slot f)
            | None -> false
          in
          if cast && (not (is_iface_value hole)) && not vtable_offset then
            self#write_instruction0 POP;
          let saved = null_hole and saved_offset = hole_vtable_offset in
          null_hole <- Some (hole, slot_mode);
          hole_vtable_offset <- vtable_offset;
          (* a call that returns a reference to a number (Array.At on an
             array of int): (page, slot) of the element, tested with DUP_U2
             as the original does; the value is read after the chain
             (取得有利属性１: `q?.AdvantageElements.At(0) ?? -1`) *)
          let ref_number =
            match e.node with
            | DummyRef (v, _) -> (
                match v.type_spec.ty with
                | Ref (Int | Bool | Float | LongInt | Enum _) -> true
                | _ -> false)
            | _ -> false
          in
          if ref_number then self#compile_fat_ref e
          else self#compile_expression e;
          null_hole <- saved;
          hole_vtable_offset <- saved_offset;
          match (e.node, self#option_value_type e) with
          | DummyRef _, _ when ref_number ->
              test ~dup:DUP_U2 ~pops:2 ();
              2
          | DummyRef _, Ref (Struct _ | Array _ | String) when receiver ->
              self#write_instruction1 PUSH 0;
              2
          | DummyRef _, Ref (Struct _ | Array _ | String) ->
              (* an object: no value if it is NULL *)
              test ~dup:DUP ~pops:1 ();
              1
          | DummyRef _, (IFace _ | Ref (IFace _)) when not receiver ->
              test ~dup:DUP_U2 ~pops:2 ();
              2
          | _, t -> self#value_slots t)
      in
      List.iteri !exits ~f:(fun i (loc, pops) ->
          if i = 0 then self#write_instruction1 PUSH 0;
          let end_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at loc current_address;
          for _ = 1 to pops do
            self#write_instruction0 POP
          done;
          for _ = 1 to slots + 1 do
            self#write_instruction1 PUSH (-1)
          done;
          self#write_address_at end_addr current_address);
      slots

    (* An option that is used as an object: the object, or NULL. *)
    method private compile_option_object (e : expression) =
      match e.node with
      | DummyRef
          ( v,
            {
              node =
                Call ({ node = Member (obj, _, ClassMethod _); _ }, [], MethodCall f);
              _;
            } )
        when String.is_suffix f.name ~suffix:"::get"
             && (match v.type_spec.ty with
                | Ref (Struct _ | Array _) -> true
                | _ -> false)
             && (match obj.node with
                | Unary
                    (NullCond, { node = Ident (_, (LocalVariable _ | GlobalVariable _)); _ })
                  ->
                    not (self#is_hole obj)
                | _ -> false) ->
          (* x?.P, x a variable, P a property that returns an object: the
             getter is called after the test, on (object, 0), as in
             `x?.P ?? NULL` (on a call result `f()?.P` or a member
             `this.m?.P`, it is in the chain: elkeditor::detail::
             CEmitterProperty@0, `this.m_emitterData?.MoveBezier`):
             `IFNZ null; POP; PUSH getter; CALLMETHOD 0; <temporary>; JUMP
             end; null: POP; POP; PUSH -1; end:`
             (stageeditor::detail::CStageEditor@OnSelectedStage) *)
          let slots = self#compile_option ~receiver:true obj in
          let t = self#option_value_type obj in
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 EQUALE;
          let null_addr = current_address + 2 in
          self#write_instruction1 IFNZ 0;
          self#compile_option_method t slots (self#getter_twin f);
          self#write_instruction1 CALLMETHOD 0;
          self#compile_stack_local_assign v;
          self#note_allocated v;
          self#add_scope_var v;
          temporaries <- v :: temporaries;
          let end_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at null_addr current_address;
          for _ = 1 to slots do
            self#write_instruction0 POP
          done;
          self#write_instruction1 PUSH (-1);
          self#write_address_at end_addr current_address
      | _ ->
      if self#option_slots e <> 1 then
        unsupported "option as an object %s" (expr_to_string e);
      if self#compile_option e <> 1 then
        unsupported "option as an object %s" (expr_to_string e);
      self#write_instruction1 PUSH (-1);
      self#write_instruction0 EQUALE;
      let have_addr = current_address + 2 in
      self#write_instruction1 IFZ 0;
      self#write_instruction0 POP;
      self#write_instruction1 PUSH (-1);
      self#write_address_at have_addr current_address

    (* Pushes the method [f] for a call on the value of an option: an
       interface value (object, vtable offset), an object with a 0 above it
       ([slots] = 2), or an object. *)
    method private compile_option_method (t : jaf_type) slots (f : fundecl) =
      match (value_type t, slots) with
      | IFace (iname, _), _ ->
          self#note_twin_slot (self#twin_interface_slot iname f);
          self#compile_push_vmethod (self#interface_slot iname f)
      | _, 2 -> (
          (* (object, 0) *)
          match self#virtual_slot f with
          | Some slot ->
              self#note_twin_slot (self#twin_virtual_slot f);
              self#compile_push_vmethod slot
          | None ->
              self#write_instruction0 POP;
              self#write_instruction1 PUSH (fun_index f))
      | _, _ -> (
          match self#virtual_slot f with
          | Some slot ->
              self#write_instruction1 PUSH 0;
              self#note_twin_slot (self#twin_virtual_slot f);
              self#compile_push_vmethod slot
          | None -> self#write_instruction1 PUSH (fun_index f))

    (* The default d of `r ?? d` when r is a reference to a number: (page,
       slot) of d; a value is stored in its temporary first. *)
    method private compile_coalesce_default_ref (rhs : expression) =
      match rhs.node with
      | DummyRef (d, value) when is_scalar_value d.type_spec.ty ->
          self#compile_expression value;
          self#write_instruction0 PUSHLOCALPAGE;
          self#write_instruction0 SWAP;
          self#write_instruction1 PUSH (var_index d);
          self#write_instruction0 SWAP;
          self#write_instruction0
            (match d.type_spec.ty with Float -> F_ASSIGN | _ -> ASSIGN);
          self#write_instruction0 POP;
          self#write_instruction0 PUSHLOCALPAGE;
          self#write_instruction1 PUSH (var_index d)
      | _ when self#is_simple_lvalue rhs -> self#compile_slot rhs
      | _ -> unsupported "?? on a reference with %s" (expr_to_string rhs)

    (* [e] is an option: a chain with `x?`, or `a ?? b` with b an option *)
    method private is_option_expr (e : expression) =
      Option.is_some (self#spine_null_cond e)
      ||
      match e.node with
      | Binary (NullCoalesce, _, b) -> self#is_option_expr b
      | _ -> false

    (* Drop the value of an option that has none ([slots] slots). *)
    method private drop_option_value slots (t : jaf_type) =
      match (slots, t) with
      | 1, String -> self#write_instruction0 DELETE
      | _ ->
          for _ = 1 to slots do
            self#write_instruction0 POP
          done

    (* `a ?? b` with b an option is an option too: the value and the flag of
       a, or of b. Returns the number of slots of the value. *)
    method private compile_option_coalesce (a : expression) (b : expression) :
        int =
      let option_of (e : expression) =
        match e.node with
        | Binary (NullCoalesce, a', b') when self#is_option_expr b' ->
            self#compile_option_coalesce a' b'
        | _ -> self#compile_option e
      in
      let slots = option_of a in
      let t = self#option_value_type a in
      self#write_instruction1 PUSH (-1);
      self#write_instruction0 EQUALE;
      let have_addr = current_address + 2 in
      self#write_instruction1 IFZ 0;
      self#drop_option_value slots t;
      ignore (option_of b : int);
      let end_addr = current_address + 2 in
      self#write_instruction1 JUMP 0;
      self#write_address_at have_addr current_address;
      self#write_instruction1 PUSH 0;
      self#write_address_at end_addr current_address;
      slots

    (* a ?? b. With [as_object] (compile_object) a string is left as the
       reference, not copied. *)
    method private compile_null_coalesce ?(as_object = false) (lhs : expression)
        (rhs : expression) =
      let null_handle (e : expression) =
        match e.node with
        | Null | ConstInt -1 -> true
        | Unary (UMinus, { node = ConstInt 1; _ }) -> true
        | _ -> false
      in
      (* a variable or a member of this that holds an object *)
      let lvalue_object (e : expression) =
        let rec strip : jaf_type -> jaf_type = function
          | Ref t | Wrap t -> strip t
          | t -> t
        in
        (match e.node with
        | Ident (_, (LocalVariable _ | GlobalVariable _))
        | Member ({ node = This; _ }, _, ClassVariable _) ->
            true
        | _ -> false)
        && match strip (self#lvalue_type e) with
           | Struct _ | Array _ -> true
           | _ -> false
      in
      match lhs.node with
      (* T(e) ?? NULL: the interface value (object, vtable offset), or
         (-1, 0); with `?? -1` (an int) or a class T, the handle of the
         object: `X_ICAST T; PUSH -1; EQUALE; IFZ have; POP; POP; PUSH -1;
         PUSH 0; have: POP` (elkeditor::detail::CEmitterKey@0, printed
         `T(T(e) ?? -1).M()` by sys4dc) *)
      | Cast (((Struct _ | IFace _) as t), arg) when null_handle rhs ->
          self#compile_cast_option t arg;
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 EQUALE;
          let have_addr = current_address + 2 in
          self#write_instruction1 IFZ 0;
          self#write_instruction0 POP;
          self#write_instruction0 POP;
          self#write_instruction1 PUSH (-1);
          self#write_instruction1 PUSH 0;
          self#write_address_at have_addr current_address;
          (match (t, rhs.node) with
          | IFace _, Null -> ()
          | _ -> self#write_instruction0 POP)
      (* a ?? b, two variables that hold objects: the reference (page, slot)
         of a, tested on its value, else the one of b; then the object:
         `a; DUP2; REF; PUSH -1; EQUALE; IFZ have; POP; POP; b; have: REF`
         (modelviewer::detail::CMotionTextureAnimeData@GetTextureIndex) *)
      | _ when lvalue_object lhs && lvalue_object rhs ->
          let slot (e : expression) =
            self#compile_slot e;
            match self#lvalue_type e with
            | Wrap _ -> self#write_instruction0 REFREF
            | _ -> ()
          in
          slot lhs;
          self#write_instruction0 DUP2;
          self#write_instruction0 REF;
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 EQUALE;
          let have_addr = current_address + 2 in
          self#write_instruction1 IFZ 0;
          self#write_instruction0 POP;
          self#write_instruction0 POP;
          slot rhs;
          self#write_address_at have_addr current_address;
          self#write_instruction0 REF
      (* x?...m ?? d, m a member variable (see compile_option) *)
      | Member (_, _, ClassVariable v)
        when Option.is_none (self#spine_null_cond lhs)
             && Option.is_some (self#member_null_cond lhs) -> (
          let slots = self#compile_option lhs in
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 EQUALE;
          let have_addr = current_address + 2 in
          self#write_instruction1 IFZ 0;
          for _ = 1 to slots do
            self#write_instruction0 POP
          done;
          match value_type v.type_spec.ty with
          | Struct _ | Array _ ->
              self#compile_object rhs;
              self#write_address_at have_addr current_address
          | String ->
              (* the string, or d in its temporary; then a copy *)
              self#compile_object rhs;
              self#write_address_at have_addr current_address;
              if not as_object then self#write_instruction0 A_REF
          | IFace (_, ino) ->
              self#compile_interface_value ~target:ino rhs;
              self#write_address_at have_addr current_address
          | _ ->
              self#compile_coalesce_default_ref rhs;
              self#write_address_at have_addr current_address;
              self#write_instruction0 REF)
      (* (a ?? b) ?? d with b an option: the option of a ?? b, then d *)
      | Binary (NullCoalesce, a, b) when self#is_option_expr b ->
          let slots = self#compile_option_coalesce a b in
          let t = self#option_value_type a in
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 EQUALE;
          let have_addr = current_address + 2 in
          self#write_instruction1 IFZ 0;
          self#drop_option_value slots t;
          self#compile_expression rhs;
          self#write_address_at have_addr current_address
      (* (x?...m = v) ?? d, m a member variable that is a number: the value
         is assigned through the reference (object, member) *)
      | Assign
          ( EqAssign,
            ({ node = Member (_, _, ClassVariable m); _ } as target),
            value )
        when Option.is_none (self#spine_null_cond target)
             && Option.is_some (self#member_null_cond target)
             && match value_type m.type_spec.ty with
                | Int | Bool | Float | LongInt | Enum _ -> true
                | _ -> false ->
          let slots = self#compile_option target in
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 EQUALE;
          let null_addr = current_address + 2 in
          self#write_instruction1 IFNZ 0;
          self#compile_expression value;
          self#write_instruction0
            (match value_type m.type_spec.ty with Float -> F_ASSIGN | _ -> ASSIGN);
          let end_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at null_addr current_address;
          for _ = 1 to slots do
            self#write_instruction0 POP
          done;
          self#compile_expression rhs;
          self#write_address_at end_addr current_address
      | _ -> self#compile_null_coalesce_chain ~as_object lhs rhs

    method private compile_null_coalesce_chain ~as_object (lhs : expression)
        (rhs : expression) =
      match self#spine_null_cond lhs with
      | Some _ ->
          (* In `opt.Prop ?? d` the getter is called on the value. *)
          let getter (f : fundecl) args =
            List.is_empty args && String.is_suffix f.name ~suffix:"::get"
          in
          let opt, cont =
            match lhs.node with
            | Call
                ( { node = Member (obj, _, ClassMethod _); _ },
                  args,
                  MethodCall f )
              when getter f args ->
                (obj, Some (f, None))
            | DummyRef
                ( v,
                  {
                    node =
                      Call
                        ( { node = Member (obj, _, ClassMethod _); _ },
                          args,
                          MethodCall f );
                    _;
                  } )
              when getter f args ->
                (obj, Some (f, Some v))
            | _ -> (lhs, None)
          in
          let slots =
            self#compile_option ~receiver:(Option.is_some cont) opt
          in
          let t = self#option_value_type opt in
          let null_handle (e : expression) =
            match e.node with
            | Null | ConstInt -1 -> true
            | Unary (UMinus, { node = ConstInt 1; _ }) -> true
            | _ -> false
          in
          (match cont with
          | Some (f, Some v)
            when (match v.type_spec.ty with IFace _ -> true | _ -> false)
                 && null_handle rhs ->
              (* `x?.P ?? NULL`, P an interface: the getter first, the
                 default (-1, 0) after it, as the original compiler; with
                 `?? -1` the value is the handle of the object (the vtable
                 offset dropped) *)
              self#write_instruction1 PUSH (-1);
              self#write_instruction0 EQUALE;
              let null_addr = current_address + 2 in
              self#write_instruction1 IFNZ 0;
              let f = self#getter_twin f in
              self#compile_option_method t slots f;
              self#write_instruction1 CALLMETHOD 0;
              self#compile_stack_local_assign2 v;
              self#note_allocated v;
              self#add_scope_var v;
              temporaries <- v :: temporaries;
              let end_addr = current_address + 2 in
              self#write_instruction1 JUMP 0;
              self#write_address_at null_addr current_address;
              for _ = 1 to slots do
                self#write_instruction0 POP
              done;
              self#write_instruction1 PUSH (-1);
              self#write_instruction1 PUSH 0;
              self#write_address_at end_addr current_address;
              (match rhs.node with
              | Null -> ()
              | _ -> self#write_instruction0 POP)
          | _ -> (
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 EQUALE;
          let have_addr = current_address + 2 in
          self#write_instruction1 IFZ 0;
          (match (slots, t) with
          | 1, String -> self#write_instruction0 DELETE
          | _ ->
              for _ = 1 to slots do
                self#write_instruction0 POP
              done);
          let ref_number =
            Option.is_none cont
            && match t with
               | Ref (Int | Bool | Float | LongInt | Enum _) -> true
               | _ -> false
          in
          if ref_number then (
            (* x?...At(i) ?? d, a reference to a number: d in its temporary,
               then the value of either reference *)
            self#compile_coalesce_default_ref rhs;
            self#write_address_at have_addr current_address;
            self#write_instruction0 REF)
          else self#compile_expression rhs;
          (match cont with
          | None when ref_number -> ()
          | None -> self#write_address_at have_addr current_address
          | Some (f, dummy) ->
              let end_addr = current_address + 2 in
              self#write_instruction1 JUMP 0;
              self#write_address_at have_addr current_address;
              let f = self#getter_twin f in
              self#compile_option_method t slots f;
              self#write_instruction1 CALLMETHOD 0;
              (match dummy with
              | Some v ->
                  if is_two_slot v.type_spec.ty then
                    self#compile_stack_local_assign2 v
                  else self#compile_stack_local_assign v;
                  self#note_allocated v;
                  self#add_scope_var v;
                  temporaries <- v :: temporaries;
                  (match v.type_spec.ty with
                  | Ref String -> self#write_instruction0 A_REF
                  | Ref (Int | Bool | Float | LongInt | Enum _) ->
                      self#write_instruction0 REF
                  | _ -> ())
              | None -> ());
              self#write_address_at end_addr current_address)))
      | None -> (
          (* a reference that can be NULL *)
          match lhs.node with
          (* E::Parse(x) ?? d: the call returns (value, flag) *)
          | Call (_, _, (FunctionCall f | MethodCall f))
            when match f.return.ty with
                 | Option (Int | Bool | Float | LongInt | Enum _) -> true
                 | _ -> false ->
              self#compile_expression lhs;
              self#write_instruction1 PUSH (-1);
              self#write_instruction0 EQUALE;
              let have_addr = current_address + 2 in
              self#write_instruction1 IFZ 0;
              self#write_instruction0 POP;
              self#compile_expression rhs;
              self#write_address_at have_addr current_address
          (* (opt.P = v) ?? d: the setter is called on the value of the
             option; without a value the result is d. *)
          | Assign
              ( EqAssign,
                {
                  node =
                    ( Call
                        ( { node = Member (obj, _, ClassMethod acc); _ },
                          [],
                          MethodCall _ )
                    | Member (obj, _, ClassMethod acc) );
                  _;
                },
                value )
            when (String.is_suffix acc.name ~suffix:"::get"
                 || String.is_suffix acc.name ~suffix:"::set")
                 && Option.is_some (self#spine_null_cond_receiver obj) ->
              let setter =
                match self#property_accessor acc "::set" with
                | Some f -> f
                | None -> unsupported "property without a setter: %s" acc.name
              in
              let param =
                match setter.params with
                | [ p ] -> p
                | _ -> unsupported "setter parameters"
              in
              let slots = self#compile_option ~receiver:true obj in
              let t = self#option_value_type obj in
              self#write_instruction1 PUSH (-1);
              self#write_instruction0 EQUALE;
              let null_addr = current_address + 2 in
              self#write_instruction1 IFNZ 0;
              self#compile_option_method t slots setter;
              (match param.type_spec.ty with
              | Struct _ | Array _ | Ref (Struct _ | Array _) ->
                  self#compile_object_copy value
              | _ -> self#compile_argument (Some value) param);
              self#write_instruction0 DUP_X2;
              (match param.type_spec.ty with
              | String -> self#write_instruction0 A_REF
              | _ -> ());
              self#write_instruction1 CALLMETHOD 1;
              let end_addr = current_address + 2 in
              self#write_instruction1 JUMP 0;
              self#write_address_at null_addr current_address;
              for _ = 1 to slots do
                self#write_instruction0 POP
              done;
              (match param.type_spec.ty with
              | Struct _ | Array _ | Ref (Struct _ | Array _) ->
                  (* a copy, like the value passed to the setter *)
                  self#compile_object_copy rhs
              | _ -> self#compile_expression rhs);
              self#write_address_at end_addr current_address
          (* (x?.P op= v) ?? d, the value of x an interface and P a number:
             the option; IFNZ null; DUP2; the setter from the table; DUP_X2;
             POP; SWAP; the getter from the table; CALLMETHOD 0; v; op;
             DUP_X2; CALLMETHOD 1; JUMP end; null: POP; POP; d; end:
             (debug::detail::CDebugSelectFile@KeyPressEvent) *)
          | Assign
              ( (( PlusAssign | MinusAssign | TimesAssign | DivideAssign
                 | ModuloAssign | OrAssign | XorAssign | AndAssign
                 | LShiftAssign | RShiftAssign ) as op),
                {
                  node =
                    ( Call
                        ( { node = Member (obj, _, ClassMethod acc); _ },
                          [],
                          MethodCall _ )
                    | Member (obj, _, ClassMethod acc) );
                  _;
                },
                value )
            when (String.is_suffix acc.name ~suffix:"::get"
                 || String.is_suffix acc.name ~suffix:"::set")
                 && Option.is_some (self#spine_null_cond_receiver obj)
                 && match value_type (self#option_value_type obj) with
                    | IFace _ -> true
                    | _ -> false ->
              let iname =
                match value_type (self#option_value_type obj) with
                | IFace (n, _) -> n
                | _ -> assert false
              in
              let setter =
                match self#property_accessor acc "::set" with
                | Some f -> f
                | None -> unsupported "property without a setter: %s" acc.name
              in
              let getter =
                match self#property_accessor acc "::get" with
                | Some f -> self#getter_twin f
                | None -> unsupported "property without a getter: %s" acc.name
              in
              let pty =
                match setter.params with
                | [ p ] -> p.type_spec.ty
                | _ -> unsupported "setter parameters"
              in
              let binop =
                match op with
                | PlusAssign -> Plus
                | MinusAssign -> Minus
                | TimesAssign -> Times
                | DivideAssign -> Divide
                | ModuloAssign -> Modulo
                | OrAssign -> BitOr
                | XorAssign -> BitXor
                | AndAssign -> BitAnd
                | LShiftAssign -> LShift
                | _ -> RShift
              in
              let instruction =
                match (arith_type pty, Opcodes.binary (arith_type pty) binop) with
                | (Int | Bool | Float | LongInt), Some i -> i
                (* a string: `+=` is S_ADD, the setter gets a copy
                   (activityeditor::detail::CAEInfoForm@Add:
                   `(this.Activity?.GetText("...")?.Text += text) ?? text`) *)
                | _ when (match pty with String -> true | _ -> false)
                         && Poly.equal op PlusAssign ->
                    S_ADD
                | _ -> unsupported "?? on %s" (expr_to_string lhs)
              in
              let slots = self#compile_option ~receiver:true obj in
              if slots <> 2 then unsupported "?? on %s" (expr_to_string lhs);
              self#write_instruction1 PUSH (-1);
              self#write_instruction0 EQUALE;
              let null_addr = current_address + 2 in
              self#write_instruction1 IFNZ 0;
              self#write_instruction0 DUP2;
              self#compile_push_vmethod (self#interface_slot iname setter);
              self#write_instruction0 DUP_X2;
              self#write_instruction0 POP;
              self#write_instruction0 SWAP;
              self#note_twin_slot (self#twin_interface_slot iname getter);
              self#compile_push_vmethod (self#interface_slot iname getter);
              self#write_instruction1 CALLMETHOD 0;
              self#compile_expression value;
              self#write_instruction0 instruction;
              self#write_instruction0 DUP_X2;
              (match pty with
              | String -> self#write_instruction0 A_REF
              | _ -> ());
              self#write_instruction1 CALLMETHOD 1;
              let end_addr = current_address + 2 in
              self#write_instruction1 JUMP 0;
              self#write_address_at null_addr current_address;
              self#write_instruction0 POP;
              self#write_instruction0 POP;
              self#compile_expression rhs;
              self#write_address_at end_addr current_address
          (* r ?? d for a reference to a number (`a.At(i) ?? d`): without a
             referent, the reference is to a temporary that holds d. *)
          | DummyRef (v, _)
            when match v.type_spec.ty with
                 | Ref (Int | Bool | Float | LongInt | Enum _) -> true
                 | _ -> false ->
              self#compile_fat_ref lhs;
              self#write_instruction0 DUP_U2;
              self#write_instruction1 PUSH (-1);
              self#write_instruction0 EQUALE;
              let have_addr = current_address + 2 in
              self#write_instruction1 IFZ 0;
              self#write_instruction0 POP;
              self#write_instruction0 POP;
              self#compile_coalesce_default_ref rhs;
              self#write_address_at have_addr current_address;
              self#write_instruction0 REF
          | DummyRef (v, _)
            when match v.type_spec.ty with
                 | Ref (String | Struct _ | Array _) -> true
                 | _ -> false ->
              self#compile_object lhs;
              self#write_instruction0 DUP;
              self#write_instruction1 PUSH (-1);
              self#write_instruction0 EQUALE;
              let have_addr = current_address + 2 in
              self#write_instruction1 IFZ 0;
              self#write_instruction0 POP;
              self#compile_object rhs;
              self#write_address_at have_addr current_address;
              (match v.type_spec.ty with
              | Ref String when not as_object -> self#write_instruction0 A_REF
              | _ -> ())
          (* e ?? d, e with a `x?` that is not the start of a receiver chain
             (an argument, an operand): the original tests x first and
             evaluates e only if x is not NULL, as `x === NULL ? d : e`:
             `x; PUSH -1; EQUALE; IFZ have; d; JUMP end; have: e; end:`
             (activityeditor::detail::CPropertyCore@Name,
             `F(this.Activity?.Handle, n) ?? ""`) *)
          | _ when Option.is_some (self#tested_variable lhs) ->
              let (hole : expression), (x : expression) =
                Option.value_exn (self#tested_variable lhs)
              in
              self#compile_slot x;
              (match value_type (self#lvalue_type x) with
              | IFace _ ->
                  self#write_instruction0 REFREF;
                  self#write_instruction0 POP
              | _ -> self#write_instruction0 REF);
              self#write_instruction1 PUSH (-1);
              self#write_instruction0 EQUALE;
              let have_addr = current_address + 2 in
              self#write_instruction1 IFZ 0;
              self#compile_expression rhs;
              let end_addr = current_address + 2 in
              self#write_instruction1 JUMP 0;
              self#write_address_at have_addr current_address;
              (* e with x in place of x? *)
              let saved = hole.node in
              hole.node <- x.node;
              Exn.protect
                ~f:(fun () -> self#compile_expression lhs)
                ~finally:(fun () -> hole.node <- saved);
              self#write_address_at end_addr current_address
          | _ -> unsupported "?? on %s" (expr_to_string lhs))

    (* The only `x?` of [e], if x is a variable that holds an object or an
       interface and e has a number or a string value: (x?, x). *)
    method private tested_variable (e : expression) :
        (expression * expression) option =
      let holes = ref [] in
      let visitor =
        object
          inherit ivisitor as super

          method! visit_expression e =
            match e.node with
            | Lambda _ -> ()
            | Unary (NullCond, _) ->
                holes := e :: !holes;
                super#visit_expression e
            | _ -> super#visit_expression e
        end
      in
      visitor#visit_expression e;
      match (!holes, value_type e.ty) with
      | ( [ ({ node = Unary (NullCond, x); _ } as hole) ],
          (Int | Bool | Float | LongInt | Enum _ | String) )
        when self#is_simple_lvalue x
             && match value_type (self#lvalue_type x) with
                | Struct _ | IFace _ -> true
                | _ -> false ->
          Some (hole, x)
      | _ -> None

    method compile_expression (expr : expression) =
      match expr.node with
      (* hand-written reference counting on a handle kept in an int *)
      | Call ({ node = Ident _; _ }, [ Some h ], BuiltinCall RefInc) ->
          (* __sp_inc(int(x.f())): the int keeps a reference of its own to the
             object the call returned (allowed by SYS4C_STRICT_HANDLES); the
             type check can wrap the cast in another int() *)
          let rec handle_object (e : expression) =
            match e.node with
            | Cast (Int, inner) -> (
                match value_type inner.ty with
                | Struct _ -> Some inner
                | _ -> handle_object inner)
            | _ -> None
          in
          (match handle_object h with
          | Some e -> self#compile_object e
          | None -> self#compile_expression h);
          self#write_instruction0 DUP;
          self#write_instruction0 SP_INC
      | Call ({ node = Ident _; _ }, [ Some h ], BuiltinCall RefRelease) ->
          self#compile_expression h;
          self#write_instruction0 DELETE
      | Call
          ( { node = Ident _; _ },
            [ Some cond; Some text; Some file; Some line ],
            BuiltinCall Assert ) ->
          (* the condition (its temporaries are released after it), the text
             of the statement, the file, the line; ASSERT. The original
             pushes literals only (S_PUSH, S_PUSH, PUSH). *)
          (match (text.node, file.node, line.node) with
          | ConstString _, ConstString _, ConstInt _ -> ()
          | _ -> unsupported "assert with a text, file or line that is not a literal");
          self#compile_expression cond;
          self#delete_temporaries;
          self#compile_expression text;
          self#compile_expression file;
          self#compile_expression line;
          self#write_instruction0 ASSERT
      | Binary (NullCoalesce, lhs, rhs) -> self#compile_null_coalesce lhs rhs
      | _
        when match self#spine_null_cond expr with
             | Some h -> not (self#is_hole h)
             | None -> false ->
          ignore (self#compile_option expr : int)
      | ConstInt i -> self#write_instruction1 PUSH i
      | ConstFloat f -> self#write_instruction1_float F_PUSH f
      | ConstChar s -> (
          match Sjis.char_code s with
          | Some c -> self#write_instruction1 PUSH c
          | None ->
              compile_error "Invalid character constant" (ASTExpression expr))
      | ConstString s -> self#write_instruction1 S_PUSH (self#add_string s)
      | Ident (_, (LocalVariable v | GlobalVariable v)) ->
          self#compile_load expr v.type_spec.ty
      | Member (_, _, ClassVariable v) -> self#compile_load expr v.type_spec.ty
      | Subscript (obj, index) -> (
          match value_type obj.ty with
          | Array t -> self#compile_load expr t
          | String ->
              (* s[i]: the string object, the index, C_REF. Only a string
                 in a variable/member/temporary: a string that a call
                 returns by value would be left without its DELETE. *)
              if not (self#is_lvalue obj) then
                unsupported "character of a string returned by value";
              self#compile_object obj;
              self#compile_expression index;
              self#write_instruction0 C_REF
          | _ -> unsupported "subscript of a non-array")
      | This -> self#write_instruction0 PUSHSTRUCTPAGE
      | Unary (UPlus, e) -> self#compile_expression e
      | Unary (UMinus, e) ->
          self#compile_expression e;
          self#write_instruction0 (Opcodes.negate (arith_type e.ty))
      | Unary (LogNot, e) ->
          self#compile_expression e;
          self#write_instruction0 NOT
      | Unary (BitNot, e) ->
          self#compile_expression e;
          self#write_instruction0 COMPL
      | Unary (((PreInc | PreDec) as op), e) -> (
          match Opcodes.incdec op (arith_type e.ty) with
          | Some instruction when is_scalar_value (self#lvalue_type e) ->
              self#compile_fat_ref e;
              self#write_instruction0 DUP2;
              self#write_instruction0 instruction;
              self#write_instruction0 REF
          | _ -> unsupported "increment of %s" (jaf_type_to_string e.ty))
      | Unary (((PostInc | PostDec) as op), e) -> (
          match Opcodes.incdec op (arith_type e.ty) with
          | Some instruction when is_scalar_value (self#lvalue_type e) ->
              self#compile_fat_ref e;
              self#write_instruction0 DUP2;
              self#write_instruction0 REF;
              self#write_instruction0 DUP_X2;
              self#write_instruction0 POP;
              self#write_instruction0 instruction
          | _ -> unsupported "increment of %s" (jaf_type_to_string e.ty))
      | DummyRef (v, call) -> (
          match v.type_spec.ty with
          | Ref String ->
              self#compile_dummy_ref v call;
              self#write_instruction0 A_REF
          | Ref (Int | Bool | Float | LongInt | Enum _) ->
              self#compile_dummy_ref v call;
              self#write_instruction0 REF
          | IFace _ | Ref (IFace _) -> self#compile_dummy_ref v call
          | _ -> self#compile_object expr)
      | Call (dg, args, DelegateCall f) ->
          let dg_no =
            match value_type dg.ty with
            | Delegate (Some (_, no)) -> no
            | t -> unsupported "call of %s" (jaf_type_to_string t)
          in
          self#compile_object dg;
          self#compile_arguments args f.params;
          self#write_instruction1 DG_CALLBEGIN dg_no;
          let loop_addr = current_address in
          self#write_instruction2 DG_CALL dg_no 0;
          let end_addr_loc = current_address - 4 in
          self#write_instruction1 JUMP loop_addr;
          self#write_address_at end_addr_loc current_address
      | Binary (((LogOr | LogAnd) as op), a, b) ->
          (* a || b:  a; IFNZ T; b; IFNZ T; PUSH 0; JUMP E; T: PUSH 1; E:
             a && b:  a; IFZ F; b; IFZ F; PUSH 1; JUMP E; F: PUSH 0; E: *)
          let branch, short, other =
            match op with LogOr -> (IFNZ, 1, 0) | _ -> (IFZ, 0, 1)
          in
          self#compile_expression a;
          let lhs_addr = current_address + 2 in
          self#write_instruction1 branch 0;
          self#compile_expression b;
          let rhs_addr = current_address + 2 in
          self#write_instruction1 branch 0;
          self#write_instruction1 PUSH other;
          let end_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at lhs_addr current_address;
          self#write_address_at rhs_addr current_address;
          self#write_instruction1 PUSH short;
          self#write_address_at end_addr current_address
      | Binary (((RefEqual | RefNEqual | Equal | NEqual) as op), a, { node = Null; _ })
        when match self#lvalue_type a with
             | Ref (Int | Bool | Float | LongInt | Enum _) ->
                 self#is_simple_lvalue a || self#is_option_ref a
             | _ -> false ->
          (* a reference to a scalar *)
          self#compile_fat_ref a;
          self#write_instruction1 PUSH (-1);
          self#write_instruction1 PUSH 0;
          self#write_instruction0
            (match op with RefEqual | Equal -> R_EQUALE | _ -> R_NOTE)
      | Binary (((RefEqual | RefNEqual | Equal | NEqual) as op), a, { node = Null; _ })
        when (match a.node with
             | Assign (EqAssign, { node = Ident (_, LocalVariable v); _ }, _) ->
                 Poly.equal v.kind CastVar
             | DummyRef (v, _) -> (
                 match v.type_spec.ty with IFace _ | Ref (IFace _) -> true | _ -> false)
             | _ -> false)
             || match value_type a.ty with IFace _ -> true | _ -> false ->
          (* the object of an interface value, or of `x = T(e)` *)
          (match a.node with
          | Assign _ -> self#compile_expression a
          | _ ->
              self#compile_interface_value a;
              self#write_instruction0 POP);
          self#write_instruction1 PUSH (-1);
          self#write_instruction0
            (match op with RefEqual | Equal -> EQUALE | _ -> NOTE)
      | Binary
          ( ((RefEqual | RefNEqual | Equal | NEqual) as op),
            { node = Cast ((Struct _ as t), arg); _ },
            { node = Null; _ } )
        when match value_type arg.ty with
             | Int | LongInt | Bool -> false
             | _ -> true ->
          (* `S(e) != NULL`, S a class, e an interface: the object that
             X_ICAST leaves, without the flag and the vtable offset
             (e; X_ICAST S; POP; POP; PUSH -1; NOTE); `== NULL` is
             `!(S(e) != NULL)` (`NOTE; NOT`), as for `(x = S(e)) == NULL`
             (stageeditor::detail::CElementData@0). Not for `S(n)` of an
             int handle. *)
          self#compile_cast_option t arg;
          self#write_instruction0 POP;
          self#write_instruction0 POP;
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 NOTE;
          if match op with RefEqual | Equal -> true | _ -> false then
            self#write_instruction0 NOT
      | Binary (((RefEqual | RefNEqual) as op), a, b)
        when (match value_type a.ty with IFace _ -> true | _ -> false)
             || match value_type b.ty with IFace _ -> true | _ -> false ->
          (* a === b with an interface value: the objects are compared
             (`slot; REFREF; POP`) *)
          let operand (e : expression) =
            match value_type e.ty with
            | IFace _ ->
                self#compile_interface_value e;
                self#write_instruction0 POP
            | _ -> self#compile_object e
          in
          operand a;
          operand b;
          self#write_instruction0
            (match op with RefEqual -> EQUALE | _ -> NOTE)
      | Binary (((RefEqual | RefNEqual) as op), a, b)
        when match (value_type a.ty, b.node) with
             | (Struct _ | Array _ | String | Delegate _), _ -> true
             (* a foreach variable over references: wrap<ref S> *)
             | Ref (Struct _ | Array _ | String | Delegate _), _ -> (
                 match a.ty with Wrap _ -> true | _ -> false)
             | NullType, _ -> true
             | _ -> false ->
          (* comparison of object references; NULL is -1 *)
          self#compile_object a;
          self#compile_object b;
          self#write_instruction0
            (match op with RefEqual -> EQUALE | _ -> NOTE)
      (* a == b on two objects: hand-written code compares the handles
         (object identity in the language is ===); also an object or an array
         with an int, the handle itself (RPPClean: `g_party != -1`,
         SceneBattle@OnClickParty: `this.<vtable> != -1`) *)
      | Binary (((Equal | NEqual) as op), a, b)
        when (let handle (e : expression) =
                match value_type e.ty with
                | Struct _ | Array _ -> true
                | _ -> false
              in
              let int (e : expression) =
                match value_type e.ty with
                | Int | LongInt | Bool | Enum _ -> true
                | _ -> false
              in
              (handle a && (handle b || int b)) || (int a && handle b)) ->
          let operand (e : expression) =
            match value_type e.ty with
            | Struct _ | Array _ -> self#compile_object e
            | _ -> self#compile_expression e
          in
          operand a;
          operand b;
          self#write_instruction0 (match op with Equal -> EQUALE | _ -> NOTE)
      | Binary
          ( op,
            ({ node = Cast (Float, inner); _ } as a),
            ({ ty = Float | Ref Float; _ } as b) )
        when Poly.equal a.loc inner.loc
             && (match arith_type inner.ty with
                | Int | Bool | LongInt -> true
                | _ -> false)
             && Option.is_some (Opcodes.binary Float op) ->
          (* int op float, with an implicit conversion of the left operand *)
          self#compile_expression inner;
          self#compile_expression b;
          self#write_instruction0 SWAP;
          self#write_instruction0 ITOF;
          self#write_instruction0 SWAP;
          self#write_instruction0 (Option.value_exn (Opcodes.binary Float op))
      | Binary (op, a, b) -> (
          self#compile_expression a;
          self#compile_expression b;
          match (Opcodes.binary (arith_type a.ty) op, arith_type a.ty, op) with
          | Some instruction, _, _ -> self#write_instruction0 instruction
          | None, String, Modulo -> (
              match Opcodes.string_format_type (arith_type b.ty) with
              | Some t -> self#write_instruction1 S_MOD t
              | None -> unsupported "string format operand")
          | None, _, _ ->
              unsupported "binary %s on %s" (binary_op_to_string op)
                (jaf_type_to_string a.ty))
      | Assign
          ( op,
            {
              node =
                ( Call
                    ( { node = Member (obj, _, ClassMethod acc); _ },
                      [],
                      MethodCall _ )
                | Member (obj, _, ClassMethod acc) );
              _;
            },
            rhs )
        when String.is_suffix acc.name ~suffix:"::get"
             || String.is_suffix acc.name ~suffix:"::set" ->
          self#compile_property_set op obj acc rhs
      | Assign
          ( EqAssign,
            ({ node = Ident (_, LocalVariable v); _ } as lhs),
            { node = Cast (t, arg); _ } )
        when Poly.equal v.kind CastVar ->
          (* x = T(e): declares x; the value is the object or NULL *)
          self#declare_var v;
          self#compile_cast_option t arg;
          self#write_instruction0 POP;
          self#write_instruction0 PUSHLOCALPAGE;
          self#write_instruction0 DUP_X2;
          self#write_instruction0 POP;
          self#write_instruction1 PUSH (var_index v);
          self#write_instruction0 DUP_X2;
          self#write_instruction0 POP;
          self#write_instruction0 R_ASSIGN;
          self#write_instruction0 POP;
          self#write_instruction0 DUP;
          self#write_instruction0 SP_INC;
          ignore lhs
      | Assign
          ( ((PlusAssign | MinusAssign) as op),
            {
              node =
                Member
                  ({ node = Unary (NullCond, x); _ }, _, ClassVariable member);
              _;
            },
            rhs )
        when match value_type member.type_spec.ty with
             | Delegate _ -> true
             | _ -> false ->
          (* x?.<Event> += f: nothing happens if x is NULL. A variable is
             tested as (page, slot): `slot; DUP2; REF; PUSH -1; EQUALE;
             IFNZ null; REF; PUSH member; ...; null: POP; POP; ...`
             (ScrollBase@SetScrollBar) *)
          let simple = self#is_simple_lvalue x in
          if simple then (
            self#compile_slot x;
            (match self#lvalue_type x with
            | Wrap _ -> self#write_instruction0 REFREF
            | _ -> ());
            self#write_instruction0 DUP2;
            self#write_instruction0 REF)
          else (
            self#compile_object x;
            self#write_instruction0 DUP);
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 EQUALE;
          let null_addr = current_address + 2 in
          self#write_instruction1 IFNZ 0;
          if simple then self#write_instruction0 REF;
          self#write_instruction1 PUSH (var_index member);
          self#write_instruction1 PUSH 0;
          let l1 = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at null_addr current_address;
          self#write_instruction0 POP;
          if simple then self#write_instruction0 POP;
          self#write_instruction1 PUSH (-1);
          self#write_instruction1 PUSH (-1);
          self#write_instruction1 PUSH (-1);
          self#write_address_at l1 current_address;
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 EQUALE;
          let none_addr = current_address + 2 in
          self#write_instruction1 IFNZ 0;
          self#write_instruction0 REF;
          self#compile_delegate_value rhs;
          self#write_instruction0
            (match op with PlusAssign -> DG_PLUSA | _ -> DG_MINUSA);
          self#write_instruction0 DELETE;
          let end_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at none_addr current_address;
          self#write_instruction0 POP;
          self#write_instruction0 POP;
          self#compile_delegate_value rhs;
          self#write_instruction0 DELETE;
          self#write_address_at end_addr current_address;
          Stdlib.raise Accessor_assigned
      | Assign (op, lhs, rhs)
        when match value_type (self#lvalue_type lhs) with
             | Delegate _ -> true
             | _ -> false ->
          let instruction =
            match op with
            | EqAssign -> DG_ASSIGN
            | PlusAssign -> DG_PLUSA
            | MinusAssign -> DG_MINUSA
            | _ -> unsupported "delegate assignment operator"
          in
          self#compile_slot lhs;
          self#write_instruction0 REF;
          if
            in_event_accessor
            &&
            match lhs.node with
            | Member ({ node = This; _ }, _, ClassVariable _) -> true
            | _ -> false
          then (
            (* this.<Event> += value; in a generated add/remove accessor. An
               accessor that forwards to another object's event
               (`this.m_panel.<E> += value`, BattleSkillSelector) is an
               ordinary assignment: value; A_REF; DG_PLUSA; DELETE *)
            self#compile_slot rhs;
            self#write_instruction0 REF;
            self#write_instruction0 instruction;
            self#write_instruction0 POP;
            Stdlib.raise Accessor_assigned)
          else (
            self#compile_delegate_value rhs;
            self#write_instruction0 instruction)
      | Assign (EqAssign, lhs, rhs)
        when match self#lvalue_type lhs with
             | IFace _ | Ref (IFace _) -> true
             | Wrap (IFace _) -> self#is_simple_lvalue lhs
             | _ -> false ->
          let ino =
            match self#lvalue_type lhs with
            | IFace (_, no) | Ref (IFace (_, no)) | Wrap (IFace (_, no)) -> no
            | _ -> -1
          in
          self#compile_slot lhs;
          (* a foreach variable: (page, slot) of the element *)
          (match self#lvalue_type lhs with
          | Wrap _ -> self#write_instruction0 REFREF
          | _ -> ());
          self#write_instruction0 DUP2;
          self#write_instruction0 REF;
          if in_auto_accessor then (
            self#write_instruction0 DELETE;
            self#compile_interface_value ~target:ino rhs)
          else (
            self#compile_interface_value ~target:ino rhs;
            self#write_instruction0 DUP_X2;
            self#write_instruction0 POP;
            self#write_instruction0 DUP_X2;
            self#write_instruction0 POP;
            self#write_instruction0 DELETE);
          self#write_instruction0 R_ASSIGN;
          self#write_instruction0 POP;
          self#write_instruction0 SP_INC;
          Stdlib.raise Accessor_assigned
      | Assign (EqAssign, lhs, rhs)
        when match self#lvalue_type lhs with
             | Struct _ | Ref (Struct _) | Wrap (Struct _) -> true
             | _ -> false ->
          self#compile_object lhs;
          if in_auto_accessor then (
            self#compile_object rhs;
            self#write_instruction0 SR_ASSIGN;
            self#write_instruction0 POP;
            Stdlib.raise Accessor_assigned)
          else (
            self#compile_object_copy rhs;
            self#write_instruction0 SR_ASSIGN)
      | Assign (EqAssign, lhs, rhs)
        when match self#lvalue_type lhs with
             | Array _ | Ref (Array _) -> true
             | _ -> false ->
          (* `ref array@T a` holds the page of the array, as a variable:
             slot; REF; value; [A_REF]; X_SET *)
          self#compile_slot lhs;
          self#write_instruction0 REF;
          if in_auto_accessor then (
            self#compile_object rhs;
            self#write_instruction0 X_SET;
            self#write_instruction0 POP;
            Stdlib.raise Accessor_assigned);
          self#compile_argument (Some rhs)
            {
              name = "";
              location = dummy_location;
              array_dim = [];
              is_const = false;
              is_private = false;
              kind = Parameter;
              type_spec =
                {
                  ty = value_type (self#lvalue_type lhs);
                  location = dummy_location;
                };
              initval = None;
              index = None;
            };
          self#write_instruction0 X_SET
      | Assign (CharAssign, { node = Subscript (obj, index); _ }, rhs) ->
          (* s[i] = c: the string object, the index, the character, C_ASSIGN
             (a string returned by value would be a discarded copy) *)
          if not (self#is_lvalue obj) then
            unsupported "character of a string returned by value";
          self#compile_object obj;
          self#compile_expression index;
          self#compile_expression rhs;
          self#write_instruction0 C_ASSIGN
      | Assign
          ( ((TimesAssign | DivideAssign) as op),
            lhs,
            ({ node = Cast (Int, inner); _ } as rhs) )
        when Poly.equal rhs.loc inner.loc
             && (match arith_type lhs.ty with Int -> true | _ -> false)
             && match arith_type inner.ty with Float -> true | _ -> false ->
          (* `x *= v` with x an int and v a float is computed in float,
             x = int(float(x) * v): (page, slot); v; DUP_X2; POP; SWAP; DUP_X2;
             SWAP; DUP_X2; REF; ITOF; SWAP; F_MUL; FTOI; ASSIGN
             (activityeditor::detail::CGridView@Draw; `x += v` is
             `v; FTOI; PLUSA`, GlobalGameTimer@OnUpdate) *)
          self#compile_fat_ref lhs;
          self#compile_expression inner;
          self#write_instruction0 DUP_X2;
          self#write_instruction0 POP;
          self#write_instruction0 SWAP;
          self#write_instruction0 DUP_X2;
          self#write_instruction0 SWAP;
          self#write_instruction0 DUP_X2;
          self#write_instruction0 REF;
          self#write_instruction0 ITOF;
          self#write_instruction0 SWAP;
          self#write_instruction0
            (match op with TimesAssign -> F_MUL | _ -> F_DIV);
          self#write_instruction0 FTOI;
          self#write_instruction0 ASSIGN
      | Assign (op, lhs, rhs) -> (
          match arith_type lhs.ty with
          | Int | Bool | Float | LongInt -> (
              self#compile_fat_ref lhs;
              self#compile_expression rhs;
              match Opcodes.assign op (arith_type lhs.ty) with
              | Some instruction -> self#write_instruction0 instruction
              | None -> unsupported "assignment operator")
          | String when in_auto_accessor ->
              (* this.<Prop> = value; without a copy of the value *)
              self#compile_slot lhs;
              self#write_instruction0 REF;
              self#compile_slot rhs;
              self#write_instruction0 REF;
              self#write_instruction0 S_ASSIGN;
              self#write_instruction0 POP;
              (* the caller pops nothing more *)
              Stdlib.raise Accessor_assigned
          | String -> (
              self#compile_slot lhs;
              (match self#lvalue_type lhs with
              | Wrap _ when self#is_simple_lvalue lhs ->
                  self#write_instruction0 REFREF
              | _ -> ());
              self#write_instruction0 REF;
              self#compile_expression rhs;
              match op with
              | EqAssign -> self#write_instruction0 S_ASSIGN
              | PlusAssign -> self#write_instruction0 S_PLUSA2
              | _ -> unsupported "string assignment operator")
          | t -> unsupported "assignment to %s" (jaf_type_to_string t))
      | Ternary (test, con, alt)
        when (let simple (e : expression) =
                match e.node with
                | Ident (_, (LocalVariable v | GlobalVariable v))
                | Member (_, _, ClassVariable v) -> (
                    match v.type_spec.ty with
                    | Int | Bool | Float | LongInt | Enum _ -> true
                    | _ -> false)
                | _ -> false
              in
              simple con && simple alt) ->
          (* c ? a : b with two variables: the slot is chosen, then loaded *)
          self#compile_expression test;
          let ifz_addr = current_address + 2 in
          self#write_instruction1 IFZ 0;
          self#compile_slot con;
          let jump_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at ifz_addr current_address;
          self#compile_slot alt;
          self#write_address_at jump_addr current_address;
          self#write_instruction0 REF
      | Ternary (test, con, alt)
        when (match con.node with
             | Ident (_, (LocalVariable v | GlobalVariable v))
             | Member (_, _, ClassVariable v) -> (
                 match v.type_spec.ty with
                 | Int | Bool | Float | LongInt | Enum _ -> true
                 | _ -> false)
             | _ -> false)
             && (match alt.node with
                | Ident (_, (LocalVariable _ | GlobalVariable _))
                | Member (_, _, ClassVariable _) ->
                    false
                | _ -> true)
             && is_scalar_value alt.ty ->
          (* c ? variable : value
             c; IFZ L; slot; JUMP M; L: value; JUMP E; M: REF; E: *)
          self#compile_expression test;
          let ifz_addr = current_address + 2 in
          self#write_instruction1 IFZ 0;
          self#compile_slot con;
          let m_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at ifz_addr current_address;
          self#compile_expression alt;
          let e_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at m_addr current_address;
          self#write_instruction0 REF;
          self#write_address_at e_addr current_address
      | Ternary
          ( test,
            {
              node =
                Call
                  ({ node = Member (obj, _, ClassMethod g); _ }, [], MethodCall _);
              _;
            },
            alt )
        when String.is_suffix g.name ~suffix:"::get"
             && (is_scalar_value g.return.ty
                || match value_type g.return.ty with String -> true | _ -> false)
             && (match obj.node with
                | This | Ident _ | Member (_, _, ClassVariable _) -> true
                | _ -> false)
             && (match value_type obj.ty with IFace _ -> false | _ -> true) ->
          (* c ? obj.Prop : value, also when the value is another property
             (BattlePlayer@Hp::get: m_side == 0 ? g_party.Hp : g_enemy.Hp) and
             for a string property (BattleLog@TargetName::get)
             c; IFZ L; obj; PUSH 0; JUMP M; L: value; JUMP E; M: getter; E: *)
          let g = self#getter_twin g in
          self#compile_expression test;
          let ifz_addr = current_address + 2 in
          self#write_instruction1 IFZ 0;
          self#compile_object obj;
          self#write_instruction1 PUSH 0;
          let m_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at ifz_addr current_address;
          self#compile_expression alt;
          let e_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at m_addr current_address;
          (match self#virtual_slot g with
          | Some slot ->
              self#note_twin_slot (self#twin_virtual_slot g);
              self#compile_push_vmethod slot
          | None ->
              self#write_instruction0 POP;
              self#write_instruction1 PUSH (fun_index g));
          self#write_instruction1 CALLMETHOD 0;
          self#write_address_at e_addr current_address
      | Ternary (test, con, alt)
        when match value_type expr.ty with
             | Struct _ | Array _ -> true
             | _ -> false ->
          self#compile_object_ternary test con alt
      | Ternary (test, con, alt) ->
          self#compile_ternary_branches test
            (fun () -> self#compile_expression con)
            (fun () -> self#compile_expression alt)
      | Cast (IFace _, _) -> self#compile_interface_value expr
      | Cast (Struct _, _) -> self#compile_object expr
      (* int(new S(args)): the int owns the new object (no temporary) *)
      | Cast
          ( Int,
            { node = Call ({ node = New ts; _ }, args, MethodCall f); _ } ) ->
          let sno =
            match ts.ty with
            | Struct (_, no) -> no
            | t -> unsupported "new %s" (jaf_type_to_string t)
          in
          self#compile_arguments args f.params;
          self#write_instruction2 NEW sno (fun_index f)
      | Cast (Int, { node = New ts; _ }) ->
          let sno =
            match ts.ty with
            | Struct (_, no) -> no
            | t -> unsupported "new %s" (jaf_type_to_string t)
          in
          self#write_instruction2 NEW sno (-1)
      | Cast (Int, e)
        when match value_type e.ty with Struct _ -> true | _ -> false ->
          (* the handle of an object. The object that a call returned is kept
             in a temporary and released with it, so the int does not own it
             (hand-written code often keeps the call's reference in the int).
             SYS4C_STRICT_HANDLES (normalization of hand-written functions)
             refuses this, to keep such functions as they are. *)
          (match e.node with
          | DummyRef _ | Call _
            when Option.is_some (Stdlib.Sys.getenv_opt "SYS4C_STRICT_HANDLES") ->
              unsupported "int() of an object that a call returned: %s"
                (expr_to_string e)
          | _ -> ());
          self#compile_object e
      | Cast (Int, e)
        when match value_type e.ty with Array _ -> true | _ -> false ->
          (* the handle of an array, as of an object (フラグ确認: an array
             that a method returns compared with a number) *)
          (match e.node with
          | DummyRef _ | Call _
            when Option.is_some (Stdlib.Sys.getenv_opt "SYS4C_STRICT_HANDLES") ->
              unsupported "int() of an array that a call returned: %s"
                (expr_to_string e)
          | _ -> ());
          self#compile_object e
      | Cast (Int, e)
        when match value_type e.ty with String -> true | _ -> false ->
          (* the handle of a string *)
          self#compile_expression e
      | Cast (dst_t, e) -> (
          self#compile_expression e;
          match (arith_type e.ty, arith_type dst_t) with
          | (Int | Bool | LongInt), (Int | Bool | LongInt) -> ()
          | Float, Float | String, String -> ()
          | (Int | Bool | LongInt), Float -> self#write_instruction0 ITOF
          | Float, (Int | LongInt) -> self#write_instruction0 FTOI
          | s, d ->
              unsupported "cast from %s to %s" (jaf_type_to_string s)
                (jaf_type_to_string d))
      | Call (_, args, FunctionCall f) ->
          self#compile_arguments args f.params;
          self#write_instruction1 CALLFUNC (fun_index f)
      | Call ({ node = DummyRef (v, { node = New ts; _ }); _ }, args, MethodCall f)
        ->
          self#compile_new v ts args (Some f)
      | Call ({ node = Member (obj, _, _); _ }, args, MethodCall f) ->
          let f = self#getter_twin f in
          self#compile_method_receiver obj f;
          (* an instance of a generic method: `M<T>` *)
          let generic =
            String.is_suffix f.name ~suffix:">"
            && not (String.is_prefix f.name ~prefix:"<")
          in
          self#compile_arguments ~plain_cast_var:generic args f.params;
          self#write_instruction1 CALLMETHOD (self#nr_arg_slots f)
      | Call (_, args, HLLCall (lib, f)) ->
          let self_arg =
            match (lib.hll_name, args) with
            | "Array", Some obj :: _ -> Some obj
            | _ -> None
          in
          (* the generic parameter is the type of the elements *)
          let elem =
            match self_arg with
            | Some obj -> (
                match value_type obj.ty with Array t -> Some t | _ -> None)
            | None -> None
          in
          let rec subst (t : jaf_type) : jaf_type =
            match (t, elem) with
            | HLLParam, Some e -> e
            | Ref t', _ -> (
                match subst t' with Ref _ as r -> r | r -> Ref r)
            | Array t', _ -> Array (subst t')
            | Wrap t', _ -> Wrap (subst t')
            | Option t', _ -> Option (subst t')
            | t, _ -> t
          in
          let params =
            List.map f.params ~f:(fun p ->
                let ty = subst p.type_spec.ty in
                { p with type_spec = { p.type_spec with ty } })
          in
          (* The name of a function, for a delegate: converted with the type
             of the delegate. *)
          let dg_type =
            match args with
            | Some { ty; _ } :: _ -> (
                match value_type ty with
                | Delegate (Some (_, no)) -> Some no
                | _ -> None)
            | _ -> None
          in
          (match
             List.iter2 args params ~f:(fun arg param ->
                 match (arg, param.type_spec.ty, dg_type) with
                 | Some a, (HLLFunc | HLLFunc2), Some no
                   when match value_type a.ty with String -> true | _ -> false
                   ->
                     self#compile_expression a;
                     self#write_instruction1 PUSH (-1);
                     self#write_instruction0 SWAP;
                     self#write_instruction1 DG_STR_TO_METHOD no
                 | _ -> self#compile_argument arg param)
           with
          | Ok () -> ()
          | Unequal_lengths -> unsupported "argument count");
          self#write_instruction3 CALLHLL
            (Option.value_exn lib.index)
            (fun_index f)
            (self#hll_type_param lib self_arg)
      | _ -> unsupported "expression %s" (expr_to_string expr)

    (* Emit the receiver of a call of the method [f] on [obj], then the
       function: its number, or the entry of the virtual method table. *)
    method private compile_method_receiver (obj : expression) (f : fundecl) =
      let obj_type =
        match obj.node with
        | Unary (NullCond, _) -> value_type (self#option_value_type obj)
        | _ -> value_type obj.ty
      in
      match (obj_type, obj.node) with
      | Struct _, Unary (NullCond, _) when hole_vtable_offset && self#is_hole obj
        -> (
          (* `T(e)?.M()`: (object, vtable offset) of the cast is on the
             stack *)
          hole_vtable_offset <- false;
          match self#virtual_slot f with
          | Some slot ->
              self#note_twin_slot (self#twin_virtual_slot f);
              self#compile_push_vmethod slot
          | None ->
              self#write_instruction0 POP;
              self#write_instruction1 PUSH (fun_index f))
      | Struct _, Ident (_, LocalVariable v) when Poly.equal v.kind CastVar -> (
          (* (object, vtable offset) of a variable declared by a cast *)
          self#compile_slot obj;
          self#write_instruction0 REFREF;
          match self#virtual_slot f with
          | Some slot ->
              self#note_twin_slot (self#twin_virtual_slot f);
              self#compile_push_vmethod slot
          | None ->
              self#write_instruction0 POP;
              self#write_instruction1 PUSH (fun_index f))
      | IFace (iname, _), _ ->
          (* (object, vtable offset), then the function from the table *)
          self#compile_interface_value obj;
          self#note_twin_slot (self#twin_interface_slot iname f);
          self#compile_push_vmethod (self#interface_slot iname f)
      | _, _ -> (
          self#compile_object obj;
          match self#virtual_slot f with
          | Some slot ->
              self#write_instruction1 PUSH 0;
              self#note_twin_slot (self#twin_virtual_slot f);
              self#compile_push_vmethod slot
          | None -> self#write_instruction1 PUSH (fun_index f))

    method private virtual_slot (f : fundecl) =
      Option.bind f.class_name ~f:(fun cname ->
          Hashtbl.find (vtable_slots ctx.ain cname) (fun_index f))

    (* The accessor [suffix] ("::get" or "::set") of the property of the
       accessor [acc]. *)
    method private property_accessor (acc : fundecl) suffix =
      let prop = String.drop_suffix acc.name 5 in
      match acc.class_name with
      | None -> None
      | Some cname ->
          List.hd
            (find_functions ctx (method_mangled_name cname (prop ^ suffix)))

    (* `obj.Prop op= rhs`. The value stays on the stack. *)
    method private compile_property_set op (obj : expression) (acc : fundecl)
        (rhs : expression) =
      let setter =
        match self#property_accessor acc "::set" with
        | Some f -> f
        | None -> unsupported "property without a setter: %s" acc.name
      in
      let param =
        match setter.params with
        | [ p ] -> p
        | _ -> unsupported "setter with %d parameters" (List.length setter.params)
      in
      let pty = param.type_spec.ty in
      let call () =
        self#write_instruction0 DUP_X2;
        (match pty with
        | String -> self#write_instruction0 A_REF
        | Int | Bool | Float | LongInt | Enum _ -> ()
        | Struct _ | Array _ | Ref (Struct _ | Array _) -> ()
        | Delegate _ | Ref (Delegate _) -> ()
        | t -> unsupported "property of type %s" (jaf_type_to_string t));
        self#write_instruction1 CALLMETHOD 1
      in
      match op with
      | EqAssign -> (
          self#compile_method_receiver obj setter;
          match pty with
          | Struct _ | Array _ | Ref (Struct _ | Array _) ->
              (* the setter gets a copy of the object *)
              self#compile_object_copy rhs;
              call ()
          | Bool -> (
              match rhs.node with
              | Cast
                  ( Bool,
                    ({
                       node =
                         ( Ident (_, (LocalVariable v | GlobalVariable v))
                         | Member (_, _, ClassVariable v) );
                       _;
                     } as inner) )
                when Poly.equal rhs.loc inner.loc
                     && match v.type_spec.ty with Int -> true | _ -> false ->
                  (* an int variable converted to the bool parameter of the
                     setter: `v; ITOB` (the lambda of
                     elkeditor::detail::CElkActionLog@RegisterRestoreEmitterIntParamAction;
                     constants and comparisons are passed as they are) *)
                  self#compile_expression inner;
                  self#write_instruction0 ITOB;
                  call ()
              | _ ->
                  self#compile_argument (Some rhs) param;
                  call ())
          | Delegate _ | Ref (Delegate _) ->
              (* a copy of the delegate: value; A_REF; DUP_X2; CALLMETHOD 1
                 (the statement deletes the copy) *)
              self#compile_delegate_value rhs;
              call ()
          | _ ->
              self#compile_argument (Some rhs) param;
              call ())
      | _ -> (
          let getter =
            match self#property_accessor acc "::get" with
            | Some f -> self#getter_twin f
            | None -> unsupported "property without a getter: %s" acc.name
          in
          let binop =
            match op with
            | PlusAssign -> Plus
            | MinusAssign -> Minus
            | TimesAssign -> Times
            | DivideAssign -> Divide
            | ModuloAssign -> Modulo
            | OrAssign -> BitOr
            | XorAssign -> BitXor
            | AndAssign -> BitAnd
            | LShiftAssign -> LShift
            | RShiftAssign -> RShift
            | _ -> unsupported "property assignment operator"
          in
          match
            ( value_type obj.ty,
              self#virtual_slot setter,
              Opcodes.binary (arith_type pty) binop )
          with
          | IFace (iname, _), _, Some instruction ->
              (* (obj, offset); DUP2; setter from the table; DUP_X2; POP;
                 SWAP; getter from the table; CALLMETHOD 0; rhs; op ->
                 setter call *)
              self#compile_interface_value obj;
              self#write_instruction0 DUP2;
              self#compile_push_vmethod (self#interface_slot iname setter);
              self#write_instruction0 DUP_X2;
              self#write_instruction0 POP;
              self#write_instruction0 SWAP;
              self#note_twin_slot (self#twin_interface_slot iname getter);
              self#compile_push_vmethod (self#interface_slot iname getter);
              self#write_instruction1 CALLMETHOD 0;
              self#compile_expression rhs;
              self#write_instruction0 instruction;
              call ()
          | IFace _, _, _ | _, Some _, _ ->
              unsupported "compound assignment to a virtual property"
          | _, None, None -> unsupported "property assignment operator"
          | _, None, Some instruction ->
              (* obj; setter; obj.getter(); rhs; op; -> setter call *)
              self#compile_object obj;
              self#write_instruction1 PUSH 0;
              self#write_instruction0 DUP2;
              self#write_instruction0 POP;
              self#write_instruction1 PUSH (fun_index setter);
              self#write_instruction0 DUP_X2;
              self#write_instruction0 POP;
              self#write_instruction0 SWAP;
              self#write_instruction0 POP;
              self#write_instruction1 PUSH (fun_index getter);
              self#write_instruction1 CALLMETHOD 0;
              self#compile_expression rhs;
              self#write_instruction0 instruction;
              call ())

    method private compile_expr_and_pop (expr : expression) =
      match expr.node with
      | Unary (((PreInc | PreDec) as op), e)
        when is_scalar_value (self#lvalue_type e) -> (
          match Opcodes.incdec op (arith_type e.ty) with
          | Some instruction ->
              self#compile_fat_ref e;
              self#write_instruction0 DUP2;
              self#write_instruction0 instruction;
              self#write_instruction0 POP;
              self#write_instruction0 POP
          | None -> unsupported "increment")
      (* `++a, ++b` (the increment of a for loop): each one as a statement *)
      | Seq (a, b) ->
          self#compile_expr_and_pop a;
          self#compile_expr_and_pop b
      | _ -> self#compile_expr_and_pop' expr

    method private compile_expr_and_pop' (expr : expression) =
      match (expr.node, self#spine_null_cond expr) with
      (* `__sp_inc(h);` alone: SP_INC without DUP *)
      | Call ({ node = Ident _; _ }, [ Some h ], BuiltinCall RefInc), _ ->
          self#compile_expression h;
          self#write_instruction0 SP_INC
      | Binary (NullCoalesce, _, _), _ | _, None ->
          self#compile_expr_and_pop'' expr
      | _, Some _ ->
          (* the flag, then the value *)
          let slots = self#compile_option expr in
          self#write_instruction0 POP;
          (match (slots, self#option_value_type expr) with
          | 1, String -> self#write_instruction0 DELETE
          | _ ->
              for _ = 1 to slots do
                self#write_instruction0 POP
              done)

    method private compile_expr_and_pop'' (expr : expression) =
      let is_property_set =
        match expr.node with
        | Assign
            ( _,
              {
                node =
                  ( Call
                      ( { node = Member (_, _, ClassMethod acc); _ },
                        [],
                        MethodCall _ )
                  | Member (_, _, ClassMethod acc) );
                _;
              },
              _ ) ->
            String.is_suffix acc.name ~suffix:"::get"
            || String.is_suffix acc.name ~suffix:"::set"
        | _ -> false
      in
      match self#compile_expression expr with
      | exception Accessor_assigned -> ()
      | () ->
          ignore is_property_set;
          self#pop_value expr

    method private pop_value (expr : expression) =
      match arith_type expr.ty with
      | _
        when match expr.node with
             | DummyRef (v, _) -> (
                 match v.type_spec.ty with
                 | Ref (Struct _ | Array _ | String) -> true
                 | _ -> false)
             | _ -> false ->
          (* a reference that a temporary holds *)
          self#write_instruction0 POP
      | _
        when match expr.node with
             | Assign (_, lhs, _) -> (
                 match value_type (self#lvalue_type lhs) with
                 | Delegate _ -> true
                 | _ -> false)
             | _ -> false ->
          self#write_instruction0 DELETE
      | Void -> ()
      | Int | Bool | Float | LongInt -> self#write_instruction0 POP
      | String | Delegate _ | Array _ -> self#write_instruction0 DELETE
      | _
        when match expr.node with
             | Assign (_, lhs, _) -> (
                 match value_type (self#lvalue_type lhs) with
                 | Delegate _ -> true
                 | _ -> false)
             | _ -> false ->
          self#write_instruction0 DELETE
      | Struct _ -> (
          match expr.node with
          | Assign _ -> self#write_instruction0 DELETE
          (* (opt.P = v) ?? v: a copy either way (compile_null_coalesce) *)
          | Binary (NullCoalesce, { node = Assign _; _ }, _) ->
              self#write_instruction0 DELETE
          | _ -> self#write_instruction0 POP)
      | IFace _ ->
          self#write_instruction0 POP;
          self#write_instruction0 POP
      | t -> unsupported "discarding a value of type %s" (jaf_type_to_string t)

    method private compile_variable_declaration (decl : variable) =
      self#declare_var decl;
      self#add_scope_var decl;
      if decl.is_const then ()
      else
        match decl.type_spec.ty with
        | (Int | Bool | LongInt | Float | Enum _) as ty ->
            self#write_instruction0 PUSHLOCALPAGE;
            self#write_instruction1 PUSH (var_index decl);
            (match decl.initval with
            | Some e -> self#compile_expression e
            | None -> (
                match ty with
                | Float -> self#write_instruction1_float F_PUSH 0.0
                | _ -> self#write_instruction1 PUSH 0));
            self#write_instruction0
              (match ty with Float -> F_ASSIGN | _ -> ASSIGN);
            self#delete_temporaries;
            self#write_instruction0 POP
        | String -> (
            match decl.initval with
            | Some e ->
                self#write_instruction0 PUSHLOCALPAGE;
                self#write_instruction1 PUSH (var_index decl);
                self#write_instruction0 REF;
                self#compile_expression e;
                self#write_instruction0 S_ASSIGN;
                self#delete_temporaries;
                self#write_instruction0 DELETE
            | None ->
                self#write_instruction0 PUSHLOCALPAGE;
                self#write_instruction1 PUSH (var_index decl);
                self#write_instruction0 REF;
                self#write_instruction1 S_PUSH (self#add_string "");
                self#write_instruction0 S_ASSIGN;
                self#write_instruction0 DELETE)
        | Ref (Struct _ | Array _ | String) -> (
            self#write_instruction0 PUSHLOCALPAGE;
            self#write_instruction1 PUSH (var_index decl);
            self#write_instruction0 DUP2;
            self#write_instruction0 REF;
            self#write_instruction0 DELETE;
            match decl.initval with
            | None | Some { node = Null; _ } ->
                (* .LOCALDELETE *)
                self#write_instruction1 PUSH (-1);
                self#write_instruction0 ASSIGN;
                self#write_instruction0 POP
            | Some { node = DummyRef (v, { node = ArrayLiteral elems; _ }); _ }
              ->
                (* ref array@T x = [...]: the literal is built in its
                   temporary array, which x keeps (it is not freed); the
                   temporaries of the elements are released before the
                   ASSIGN, the last one first *)
                let outer = temporaries in
                temporaries <- [];
                self#note_allocated v;
                self#compile_array_literal v elems;
                self#release_vars temporaries;
                temporaries <- outer;
                self#write_instruction0 ASSIGN;
                self#write_instruction0 SP_INC
            | Some e ->
                self#compile_object e;
                self#write_instruction0 ASSIGN;
                self#write_instruction0 SP_INC)
        | IFace (_, ino) -> (
            self#write_instruction0 PUSHLOCALPAGE;
            self#write_instruction1 PUSH (var_index decl);
            self#write_instruction0 DUP2;
            self#write_instruction0 REF;
            self#write_instruction0 DELETE;
            match decl.initval with
            | None | Some { node = Null; _ } ->
                self#write_instruction1 PUSH (-1);
                self#write_instruction0 ASSIGN;
                self#write_instruction0 POP
            | Some e ->
                self#compile_interface_value ~target:ino e;
                self#write_instruction0 R_ASSIGN;
                self#write_instruction0 POP;
                self#write_instruction0 SP_INC)
        | Ref (Int | Bool | Float | LongInt | Enum _) -> (
            self#write_instruction0 PUSHLOCALPAGE;
            self#write_instruction1 PUSH (var_index decl);
            self#write_instruction0 DUP2;
            self#write_instruction0 REF;
            self#write_instruction0 DELETE;
            match decl.initval with
            | None | Some { node = Null; _ } ->
                self#write_instruction1 PUSH (-1);
                self#write_instruction0 ASSIGN;
                self#write_instruction0 POP
            | Some e ->
                self#compile_fat_ref e;
                self#write_instruction0 R_ASSIGN;
                self#write_instruction0 POP;
                self#write_instruction0 SP_INC)
        | Delegate _ -> (
            match decl.initval with
            | None ->
                self#write_instruction0 PUSHLOCALPAGE;
                self#write_instruction1 PUSH (var_index decl);
                self#write_instruction0 REF;
                self#write_instruction0 DG_NEW;
                self#write_instruction0 DG_ASSIGN;
                self#write_instruction0 DELETE
            | Some e ->
                self#write_instruction0 PUSHLOCALPAGE;
                self#write_instruction1 PUSH (var_index decl);
                self#write_instruction0 REF;
                self#compile_delegate_value e;
                self#write_instruction0 DG_ASSIGN;
                self#write_instruction0 DELETE)
        | Struct _ when Poly.equal decl.kind CastVar -> (
            (* T x = T(e): x holds (object, vtable offset) *)
            self#write_instruction0 PUSHLOCALPAGE;
            self#write_instruction1 PUSH (var_index decl);
            self#write_instruction0 DUP2;
            self#write_instruction0 REF;
            self#write_instruction0 DELETE;
            match decl.initval with
            | Some ({ node = Cast _; _ } as e) ->
                self#compile_interface_value e;
                self#write_instruction0 R_ASSIGN;
                self#write_instruction0 POP;
                self#write_instruction0 SP_INC
            | _ -> unsupported "declaration of a cast variable")
        | Struct (_, sno) -> (
            match decl.initval with
            | None | Some { node = New _; _ } ->
                (* .LOCALCREATE *)
                self#write_instruction0 PUSHLOCALPAGE;
                self#write_instruction1 PUSH (var_index decl);
                self#write_instruction0 DUP2;
                self#write_instruction0 REF;
                self#write_instruction0 DELETE;
                self#write_instruction0 DUP2;
                self#write_instruction2 NEW sno (-1);
                self#write_instruction0 ASSIGN;
                self#write_instruction0 POP;
                self#write_instruction0 POP;
                self#write_instruction0 POP
            | Some e -> self#compile_struct_declaration decl sno e)
        (* T x[n] (up to four dimensions): x.Alloc(n, -1, -1, -1), as the
           original compiler writes it (no Free before) *)
        | Array t
          when (not (List.is_empty decl.array_dim))
               && List.length decl.array_dim <= 4
               && Option.is_none decl.initval ->
            let lib, alloc = self#array_hll "Alloc" in
            self#write_instruction0 PUSHLOCALPAGE;
            self#write_instruction1 PUSH (var_index decl);
            self#write_instruction0 REF;
            List.iter decl.array_dim ~f:self#compile_expression;
            for _ = List.length decl.array_dim + 1 to 4 do
              self#write_instruction1 PUSH (-1)
            done;
            self#write_instruction3 CALLHLL lib alloc (self#array_type_code t)
        | Array t when List.is_empty decl.array_dim -> (
            match decl.initval with
            | Some { node = ArrayLiteral elems; _ } ->
                (* built in the variable *)
                self#compile_array_literal decl elems;
                self#delete_temporaries;
                self#write_instruction0 POP
            | None ->
                let lib, free = self#array_hll "Free" in
                self#write_instruction0 PUSHLOCALPAGE;
                self#write_instruction1 PUSH (var_index decl);
                self#write_instruction0 REF;
                self#write_instruction3 CALLHLL lib free (self#array_type_code t)
            | Some e ->
                self#write_instruction0 PUSHLOCALPAGE;
                self#write_instruction1 PUSH (var_index decl);
                self#write_instruction0 REF;
                self#compile_argument (Some e) decl;
                self#write_instruction0 X_SET;
                self#delete_temporaries;
                self#write_instruction0 DELETE)
        | t -> unsupported "declaration of type %s" (jaf_type_to_string t)

    (* The lambdas in the expressions of a statement are compiled before the
       code of the statement, each behind a jump. *)
    method private compile_statement_lambdas (stmt : statement) =
      let rec lambdas (e : expression) acc =
        match e.node with
        | Lambda f -> f :: acc
        | ConstInt _ | ConstFloat _ | ConstChar _ | ConstString _ | Ident _
        | FuncAddr _ | MemberAddr _ | This | Null | New _ ->
            acc
        | Unary (_, a)
        | Cast (_, a)
        | Member (a, _, _)
        | RvalueRef a
        | DummyRef (_, a) ->
            lambdas a acc
        | Binary (_, a, b)
        | Assign (_, a, b)
        | Seq (a, b)
        | Subscript (a, b)
        | RefAssignExpr (a, b) ->
            lambdas b (lambdas a acc)
        | Ternary (a, b, c) -> lambdas c (lambdas b (lambdas a acc))
        | Call (f, args, _) ->
            List.fold args ~init:(lambdas f acc) ~f:(fun acc arg ->
                match arg with Some a -> lambdas a acc | None -> acc)
        | ArrayLiteral es ->
            List.fold es ~init:acc ~f:(fun acc a -> lambdas a acc)
      in
      let opt e acc = match e with Some e -> lambdas e acc | None -> acc in
      let found =
        match stmt.node with
        | Declarations ds ->
            List.fold ds.vars ~init:[] ~f:(fun acc v -> opt v.initval acc)
        | Expression e | If (e, _, _) | While (e, _) | Switch (e, _) ->
            lambdas e []
        | Return e -> opt e []
        | RefAssign (a, b) | ObjSwap (a, b) -> lambdas b (lambdas a [])
        | ForEach fe -> lambdas fe.fe_array []
        | For (_, test, inc, _) -> opt inc (opt test [])
        | _ -> []
      in
      (* the receiver of a library method is also its first argument, so a
         lambda in it is found twice (SceneFriend@FadeInPanel:
         `a.Where(λ).QuickSort(μ)`): each lambda is compiled once *)
      let found =
        List.fold found ~init:[] ~f:(fun acc f ->
            if List.mem acc f ~equal:phys_equal then acc else f :: acc)
        |> List.rev
      in
      (* the temporaries of the statement, in pre-order *)
      let rec dummies (e : expression) acc =
        match e.node with
        | DummyRef (v, a) -> dummies a (v :: acc)
        | Lambda _ | ConstInt _ | ConstFloat _ | ConstChar _ | ConstString _
        | Ident _ | FuncAddr _ | MemberAddr _ | This | Null | New _ ->
            acc
        | Unary (_, a) | Cast (_, a) | Member (a, _, _) | RvalueRef a ->
            dummies a acc
        | Binary (_, a, b)
        | Assign (_, a, b)
        | Seq (a, b)
        | Subscript (a, b)
        | RefAssignExpr (a, b) ->
            dummies b (dummies a acc)
        (* of a `c ? a : b` of objects, the temporaries of b are released
           before the ones of a (parts::detail::CPartsTimeLineItem@BuildGridBase;
           of numbers a first: activityeditor::detail::CInstanceItem@BeginMove);
           in `c ? obj.P : b` the one of P first, the ones of obj last
           (PlayerDetailCardList@InitCardParts) *)
        | Ternary (a, b, c) -> (
            match (self#object_property_ternary b, value_type e.ty) with
            | Some (v, obj, _), _ -> dummies obj (dummies c (v :: dummies a acc))
            | None, (Struct _ | Array _) -> dummies b (dummies c (dummies a acc))
            | None, _ -> dummies c (dummies b (dummies a acc)))
        | Call (f, args, _) ->
            List.fold args ~init:(dummies f acc) ~f:(fun acc arg ->
                match arg with Some a -> dummies a acc | None -> acc)
        | ArrayLiteral es ->
            List.fold es ~init:acc ~f:(fun acc a -> dummies a acc)
      in
      let dopt e acc = match e with Some e -> dummies e acc | None -> acc in
      temp_order <-
        List.rev
          (match stmt.node with
          | Declarations ds ->
              List.fold ds.vars ~init:[] ~f:(fun acc v -> dopt v.initval acc)
          | Expression e | If (e, _, _) | While (e, _) | Switch (e, _)
          | DoWhile (e, _) ->
              dummies e []
          | Return e -> dopt e []
          | RefAssign (a, b) | ObjSwap (a, b) -> dummies b (dummies a [])
          | ForEach fe -> dummies fe.fe_array []
          | For (_, test, inc, _) -> dopt inc (dopt test [])
          | _ -> []);
      List.iter (List.rev found) ~f:(fun f ->
          let jump_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          let saved_temporaries = temporaries
          and saved_order = temp_order
          and saved_auto = in_auto_accessor
          and saved_event = in_event_accessor
          and saved_scopes = Stack.to_list scopes
          and saved_allocated = allocated
          and saved_marks = marks in
          Stack.clear scopes;
          allocated <- [];
          marks <- [];
          self#compile_function f;
          allocated <- saved_allocated;
          marks <- saved_marks;
          Stack.clear scopes;
          List.iter (List.rev saved_scopes) ~f:(Stack.push scopes);
          temporaries <- saved_temporaries;
          temp_order <- saved_order;
          in_auto_accessor <- saved_auto;
          in_event_accessor <- saved_event;
          self#write_address_at jump_addr current_address)

    (* S x = e;  The object is created, then assigned. *)
    method private compile_struct_declaration (decl : variable) sno
        (e : expression) =
      self#write_instruction0 PUSHLOCALPAGE;
      self#write_instruction1 PUSH (var_index decl);
      if in_auto_accessor then (
        (* T tmp = this.<Prop>; *)
        self#write_instruction0 DUP2;
        self#write_instruction2 NEW sno (-1);
        self#write_instruction0 ASSIGN;
        self#write_instruction0 POP;
        self#write_instruction0 REF;
        self#compile_object e;
        self#write_instruction0 SR_ASSIGN;
        self#write_instruction0 POP)
      else (
        self#write_instruction0 DUP2;
        self#write_instruction0 REF;
        self#write_instruction0 DELETE;
        self#write_instruction0 DUP2;
        self#write_instruction2 NEW sno (-1);
        self#write_instruction0 ASSIGN;
        self#write_instruction0 POP;
        self#write_instruction0 REF;
        self#compile_object_copy e;
        self#write_instruction0 SR_ASSIGN;
        self#delete_temporaries;
        self#write_instruction0 DELETE)

    (* True while the single expression of a lambda `() => e` is compiled:
       its temporaries are not released. *)
    val mutable in_expression_lambda = false

    method compile_statement (stmt : statement) =
      self#mark_location stmt.loc;
      self#compile_statement_lambdas stmt;
      (match stmt.node with
      | Goto _ ->
          List.iter (List.rev stmt.delete_vars) ~f:self#compile_delete_var
      | _ -> ());
      self#compile_statement' stmt;
      match stmt.node with
      | Return _ -> temporaries <- []
      | _ when in_expression_lambda -> temporaries <- []
      | _ -> self#delete_temporaries

    (* Emits the test and the branch to the `then` part. [on_false] writes
       the code of the path that skips it. Returns the location of the
       address to fill with the `else` address, and true if [on_false] was
       not called (its code goes to the `else` address). *)
    method private compile_condition_branch (test : expression)
        ~(force_jump : unit -> bool) ~(on_false : unit -> unit) =
      let negated, test =
        match test.node with
        | Unary (LogNot, e) when not !not_branch_style -> (true, e)
        (* `if ((x = T(e)) == NULL)`: the original compiler tests `!= NULL`
           (`DUP; SP_INC; PUSH -1; NOTE`) and branches the other way *)
        | Binary
            ( ((Equal | RefEqual) as op),
              ({
                 node =
                   Assign
                     ( EqAssign,
                       { node = Ident (_, LocalVariable v); _ },
                       { node = Cast _; _ } );
                 _;
               } as a),
              ({ node = Null; _ } as n) )
          when Poly.equal v.kind CastVar ->
            ( true,
              {
                test with
                node =
                  Binary
                    ((match op with Equal -> NEqual | _ -> RefNEqual), a, n);
              } )
        | _ -> (false, test)
      in
      self#compile_expression test;
      self#delete_temporaries;
      let forced = force_jump () in
      if !ifnz_jump_style || forced then (
        let then_addr = current_address + 2 in
        self#write_instruction1 (if negated then IFZ else IFNZ) 0;
        on_false ();
        let else_addr = current_address + 2 in
        self#write_instruction1 JUMP 0;
        self#write_address_at then_addr current_address;
        (else_addr, false))
      else
        let else_addr = current_address + 2 in
        self#write_instruction1 (if negated then IFNZ else IFZ) 0;
        (else_addr, true)

    method private compile_statement' (stmt : statement) =
      match stmt.node with
      | EmptyStatement -> ()
      | Declarations decls ->
          List.iter decls.vars ~f:self#compile_variable_declaration
      | Message msg -> self#write_instruction1 MSG (self#add_message msg)
      | Expression e -> self#compile_expr_and_pop e
      | Compound stmts -> self#compile_block stmts
      | If (test, con, alt) -> (
          (* What the condition allocated is released on the paths of the
             statement:
             - `if ((x = T(e)) != NULL)`: the temporaries where x is NULL; x
               and the temporaries after the `then` part;
             - `if ((x = T(e)) == NULL)`: nothing (x belongs to the enclosing
               block);
             - otherwise, in unoptimized code: the temporaries on both
               paths. *)
          let mark = allocated in
          let false_vars = ref [] and true_vars = ref [] in
          let cast_var (e : expression) =
            match e.node with
            | Assign (EqAssign, { node = Ident (_, LocalVariable v); _ }, _)
              when Poly.equal v.kind CastVar ->
                Some v
            | _ -> None
          in
          let collect () =
            let vars = self#allocated_since mark in
            match test.node with
            | Binary ((NEqual | RefNEqual), a, { node = Null; _ })
              when Option.is_some (cast_var a) ->
                true_vars := vars;
                false_vars :=
                  List.filter vars ~f:(fun v -> not (Poly.equal v.kind CastVar))
            | Binary ((Equal | RefEqual), a, { node = Null; _ })
              when Option.is_some (cast_var a) ->
                ()
            | _ ->
                if !ifnz_jump_style then (
                  true_vars := vars;
                  false_vars := vars)
          in
          let releasable (vars : variable list) =
            List.exists vars ~f:(fun (v : variable) ->
                match v.type_spec.ty with
                | Struct _ | IFace _ | Ref _ -> true
                | _ -> false)
          in
          let has_vars () = releasable !false_vars || releasable !true_vars in
          let else_addr, pending =
            self#compile_condition_branch test
              ~force_jump:(fun () ->
                collect ();
                has_vars ())
              ~on_false:(fun () -> self#release_vars !false_vars)
          in
          self#compile_statement con;
          self#release_vars !true_vars;
          match alt.node with
          | EmptyStatement when pending && has_vars () ->
              let end_addr = current_address + 2 in
              self#write_instruction1 JUMP 0;
              self#write_address_at else_addr current_address;
              self#release_vars !false_vars;
              self#write_address_at end_addr current_address
          | EmptyStatement -> self#write_address_at else_addr current_address
          | _ ->
              let end_addr = current_address + 2 in
              self#write_instruction1 JUMP 0;
              self#write_address_at else_addr current_address;
              if pending then self#release_vars !false_vars;
              self#compile_statement alt;
              self#write_address_at end_addr current_address)
      | While (test, body) ->
          let loop_addr = current_address in
          self#start_loop loop_addr;
          self#compile_expression test;
          self#delete_temporaries;
          let break_addr = current_address + 2 in
          self#write_instruction1 IFZ 0;
          self#compile_loop_body body;
          self#write_instruction1 JUMP loop_addr;
          self#write_address_at break_addr current_address;
          self#end_loop
      | ForEach fe -> self#compile_foreach fe
      | Return None -> self#write_instruction0 RETURN
      | Return (Some e) ->
          (match ((Option.value_exn current_function).return.ty, e.node) with
          | (Int | Bool | Float | LongInt | Enum _ | String), _ ->
              self#compile_expression e
          (* an unreachable `return c;` of hand-written bytecode, kept as it
             is (TypeAnalysis does not check its type) *)
          | (Struct _ | Array _ | Ref _ | Delegate _), ConstInt n ->
              self#write_instruction1 PUSH n
          | ( (Struct _ | Array _ | Ref _ | Delegate _),
              Unary (UMinus, { node = ConstInt n; _ }) ) ->
              self#write_instruction1 PUSH (-n)
          | t, _ -> (
          match t with
          | Int | Bool | Float | LongInt | Enum _ | String ->
              self#compile_expression e
          | Ref (Struct _ | Array _ | String | Delegate _) -> (
              (* a getter of a delegate property: like an object, REF; DUP;
                 SP_INC *)
              match e.node with
              | Null -> self#write_instruction1 PUSH (-1)
              | _ ->
                  self#compile_object e;
                  self#write_instruction0 DUP;
                  self#write_instruction0 SP_INC)
          | Struct _ | Array _ -> (
              (* by value: a copy of a variable, or the temporary object;
                 `x?.m ?? v` is a variable either way *)
              match e.node with
              | Binary (NullCoalesce, { node = Member (_, _, ClassVariable _); _ }, r)
                when self#is_lvalue r ->
                  self#compile_object e;
                  self#write_instruction0 A_REF
              (* `return x = [];`: a copy of the emptied array *)
              | Assign
                  ( EqAssign,
                    _,
                    {
                      node =
                        ( ArrayLiteral []
                        | DummyRef (_, { node = ArrayLiteral []; _ }) );
                      _;
                    } ) ->
                  self#compile_object e;
                  self#write_instruction0 A_REF
              | _ -> self#compile_object_copy e)
          | IFace (_, ino) -> (
              match e.node with
              | Null ->
                  self#write_instruction1 PUSH (-1);
                  self#write_instruction1 PUSH 0
              | _ ->
                  self#compile_interface_value ~target:ino e;
                  self#write_instruction0 DUP_U2;
                  self#write_instruction0 SP_INC)
          | Ref (Int | Bool | Float | LongInt | Enum _) -> (
              match e.node with
              | Null ->
                  self#write_instruction1 PUSH (-1);
                  self#write_instruction1 PUSH 0
              (* return x?...m ?? NULL: (object, member), or (-1, 0) *)
              | Binary
                  ( NullCoalesce,
                    ({ node = Member (_, _, ClassVariable _); _ } as l),
                    { node = Null; _ } )
                when Option.is_none (self#spine_null_cond l)
                     && Option.is_some (self#member_null_cond l) ->
                  ignore (self#compile_option l : int);
                  self#write_instruction1 PUSH (-1);
                  self#write_instruction0 EQUALE;
                  let null_addr = current_address + 2 in
                  self#write_instruction1 IFNZ 0;
                  let have_addr = current_address + 2 in
                  self#write_instruction1 JUMP 0;
                  self#write_address_at null_addr current_address;
                  self#write_instruction0 POP;
                  self#write_instruction0 POP;
                  self#write_instruction1 PUSH (-1);
                  self#write_instruction1 PUSH 0;
                  self#write_address_at have_addr current_address;
                  self#write_instruction0 DUP_U2;
                  self#write_instruction0 SP_INC
              | _ ->
                  self#compile_fat_ref e;
                  self#write_instruction0 DUP_U2;
                  self#write_instruction0 SP_INC)
          | Delegate _ -> self#compile_delegate_value e
          | t -> unsupported "return of type %s" (jaf_type_to_string t)));
          self#write_instruction0 RETURN
      | Break ->
          (* releases what was allocated in the loop or the switch *)
          (match marks with
          | (_, mark) :: _ -> self#release_since mark
          | [] -> ());
          self#push_break_addr (current_address + 2) (ASTStatement stmt);
          self#write_instruction1 JUMP 0
      | Continue ->
          (match List.find marks ~f:fst with
          | Some (_, mark) -> self#release_since mark
          | None -> ());
          self#add_continue (ASTStatement stmt)
      | DoWhile (test, body) ->
          let loop_addr = current_address in
          self#start_loop (-1);
          self#compile_loop_body body;
          self#resolve_continues;
          self#compile_expression test;
          self#delete_temporaries;
          self#write_instruction1 IFNZ loop_addr;
          self#end_loop
      | For (init, None, None, body) ->
          self#compile_for_init init;
          let loop_addr = current_address in
          self#start_loop loop_addr;
          self#compile_loop_body body;
          self#write_instruction1 JUMP loop_addr;
          self#end_loop
      | For (init, test, inc, body) ->
          self#compile_for_init init;
          let test_addr = current_address in
          let break_addr =
            Option.map test ~f:(fun e ->
                self#compile_expression e;
                self#delete_temporaries;
                let break_addr = current_address + 2 in
                self#write_instruction1 IFZ 0;
                break_addr)
          in
          let body_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          let loop_addr = current_address in
          self#start_loop loop_addr;
          Option.iter inc ~f:self#compile_expr_and_pop;
          self#delete_temporaries;
          self#write_instruction1 JUMP test_addr;
          (* the unoptimized code has the jump twice *)
          if !ifnz_jump_style then self#write_instruction1 JUMP test_addr;
          self#write_address_at body_addr current_address;
          self#compile_loop_body body;
          self#write_instruction1 JUMP loop_addr;
          Option.iter break_addr ~f:(fun break_addr ->
              self#write_address_at break_addr current_address);
          self#end_loop
      | Label name -> self#add_label name stmt
      | Goto name -> self#write_goto name stmt
      | Switch (expr, stmts) ->
          self#compile_expression expr;
          self#delete_temporaries;
          self#start_switch (arith_type expr.ty) (ASTExpression expr);
          self#push_break_addr (current_address + 2) (ASTStatement stmt);
          self#write_instruction1 JUMP 0;
          (* the end of the body releases what a `break` releases *)
          let mark = allocated in
          marks <- (false, mark) :: marks;
          List.iter stmts ~f:self#compile_statement;
          marks <- List.tl_exn marks;
          self#release_since mark;
          self#end_switch
      | Case { node; _ } -> self#add_switch_case node (ASTStatement stmt)
      | Default -> self#set_switch_default (ASTStatement stmt)
      | RefAssign (lhs, ({ node = Cast (Struct _, _); _ } as rhs))
        when (not in_auto_accessor)
             && match self#lvalue_type lhs with
                | Ref (Struct _) -> true
                | _ -> false ->
          (* x <- S(e): the original compiler takes the cast as an interface
             value and drops the vtable offset, and a `?.` chain in e goes
             through subscripts (elkeditor::detail::CSizeKeyFrameProperty@
             SetEmitterNumber, the only one in Rance 10):
             slot; DUP2; REF; e; X_ICAST S; PUSH -1; EQUALE; IFZ ok; POP;
             POP; PUSH -1; PUSH 0; ok: POP; SWAP; DELETE; ASSIGN; SP_INC
             (compile_interface_value writes `IFNZ n; JUMP ok; n:` for the
             IFZ, the same branch after Verify12.normalize) *)
          self#compile_slot lhs;
          self#write_instruction0 DUP2;
          self#write_instruction0 REF;
          chain_subscripts <- true;
          Exn.protect
            ~f:(fun () -> self#compile_interface_value rhs)
            ~finally:(fun () -> chain_subscripts <- false);
          self#write_instruction0 POP;
          self#write_instruction0 SWAP;
          self#write_instruction0 DELETE;
          self#write_instruction0 ASSIGN;
          self#write_instruction0 SP_INC
      | RefAssign (lhs, rhs) -> (
          match self#lvalue_type lhs with
          | Ref (Struct _ | Array _ | String)
          | Struct _ | Array _
          | Wrap (Ref (Struct _ | Array _ | String)) ->
              self#compile_slot lhs;
              (* the variable of a foreach loop: the slot of the element is
                 loaded from it (`slot; REFREF; DUP2; REF; ...`) *)
              (match self#lvalue_type lhs with
              | Wrap _ -> self#write_instruction0 REFREF
              | _ -> ());
              self#write_instruction0 DUP2;
              self#write_instruction0 REF;
              if in_auto_accessor then (
                self#write_instruction0 DELETE;
                self#compile_object rhs)
              else (
                self#compile_object rhs;
                self#write_instruction0 SWAP;
                self#write_instruction0 DELETE);
              self#write_instruction0 ASSIGN;
              self#write_instruction0 SP_INC
          | Ref (Int | Bool | Float | LongInt | Enum _) ->
              (* a reference to a scalar takes the place of e (as the
                 variable of a foreach loop does) *)
              self#compile_slot lhs;
              self#compile_fat_ref rhs;
              self#write_instruction0 R_ASSIGN;
              self#write_instruction0 POP;
              self#write_instruction0 POP
          | t -> unsupported "reference assignment to %s" (jaf_type_to_string t))
      | ObjSwap (a, b) ->
          (* a <=> b: the two values are exchanged; AIN v9+ has the type as an
             argument *)
          self#compile_slot a;
          self#compile_slot b;
          self#write_instruction1 OBJSWAP
            (Ain.Type.int_of_data_type (Ain.version ctx.ain) (jaf_to_ain_type a.ty))
      | _ -> unsupported "statement %s" (String.prefix (stmt_to_string stmt) 30)

    (* foreach (var, index : array) body *)
    method private compile_foreach (fe : foreach) =
      let get = function
        | Some v -> v
        | None -> unsupported "foreach without variables"
      in
      let index = get fe.fe_index_decl
      and var = get fe.fe_var_decl
      and container = get fe.fe_container in
      let elem =
        match container.type_spec.ty with
        | Ref (Array t) -> t
        | _ -> unsupported "foreach container type"
      in
      self#declare_var index;
      self#declare_var var;
      let header_mark = allocated in
      let local_ref (v : variable) =
        self#write_instruction0 PUSHLOCALPAGE;
        self#write_instruction1 PUSH (var_index v);
        self#write_instruction0 REF
      in
      (* container <- array *)
      let coalesce =
        match fe.fe_array.node with
        | Binary (NullCoalesce, { node = DummyRef (rv, l); _ }, r)
          when String.equal rv.name VariableAlloc.rvalue_dummy_name
               && Option.is_some (self#spine_null_cond l) ->
            Some (self#compile_foreach_coalesce rv l r)
        | _ ->
            self#compile_object fe.fe_array;
            None
      in
      self#compile_stack_local_assign container;
      self#note_allocated container;
      let header_vars = self#allocated_since header_mark in
      self#write_instruction0
        (if self#is_lvalue fe.fe_array || Option.is_some coalesce then SP_INC
         else POP);
      let lhs_temps = Option.value coalesce ~default:[] in
      let header_vars =
        List.filter header_vars ~f:(fun v ->
            not (List.mem lhs_temps v ~equal:phys_equal))
      in
      (* the local array of an array literal is freed after the loop *)
      let array_temps, other_temps =
        List.partition_tf temporaries ~f:(fun (v : variable) ->
            match v.type_spec.ty with Array _ -> true | _ -> false)
      in
      temporaries <- other_temps;
      let lib, numof = self#array_hll "Numof" in
      (* index = -1, or the number of elements for foreach_r *)
      self#write_instruction0 PUSHLOCALPAGE;
      self#write_instruction1 PUSH (var_index index);
      if fe.fe_reverse then (
        local_ref container;
        self#write_instruction3 CALLHLL lib numof (self#array_type_code elem))
      else self#write_instruction1 PUSH (-1);
      self#write_instruction0 ASSIGN;
      self#delete_temporaries;
      self#write_instruction0 POP;
      let loop_addr = current_address in
      self#start_loop loop_addr;
      (* ++index < container.Numof(), or --index >= 0 *)
      self#write_instruction0 PUSHLOCALPAGE;
      self#write_instruction1 PUSH (var_index index);
      if fe.fe_reverse then (
        self#write_instruction0 DEC;
        local_ref index;
        self#write_instruction1 PUSH 0;
        self#write_instruction0 GTE)
      else (
        self#write_instruction0 INC;
        local_ref index;
        local_ref container;
        self#write_instruction3 CALLHLL lib numof (self#array_type_code elem);
        self#write_instruction0 LT);
      let break_addr = current_address + 2 in
      self#write_instruction1 IFZ 0;
      (* var <- container[index] (index * 2 for an array of interfaces) *)
      self#write_instruction0 PUSHLOCALPAGE;
      self#write_instruction1 PUSH (var_index var);
      local_ref container;
      local_ref index;
      (match value_type elem with
      | IFace _ ->
          self#write_instruction1 PUSH 2;
          self#write_instruction0 MUL
      | _ -> ());
      self#write_instruction0 R_ASSIGN;
      self#write_instruction0 POP;
      self#write_instruction0 POP;
      self#compile_loop_body fe.fe_body;
      self#write_instruction1 JUMP loop_addr;
      self#write_address_at break_addr current_address;
      self#end_loop;
      (* releases the container and the temporaries of the array expression *)
      self#release_vars
        (List.filter header_vars ~f:(fun (v : variable) ->
             match v.type_spec.ty with Array _ -> false | _ -> true));
      temporaries <- array_temps;
      self#delete_temporaries;
      (* `x?.f() ?? []`: the temporaries of x?.f() last *)
      self#release_vars lhs_temps

    (* The container of `foreach (c : x?.f() ?? [])`, f returning an array by
       value (VariableAlloc): a reference to the array of either side, as the
       original compiler writes it (PlayerCardCollection@ForeachOrganization):
         x?.f(); PUSH -1; EQUALE; IFZ have;
         DELETE; []; <release the temporaries of x?.f()>; JUMP end;
         have: <the array in the temporary [rv]>; end:
       The temporaries of x?.f() are not released at the end of the statement
       but after the loop, after the literal (the result). *)
    method private compile_foreach_coalesce (rv : variable) (l : expression)
        (r : expression) =
      let before = temporaries in
      if self#compile_option l <> 1 then
        unsupported "foreach container %s" (expr_to_string l);
      let lhs_temps =
        List.filter temporaries ~f:(fun v ->
            not (List.mem before v ~equal:phys_equal))
      in
      self#write_instruction1 PUSH (-1);
      self#write_instruction0 EQUALE;
      let have_addr = current_address + 2 in
      self#write_instruction1 IFZ 0;
      self#write_instruction0 DELETE;
      self#compile_object r;
      self#release_vars lhs_temps;
      let end_addr = current_address + 2 in
      self#write_instruction1 JUMP 0;
      self#write_address_at have_addr current_address;
      self#compile_stack_local_assign rv;
      self#note_allocated rv;
      self#add_scope_var rv;
      temporaries <-
        rv
        :: List.filter temporaries ~f:(fun v ->
               not (List.mem lhs_temps v ~equal:phys_equal));
      self#write_address_at end_addr current_address;
      lhs_temps

    (* The body of a loop. `break` and `continue` release what was allocated
       in it. *)
    method private compile_loop_body (body : statement) =
      let mark = allocated in
      marks <- (true, mark) :: marks;
      self#compile_statement body;
      marks <- List.tl_exn marks

    method private compile_for_init (init : statement) =
      match init.node with
      | EmptyStatement -> ()
      | _ -> self#compile_statement init

    method compile_block (stmts : statement list) =
      self#start_scope;
      let rec loop = function
        | ({
             node =
               Declarations
                 {
                   vars =
                     [
                       ({
                          type_spec = { ty = Struct (_, sno); _ };
                          initval = None | Some { node = New _; _ };
                          _;
                        } as decl);
                     ];
                   _;
                 };
             _;
           } as s1)
          :: {
               node =
                 Expression
                   {
                     node =
                       Assign
                         ( EqAssign,
                           { node = Ident (_, LocalVariable v); _ },
                           rhs );
                     _;
                   };
               _;
             }
          :: rest
          when phys_equal v decl ->
            (* sys4dc prints `S x = e;` as `S x = new S; x = e;` *)
            self#mark_location s1.loc;
            self#compile_statement_lambdas
              { s1 with node = Expression rhs };
            self#declare_var decl;
            self#add_scope_var decl;
            self#compile_struct_declaration decl sno rhs;
            self#delete_temporaries;
            loop rest
        | s :: rest ->
            self#compile_statement s;
            loop rest
        | [] -> ()
      in
      loop stmts;
      self#end_scope

    method private compile_default_return (t : jaf_type) =
      match t with
      | Void -> ()
      | Int | Bool | LongInt | Enum _ -> self#write_instruction1 PUSH 0
      | Float -> self#write_instruction1_float F_PUSH 0.0
      | String -> self#write_instruction1 S_PUSH (self#add_string "")
      | Ref (String | Struct _ | Array _) | Struct _ | Array _ ->
          self#write_instruction1 PUSH (-1)
      | IFace _ | Ref (Int | Bool | Float | LongInt | Enum _ | IFace _) ->
          self#write_instruction1 PUSH (-1);
          self#write_instruction1 PUSH 0
      | Delegate _ -> self#write_instruction0 DG_NEW
      | t -> unsupported "default return of type %s" (jaf_type_to_string t)

    (* The accessors of an auto-property `T <Prop>` are generated by the
       original compiler: they end with ENDFUNC and have no default return. *)
    method private is_auto_accessor (decl : fundecl) =
      match decl.class_name with
      | Some cname -> (
          match
            ( String.chop_suffix decl.name ~suffix:"::get",
              String.chop_suffix decl.name ~suffix:"::set" )
          with
          | Some prop, _ | None, Some prop -> (
              match Hashtbl.find ctx.structs cname with
              | Some s -> Hashtbl.mem s.members ("<" ^ prop ^ ">")
              | None -> false)
          | None, None -> false)
      | None -> false

    (* A function in the namespace of a class (`S::f`) is compiled like a
       method. *)
    method private is_class_static (decl : fundecl) =
      Option.is_none decl.class_name
      && List.exists (Util.qualified_splits decl.name) ~f:(fun (qual, _) ->
          Hashtbl.mem ctx.structs qual)

    method compile_function (decl : fundecl) =
      let auto = self#is_auto_accessor decl in
      (* ENDFUNC is written for functions, lambdas and generated accessors,
         not for methods. *)
      let endfunc =
        decl.is_lambda || auto
        || (Option.is_none decl.class_name && not (self#is_class_static decl))
      in
      (* A lambda `x => e` (sys4dc prints `{ return e; }`, or `{ e; }` if it
         returns nothing) has no default return; a lambda with a block has
         one. *)
      let expression_lambda =
        decl.is_lambda
        &&
        match (decl.body, decl.return.ty) with
        | Some [ { node = Return (Some _); _ } ], _ -> true
        | Some [ { node = Expression _; _ } ], Void -> true
        | _ -> false
      in
      let event_accessor =
        String.is_suffix decl.name ~suffix:"::add"
        || String.is_suffix decl.name ~suffix:"::remove"
      in
      self#write_function decl ~endfunc ~body:(fun () ->
          temporaries <- [];
          if not decl.is_lambda then (
            allocated <- [];
            marks <- []);
          in_auto_accessor <- auto;
          in_event_accessor <- event_accessor;
          frames <- ref (List.rev decl.params) :: frames;
          let saved_expression_lambda = in_expression_lambda in
          in_expression_lambda <-
            (expression_lambda
            &&
            match decl.body with
            | Some [ { node = Expression _; _ } ] -> true
            | _ -> false);
          self#compile_block (Option.value_exn decl.body);
          in_expression_lambda <- saved_expression_lambda;
          frames <- List.tl_exn frames;
          in_auto_accessor <- false;
          in_event_accessor <- false;
          if not (auto || expression_lambda) then (
            self#compile_default_return decl.return.ty;
            self#write_instruction0 RETURN)
          else
            match decl.return.ty with
            | Void -> self#write_instruction0 RETURN
            | _ -> ())

    method compile ?(eof = true) jaf_name (decls : declaration list) =
      List.iter decls ~f:(function
        | Jaf.Function f -> self#compile_function f
        | Global _ | GlobalGroup _ | FuncTypeDef _ | DelegateDef _ | Enum _ -> ()
        | StructDef d ->
            List.iter d.decls ~f:(function
              | AccessSpecifier _ | MemberDecl _ -> ()
              | Constructor f | Destructor f | Method f ->
                  if Option.is_some f.body then self#compile_function f));
      if eof then self#write_eof jaf_name;
      self#write_buffer
  end

let compile ?eof ctx jaf_name decls debug_info =
  (new jaf_compiler12 ctx debug_info)#compile ?eof jaf_name decls
