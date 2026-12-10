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

(* Development aid for the AIN v11+ code generator: compares the code that
   sys4c generates for a function with the code of the same function in the
   base AIN, instruction by instruction. *)

open Common
open Base

type insn = { addr : int; op : Bytecode.opcode; args : int list }

(* The number of operands in AIN v11+. *)
let nr_operands (op : Bytecode.opcode) =
  match op with
  | CALLHLL -> 3
  | NEW -> 2
  | S_MOD | OBJSWAP | DG_STR_TO_METHOD | X_ICAST -> 1
  | op -> List.length (Bytecode.args_of_opcode op)

let decode_at (code : bytes) addr =
  let op = Bytecode.opcode_of_int (Stdlib.Bytes.get_uint16_le code addr) in
  let n = nr_operands op in
  let args =
    List.init n ~f:(fun i ->
        Int32.to_int_exn (Stdlib.Bytes.get_int32_le code (addr + 2 + (i * 4))))
  in
  ({ addr; op; args }, addr + 2 + (n * 4))

let is_lambda ain index =
  String.is_substring
    (Ain.get_function_by_index ain index).name
    ~substring:"<lambda : "

(* The instructions of the function that starts at [address] (the address after
   its FUNC instruction), up to its ENDFUNC or to the next function. Lambdas
   are inside. [limit] bounds the scan. *)
let function_code ain (code : bytes) ~index ~address ~limit =
  let rec loop addr depth acc =
    if addr >= limit then List.rev acc
    else
      match decode_at code addr with
      | exception _ -> List.rev acc
      | insn, next -> (
          match (insn.op, insn.args) with
          | ENDFUNC, [ n ] when n = index -> List.rev (insn :: acc)
          | FUNC, [ n ] when is_lambda ain n ->
              loop next (depth + 1) (insn :: acc)
          | FUNC, _ | EOF, _ -> List.rev acc
          | _ -> loop next depth (insn :: acc))
  in
  loop address 0 []

(* An instruction as text, with addresses relative to [base] and strings and
   messages spelled out. *)
let show ain ~base ?(offset = 0) ?addr_map (i : insn) =
  ignore offset;
  let name = Bytecode.string_of_opcode i.op in
  let types = Bytecode.args_of_opcode i.op in
  let rel v = match addr_map with Some f -> f v | None -> v - base in
  let arg k v =
    match List.nth types k with
    | Some Bytecode.Address -> Printf.sprintf "@%d" (rel v)
    | Some Bytecode.String ->
        Printf.sprintf "%S" (Option.value (Ain.get_string ain v) ~default:"?")
    | Some Bytecode.Message ->
        Printf.sprintf "'%s'" (Option.value (Ain.get_message ain v) ~default:"?")
    | _ -> Int.to_string v
  in
  match (i.op, i.args) with
  | (SWITCH | STRSWITCH), [ n ] -> (
      (* the table, not its number *)
      match Ain.get_switch ain n with
      | None -> name ^ " ?"
      | Some sw ->
          let case (v, addr) =
            let v =
              match sw.case_type with
              | Ain.Switch.IntCase -> Int32.to_string v
              | StringCase ->
                  Printf.sprintf "%S"
                    (Option.value
                       (Ain.get_string ain (Int32.to_int_exn v))
                       ~default:"?")
            in
            Printf.sprintf "%s:@%d" v (rel addr)
          in
          Printf.sprintf "%s {%s default:@%d}" name
            (String.concat ~sep:" "
               (List.sort ~compare:String.compare (List.map sw.cases ~f:case)))
            (if sw.default_address < 0 then -1 else rel sw.default_address))
  | _, [] -> name
  | _, args -> name ^ " " ^ String.concat ~sep:" " (List.mapi args ~f:arg)

(* [Norm_match]: the same after [normalize]. The lists of [Diff] are the
   normalized instructions from the first difference. *)
type result =
  | Match
  | Norm_match
  | Release_match
      (** the same but for the releases of local variables (.LOCALDELETE) *)
  | Diff of int * string list * string list

(* Without the releases of local variables:
   PUSHLOCALPAGE; PUSH n; DUP2; REF; DELETE; PUSH -1; ASSIGN; POP
   A jump to a release that is removed goes to the instruction after it, as
   it would in the code without the release (`normalize` keeps a JUMP after
   a JUMP only if it is a jump target: SkillEffectExecuter@InnerProcess, a
   loop whose body ends with a release in one version and not in the
   other). *)
let strip_releases (l : insn list) =
  let rec strip (l : insn list) =
    match l with
    | { op = PUSHLOCALPAGE; _ }
      :: { op = PUSH; _ }
      :: { op = DUP2; _ }
      :: { op = REF; _ }
      :: { op = DELETE; _ }
      :: { op = PUSH; args = [ -1 ]; _ }
      :: { op = ASSIGN; _ }
      :: { op = POP; _ }
      :: rest ->
        strip rest
    | x :: rest -> x :: strip rest
    | [] -> []
  in
  let kept = strip l in
  let addrs = Array.of_list (List.map kept ~f:(fun i -> i.addr)) in
  let n = Array.length addrs in
  (* the first remaining instruction at or after [a] *)
  let next_kept a =
    let rec search lo hi =
      if lo >= hi then lo
      else
        let mid = (lo + hi) / 2 in
        if addrs.(mid) < a then search (mid + 1) hi else search lo mid
    in
    let k = search 0 n in
    if k < n then addrs.(k) else a
  in
  List.map kept ~f:(fun i ->
      match (i.op, i.args) with
      | (JUMP | IFZ | IFNZ), [ a ] -> { i with args = [ next_kept a ] }
      | DG_CALL, [ t; a ] -> { i with args = [ t; next_kept a ] }
      | _ -> i)

let negate_cmp : Bytecode.opcode -> Bytecode.opcode option = function
  | EQUALE -> Some NOTE
  | NOTE -> Some EQUALE
  | LT -> Some GTE
  | GTE -> Some LT
  | GT -> Some LTE
  | LTE -> Some GT
  | F_EQUALE -> Some F_NOTE
  | F_NOTE -> Some F_EQUALE
  | F_LT -> Some F_GTE
  | F_GTE -> Some F_LT
  | F_GT -> Some F_LTE
  | F_LTE -> Some F_GT
  | S_EQUALE -> Some S_NOTE
  | S_NOTE -> Some S_EQUALE
  | R_EQUALE -> Some R_NOTE
  | R_NOTE -> Some R_EQUALE
  | _ -> None

(* A normal form for the comparison: the original compiler wrote the same
   branch in several ways (with and without optimization, with the condition
   negated or not).
   - `IFNZ L1; JUMP L2; L1:` is `IFZ L2`, and `IFZ L1; JUMP L2; L1:` is
     `IFNZ L2`
   - `NOT; IFZ L` is `IFNZ L`, and `NOT; IFNZ L` is `IFZ L`
   - `cmp; IFNZ L` is `negated cmp; IFZ L`
   - a JUMP right after a JUMP is dead code (unless it is a jump target)
   Returns the instructions and a function from an address to the position of
   the instruction at or after it. *)
let normalize (insns : insn list) =
  let targets = Hash_set.create (module Int) in
  List.iter insns ~f:(fun i ->
      match (i.op, i.args) with
      | (JUMP | IFZ | IFNZ), [ a ] -> Hash_set.add targets a
      | DG_CALL, [ _; a ] -> Hash_set.add targets a
      | _ -> ());
  let rec pass1 = function
    | ({ op = IFNZ; args = [ l1 ]; _ } as a)
      :: { op = JUMP; args = [ l2 ]; _ }
      :: (next :: _ as rest)
      when next.addr = l1 ->
        { a with op = IFZ; args = [ l2 ] } :: pass1 rest
    | ({ op = IFZ; args = [ l1 ]; _ } as a)
      :: { op = JUMP; args = [ l2 ]; _ }
      :: (next :: _ as rest)
      when next.addr = l1 ->
        { a with op = IFNZ; args = [ l2 ] } :: pass1 rest
    | x :: rest -> x :: pass1 rest
    | [] -> []
  in
  (* The releases of temporaries (.LOCALDELETE) can stand between a condition
     and its branch. *)
  let rec releases acc = function
    | ({ op = PUSHLOCALPAGE; _ } as i1)
      :: ({ op = PUSH; _ } as i2)
      :: ({ op = DUP2; _ } as i3)
      :: ({ op = REF; _ } as i4)
      :: ({ op = DELETE; _ } as i5)
      :: ({ op = PUSH; args = [ -1 ]; _ } as i6)
      :: ({ op = ASSIGN; _ } as i7)
      :: ({ op = POP; _ } as i8)
      :: rest ->
        releases (i8 :: i7 :: i6 :: i5 :: i4 :: i3 :: i2 :: i1 :: acc) rest
    | rest -> (List.rev acc, rest)
  in
  let rec pass2 = function
    | ({ op = NOT; _ } as n) :: rest -> (
        match releases [] rest with
        | rel, { op = IFZ; args; _ } :: rest' ->
            pass2 (rel @ ({ n with op = IFNZ; args } :: rest'))
        | rel, { op = IFNZ; args; _ } :: rest' ->
            pass2 (rel @ ({ n with op = IFZ; args } :: rest'))
        | _ -> n :: pass2 rest)
    | x :: rest -> x :: pass2 rest
    | [] -> []
  in
  let rec pass3 = function
    | (c : insn) :: rest when Option.is_some (negate_cmp c.op) -> (
        match releases [] rest with
        | rel, ({ op = IFNZ; _ } as b) :: rest' ->
            ({ c with op = Option.value_exn (negate_cmp c.op) } :: rel)
            @ ({ b with op = IFZ } :: pass3 rest')
        | _ -> c :: pass3 rest)
    | x :: rest -> x :: pass3 rest
    | [] -> []
  in
  let rec pass4 = function
    | ({ op = JUMP; _ } as a) :: ({ op = JUMP; _ } as b) :: rest
      when not (Hash_set.mem targets b.addr) ->
        pass4 (a :: rest)
    | x :: rest -> x :: pass4 rest
    | [] -> []
  in
  (* An empty `if (c) {}` (code removed by hand edits): a conditional jump to
     the next instruction, which only pops the condition. `IFZ next` and
     `IFNZ next` do the same, and so do a comparison and its negation right
     before it; sys4c and sys4dc pick the other form each time
     (S_简易存档: `if (AFL_Config_GetQuickSaveConfirm()) {}`). *)
  let canonical_cmp (op : Bytecode.opcode) : Bytecode.opcode =
    match op with
    | NOTE -> EQUALE
    | GTE -> LT
    | LTE -> GT
    | F_NOTE -> F_EQUALE
    | F_GTE -> F_LT
    | F_LTE -> F_GT
    | S_NOTE -> S_EQUALE
    | R_NOTE -> R_EQUALE
    | op -> op
  in
  let rec pass0 = function
    | (c : insn) :: ({ op = IFZ | IFNZ; args = [ a ]; _ } as b) :: (next :: _ as rest)
      when next.addr = a && Option.is_some (negate_cmp c.op)
           && not (Hash_set.mem targets b.addr) ->
        { c with op = canonical_cmp c.op } :: { b with op = IFZ } :: pass0 rest
    | ({ op = IFZ | IFNZ; args = [ a ]; _ } as b) :: (next :: _ as rest)
      when next.addr = a ->
        { b with op = IFZ } :: pass0 rest
    | x :: rest -> x :: pass0 rest
    | [] -> []
  in
  (* after pass1 / pass2: `IFNZ T; JUMP E; T:` with T = E, and `NOT; IFZ`,
     become the jump to the next instruction that pass0 recognizes *)
  let out = insns |> pass1 |> pass2 |> pass0 |> pass3 |> pass4 in
  let addrs = Array.of_list (List.map out ~f:(fun i -> i.addr)) in
  let index_of addr =
    (* the first instruction at or after [addr] *)
    let rec search lo hi =
      if lo >= hi then lo
      else
        let mid = (lo + hi) / 2 in
        if addrs.(mid) < addr then search (mid + 1) hi else search lo mid
    in
    search 0 (Array.length addrs)
  in
  (out, index_of)

(* The type operand of CALLHLL tells a generic library function (one with an
   hll_param argument, like the Array functions) the type of the elements. The
   original compiler writes -1 for the other functions; MOD code that another
   compiler wrote has 0 there (the MWScore, RWb and RFlag functions), which the game runs the
   same. Both become -1. *)
let normalize_hll_type ain (insns : insn list) =
  let generic lib fn =
    match Ain.get_library_by_index ain lib with
    | l when fn >= 0 && fn < Array.length l.functions ->
        let f = l.functions.(fn) in
        List.exists
          (f.return_type
          :: List.map f.arguments ~f:(fun (a : Ain.Library.Argument.t) ->
              a.value_type))
          ~f:(fun t ->
            String.is_substring (Ain.Type.to_string t) ~substring:"hll_param")
    | _ -> true
    | exception _ -> true
  in
  List.map insns ~f:(fun i ->
      match (i.op, i.args) with
      | CALLHLL, [ lib; fn; 0 ] when not (generic lib fn) ->
          { i with args = [ lib; fn; -1 ] }
      | _ -> i)

(* Without the default return value at the end of the function (`PUSH 0;
   RETURN`, `S_PUSH ""; RETURN`), when no path reaches it: sys4c always writes
   one, functions that were edited by hand in the bytecode often have none
   (the code before it returns on every path). *)
let drop_dead_default_return ain (insns : insn list) =
  let body, endfunc =
    match List.rev insns with
    | ({ op = ENDFUNC; _ } as e) :: rest -> (List.rev rest, [ e ])
    | _ -> (insns, [])
  in
  match List.rev body with
  | { op = RETURN; _ } :: ({ op = PUSH | S_PUSH | F_PUSH; _ } as push) :: _
    -> (
      let arr = Array.of_list body in
      let n = Array.length arr in
      let index = Hashtbl.create (module Int) in
      Array.iteri arr ~f:(fun k i -> Hashtbl.set index ~key:i.addr ~data:k);
      let seen = Array.create ~len:n false in
      let rec visit k =
        if k >= 0 && k < n && not seen.(k) then (
          seen.(k) <- true;
          let goto a = Option.iter (Hashtbl.find index a) ~f:visit in
          match (arr.(k).op, arr.(k).args) with
          | JUMP, [ a ] -> goto a
          | (IFZ | IFNZ), [ a ] ->
              goto a;
              visit (k + 1)
          | DG_CALL, [ _; a ] ->
              goto a;
              visit (k + 1)
          | (SWITCH | STRSWITCH), [ no ] -> (
              match Ain.get_switch ain no with
              | None -> visit (k + 1)
              | Some sw ->
                  List.iter sw.cases ~f:(fun (_, a) -> goto a);
                  if sw.default_address < 0 then visit (k + 1)
                  else goto sw.default_address)
          | (RETURN | ENDFUNC), _ -> ()
          | _ -> visit (k + 1))
      in
      visit 0;
      match Hashtbl.find index push.addr with
      | Some k when not seen.(k) -> List.take body (n - 2) @ endfunc
      | _ -> insns)
  | _ -> insns

(* Without the initializations of local variables to their default value at
   the start of the function, where no jump leads: the VM gives every local
   variable of a new call its default value (0, 0.0, ""; tested in the real
   engine, outputs/diff-causes-20261126), so they do nothing. sys4c writes one
   for each declaration (`int n;`); functions edited by hand in the bytecode
   often have a variable that is assigned before it is used, and no
   initialization. Parameters keep theirs. *)
let drop_entry_inits ain (func : Ain.Function.t option) (insns : insn list) =
  match func with
  | None -> insns
  | Some f ->
      let targets = Hash_set.create (module Int) in
      List.iter insns ~f:(fun i ->
          match (i.op, i.args) with
          | (JUMP | IFZ | IFNZ), [ a ] | DG_CALL, [ _; a ] ->
              Hash_set.add targets a
          | (SWITCH | STRSWITCH), [ no ] -> (
              match Ain.get_switch ain no with
              | None -> ()
              | Some sw ->
                  List.iter sw.cases ~f:(fun (_, a) -> Hash_set.add targets a);
                  Hash_set.add targets sw.default_address)
          | _ -> ());
      let var_type n =
        if n < f.nr_args then None
        else
          Option.map (List.nth f.vars n) ~f:(fun (v : Ain.Variable.t) ->
              v.value_type)
      in
      let free (l : insn list) =
        List.for_all l ~f:(fun i -> not (Hash_set.mem targets i.addr))
      in
      let rec go (l : insn list) =
        match l with
        | ({ op = PUSHLOCALPAGE; _ } as i1)
          :: ({ op = PUSH; args = [ n ]; _ } as i2)
          :: ({ op = PUSH | F_PUSH; args = [ 0 ]; _ } as i3)
          :: ({ op = ASSIGN; _ } as i4)
          :: ({ op = POP; _ } as i5)
          :: rest
          when free [ i1; i2; i3; i4; i5 ]
               &&
               match (i3.op, var_type n) with
               | PUSH, Some (Int | Bool | Enum _) -> true
               | F_PUSH, Some Float -> true
               | _ -> false ->
            go rest
        | ({ op = PUSHLOCALPAGE; _ } as i1)
          :: ({ op = PUSH; args = [ n ]; _ } as i2)
          :: ({ op = REF; _ } as i3)
          :: ({ op = S_PUSH; args = [ k ]; _ } as i4)
          :: ({ op = S_ASSIGN; _ } as i5)
          :: ({ op = DELETE; _ } as i6)
          :: rest
          when free [ i1; i2; i3; i4; i5; i6 ]
               && (match var_type n with Some String -> true | _ -> false)
               && Option.equal String.equal (Ain.get_string ain k) (Some "") ->
            go rest
        | l -> l
      in
      go insns

(* A property has a getter for a const receiver and one for a non-const
   receiver, with the same name and the same code. The source does not tell
   which one a call uses, so `PUSH n` and `PUSH m` are taken as equal when the
   functions n and m have the same name. *)
let same_function_name ain (a : insn) (b : insn) =
  match (a.op, a.args, b.op, b.args) with
  | PUSH, [ n ], PUSH, [ m ] ->
      let nr = Ain.nr_functions ain in
      n > 0 && m > 0 && n < nr && m < nr
      && String.equal
           (Ain.get_function_by_index ain n).name
           (Ain.get_function_by_index ain m).name
  | _ -> false

(* A method can have a version for a const receiver and one for a non-const
   receiver, in two slots of the virtual method table. The source does not
   tell which one a call uses. The code generator records here, for the
   address of each `PUSH slot` that it writes for a virtual call, the slot of
   the other version; the comparison accepts it (but not as an exact
   match). *)
let twin_alternatives : (int, int) Hashtbl.t = Hashtbl.create (module Int)

(* Compares two instruction lists. [base_a] and [base_b] are the addresses of
   their first instructions. [b] is the generated code. *)
let compare ?func ain ~base_a (a : insn list) ~base_b (b : insn list) =
  (* the addresses of the instructions, like the jump targets, are absolute *)
  let absolute base = function
    | [] -> []
    | first :: _ as l ->
        let shift = base - first.addr in
        List.map l ~f:(fun i -> { i with addr = i.addr + shift })
  in
  let a = absolute base_a a and b = absolute base_b b in
  let sa = List.map a ~f:(show ain ~base:base_a) in
  let sb = List.map b ~f:(show ain ~base:base_b) in
  let twin_ok = ref false in
  let same_twin (x : insn) (y : insn) =
    !twin_ok
    &&
    match (x.op, x.args, y.op, y.args) with
    | PUSH, [ n ], PUSH, [ _ ] -> (
        match Hashtbl.find twin_alternatives y.addr with
        | Some alt -> alt = n
        | None -> false)
    | _ -> false
  in
  let rec first_diff i xs ys ia ib =
    match (xs, ys, ia, ib) with
    | [], [], _, _ -> None
    | x :: xs', y :: ys', a' :: ia', b' :: ib'
      when String.equal x y || same_function_name ain a' b' || same_twin a' b'
      ->
        first_diff (i + 1) xs' ys' ia' ib'
    | _ -> Some (i, xs, ys)
  in
  match first_diff 0 sa sb a b with
  | None -> Match
  | Some _ -> (
      twin_ok := true;
      let prep l =
        drop_entry_inits ain func
          (drop_dead_default_return ain (normalize_hll_type ain l))
      in
      let a = prep a and b = prep b in
      let na, map_a = normalize a and nb, map_b = normalize b in
      let sa = List.map na ~f:(show ain ~base:base_a ~addr_map:map_a) in
      let sb = List.map nb ~f:(show ain ~base:base_b ~addr_map:map_b) in
      match first_diff 0 sa sb na nb with
      | None -> Norm_match
      | Some _
        when (let ra, map_a = normalize (strip_releases a)
              and rb, map_b = normalize (strip_releases b) in
              let sa = List.map ra ~f:(show ain ~base:base_a ~addr_map:map_a)
              and sb = List.map rb ~f:(show ain ~base:base_b ~addr_map:map_b) in
              Option.is_none (first_diff 0 sa sb ra rb)) ->
          Release_match
      | Some first ->
          (* Report the first difference other than a jump target, if there
             is one: a different target is the effect of a difference in the
             code that follows. *)
          let mask s =
            String.split s ~on:' '
            |> List.map ~f:(fun w ->
                if String.is_prefix w ~prefix:"@" then "@"
                else
                  match String.rsplit2 w ~on:':' with
                  | Some (v, a) when String.is_prefix a ~prefix:"@" -> v ^ ":@"
                  | _ -> w)
            |> String.concat ~sep:" "
          in
          let rec masked_diff i xs ys ia ib =
            match (xs, ys, ia, ib) with
            | x :: xs', y :: ys', a' :: ia', b' :: ib'
              when String.equal (mask x) (mask y)
                   || same_function_name ain a' b' || same_twin a' b' ->
                masked_diff (i + 1) xs' ys' ia' ib'
            | [], [], _, _ -> None
            | _ -> Some (i, xs, ys)
          in
          let i, xs, ys =
            match masked_diff 0 sa sb na nb with Some d -> d | None -> first
          in
          let n =
            match Sys.getenv "SYS4C_DIFF_LEN" with
            | Some s -> Int.of_string s
            | None -> 6
          in
          Diff (i, List.take xs n, List.take ys n))
