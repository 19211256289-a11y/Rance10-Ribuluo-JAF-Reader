open Base

(* The positions of the "::" separators of [name] that are not inside a
   template argument list (`<...>`). A name of AIN v11+ can be
   `ns::Class<ns::Arg>::Prop::get`. *)
let separator_positions name =
  let n = String.length name in
  let rec go i depth acc =
    if i >= n then List.rev acc
    else
      match name.[i] with
      | '<' -> go (i + 1) (depth + 1) acc
      | '>' -> go (i + 1) (max 0 (depth - 1)) acc
      | ':' when depth = 0 && i + 1 < n && Char.equal name.[i + 1] ':' ->
          go (i + 2) depth (i :: acc)
      | _ -> go (i + 1) depth acc
  in
  go 0 0 []

let split_at name i = (String.prefix name i, String.drop_prefix name (i + 2))

let parse_qualified_name name =
  match List.last (separator_positions name) with
  | Some i when i > 0 ->
      let left, right = split_at name i in
      (Some left, right)
  | _ -> (None, name)

(* All the ways to split [name] into a qualifier and the rest, the longest
   qualifier first. *)
let qualified_splits name =
  List.rev_map (separator_positions name) ~f:(split_at name)
  |> List.filter ~f:(fun (qual, _) -> not (String.is_empty qual))
