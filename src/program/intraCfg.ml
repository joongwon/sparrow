(***********************************************************************)
(*                                                                     *)
(* Copyright (c) 2007-present.                                         *)
(* Programming Research Laboratory (ROPAS), Seoul National University. *)
(* All rights reserved.                                                *)
(*                                                                     *)
(* This software is distributed under the term of the BSD license.     *)
(* See the LICENSE file for details.                                   *)
(*                                                                     *)
(***********************************************************************)
(** The nodes of a procedure's control-flow graph: its entry, its exit and
    the nodes of its statements. *)

open Vocab
open Sparrow_cil

module Node = struct
  type t = ENTRY | EXIT | Node of int [@@deriving compare]

  let equal n1 n2 =
    match (n1, n2) with
    | ENTRY, ENTRY -> true
    | EXIT, EXIT -> true
    | Node i1, Node i2 -> i1 = i2
    | _, _ -> false

  let hash = Hashtbl.hash
  let entry = ENTRY
  let exit = EXIT
  let nid = ref 0

  let fromCilStmt : Sparrow_cil.stmt -> t =
   fun s ->
    if !nid < s.sid then nid := s.sid;
    Node s.sid

  let make () =
    nid := !nid + 1;
    Node !nid

  let id n = match n with ENTRY | EXIT -> -1 | Node id -> id

  let to_string : t -> string =
   fun n ->
    match n with ENTRY -> "ENTRY" | EXIT -> "EXIT" | Node i -> string_of_int i

  let pp fmt n = Format.fprintf fmt "%s" (to_string n)
end

module NodeSet = BatSet.Make (Node)

type node = Node.t

let is_entry : node -> bool =
 fun node -> match node with Node.ENTRY -> true | _ -> false

let is_exit : node -> bool =
 fun node -> match node with Node.EXIT -> true | _ -> false
