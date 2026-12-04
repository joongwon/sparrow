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

module Node : sig
  include AbsDom.HASHABLE_SET

  val entry : t
  val exit : t
  val id : t -> int

  val make : unit -> t
  (** a new node *)

  val of_id : int -> t
  (** the node of a given id (such as a statement's); [make] then makes nodes
      of greater ids *)
end

module NodeSet : BatSet.S with type elt = Node.t

type node = Node.t

val is_entry : node -> bool
val is_exit : node -> bool
