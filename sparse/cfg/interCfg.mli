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
(** The nodes of a program: a procedure and a node of its control-flow
    graph (IntraCfg). *)

module Proc : AbsDom.HASHABLE_SET with type t = string
module ProcSet : BatSet.S with type elt = Proc.t

module Node : sig
  include AbsDom.HASHABLE_SET

  val get_pid : t -> Proc.t
  val get_cfgnode : t -> IntraCfg.Node.t
  val make : Proc.t -> IntraCfg.Node.t -> t
end

module NodeSet : BatSet.S with type elt = Node.t

type pid = Proc.t
type node = Node.t

val global_proc : Proc.t
(** the procedure of the program's global initialization *)

val start_node : node
(** the entry of [global_proc], where the program starts *)
