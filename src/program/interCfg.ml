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

module Proc = struct
  include String

  let equal = ( = )
  let hash = Hashtbl.hash
  let to_string x = x
  let pp fmt x = Format.fprintf fmt "%s" x
end

module ProcSet = BatSet.Make (Proc)

type pid = Proc.t

module Node = struct
  type t = Proc.t * IntraCfg.Node.t [@@deriving compare]

  let to_string (pid, node) = pid ^ "-" ^ IntraCfg.Node.to_string node
  let make pid node = (pid, node)
  let get_pid (pid, node) = pid
  let get_cfgnode (pid, node) = node
  let hash = Hashtbl.hash
  let equal (p1, n1) (p2, n2) = p1 = p2 && IntraCfg.Node.equal n1 n2
  let pp fmt (p, n) = Format.fprintf fmt "%a-%a" Proc.pp p IntraCfg.Node.pp n
end

module NodeSet = BatSet.Make (Node)

type node = Node.t

(* the procedure of the program's global initialization *)
let global_proc = "_G_"
let start_node = Node.make global_proc IntraCfg.Node.entry
