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
open AbsDom
(** Basic abstract domains *)

module Node = InterCfg.Node

module PowNode :
  PowDom.CPO with type t = PowDom.MakeCPO(Node).t and type elt = Node.t

module Proc = InterCfg.Proc

module PowProc :
  PowDom.CPO with type t = PowDom.MakeCPO(Proc).t and type elt = Proc.t
