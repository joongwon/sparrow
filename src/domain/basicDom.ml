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
(** Abstract Domain *)

open Vocab
open InterCfg
module Node = InterCfg.Node
module PowNode = PowDom.MakeCPO (Node)
module Proc = InterCfg.Proc
module PowProc = PowDom.MakeCPO (Proc)
