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
(** The specification of an analysis: its read-only context (AbsSem) *)
module type S = sig
  module Dom : InstrumentedMem.S

  type t = {
    locset : Dom.PowA.t;
    locset_fs : Dom.PowA.t;
    premem : Dom.t;
  }

  val empty : t
end

module Make (Dom : InstrumentedMem.S) :
  S
    with type Dom.t = Dom.t
     and type Dom.A.t = Dom.A.t
     and type Dom.PowA.t = Dom.PowA.t
