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
module type S = sig
  module Dom : InstrumentedMem.S

  type t = {
    locset : Dom.PowA.t;
    locset_fs : Dom.PowA.t;
    premem : Dom.t;
  }

  val empty : t
end

module Make (Dom : InstrumentedMem.S) = struct
  module Dom = Dom
  module PowLoc = Dom.PowA

  type t = {
    locset : PowLoc.t;
    locset_fs : PowLoc.t;
    premem : Dom.t;
  }

  let empty =
    {
      locset = Dom.PowA.bot;
      locset_fs = Dom.PowA.bot;
      premem = Dom.bot;
    }
end
