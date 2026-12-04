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
(** Commandline options *)

(** {2 Sparse Analysis} *)

val dug : bool ref

val fi : string list ref
(** patterns of the names of the locations to analyze flow-insensitively *)
val narrow : bool ref
val unsound_recursion : bool ref

(** {2 Intervals} *)

val widen_thresholds : int BatSet.t ref
(** Interval widening thresholds (default [{0}]). *)

val int_overflow : bool ref

(** {2 Output} *)

val nobar : bool ref
val profile : bool ref
val verbose : int ref

(** {2 Options lists} *)

val opts : (string * Arg.spec * string) list
