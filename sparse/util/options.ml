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
(* Sparse analysis *)
let dug = ref false

(* patterns of the names of the locations to analyze flow-insensitively *)
let fi = ref []
let narrow = ref false
let unsound_recursion = ref false

(* Output *)
let nobar = ref false
let profile = ref false
let verbose = ref 1

let opts =
  [
    ("-dug", Arg.Set dug, " Print the def-use graph");
    ("-verbose", Arg.Int (fun x -> verbose := x), "N Verbose level (default: 1)");
    ( "-fi",
      Arg.String (fun s -> fi := s :: !fi),
      "PATTERN Analyze flow-insensitively the locations whose names contain \
       PATTERN (a Str regular expression; repeatable)" );
    ("-profile", Arg.Set profile, " Profile");
    ("-narrow", Arg.Set narrow, " Narrow after widening");
    ("-unsound_recursion", Arg.Set unsound_recursion, " Unsound recursive calls");
    ("-nobar", Arg.Set nobar, " No progress bar");
  ]
