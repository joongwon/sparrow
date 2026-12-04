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
let pfs = ref 100
let narrow = ref false
let unsound_recursion = ref false

(* Interval widening thresholds (Itv.Integer.lower_widen/upper_widen and the
   narrowing that undoes them).  Default {0}. *)
let widen_thresholds = ref (BatSet.singleton 0)

let widen_thresholds_of_string s =
  if String.trim s = "" then BatSet.empty
  else
    String.split_on_char ',' s
    |> List.map (fun part ->
        match int_of_string_opt (String.trim part) with
        | Some n -> n
        | None -> raise (Arg.Bad ("-widen_thresholds: not an integer: " ^ part)))
    |> BatSet.of_list

let int_overflow = ref false

(* Output *)
let nobar = ref false
let profile = ref false
let verbose = ref 1

let opts =
  [
    ("-dug", Arg.Set dug, " Print the def-use graph");
    ("-verbose", Arg.Int (fun x -> verbose := x), "N Verbose level (default: 1)");
    ( "-pfs",
      Arg.Int (fun x -> pfs := x),
      "N Partial flow-sensitivity, 0-100 (0: flow-insensitive, 100: fully \
       flow-sensitive; default: 100)" );
    ("-profile", Arg.Set profile, " Profile");
    ("-narrow", Arg.Set narrow, " Narrow after widening");
    ( "-widen_thresholds",
      Arg.String (fun s -> widen_thresholds := widen_thresholds_of_string s),
      "N1,N2,... Interval widening thresholds, \"\" for none (default: 0)" );
    ("-unsound_recursion", Arg.Set unsound_recursion, " Unsound recursive calls");
    ("-nobar", Arg.Set nobar, " No progress bar");
    ("-int_overflow", Arg.Set int_overflow, " Consider integer overflow");
  ]
