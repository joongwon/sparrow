(* sparch: the Sparch analysis (SparchAnalysis) on the sparse analysis
   framework, after its own flow-insensitive pre-analysis. *)

open Sparrow_cil
open BasicDom
open SparchAnalysis

let check_pre = ref false
let dump = ref false
let dump_proc = ref ""
let save = ref ""
let load = ref ""

let opts =
  [
    ( "-check_pre",
      Arg.Set check_pre,
      " Check that the call edges contain those of the interval pre-analysis" );
    ("-dump", Arg.Set dump, " Print the input memory of every node");
    ( "-dump_proc",
      Arg.Set_string dump_proc,
      "NAME Print the input memory of the nodes of a procedure" );
    ( "-save",
      Arg.Set_string save,
      "FILE Save the analysis result (global, premem, inputs, outputs)" );
    ( "-load",
      Arg.Set_string load,
      "FILE Report on a saved result instead of analyzing (no source files)" );
  ]
  @ Options.opts

let call_edges (global : Global.t) =
  InterCfg.nodesof global.icfg
  |> List.filter (fun n -> InterCfg.is_callnode n global.icfg)
  |> List.concat_map (fun n ->
         InterCfg.ProcSet.elements (InterCfg.get_callees n global.icfg)
         |> List.map (fun p -> (n, p)))

let itv_global = ref None

let report (global : Global.t) premem inputof outputof =
  let nodes = InterCfg.nodesof global.icfg |> List.sort Node.compare in
  (* the flow-sensitive memories are below the flow-insensitive one *)
  let above =
    List.filter
      (fun n -> not (Dom.le (Analysis.Table.find n inputof) premem))
      nodes
  in
  Printf.printf "nodes whose input is not below the pre-analysis memory: %d\n"
    (List.length above);
  (* callees at the calls through pointers *)
  let indirect, fs, fi, narrower =
    List.fold_left
      (fun (k, fs, fi, narrower) n ->
        match InterCfg.cmdof global.icfg n with
        | IntraCfg.Cmd.Ccall (_, Lval (Var _, NoOffset), _, _) ->
            (k, fs, fi, narrower)
        | IntraCfg.Cmd.Ccall _ ->
            let a = callees_at global (Analysis.Table.find n inputof) n in
            let b = callees_at global premem n in
            let ca = PowProc.cardinal a and cb = PowProc.cardinal b in
            Printf.printf "  call %s %s (input binds %d): %s / %s\n" (Node.to_string n)
              (CilHelper.s_location (IntraCfg.Cmd.location_of (InterCfg.cmdof global.icfg n)))
              (Dom.cardinal (Analysis.Table.find n inputof))
              (PowProc.to_string a) (PowProc.to_string b);
            Option.iter
              (fun (itv : Global.t) ->
                Printf.printf "    interval pre-analysis: %s\n"
                  (try
                     InterCfg.ProcSet.elements (InterCfg.get_callees n itv.icfg)
                     |> String.concat ","
                   with _ -> "-"))
              !itv_global;
            (k + 1, fs + ca, fi + cb, if ca < cb then narrower + 1 else narrower)
        | _ -> (k, fs, fi, narrower))
      (0, 0, 0, 0) nodes
  in
  Printf.printf
    "calls through pointers: %d, callees flow-sensitive %d / \
     flow-insensitive %d, narrower at %d calls\n"
    indirect fs fi narrower;
  List.iter
    (fun n ->
      let mem = Analysis.Table.find n inputof in
      let pid = Node.get_pid n in
      match InterCfg.cmdof global.icfg n with
      | IntraCfg.Cmd.Ccall (_, Lval (Var f, NoOffset), args, loc)
        when f.vname = "sparrow_print" ->
          List.iter
            (fun e ->
              Printf.printf "sparrow_print %s @%s: %s  (flow-insensitive: %s)\n"
                (CilHelper.s_exp e) (CilHelper.s_location loc)
                (Val.to_string (Sem.eval pid e mem))
                (Val.to_string (Sem.eval pid e premem)))
            args
      | cmd ->
          if !dump then
            Printf.printf "%s %s\n  %s\n" (Node.to_string n)
              (IntraCfg.Cmd.to_string cmd) (Dom.to_string mem)
          else if pid = !dump_proc then begin
            (* the procedure's own locations, with the value of an assigned
               expression *)
            let own m =
              Dom.foldi
                (fun l v acc ->
                  match l with
                  | Loc.LVar (p, _) | Loc.Ret p when p = pid ->
                      (Loc.to_string l ^ "=" ^ Val.to_string v) :: acc
                  | _ -> acc)
                m []
              |> String.concat "; "
            in
            Printf.printf "%s %s\n  in: %s (binds %d)\n  out: %s\n"
              (Node.to_string n) (IntraCfg.Cmd.to_string cmd) (own mem)
              (Dom.cardinal mem)
              (own (Analysis.Table.find n outputof));
            match cmd with
            | IntraCfg.Cmd.Cset (_, e, _) ->
                Printf.printf "  rhs: %s\n" (Val.to_string (Sem.eval pid e mem))
            | _ -> ()
          end)
    nodes

(* The saved result: the header guards against a file of another build's
   format. *)
let header = "SPARROW-SPARCH-STATE 1 " ^ Sys.ocaml_version

type state = {
  global : Global.t;
  premem : Dom.t;
  inputof : Analysis.Table.t;
  outputof : Analysis.Table.t;
}

let save_state path (st : state) =
  let oc = open_out_bin path in
  output_string oc (header ^ "\n");
  Marshal.to_channel oc st [];
  close_out oc

let load_state path : state =
  let ic = open_in_bin path in
  let h = input_line ic in
  if h <> header then failwith (path ^ ": not a state of this build (" ^ h ^ ")");
  let st = Marshal.from_channel ic in
  close_in ic;
  st

let analyze () =
  Sparrow_cil.initCIL ();
  let file = Frontend.parse () |> Frontend.makeCFGinfo in
  let global = Global.init file in
  (* The call graph is imperative and shared by the copies of [global]: the
     interval pre-analysis, when checked against, runs first. *)
  let itv =
    if !check_pre then
      Some (StepManager.stepf true "Interval pre-analysis" PreAnalysis.perform global)
    else None
  in
  let global, premem =
    StepManager.stepf true "Sparch pre-analysis" pre_analysis global
  in
  itv_global := itv;
  Option.iter
    (fun itv ->
      let ours = call_edges global in
      let theirs = call_edges itv in
      let missing = List.filter (fun e -> not (List.mem e ours)) theirs in
      List.iter
        (fun (n, p) -> prerr_endline ("missing: " ^ Node.to_string n ^ " -> " ^ p))
        missing;
      Printf.printf "check_pre: %d interval call edges, %d missing; %d call edges\n"
        (List.length theirs) (List.length missing) (List.length ours))
    itv;
  let global, inputof, outputof =
    StepManager.stepf true "Sparch sparse analysis" do_analysis (global, premem)
  in
  let st = { global; premem; inputof; outputof } in
  if !save <> "" then
    StepManager.stepf true "Save the result" (save_state !save) st;
  st

let () =
  Printexc.record_backtrace true;
  Arg.parse (Arg.align opts) Frontend.args "Usage: sparch [options] files";
  let st = if !load <> "" then load_state !load else analyze () in
  report st.global st.premem st.inputof st.outputof
