(* sparche: the Sparche analysis (SparcheAnalysis) on the sparse analysis
   framework, after its own flow-insensitive pre-analysis. *)

open Sparrow_cil
open BasicDom
open SparcheAnalysis

let dump = ref false
let dump_proc = ref ""
let save = ref ""
let load = ref ""
let print_ir = ref false
let cis = ref []

let opts =
  [
    ("-dump", Arg.Set dump, " Print the input memory of every node");
    ( "-cis",
      Arg.String
        (fun s -> cis := !cis @ String.split_on_char ',' s),
      "S1,S2,... The common initial sequence rule for these structs: a \
       struct's fields that begin like one of them are its fields" );
    ( "-print_ir",
      Arg.Set print_ir,
      " Print the program in the IR (IrProgram) and exit" );
    ( "-dump_proc",
      Arg.Set_string dump_proc,
      "NAME Print the input memory of the nodes of a procedure" );
    ( "-save",
      Arg.Set_string save,
      "FILE Save the analysis result (program, premem, inputs, outputs)" );
    ( "-load",
      Arg.Set_string load,
      "FILE Report on a saved result instead of analyzing (no source files)" );
  ]
  @ Options.opts

let report (program : IrProgram.t) premem inputof outputof =
  let nodes = IrProgram.nodesof program |> List.sort Node.compare in
  (* the flow-sensitive memories are below the flow-insensitive one *)
  let above =
    List.filter
      (fun n -> not (Dom.le (Analysis.Table.find n inputof) premem))
      nodes
  in
  Printf.printf "nodes whose input is not below the pre-analysis memory: %d\n"
    (List.length above);
  (* the first few locations above, and whether only their integers are *)
  let shown = ref 0 in
  List.iter
    (fun n ->
      Dom.iter
        (fun l v ->
          let w = Dom.find l premem in
          if not (Val.le v w) then begin
            (* the locations and procedures, without the intervals *)
            let keys p = Ptr.fold_keys (fun l acc -> l :: acc) p [] in
            let sub a b = List.for_all (fun l -> List.mem l (keys b)) (keys a) in
            let ints_only =
              sub v.Val.ptr w.Val.ptr
              && PowProc.le v.Val.fn w.Val.fn
              && SMap.for_all (fun s p -> sub p (Val.str_of s w)) v.Val.str
            in
            if !shown < 20 || not ints_only then
              Printf.printf "  above at %s: %s = %s / %s%s\n" (Node.to_string n)
                (Loc.to_string l) (Val.to_string v) (Val.to_string w)
                (if ints_only then "" else "  (LOCATIONS ABOVE)");
            incr shown
          end)
        (Analysis.Table.find n inputof))
    above;
  (* the nodes that consult the reachability and are not reached *)
  let checking = List.filter (Sem.checks_reach program) nodes in
  let unreached =
    List.filter
      (fun n ->
        (not (IrProgram.is_returnnode n program))
        && not (Val.reachable (Raw.find Loc.reach (Analysis.Table.find n inputof))))
      checking
  in
  Printf.printf "nodes not reached: %d of %d that consult the reachability\n"
    (List.length unreached) (List.length checking);
  (* the calls that are reached and do not return: their callees' exits are
     not reached, or they have no callee *)
  let reached n =
    Val.reachable (Raw.find Loc.reach (Analysis.Table.find n inputof))
  in
  let stuck =
    List.filter
      (fun c ->
        IrProgram.is_callnode c program
        && reached c
        && not
             (Val.reachable
                (Raw.find Loc.reach
                   (Analysis.Table.find (IrProgram.returnof c program) outputof))))
      nodes
  in
  (* the conditions reached that read nothing (an uninitialized location,
     or nothing through a pointer to nothing): both branches are cut *)
  let empty_conditions =
    List.filter
      (fun n ->
        match IrProgram.cmdof program n with
        | IrCfg.Cmd.Cassume (e, _) when reached n ->
            let v =
              Sem.eval (Sem.ctx AbsSem.Strong program n) e
                (Analysis.Table.find n inputof)
            in
            Val.eq v Val.bot
        | _ -> false)
      nodes
  in
  Printf.printf "conditions reached that evaluate to bot: %d\n"
    (List.length empty_conditions);
  List.iter
    (fun n ->
      Printf.printf "  %s %s %s\n" (Node.to_string n)
        (CilHelper.s_location (IrCfg.Cmd.location_of (IrProgram.cmdof program n)))
        (IrCfg.Cmd.to_string (IrProgram.cmdof program n)))
    empty_conditions;
  Printf.printf "calls reached that do not return: %d\n" (List.length stuck);
  List.iter
    (fun c ->
      let callees = callees_at program (Analysis.Table.find c inputof) c in
      Printf.printf "  %s %s: %s\n" (Node.to_string c)
        (CilHelper.s_location
           (IrCfg.Cmd.location_of (IrProgram.cmdof program c)))
        (PowProc.to_string callees))
    stuck;
  (* callees at the calls through pointers *)
  let indirect, fs, fi, narrower =
    List.fold_left
      (fun (k, fs, fi, narrower) n ->
        match IrProgram.cmdof program n with
        | IrCfg.Cmd.Ccall (_, Lval (Var _, NoOffset), _, _) ->
            (k, fs, fi, narrower)
        | IrCfg.Cmd.Ccall _ ->
            let a = callees_at program (Analysis.Table.find n inputof) n in
            let b = callees_at program premem n in
            let ca = PowProc.cardinal a and cb = PowProc.cardinal b in
            Printf.printf "  call %s %s (input binds %d): %s / %s\n"
              (Node.to_string n)
              (CilHelper.s_location
                 (IrCfg.Cmd.location_of (IrProgram.cmdof program n)))
              (Dom.cardinal (Analysis.Table.find n inputof))
              (PowProc.to_string a) (PowProc.to_string b);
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
      let ctx = Sem.ctx AbsSem.Strong program n in
      let pid = Node.get_pid n in
      match IrProgram.cmdof program n with
      | IrCfg.Cmd.Ccall (_, Lval (Var f, NoOffset), args, loc)
        when f.vname = "sparrow_print" ->
          let reached = Val.reachable (Raw.find Loc.reach mem) in
          List.iter
            (fun e ->
              Printf.printf "sparrow_print %s @%s: %s  (flow-insensitive: %s)\n"
                (CilHelper.s_exp e) (CilHelper.s_location loc)
                (if reached then Val.to_string (Sem.eval ctx e mem)
                 else "unreached")
                (Val.to_string (Sem.eval ctx e premem)))
            args
      | cmd ->
          if !dump then
            Printf.printf "%s %s\n  %s\n" (Node.to_string n)
              (IrCfg.Cmd.to_string cmd) (Dom.to_string mem)
          else if pid = !dump_proc then begin
            (* the procedure's own locations, with the value of an assigned
               expression *)
            let own m =
              Dom.foldi
                (fun l v acc ->
                  match Loc.root l with
                  | (Loc.LVar (p, _) | Loc.Ret p) when p = pid ->
                      (Loc.to_string l ^ "=" ^ Val.to_string v) :: acc
                  | Loc.Reach -> ("@reach=" ^ Val.to_string v) :: acc
                  | _ -> acc)
                m []
              |> String.concat "; "
            in
            Printf.printf "%s %s\n  in: %s (binds %d)\n  out: %s\n"
              (Node.to_string n) (IrCfg.Cmd.to_string cmd) (own mem)
              (Dom.cardinal mem)
              (own (Analysis.Table.find n outputof));
            match cmd with
            | IrCfg.Cmd.Cset (_, e, _) ->
                Printf.printf "  rhs: %s\n" (Val.to_string (Sem.eval ctx e mem))
            | _ -> ()
          end)
    nodes

(* The saved result: the header guards against a file of another build's
   format. *)
let header = "SPARROW-SPARCHE-STATE 3 " ^ Sys.ocaml_version

type state = {
  program : IrProgram.t;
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

(* the table of the common initial sequence rule (SparcheAnalysis.Cis) *)
let init_cis (program : IrProgram.t) =
  Hashtbl.reset sp_memo;
  if !cis <> [] then
    Vocab.my_prerr_endline
      ("common initial sequence: "
      ^ string_of_int (Cis.init program.file !cis)
      ^ " structs")

let analyze () =
  Sparrow_cil.initCIL ();
  let file = Frontend.parse () |> Frontend.makeCFGinfo in
  let program = IrProgram.init file in
  init_cis program;
  let program, premem =
    StepManager.stepf true "Sparche pre-analysis" pre_analysis program
  in
  let program, inputof, outputof =
    StepManager.stepf true "Sparche sparse analysis" do_analysis
      (program, premem)
  in
  let st = { program; premem; inputof; outputof } in
  if !save <> "" then
    StepManager.stepf true "Save the result" (save_state !save) st;
  st

let () =
  Printexc.record_backtrace true;
  Arg.parse (Arg.align opts) Frontend.args "Usage: sparche [options] files";
  if !print_ir then begin
    Sparrow_cil.initCIL ();
    let program =
      Frontend.parse () |> Frontend.makeCFGinfo |> IrProgram.init
    in
    IrProgram.nodesof program
    |> List.sort Node.compare
    |> List.iter (fun n ->
           Printf.printf "%s %s -> %s\n" (Node.to_string n)
             (IrCfg.Cmd.to_string (IrProgram.cmdof program n))
             (IrCfg.succ (Node.get_cfgnode n)
                (IrProgram.cfgof program (Node.get_pid n))
             |> List.map IntraCfg.Node.to_string
             |> String.concat ","));
    exit 0
  end;
  let st =
    if !load <> "" then begin
      Sparrow_cil.initCIL ();
      let st = load_state !load in
      init_cis st.program;
      st
    end
    else analyze ()
  in
  report st.program st.premem st.inputof st.outputof
