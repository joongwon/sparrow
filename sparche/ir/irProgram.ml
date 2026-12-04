(* The IR of Sparche: a program, the graphs of its procedures (IrCfg), among
   them the synthetic bodies of the library functions it uses, and of
   the global procedure, which initializes the globals and calls main, with
   the call edges and the call graph that an analysis adds.

   It started as Sparrow's program (since removed) without the results it
   carried (the interval pre-analysis's memory and dump) and its IL
   optimization.  Nodes and procedures are BasicDom.Node and BasicDom.Proc.
*)

open Vocab
module Node = InterCfg.Node
module NodeSet = InterCfg.NodeSet
module ProcSet = InterCfg.ProcSet

type pid = InterCfg.pid
type node = Node.t

type t = {
  file : Sparrow_cil.file;
  cfgs : (pid, IrCfg.t) BatMap.t;
  call_edges : (node, ProcSet.t) BatMap.t;
  callgraph : CallGraph.t;
  addr_taken : (pid * string) BatSet.t;
      (** the locals whose address a command takes *)
}

let global_proc = InterCfg.global_proc
let start_node = Node.make global_proc IntraCfg.Node.entry

(** {2 Procedures} *)

let cfgof g pid =
  try BatMap.find pid g.cfgs
  with Not_found ->
    prerr_endline ("IrProgram.cfgof " ^ pid);
    raise Not_found

let fold_cfgs f g a = BatMap.foldi f g.cfgs a
let pidsof g = BatMap.foldi (fun pid _ acc -> pid :: acc) g.cfgs []
let is_undef pid g = not (BatMap.mem pid g.cfgs)
let argsof g pid = IrCfg.get_formals (cfgof g pid)
let fundecof g pid = IrCfg.get_fd (cfgof g pid)

(** {2 Nodes} *)

let nodesof g =
  BatMap.foldi
    (fun pid cfg ->
      List.append (List.map (fun n -> Node.make pid n) (IrCfg.nodesof cfg)))
    g.cfgs []

let nodes_of_pid g pid = List.map (Node.make pid) (IrCfg.nodesof (cfgof g pid))
let on f n g = f (Node.get_cfgnode n) (cfgof g (Node.get_pid n))
let cmdof g n = on IrCfg.find_cmd n g
let entryof _ pid = Node.make pid IntraCfg.Node.entry
let exitof _ pid = Node.make pid IntraCfg.Node.exit

(** {2 Calls} *)

let is_callnode n g = on IrCfg.is_callnode n g
let is_returnnode n g = try on IrCfg.is_returnnode n g with _ -> false
let returnof n g = Node.make (Node.get_pid n) (on IrCfg.returnof n g)
let callof n g = Node.make (Node.get_pid n) (on IrCfg.callof n g)
let callnodesof g = List.filter (fun node -> is_callnode node g) (nodesof g)

let get_callees node g =
  try BatMap.find node g.call_edges with Not_found -> ProcSet.empty

let add_call_edge node pid g =
  {
    g with
    call_edges =
      BatMap.add node (ProcSet.add pid (get_callees node g)) g.call_edges;
  }

let is_rec pid g = CallGraph.is_rec g.callgraph pid

(** {2 Variables} *)

let is_formal pid x g =
  List.exists (fun (v : Sparrow_cil.varinfo) -> v.vname = x) (argsof g pid)

(* whether a command takes the address of the local [x] of [pid] *)
let is_addr_taken pid x g = BatSet.mem (pid, x) g.addr_taken

(* The locals whose address a command takes: [&x...], or [x...] an array
   that decays to the address of its first element *)
let addr_taken_of cfgs =
  BatMap.foldi
    (fun pid cfg acc ->
      let taken = ref acc in
      let v =
        object
          inherit Sparrow_cil.nopCilVisitor

          method! vexpr e =
            (match e with
            | Sparrow_cil.AddrOf (Sparrow_cil.Var x, _)
            | Sparrow_cil.StartOf (Sparrow_cil.Var x, _)
              when not x.vglob ->
                taken := BatSet.add (pid, x.vname) !taken
            | _ -> ());
            Sparrow_cil.DoChildren
        end
      in
      List.iter
        (fun n -> IrCfg.Cmd.visit v (IrCfg.find_cmd n cfg))
        (IrCfg.nodesof cfg);
      !taken)
    cfgs BatSet.empty

(** {2 Construction} *)

let remove_node n g =
  let pid = Node.get_pid n in
  { g with cfgs = BatMap.add pid (on IrCfg.remove_node n g) g.cfgs }

let remove_function pid g =
  {
    g with
    cfgs = BatMap.remove pid g.cfgs;
    call_edges =
      BatMap.filter (fun node _ -> Node.get_pid node <> pid) g.call_edges;
    callgraph = CallGraph.remove_function pid g.callgraph;
  }

let unreachable_node g =
  fold_cfgs
    (fun pid cfg ->
      IntraCfg.NodeSet.fold
        (fun node -> NodeSet.add (Node.make pid node))
        (IrCfg.unreachable_node cfg))
    g NodeSet.empty

let remove_unreachable_nodes g =
  let nodes_all = nodesof g in
  let unreachable = unreachable_node g in
  let g = NodeSet.fold remove_node unreachable g in
  my_prerr_newline ();
  my_prerr_endline ("#nodes all   : " ^ string_of_int (List.length nodes_all));
  my_prerr_endline
    ("#unreachable : " ^ string_of_int (NodeSet.cardinal unreachable));
  g

(* The procedures that the global procedure does not reach by the call graph *)
let remove_unreachable_functions g =
  let open BasicDom in
  let pids_all = PowProc.of_list (pidsof g) in
  let reachable = CallGraph.trans_callees global_proc g.callgraph in
  let unreachable =
    PowProc.diff pids_all reachable |> PowProc.remove global_proc
  in
  let recursive = PowProc.filter (fun pid -> is_rec pid g) reachable in
  let g = PowProc.fold remove_function unreachable g in
  my_prerr_newline ();
  my_prerr_endline
    ("#functions all : " ^ string_of_int (PowProc.cardinal pids_all));
  my_prerr_endline ("#recursive : " ^ string_of_int (PowProc.cardinal recursive));
  if PowProc.cardinal recursive > 0 then
    my_prerr_endline (PowProc.to_string recursive);
  my_prerr_endline
    ("#unreachable   : " ^ string_of_int (PowProc.cardinal unreachable));
  if PowProc.cardinal unreachable > 0 then
    my_prerr_endline (PowProc.to_string unreachable);
  g

(* The functions that the program uses but does not define *)
let library_functions (file : Sparrow_cil.file) =
  let defined = Hashtbl.create 1024 in
  List.iter
    (function
      | Sparrow_cil.GFun (f, _) -> Hashtbl.replace defined f.svar.vname ()
      | _ -> ())
    file.globals;
  let used = Hashtbl.create 256 in
  Sparrow_cil.visitCilFileSameGlobals
    (object
       inherit Sparrow_cil.nopCilVisitor

       method! vvrbl v =
         if
           Sparrow_cil.isFunctionType v.vtype
           && (not (Hashtbl.mem defined v.vname))
           && not (Hashtbl.mem used v.vname)
         then Hashtbl.add used v.vname v;
         Sparrow_cil.SkipChildren
    end)
    file;
  Hashtbl.fold (fun _ v acc -> v :: acc) used []

(** The program of a CIL file: its functions, a synthetic body for each
    library function it uses, and the global procedure *)
let init (file : Sparrow_cil.file) =
  let cfgs =
    List.fold_left
      (fun m g ->
        match g with
        | Sparrow_cil.GFun (f, loc) ->
            BatMap.add f.svar.vname (IrCfg.init f loc) m
        | _ -> m)
      BatMap.empty file.globals
    |> fun m ->
    List.fold_left
      (fun m (v : Sparrow_cil.varinfo) -> BatMap.add v.vname (IrCfg.library v) m)
      m (library_functions file)
    |> BatMap.add global_proc
         (IrCfg.generate_global_proc file.globals
            (Sparrow_cil.emptyFunction global_proc))
    |> BatMap.map (fun cfg -> IrCfg.compute_scc (IrCfg.compute_dom cfg))
  in
  {
    file;
    cfgs;
    call_edges = BatMap.empty;
    callgraph = CallGraph.create ();
    addr_taken = addr_taken_of cfgs;
  }
  |> remove_unreachable_nodes

(** {2 Queries} *)

(* the return type of a procedure *)
let rtype g pid =
  match (fundecof g pid).svar.vtype with
  | Sparrow_cil.TFun (t, _, _, _) -> t
  | _ -> Sparrow_cil.voidType

let is_variadic g pid =
  match Sparrow_cil.unrollType (fundecof g pid).svar.vtype with
  | Sparrow_cil.TFun (_, _, va, _) -> va
  | _ -> false

(* The string literals of the commands, with their nodes *)
let literals g =
  let found = ref [] in
  let visitor node =
    object
      inherit Sparrow_cil.nopCilVisitor

      method! vexpr e =
        match e with
        | Sparrow_cil.Const (Sparrow_cil.CStr (str, _)) ->
            found := (node, str) :: !found;
            Sparrow_cil.SkipChildren
        | _ -> Sparrow_cil.DoChildren
    end
  in
  List.iter
    (fun n -> IrCfg.Cmd.visit (visitor n) (cmdof g n))
    (nodesof g);
  List.sort_uniq compare !found

(** {2 Print} *)

let to_json g =
  `Assoc
    (BatMap.foldi
       (fun pid cfg json -> (pid, IrCfg.to_json cfg) :: json)
       g.cfgs [])
