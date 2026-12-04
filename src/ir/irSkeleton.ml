(* The IR of Sparche (IrProgram) as the skeleton of the sparse analysis
   framework *)

type t = IrProgram.t
type cfg = IrCfg.t

let pids = IrProgram.pidsof
let fold_cfgs = IrProgram.fold_cfgs
let cfg = IrProgram.cfgof

let formals g pid =
  List.map (fun (v : Sparrow_cil.varinfo) -> v.vname) (IrProgram.argsof g pid)

let cfg_pid = IrCfg.get_pid
let cfg_nodes = IrCfg.nodesof
let cfg_succ = IrCfg.succ
let dom_fronts = IrCfg.dom_fronts
let dom_children = IrCfg.children_of_dom_tree
let nodes = IrProgram.nodesof
let start (_ : t) = IrProgram.start_node
let entry = IrProgram.entryof
let exit = IrProgram.exitof
let call_nodes = IrProgram.callnodesof
let is_call = IrProgram.is_callnode
let callees = IrProgram.get_callees
let is_return = IrProgram.is_returnnode
let return_of_call = IrProgram.returnof
let call_of_return = IrProgram.callof
let trans_callees pid (g : t) = CallGraph.trans_callees pid g.callgraph
let is_rec = IrProgram.is_rec

let to_json (g : t) =
  [
    ("callgraph", CallGraph.to_json g.callgraph); ("cfgs", IrProgram.to_json g);
  ]
