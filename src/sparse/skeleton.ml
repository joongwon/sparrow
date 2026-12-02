(* The program skeleton of the sparse analysis framework: what the framework
   needs to know of a program, apart from its semantics.  A program is a set of
   procedures; a procedure is a graph of nodes (BasicDom.Node: the procedure and
   a node of its own, IntraCfg.Node, among which its entry and exit), with
   intraprocedural edges and its dominator tree; a call node has callees, and
   control comes back from a callee's exit to the call's return site.

   The commands of the nodes are not the framework's: the semantics
   (AbsSem.GENERIC) gives them their meaning, on the program it takes.
   SparrowSkeleton is Sparrow's program (Global.t, InterCfg). *)

module type S = sig
  type t
  type cfg (* a procedure's graph *)

  (** {2 Procedures} *)

  val pids : t -> InterCfg.pid list
  val fold_cfgs : (InterCfg.pid -> cfg -> 'a -> 'a) -> t -> 'a -> 'a
  val cfg : t -> InterCfg.pid -> cfg
  val formals : t -> InterCfg.pid -> string list

  (** {2 A procedure's graph} *)

  val cfg_pid : cfg -> InterCfg.pid
  val cfg_nodes : cfg -> IntraCfg.Node.t list
  val cfg_succ : IntraCfg.Node.t -> cfg -> IntraCfg.Node.t list
  val dom_fronts : IntraCfg.Node.t -> cfg -> IntraCfg.NodeSet.t
  val dom_children : IntraCfg.Node.t -> cfg -> IntraCfg.NodeSet.t

  (** {2 Nodes} *)

  val nodes : t -> BasicDom.Node.t list
  val start : t -> BasicDom.Node.t
  val entry : t -> InterCfg.pid -> BasicDom.Node.t
  val exit : t -> InterCfg.pid -> BasicDom.Node.t

  (** {2 Calls} *)

  val call_nodes : t -> BasicDom.Node.t list
  val is_call : BasicDom.Node.t -> t -> bool
  val callees : BasicDom.Node.t -> t -> InterCfg.ProcSet.t
  val is_return : BasicDom.Node.t -> t -> bool
  val return_of_call : BasicDom.Node.t -> t -> BasicDom.Node.t
  val call_of_return : BasicDom.Node.t -> t -> BasicDom.Node.t

  (** {2 Call graph} *)

  val trans_callees : InterCfg.pid -> t -> BasicDom.PowProc.t
  val is_rec : InterCfg.pid -> t -> bool

  (** {2 Print} *)

  val to_json : t -> (string * Yojson.Safe.t) list
  (** the call graph and the graphs of the procedures, for the def-use graph
      dump (-dug) *)
end
