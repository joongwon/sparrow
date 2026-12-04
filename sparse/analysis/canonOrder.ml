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
(* Canonical traversal order of the sparse fixpoint (DUG weak topological
   order and worklist priority).

   Every DUG node carries a key (procedure, position).  The nodes are
   numbered by ascending key and every choice the decomposition makes is a
   function of those numbers: the strongly connected components are found by
   visiting vertices and successors in ascending number, a component's head is
   its entry with the most predecessors inside the component and, on a tie,
   the smallest number, and the worklist breaks order ties by the number.
   Nothing depends on the iteration order of a hash table. *)

type position = Entry | Exit | Body of int
type key = { procedure : string; position : position }

let compare_position a b =
  match (a, b) with
  | Entry, Entry | Exit, Exit -> 0
  | Entry, _ -> -1
  | _, Entry -> 1
  | Exit, _ -> -1
  | _, Exit -> 1
  | Body x, Body y -> Int.compare x y

let compare_key a b =
  let c = String.compare a.procedure b.procedure in
  if c <> 0 then c else compare_position a.position b.position

(* The key of a node: its procedure and its position in its CFG. *)
let key_of node =
  let n = InterCfg.Node.get_cfgnode node in
  {
    procedure = InterCfg.Node.get_pid node;
    position =
      (if IntraCfg.is_entry n then Entry
       else if IntraCfg.is_exit n then Exit
       else Body (IntraCfg.Node.id n));
  }

(* ------------------------------------------------------------------ *)
(* Decomposition kernel over vertices 0..n-1 numbered in key order.     *)

type t = {
  succ : int array array;
  pred : int array array;
  mark_self : int array;
  mark_parent : int array;
  root : int array;
  root_gen : int array;
  comp : int array;
  comp_gen : int array;
  frame_vertex : int array;
  frame_next : int array;
  frame_child : int array;
  frame_number : int array;
  stack_number : int array;
  stack_vertex : int array;
  mutable stamp : int;
}

let make n succ =
  let degrees = Array.make n 0 in
  Array.iter (Array.iter (fun w -> degrees.(w) <- degrees.(w) + 1)) succ;
  let pred = Array.map (fun degree -> Array.make degree 0) degrees in
  Array.fill degrees 0 n 0;
  Array.iteri
    (fun v row ->
      Array.iter
        (fun w ->
          let i = degrees.(w) in
          pred.(w).(i) <- v;
          degrees.(w) <- i + 1)
        row)
    succ;
  let capacity = max 16 n in
  {
    succ;
    pred;
    mark_self = Array.make n (-1);
    mark_parent = Array.make n (-1);
    root = Array.make n 0;
    root_gen = Array.make n (-1);
    comp = Array.make n 0;
    comp_gen = Array.make n (-1);
    frame_vertex = Array.make capacity 0;
    frame_next = Array.make capacity 0;
    frame_child = Array.make capacity 0;
    frame_number = Array.make capacity 0;
    stack_number = Array.make n 0;
    stack_vertex = Array.make n 0;
    stamp = 0;
  }

let fresh t =
  t.stamp <- t.stamp + 1;
  t.stamp

(* Tarjan's components of the subgraph on [members] whose vertices satisfy
   [inside], without the edges into [cut].  Roots are tried in member order
   ([descending] reverses it) and successors in descending order (the last
   successor is visited first), which is ocamlgraph's [Components.scc] on a
   graph enumerated in ascending order.  Components come out in completion
   order (reverse topological), each in descending vertex order. *)
let components_of t ~descending members inside cut =
  let gen = fresh t in
  let numdfs = ref 0
  and numcomp = ref 0
  and stack_size = ref 0
  and frame_size = ref 0 in
  let visit v =
    if t.root_gen.(v) <> gen then begin
      incr numdfs;
      t.root_gen.(v) <- gen;
      t.root.(v) <- !numdfs;
      let i = !frame_size in
      t.frame_vertex.(i) <- v;
      t.frame_number.(i) <- !numdfs;
      t.frame_next.(i) <- Array.length t.succ.(v) - 1;
      t.frame_child.(i) <- -1;
      incr frame_size
    end
  in
  let finish () =
    while !frame_size > 0 do
      let i = !frame_size - 1 in
      let v = t.frame_vertex.(i) and child = t.frame_child.(i) in
      if child >= 0 then begin
        t.frame_child.(i) <- -1;
        if t.comp_gen.(child) <> gen then
          t.root.(v) <- min t.root.(v) t.root.(child)
      end
      else if t.frame_next.(i) >= 0 then begin
        let w = t.succ.(v).(t.frame_next.(i)) in
        t.frame_next.(i) <- t.frame_next.(i) - 1;
        if inside w && w <> cut then begin
          t.frame_child.(i) <- w;
          visit w
        end
      end
      else begin
        decr frame_size;
        let number = t.frame_number.(i) in
        if t.root.(v) = number then begin
          t.comp_gen.(v) <- gen;
          t.comp.(v) <- !numcomp;
          while !stack_size > 0 && t.stack_number.(!stack_size - 1) > number do
            decr stack_size;
            let w = t.stack_vertex.(!stack_size) in
            t.comp_gen.(w) <- gen;
            t.comp.(w) <- !numcomp
          done;
          incr numcomp
        end
        else begin
          t.stack_number.(!stack_size) <- number;
          t.stack_vertex.(!stack_size) <- v;
          incr stack_size
        end
      end
    done
  in
  let length = Array.length members in
  let member i = members.(if descending then length - 1 - i else i) in
  for i = 0 to length - 1 do
    visit (member i);
    finish ()
  done;
  let sizes = Array.make !numcomp 0 in
  Array.iter
    (fun v ->
      let c = t.comp.(v) in
      sizes.(c) <- sizes.(c) + 1)
    members;
  let components = Array.map (fun size -> Array.make size 0) sizes in
  for i = 0 to length - 1 do
    let v = member i in
    let c = t.comp.(v) in
    sizes.(c) <- sizes.(c) - 1;
    components.(c).(sizes.(c)) <- v
  done;
  components

(* The head of component [scc] (marked [self]) inside the level whose members
   carry [parent] ([None]: the whole graph).  Score = predecessors inside the
   component; candidates = members with a predecessor outside it in the
   level.  The head is the candidate of the highest score and, on a tie, the
   smallest number.  A component without an entry takes its smallest
   vertex. *)
let head t scc self parent =
  let outside u =
    t.mark_self.(u) <> self
    && match parent with None -> true | Some pid -> t.mark_parent.(u) = pid
  in
  let best = ref None in
  Array.iter
    (fun v ->
      if Array.exists outside t.pred.(v) then begin
        let score = ref 0 in
        let predecessors = t.pred.(v) in
        for i = 0 to Array.length predecessors - 1 do
          if t.mark_self.(predecessors.(i)) = self then incr score
        done;
        let score = !score in
        match !best with
        | Some (chosen, previous)
          when score < previous || (score = previous && chosen < v) ->
            ()
        | _ -> best := Some (v, score)
      end)
    scc;
  match !best with
  | None -> Array.fold_left min max_int scc
  | Some (vertex, _) -> vertex

(* Sparrow's recursive weak topological order ([get_order1]): a component of
   size s gets head order [order + 3s]; the components after it are numbered
   from [head order + 1]; then the head's incoming edges are cut and the
   component's interior is decomposed from [order]. *)
let order_arrays t sccs =
  let count = Array.length t.succ in
  let orders = Array.make count (-1)
  and heads = Array.make count false
  and head_orders = Array.make count (-1) in
  let reverse rows =
    let last = Array.length rows - 1 in
    for i = 0 to (Array.length rows / 2) - 1 do
      let row = rows.(i) in
      rows.(i) <- rows.(last - i);
      rows.(last - i) <- row
    done;
    rows
  in
  let rec get_order sccs offset parent order =
    if offset = Array.length sccs then order
    else
      let scc = sccs.(offset) in
      let size = Array.length scc in
      if size > 1 then begin
        let headorder = order + (3 * size) in
        let self = fresh t in
        Array.iter (fun v -> t.mark_self.(v) <- self) scc;
        let head = head t scc self parent in
        heads.(head) <- true;
        head_orders.(head) <- headorder;
        ignore (get_order sccs (offset + 1) parent (headorder + 1));
        let pid = fresh t in
        Array.iter (fun v -> t.mark_parent.(v) <- pid) scc;
        let inner =
          components_of t ~descending:true scc
            (fun w -> t.mark_parent.(w) = pid)
            head
          |> reverse
        in
        get_order inner 0 (Some pid) order
      end
      else begin
        orders.(scc.(0)) <- order;
        get_order sccs (offset + 1) parent (order + 1)
      end
  in
  ignore (get_order sccs 0 None 0);
  (orders, heads, head_orders)

type decomposition = {
  orders : int array; (* every vertex *)
  heads : bool array; (* loop heads, including self-loop vertices *)
  head_orders : int array; (* -1: none *)
}

(* [successors.(v)]: ascending, duplicate-free.  [touched.(v)]: [v] is an
   endpoint of some edge.  Untouched vertices get trailing orders in
   ascending number. *)
let decompose successors touched =
  let count = Array.length successors in
  let t = make count successors in
  let member_count =
    Array.fold_left (fun n b -> if b then n + 1 else n) 0 touched
  in
  let members = Array.make member_count 0 and next = ref 0 in
  for i = 0 to count - 1 do
    if touched.(i) then begin
      members.(!next) <- i;
      incr next
    end
  done;
  let components =
    components_of t ~descending:false members (fun _ -> true) (-1)
  in
  let sccs =
    Array.init (Array.length components) (fun i ->
        components.(Array.length components - 1 - i))
  in
  let orders, heads, head_orders = order_arrays t sccs in
  Array.iteri
    (fun i succ -> if Array.exists (( = ) i) succ then heads.(i) <- true)
    successors;
  let highest = Array.fold_left max 0 orders in
  let next = ref (highest + 1) in
  Array.iteri
    (fun i o ->
      if o < 0 then begin
        orders.(i) <- !next;
        incr next
      end)
    orders;
  { orders; heads; head_orders }
