import CasperLean.Blocks.SquareTransposerInitialization
import CasperLean.Blocks.SquareTransposerComplete

/-!
# Source drawing and executable interface bridges

These statements connect the source-indexed wiring functions in `Config` to
the registers and ports actually used by `runAt` and `runFamily`. They are
structural facts about the represented circuit, not an unproved transfer from
`Netlist.run`, a MATLAB compiler, or a vendor simulator.
-/

namespace Casper.Blocks.SquareTransposer

/-- Looking up a source-wired barrel input recovers exactly its source lane. -/
theorem source_front_inverse (n q : Nat) (hq : q < laneCount n) :
    negResidue (laneCount n) (barrelInputLane n q) = q := by
  unfold negResidue
  rw [Nat.mod_eq_of_lt (barrel_input_lane_bounded n q)]
  exact barrel_input_permutation_involutive n q hq

/-- Literal front wiring: source lane q goes through q registers and then to
barrel input port `3 + (-q mod N)`. -/
theorem frontPacket_source_wire (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t q : Nat) (hq : q < laneCount n) :
    (frontPacket n async initial input t).data (barrelInputLane n q) =
      registerOutput (frontDelay q) initial (inputService async input)
        (fun s => input.data s q) t := by
  simp only [frontPacket, source_front_inverse n q hq, frontDelay]

theorem frontPacket_zero_direct (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) :
    (frontPacket n async initial input t).data 0 = input.data t 0 := by
  simp only [frontPacket, negResidue_zero, registerOutput_zero]

/-- The callback's `N-(q+1)` is exactly the runner's register depth. -/
theorem backDelay_eq_runner_depth (n q : Nat) :
    backDelay n q = laneCount n - 1 - q := by
  unfold backDelay
  omega

theorem runAt_data_source_wire (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) (o : Fin (laneCount n)) :
    (runAt n async initial input t).data o =
      registerOutput (backDelay n o.val) initial (backEnable n async initial input)
        (fun s => (barrelTrace n async initial input s).data o.val) t := by
  rw [backDelay_eq_runner_depth]
  rfl

theorem runAt_last_lane_direct (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) (o : Fin (laneCount n))
    (ho : o.val = laneCount n - 1) :
    (runAt n async initial input t).data o =
      (barrelTrace n async initial input t).data o.val := by
  rw [runAt_data_source_wire, ho, back_last_is_direct, registerOutput_zero]

/-- Sync uses the same back-service control and its source N-1 delay. -/
theorem runAt_sync_source_wire (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) :
    (runAt n async initial input t).sync =
      (backEnable n async initial input t && registerOutput (syncDelay n) false (backEnable n async initial input)
        (fun s => (barrelTrace n async initial input s).sync) t) := rfl

theorem barrelTrace_source_latency (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) :
    barrelTrace n async initial input t =
      barrelPipeline (laneCount n) initial (barrelLatency n)
        (frontPacket n async initial input) t := rfl

/-- Selector width is enforced by the executable down counter, not assumed. -/
theorem frontPacket_selector_width (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) :
    (frontPacket n async initial input t).selector < 2 ^ n := by
  exact counterRun_bounded (laneCount_pos n) (inputService async input) input.sync t

theorem frontPacket_control_source_wires (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) :
    (frontPacket n async initial input t).selector =
      counterRun (laneCount n) (inputService async input) input.sync t ∧
    (frontPacket n async initial input t).sync = (input.sync t && inputService async input t) ∧
    (frontPacket n async initial input t).enable = inputService async input t := by
  exact ⟨rfl, rfl, rfl⟩

/-- Source one-based port q+2 is list position q+1. -/
theorem public_payload_slot (async : Bool) (out : CircuitOutput α n)
    (q : Fin (laneCount n)) :
    (publicValues async out)[q.val + 1]? = some (.payload (out.data q)) := by
  simp only [publicValues, List.cons_append, List.nil_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simp)]
  simp

theorem public_async_valid_last (out : CircuitOutput α n) :
    (publicValues true out)[laneCount n + 1]? = some (.control (out.valid.getD false)) := by
  simp only [publicValues, ↓reduceIte, List.cons_append, List.nil_append,
    List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem public_synchronous_no_extra_slot (out : CircuitOutput α n) :
    (publicValues false out)[laneCount n + 1]? = none := by
  simp [publicValues]

theorem source_input_payload_port (n : Nat) (async : Bool) (q : Fin (laneCount n)) :
    (populatedInputPorts n async)[q.val + 1]? =
      some ⟨"in" ++ Nat.repr q.val, q.val + 2⟩ := by
  simp only [populatedInputPorts, List.cons_append, List.nil_append,
    List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simp), List.getElem?_map,
    List.getElem?_range q.isLt]
  rfl

theorem source_output_payload_port (n : Nat) (async : Bool) (q : Fin (laneCount n)) :
    (populatedOutputPorts n async)[q.val + 1]? =
      some ⟨"out" ++ Nat.repr q.val, q.val + 2⟩ := by
  simp only [populatedOutputPorts, List.cons_append, List.nil_append,
    List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simp), List.getElem?_map,
    List.getElem?_range q.isLt]
  rfl

theorem source_async_valid_port (n : Nat) :
    (populatedOutputPorts n true)[laneCount n + 1]? =
      some ⟨"dvalid", laneCount n + 2⟩ := by
  simp only [populatedOutputPorts, ↓reduceIte, List.cons_append, List.nil_append,
    List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem source_async_enable_port (n : Nat) :
    (populatedInputPorts n true)[laneCount n + 1]? =
      some ⟨"en", laneCount n + 2⟩ := by
  simp only [populatedInputPorts, ↓reduceIte, List.cons_append, List.nil_append,
    List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by simp)]
  simp

/-- The source port descriptor and the actual output list agree lane by lane. -/
theorem public_payload_port_correspondence (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) (q : Fin (laneCount n)) :
    (populatedOutputPorts n async)[q.val + 1]? =
      some ⟨"out" ++ Nat.repr q.val, q.val + 2⟩ ∧
    (publicValues async (runAt n async initial input t))[q.val + 1]? =
      some (.payload ((runAt n async initial input t).data q)) :=
  ⟨source_output_payload_port n async q, public_payload_slot async _ q⟩

/-- The empty resolved drawing has no ports and no public values, including
async on. It is not the internal zero-stage barrel identity. -/
theorem source_empty_public_interface (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) :
    resolve ⟨0, async⟩ = .empty ∧
    inputPorts (resolve ⟨0, async⟩) = [] ∧
    outputPorts (resolve ⟨0, async⟩) = [] ∧
    runFamily ⟨0, async⟩ initial input t = .ok [] := by
  simp [resolve, inputPorts, outputPorts, runFamily]

/-- Main structural bridge: source front and back depths, reversal wiring,
sync path and selector width all describe the executed populated circuit. -/
theorem populated_source_wiring (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) (q : Fin (laneCount n)) :
    (frontPacket n async initial input t).data (barrelInputLane n q.val) =
      registerOutput (frontDelay q.val) initial (inputService async input)
        (fun s => input.data s q.val) t ∧
    (runAt n async initial input t).data q =
      registerOutput (backDelay n q.val) initial (backEnable n async initial input)
        (fun s => (barrelTrace n async initial input s).data q.val) t ∧
    (runAt n async initial input t).sync =
      (backEnable n async initial input t && registerOutput (syncDelay n) false (backEnable n async initial input)
        (fun s => (barrelTrace n async initial input s).sync) t) ∧
    (frontPacket n async initial input t).selector < 2 ^ n :=
  ⟨frontPacket_source_wire n async initial input t q.val q.isLt,
    runAt_data_source_wire n async initial input t q,
    runAt_sync_source_wire n async initial input t,
    frontPacket_selector_width n async initial input t⟩

/-! ## Hierarchical generated graph
Indices q and g are zero based. The labels on muxes and slices are one based.
Node properties are explicit assignments. Missing Port means implicit numbering.
The two calls for dvi update a single node. -/
structure Node where
  name : String
  source : String
  position : List Nat
  params : List (String × String)

structure Wire where
  src : String
  outPort : Nat
  dst : String
  inPort : Nat

structure Graph where
  nodes : List Node
  wires : List Wire

structure Child where
  name : String
  barrel : Bool
  size : Nat
  async : Bool
  position : List Nat

def delayCalls (a : Bool) : List Node :=
  (if a then [⟨"dvi", "built-in/inport", [40,73,70,87], [("Port","2")]⟩] else []) ++
  [⟨"din", "built-in/inport", if a then [25,28,55,42] else [25,43,55,57], [("Port","1")]⟩] ++
  (if a then [⟨"dvi", "built-in/inport", [25,58,55,72], [("Port","2")]⟩] else []) ++
  [⟨"dout", "built-in/outport", [165,43,195,57], [("Port","1")]⟩,
   ⟨"dly", "xbsIndex_r4/Delay", [80,20,140,80],
     [("latency","double(DelayLen)"), ("en",checkbox a), ("reg_retiming","on")]⟩]

def delayGraph (len : Nat) (a : Bool) : Graph :=
  if len == 0 then ⟨[], []⟩ else
  ⟨(delayCalls a).drop (if a then 1 else 0),
    [⟨"din",1,"dly",1⟩, ⟨"dly",1,"dout",1⟩] ++ (if a then [⟨"dvi",1,"dly",2⟩] else [])⟩

def muxNode (i j : Nat) : Node :=
  ⟨muxName i j, "xbsIndex_r4/Mux", [15+150*j,67+80*i,40+150*j,133+80*i], [("latency","1")]⟩

def barrelLane (n i : Nat) : List Node :=
  [⟨"In" ++ i.repr, "built-in/inport", [15,i*80+95,45,109+80*i], []⟩,
   ⟨"Out" ++ i.repr, "built-in/outport", [15+150*(n+1),95+i*80,45+150*(n+1),109+80*i], []⟩] ++
    (List.range n).map (fun j => muxNode i (j+1))

def groupCount (n : Nat) : Nat := (laneCount n + 1023) / 1024

def sliceNode (j g : Nat) : Node :=
  let x := 85 + 150*(j-1)
  let y := 91 + 80*(1024*g)
  ⟨sliceName j (g+1), "xbsIndex_r4/Slice", [x,y,x+45,y+28], [("bit1","-" ++ (j-1).repr)]⟩

def barrelNodes (n : Nat) (a : Bool) : List Node :=
  let N := laneCount n
  let y := (N+1)*80
  let z := (N+2)*80
  [⟨"sel", "built-in/inport", [15,23,45,37], [("Port","1")]⟩,
   ⟨"sync_in", "built-in/inport", [15,y+95,45,109+y], [("Port","2")]⟩,
   ⟨"sync_out", "built-in/outport", [135,y+95,165,109+y], [("Port","1")]⟩,
   ⟨"Delay_sync", "xbsIndex_r4/Delay", [75,y+95,105,109+y],
     [("reg_retiming","on"), ("latency",n.repr)]⟩] ++
  (List.range N).flatMap (fun q => barrelLane n (q+1)) ++
  (List.range (n-1)).map (fun r =>
    ⟨"Delay" ++ (r+1).repr, "xbsIndex_r4/Delay", [15+150*(r+1),15,45+150*(r+1),45],
      [("reg_retiming","on")]⟩) ++
  (List.range n).flatMap (fun r => (List.range (groupCount n)).map (sliceNode (r+1))) ++
  if a then
    [⟨"en", "built-in/inport", [15,z+95,45,109+z], [("Port",(N+3).repr)]⟩,
     ⟨"dvalid", "built-in/outport", [135,z+95,165,109+z], [("Port",(N+2).repr)]⟩,
     ⟨"den", "xbsIndex_r4/Delay", [75,z+95,105,109+z],
       [("reg_retiming","on"), ("latency",n.repr)]⟩]
  else []

def groupWidth (n g : Nat) : Nat := min 1024 (laneCount n - 1024*g)

def sliceWires (n j g : Nat) : List Wire :=
  let src := if j == 1 then "sel" else "Delay" ++ (j-1).repr
  let s := sliceName j (g+1)
  ⟨src,1,s,1⟩ :: (List.range (groupWidth n g)).map
    (fun r => ⟨s,1,muxName (1024*g+r+1) j,1⟩)

def switchedLane (n q j : Nat) : Nat :=
  ((Int.ofNat q - Int.ofNat (laneCount n / 2^j)) % Int.ofNat (laneCount n)).toNat + 1

def edgeWires (n q : Nat) : List Wire :=
  let i := q+1
  [⟨"In" ++ i.repr,1,muxName i 1,2⟩,
   ⟨"In" ++ i.repr,1,muxName (switchedLane n q 1) 1,3⟩,
   ⟨muxName i n,1,"Out" ++ i.repr,1⟩]

def innerWires (n q j : Nat) : List Wire :=
  [⟨muxName (q+1) j,1,muxName (q+1) (j+1),2⟩,
   ⟨muxName (q+1) j,1,muxName (switchedLane n q (j+1)) (j+1),3⟩]

def barrelWires (n : Nat) (a : Bool) : List Wire :=
  [⟨"sync_in",1,"Delay_sync",1⟩, ⟨"Delay_sync",1,"sync_out",1⟩] ++
  (if n > 1 then [⟨"sel",1,"Delay1",1⟩] else []) ++
  (List.range (n-2)).map (fun r => ⟨"Delay" ++ (r+1).repr,1,"Delay" ++ (r+2).repr,1⟩) ++
  (List.range n).flatMap (fun r => (List.range (groupCount n)).flatMap (sliceWires n (r+1))) ++
  (List.range (laneCount n)).flatMap (edgeWires n) ++
  (List.range (laneCount n)).flatMap (fun q =>
    (List.range (n-1)).flatMap (fun r => innerWires n q (r+1))) ++
  if a then [⟨"en",1,"den",1⟩, ⟨"den",1,"dvalid",1⟩] else []

def barrelGraph (n : Nat) (a : Bool) : Graph :=
  if n == 0 then ⟨[], []⟩ else ⟨barrelNodes n a, barrelWires n a⟩

def laneChildren (n : Nat) (a : Bool) (q : Nat) : List Child :=
  (if q == 0 then [] else
    [⟨"df" ++ q.repr, false, frontDelay q, a, [70,q*50+148,100,q*50+172]⟩]) ++
  if backDelay n q == 0 then [] else
    [⟨"db" ++ q.repr, false, backDelay n q, a, [370,q*50+108,400,q*50+132]⟩]

def children (n : Nat) (a : Bool) : List Child :=
  if n == 0 then [] else
    [⟨"dsync", false, syncDelay n, a, [370,52,400,78]⟩,
     ⟨"barrel_switcher", true, n, a, [245,22,305,22+(laneCount n+2)*50]⟩] ++
    (List.range (laneCount n)).flatMap (laneChildren n a)

def childNode (c : Child) : Node :=
  if c.barrel then
    ⟨c.name, "casper_library_reorder/barrel_switcher", c.position,
      [("async",checkbox c.async), ("n_inputs",c.size.repr)]⟩
  else
    ⟨c.name, "casper_library_delays/delay_slr", c.position,
      [("DelayLen",c.size.repr), ("async",checkbox c.async)]⟩

def parentPorts (n : Nat) (a : Bool) : List Node :=
  let N := laneCount n
  [⟨"sync", "built-in/inport", [15,103,45,117], [("Port","1")]⟩,
   ⟨"sync_out", "built-in/outport", [455,58,485,72], [("Port","1")]⟩] ++
  (if a then
    [⟨"en", "built-in/inport", [15,(N+1)*50+153,45,167+50*(N+1)], [("Port",(N+2).repr)]⟩,
     ⟨"dvalid", "built-in/outport", [415,113+N*50,445,127+50*N], [("Port",(N+2).repr)]⟩]
   else []) ++
  (List.range N).flatMap (fun q =>
    [⟨"in" ++ q.repr, "built-in/inport", [15,q*50+153,45,167+50*q], [("Port",(q+2).repr)]⟩,
     ⟨"out" ++ q.repr, "built-in/outport", [415,113+q*50,445,127+50*q], [("Port",(q+2).repr)]⟩])

def syncGates : List Node :=
  let params := [("logical_function","AND"), ("inputs","2"), ("latency","0")]
  [⟨"sync_en", "xbsIndex_r4/Logical", [115,44,145,76], params⟩,
   ⟨"sync_valid", "xbsIndex_r4/Logical", [410,50,440,80], params⟩]

def generatedNodes (n : Nat) (a : Bool) : List Node :=
  if n == 0 then [] else
  parentPorts n a ++
  [⟨"counter", "xbsIndex_r4/Counter", [180,44,220,76], [("cnt_type","Free Running"),
    ("n_bits","n_inputs"), ("arith_type","Unsigned"), ("rst","on"), ("en",checkbox a),
    ("operation","Down")]⟩] ++ (children n a).map childNode ++ (if a then syncGates else [])

def laneWires (n : Nat) (a : Bool) (q : Nat) : List Wire :=
  let b := "barrel_switcher"
  let df := "df" ++ q.repr
  let db := "db" ++ q.repr
  let src := "in" ++ q.repr
  let dst := "out" ++ q.repr
  let port := barrelInputPort n q
  (if q == 0 then [⟨src,1,b,port⟩] else
    [⟨src,1,df,1⟩, ⟨df,1,b,port⟩] ++ (if a then [⟨"en",1,df,2⟩] else [])) ++
  if backDelay n q == 0 then [⟨b,q+2,dst,1⟩] else
    [⟨b,q+2,db,1⟩, ⟨db,1,dst,1⟩] ++ (if a then [⟨b,laneCount n+2,db,2⟩] else [])

def generatedWires (n : Nat) (a : Bool) : List Wire :=
  if n == 0 then [] else
  let b := "barrel_switcher"
  [⟨"counter",1,b,1⟩, ⟨b,1,"dsync",1⟩] ++
  (List.range (laneCount n)).flatMap (laneWires n a) ++
  if a then [⟨"sync",1,"sync_en",1⟩, ⟨"en",1,"sync_en",2⟩,
      ⟨"sync_en",1,"counter",1⟩, ⟨"sync_en",1,b,2⟩, ⟨"en",1,"counter",2⟩, ⟨"en",1,b,laneCount n+3⟩,
    ⟨b,laneCount n+2,"dvalid",1⟩, ⟨b,laneCount n+2,"dsync",2⟩,
      ⟨"dsync",1,"sync_valid",1⟩, ⟨b,laneCount n+2,"sync_valid",2⟩, ⟨"sync_valid",1,"sync_out",1⟩]
    else [⟨"sync",1,"counter",1⟩, ⟨"sync",1,b,2⟩, ⟨"dsync",1,"sync_out",1⟩]

def expand (c : Child) : Graph :=
  if c.barrel then barrelGraph c.size c.async else delayGraph c.size c.async

structure Hierarchy where
  root : Graph
  nested : List (String × Graph)

def generatedGraph (n : Nat) (a : Bool) : Hierarchy :=
  ⟨⟨generatedNodes n a, generatedWires n a⟩, (children n a).map (fun c => (c.name, expand c))⟩

/-! ## Exact ordered inventories and assignments -/

theorem delayCalls_exact (a : Bool) :
    delayCalls a = (
    (if a then [⟨"dvi", "built-in/inport", [40,73,70,87], [("Port","2")]⟩] else []) ++
    [⟨"din", "built-in/inport", if a then [25,28,55,42] else [25,43,55,57], [("Port","1")]⟩] ++
    (if a then [⟨"dvi", "built-in/inport", [25,58,55,72], [("Port","2")]⟩] else []) ++
    [⟨"dout", "built-in/outport", [165,43,195,57], [("Port","1")]⟩,
     ⟨"dly", "xbsIndex_r4/Delay", [80,20,140,80],
       [("latency","double(DelayLen)"), ("en",checkbox a), ("reg_retiming","on")]⟩]) := rfl

theorem delayGraph_exact (len : Nat) (a : Bool) :
    delayGraph len a = (
    if len == 0 then ⟨[], []⟩ else
    ⟨(delayCalls a).drop (if a then 1 else 0),
      [⟨"din",1,"dly",1⟩, ⟨"dly",1,"dout",1⟩] ++ (if a then [⟨"dvi",1,"dly",2⟩] else [])⟩) := rfl

theorem muxNode_exact (i j : Nat) :
    muxNode i j = (
    ⟨muxName i j, "xbsIndex_r4/Mux", [15+150*j,67+80*i,40+150*j,133+80*i], [("latency","1")]⟩) := rfl

theorem barrelLane_exact (n i : Nat) :
    barrelLane n i = (
    [⟨"In" ++ i.repr, "built-in/inport", [15,i*80+95,45,109+80*i], []⟩,
     ⟨"Out" ++ i.repr, "built-in/outport", [15+150*(n+1),95+i*80,45+150*(n+1),109+80*i], []⟩] ++
      (List.range n).map (fun j => muxNode i (j+1))) := rfl

theorem groupCount_exact (n : Nat) :
    groupCount n = (
    (laneCount n + 1023) / 1024) := rfl

theorem sliceNode_exact (j g : Nat) :
    sliceNode j g = (
    let x := 85 + 150*(j-1)
    let y := 91 + 80*(1024*g)
    ⟨("Slice" ++ (j.repr ++ "_" ++ (g+1).repr)), "xbsIndex_r4/Slice", [x,y,x+45,y+28], [("bit1","-" ++ (j-1).repr)]⟩) := rfl

theorem barrelNodes_exact (n : Nat) (a : Bool) :
    barrelNodes n a = (
    let N := laneCount n
    let y := (N+1)*80
    let z := (N+2)*80
    [⟨"sel", "built-in/inport", [15,23,45,37], [("Port","1")]⟩,
     ⟨"sync_in", "built-in/inport", [15,y+95,45,109+y], [("Port","2")]⟩,
     ⟨"sync_out", "built-in/outport", [135,y+95,165,109+y], [("Port","1")]⟩,
     ⟨"Delay_sync", "xbsIndex_r4/Delay", [75,y+95,105,109+y],
       [("reg_retiming","on"), ("latency",n.repr)]⟩] ++
    (List.range N).flatMap (fun q => barrelLane n (q+1)) ++
    (List.range (n-1)).map (fun r =>
      ⟨"Delay" ++ (r+1).repr, "xbsIndex_r4/Delay", [15+150*(r+1),15,45+150*(r+1),45],
        [("reg_retiming","on")]⟩) ++
    (List.range n).flatMap (fun r => (List.range (groupCount n)).map (sliceNode (r+1))) ++
    if a then
      [⟨"en", "built-in/inport", [15,z+95,45,109+z], [("Port",(N+3).repr)]⟩,
       ⟨"dvalid", "built-in/outport", [135,z+95,165,109+z], [("Port",(N+2).repr)]⟩,
       ⟨"den", "xbsIndex_r4/Delay", [75,z+95,105,109+z],
         [("reg_retiming","on"), ("latency",n.repr)]⟩]
    else []) := rfl

theorem groupWidth_exact (n g : Nat) :
    groupWidth n g = (
    min 1024 (laneCount n - 1024*g)) := rfl

theorem sliceWires_exact (n j g : Nat) :
    sliceWires n j g = (
    let src := if j == 1 then "sel" else "Delay" ++ (j-1).repr
    let s := ("Slice" ++ (j.repr ++ "_" ++ (g+1).repr))
    ⟨src,1,s,1⟩ :: (List.range (groupWidth n g)).map
      (fun r => ⟨s,1,muxName (1024*g+r+1) j,1⟩)) := rfl

theorem switchedLane_exact (n q j : Nat) :
    switchedLane n q j = (
    ((Int.ofNat q - Int.ofNat (laneCount n / 2^j)) % Int.ofNat (laneCount n)).toNat + 1) := rfl

theorem edgeWires_exact (n q : Nat) :
    edgeWires n q = (
    let i := q+1
    [⟨"In" ++ i.repr,1,muxName i 1,2⟩,
     ⟨"In" ++ i.repr,1,muxName (switchedLane n q 1) 1,3⟩,
     ⟨muxName i n,1,"Out" ++ i.repr,1⟩]) := rfl

theorem innerWires_exact (n q j : Nat) :
    innerWires n q j = (
    [⟨muxName (q+1) j,1,muxName (q+1) (j+1),2⟩,
     ⟨muxName (q+1) j,1,muxName (switchedLane n q (j+1)) (j+1),3⟩]) := rfl

theorem barrelWires_exact (n : Nat) (a : Bool) :
    barrelWires n a = (
    [⟨"sync_in",1,"Delay_sync",1⟩, ⟨"Delay_sync",1,"sync_out",1⟩] ++
    (if n > 1 then [⟨"sel",1,"Delay1",1⟩] else []) ++
    (List.range (n-2)).map (fun r => ⟨"Delay" ++ (r+1).repr,1,"Delay" ++ (r+2).repr,1⟩) ++
    (List.range n).flatMap (fun r => (List.range (groupCount n)).flatMap (sliceWires n (r+1))) ++
    (List.range (laneCount n)).flatMap (edgeWires n) ++
    (List.range (laneCount n)).flatMap (fun q =>
      (List.range (n-1)).flatMap (fun r => innerWires n q (r+1))) ++
    if a then [⟨"en",1,"den",1⟩, ⟨"den",1,"dvalid",1⟩] else []) := rfl

theorem barrelGraph_exact (n : Nat) (a : Bool) :
    barrelGraph n a = (
    if n == 0 then ⟨[], []⟩ else ⟨barrelNodes n a, barrelWires n a⟩) := rfl

theorem laneChildren_exact (n : Nat) (a : Bool) (q : Nat) :
    laneChildren n a q = (
    (if q == 0 then [] else
      [⟨"df" ++ q.repr, false, q, a, [70,q*50+148,100,q*50+172]⟩]) ++
    if (laneCount n - (q+1)) == 0 then [] else
      [⟨"db" ++ q.repr, false, (laneCount n - (q+1)), a, [370,q*50+108,400,q*50+132]⟩]) := rfl

theorem children_exact (n : Nat) (a : Bool) :
    children n a = (
    if n == 0 then [] else
      [⟨"dsync", false, (laneCount n - 1), a, [370,52,400,78]⟩,
       ⟨"barrel_switcher", true, n, a, [245,22,305,22+(laneCount n+2)*50]⟩] ++
      (List.range (laneCount n)).flatMap (laneChildren n a)) := rfl

theorem childNode_exact (c : Child) :
    childNode c = (
    if c.barrel then
      ⟨c.name, "casper_library_reorder/barrel_switcher", c.position,
        [("async",checkbox c.async), ("n_inputs",c.size.repr)]⟩
    else
      ⟨c.name, "casper_library_delays/delay_slr", c.position,
        [("DelayLen",c.size.repr), ("async",checkbox c.async)]⟩) := rfl

theorem parentPorts_exact (n : Nat) (a : Bool) :
    parentPorts n a = (
    let N := laneCount n
    [⟨"sync", "built-in/inport", [15,103,45,117], [("Port","1")]⟩,
     ⟨"sync_out", "built-in/outport", [455,58,485,72], [("Port","1")]⟩] ++
    (if a then
      [⟨"en", "built-in/inport", [15,(N+1)*50+153,45,167+50*(N+1)], [("Port",(N+2).repr)]⟩,
       ⟨"dvalid", "built-in/outport", [415,113+N*50,445,127+50*N], [("Port",(N+2).repr)]⟩]
     else []) ++
    (List.range N).flatMap (fun q =>
      [⟨"in" ++ q.repr, "built-in/inport", [15,q*50+153,45,167+50*q], [("Port",(q+2).repr)]⟩,
       ⟨"out" ++ q.repr, "built-in/outport", [415,113+q*50,445,127+50*q], [("Port",(q+2).repr)]⟩])) := rfl

theorem generatedNodes_exact (n : Nat) (a : Bool) :
    generatedNodes n a = (
    if n == 0 then [] else
    parentPorts n a ++
    [⟨"counter", "xbsIndex_r4/Counter", [180,44,220,76], [("cnt_type","Free Running"),
      ("n_bits","n_inputs"), ("arith_type","Unsigned"), ("rst","on"), ("en",checkbox a),
      ("operation","Down")]⟩] ++ (children n a).map childNode ++ (if a then syncGates else [])) := rfl

theorem laneWires_exact (n : Nat) (a : Bool) (q : Nat) :
    laneWires n a q = (
    let b := "barrel_switcher"
    let df := "df" ++ q.repr
    let db := "db" ++ q.repr
    let src := "in" ++ q.repr
    let dst := "out" ++ q.repr
    let port := ((laneCount n - q) % laneCount n + 3)
    (if q == 0 then [⟨src,1,b,port⟩] else
      [⟨src,1,df,1⟩, ⟨df,1,b,port⟩] ++ (if a then [⟨"en",1,df,2⟩] else [])) ++
    if (laneCount n - (q+1)) == 0 then [⟨b,q+2,dst,1⟩] else
      [⟨b,q+2,db,1⟩, ⟨db,1,dst,1⟩] ++ (if a then [⟨b,laneCount n+2,db,2⟩] else [])) := rfl

theorem generatedWires_exact (n : Nat) (a : Bool) :
    generatedWires n a = (
    if n == 0 then [] else
    let b := "barrel_switcher"
    [⟨"counter",1,b,1⟩, ⟨b,1,"dsync",1⟩] ++
    (List.range (laneCount n)).flatMap (laneWires n a) ++
    if a then [⟨"sync",1,"sync_en",1⟩, ⟨"en",1,"sync_en",2⟩,
      ⟨"sync_en",1,"counter",1⟩, ⟨"sync_en",1,b,2⟩, ⟨"en",1,"counter",2⟩, ⟨"en",1,b,laneCount n+3⟩,
      ⟨b,laneCount n+2,"dvalid",1⟩, ⟨b,laneCount n+2,"dsync",2⟩,
      ⟨"dsync",1,"sync_valid",1⟩, ⟨b,laneCount n+2,"sync_valid",2⟩, ⟨"sync_valid",1,"sync_out",1⟩]
    else [⟨"sync",1,"counter",1⟩, ⟨"sync",1,b,2⟩, ⟨"dsync",1,"sync_out",1⟩]) := rfl

theorem expand_exact (c : Child) :
    expand c = (
    if c.barrel then barrelGraph c.size c.async else delayGraph c.size c.async) := rfl

theorem generatedGraph_exact (n : Nat) (a : Bool) :
    generatedGraph n a = (
    ⟨⟨generatedNodes n a, generatedWires n a⟩, (children n a).map (fun c => (c.name, expand c))⟩) := rfl

theorem group_coverage (n q : Nat) (hq : q < laneCount n) :
    q / 1024 < groupCount n ∧ q % 1024 < groupWidth n (q / 1024) ∧
    1024 * (q / 1024) + q % 1024 = q ∧
    ∀ g r, r < groupWidth n g → q = 1024*g + r → g = q / 1024 ∧ r = q % 1024 := by
  unfold groupCount groupWidth
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro g r h he
  omega

theorem slice_fanout (n j g : Nat) :
    (sliceWires n j g).length = 1 + min 1024 (laneCount n - 1024*g) ∧
    (sliceWires n j g).tail.length ≤ 1024 := by
  simp [sliceWires, groupWidth, Nat.add_comm]
  omega

theorem mux_in_hierarchy (n q r : Nat) (a : Bool) (hq : q < laneCount n) (hr : r < n) :
    ("barrel_switcher", barrelGraph n a) ∈ (generatedGraph n a).nested ∧
    muxNode (q+1) (r+1) ∈ (barrelGraph n a).nodes ∧
    Wire.mk (sliceName (r+1) (q/1024+1)) 1 (muxName (q+1) (r+1)) 1 ∈
      (barrelGraph n a).wires := by
  have hn : (n == 0) = false := by simp; omega
  obtain ⟨hg, hw, he, _⟩ := group_coverage n q hq
  simp only [generatedGraph, children, barrelGraph, hn, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [expand, barrelGraph, hn]⟩
  · unfold barrelNodes
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨q, List.mem_range.mpr hq, ?_⟩
    exact List.mem_append_right _ (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩)
  · unfold barrelWires
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, List.mem_flatMap.mpr
      ⟨q / 1024, List.mem_range.mpr hg, List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨q % 1024, List.mem_range.mpr hw, ?_⟩)⟩⟩
    simp only [he]

theorem wrapped_switch_inverse (n q j : Nat) (hq : q < laneCount n) (hj : j ≤ n) :
    1 ≤ switchedLane n q j ∧ switchedLane n q j ≤ laneCount n ∧
    (switchedLane n q j - 1 + 2^(n-j)) % laneCount n = q := by
  have hp : (0 : Int) < ↑(laneCount n) := by exact_mod_cast laneCount_pos n
  let x := (q : Int) - ↑(2^(n-j) : Nat)
  have h0 := Int.emod_nonneg x (show (laneCount n : Int) ≠ 0 by omega)
  have hlt := Int.emod_lt_of_pos x hp
  have hd : laneCount n / 2^j = 2^(n-j) := Nat.pow_div hj (by decide)
  unfold switchedLane
  rw [hd]
  change 1 ≤ (x % ↑(laneCount n)).toNat + 1 ∧ (x % ↑(laneCount n)).toNat + 1 ≤ laneCount n ∧ _
  refine ⟨by omega, by omega, ?_⟩
  change ((x % ↑(laneCount n)).toNat + 1 - 1 + 2^(n-j)) % laneCount n = q
  rw [Nat.add_sub_cancel]
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.natCast_add, Int.toNat_of_nonneg h0, Int.emod_add_emod,
      show x + ↑(2^(n-j) : Nat) = (q : Int) by unfold x; omega,
      ← Int.natCast_emod, Nat.mod_eq_of_lt hq]

theorem mux_stage_source (n q j : Nat) (hq : q < laneCount n) (hj : j ≤ n)
    (p : BarrelPacket α) (h : p.selector.testBit (n-j) = true) :
    (muxStage (laneCount n) (n-j) p).data (switchedLane n q j - 1) = p.data q := by
  simp only [muxStage, muxOffset, h, ↓reduceIte, (wrapped_switch_inverse n q j hq hj).2.2]

theorem barrel_child_collision_free (n : Nat) (a : Bool) (hn : 0 < n)
    (i j k l : Nat) (hi : validMuxLocation n i j) (hk : validMuxLocation n k l) :
    ("barrel_switcher", barrelGraph n a) ∈ (generatedGraph n a).nested ∧
    muxNode i j ∈ (barrelGraph n a).nodes ∧ muxNode k l ∈ (barrelGraph n a).nodes ∧
    ((muxNode i j).name = (muxNode k l).name ↔ i = k ∧ j = l) := by
  have hm (x y : Nat) (h : validMuxLocation n x y) : muxNode x y ∈ (barrelGraph n a).nodes := by
    unfold validMuxLocation at h
    have := (mux_in_hierarchy n (x-1) (y-1) a (by omega) (by omega)).2.1
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ x), Nat.sub_add_cancel (by omega : 1 ≤ y)] at this
  exact ⟨(mux_in_hierarchy n 0 0 a (laneCount_pos n) hn).1, hm i j hi, hm k l hk,
    mux_names_collision_free_iff i j k l⟩

/-! A child site supplies independent fresh and existing helper contexts.
Only the direct matched handle selects an existing cache. On a forced
mismatch the old implementation survives and its callback remains external. -/
structure Site where
  parent : String
  found : List FoundBlock
  link : Nat → Link
  force : Bool
  existing : Nat → Environment × Graph
  fresh : Environment

inductive ChildResult where
  | failed
  | retained (graph : Graph)
  | rebuilt (graph : Graph) (saved : SaveResult)
  | forced (prior : Graph)

def childCallback (c : Child) (e : Environment) (old : Graph) : ChildResult :=
  let g := if c.barrel then Generator.barrel else Generator.delay
  let args := explicitArgs g c.size c.async
  let plan := callback g e args
  match plan.redraw with
  | none => if plan.steps.contains .cached then .retained old else .failed
  | some p =>
    let graph := if c.barrel then barrelGraph p.nInputs.toNat p.async
                 else delayGraph p.nInputs.toNat p.async
    .rebuilt graph (saveState (deleteLines e) (serialized g args))

def visitChild (c : Child) (site : Site) : ChildResult :=
  let ref := (childNode c).source
  match reuseBlock site.parent c.name ref site.found site.link site.force true with
  | .multiple => .failed
  | .add _ | .replace .. => childCallback c {site.fresh with previous := none} ⟨[], []⟩
  | .keep h => .retained (site.existing h).2
  | .setParams h =>
    if ((linkSource (site.link h)).replace "\n" " ").toLower == ref.toLower then
      childCallback c (site.existing h).1 (site.existing h).2
    else .forced (site.existing h).2

def ChildResult.ok : ChildResult → Bool
  | .rebuilt _ (.write ..) | .retained _ => true
  | _ => false

/-- Forced reuse leaves the implementation external, but does not throw.
Only a child error stops the remaining calls. -/
def ChildResult.isError : ChildResult → Bool
  | .failed | .rebuilt _ .failed => true
  | _ => false

theorem child_error_not_ok (r : ChildResult) (h : r.isError = true) : r.ok = false := by
  cases r with
  | rebuilt _ saved => cases saved <;> first | rfl | contradiction
  | _ => first | rfl | contradiction

/-- Record each call in source order, including the call that raised an error. -/
def visitChildren (sites : String → Site) : List Child → List (String × ChildResult)
  | [] => []
  | c :: cs =>
    let result := visitChild c (sites c.name)
    (c.name, result) :: (if result.isError then [] else visitChildren sites cs)

theorem visitChildren_all_ok (sites : String → Site) (cs : List Child) :
    (visitChildren sites cs).all (·.2.ok) =
      cs.all (fun c => (visitChild c (sites c.name)).ok) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : (visitChild c (sites c.name)).isError = true
    · simp [visitChildren, child_error_not_ok _ h]
    · simp [visitChildren, h, ih]

theorem visitChildren_prefix (sites : String → Site) (prior rest : List Child)
    (h : ∀ c ∈ prior, (visitChild c (sites c.name)).isError = false) :
    visitChildren sites (prior ++ rest) =
      prior.map (fun c => (c.name, visitChild c (sites c.name))) ++ visitChildren sites rest := by
  induction prior with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, visitChildren, h c List.mem_cons_self, Bool.false_eq_true,
      ↓reduceIte, List.map_cons, ih (fun d hd => h d (List.mem_cons_of_mem _ hd))]

structure Attempt where
  decision : Decision
  drawing : Option Hierarchy
  visits : List (String × ChildResult)
  invalidated : Option Environment
  saved : Option SaveResult

def squareCallback (e : Environment) (args : List Value) (sites : String → Site) : Attempt :=
  let plan := callback .square e args
  match plan.redraw with
  | none => ⟨plan, none, [], none, none⟩
  | some p =>
    let n := p.nInputs.toNat
    let visits := visitChildren sites (children n p.async)
    let cleared := deleteLines e
    ⟨plan, some (generatedGraph n p.async), visits, some cleared,
      if visits.all (·.2.ok) then some (saveState cleared (serialized .square args)) else none⟩

theorem no_redraw (e : Environment) (args : List Value) (sites : String → Site)
    (h : (callback .square e args).redraw = none) :
    squareCallback e args sites = ⟨callback .square e args, none, [], none, none⟩ := by
  simp [squareCallback, h]

theorem typed_square_redraw (e : Environment) (args : List Value) (sites : String → Site)
    (p : Parameters) (h : (callback .square e args).redraw = some p) :
    let n := p.nInputs.toNat
    let visits := visitChildren sites (children n p.async)
    squareCallback e args sites =
      ⟨callback .square e args, some (generatedGraph n p.async), visits, some (deleteLines e),
        if visits.all (·.2.ok) then some (saveState (deleteLines e) (serialized .square args))
        else none⟩ := by simp [squareCallback, h]

theorem matching_child_reuses_cache (c : Child) (site : Site) (h : Nat)
    (one : handles site.parent c.name site.found = [h])
    (matchRef : ((linkSource (site.link h)).replace "\n" " ").toLower =
      (childNode c).source.toLower) :
    visitChild c site = childCallback c (site.existing h).1 (site.existing h).2 := by
  simp [visitChild, reuseBlock, one, matchRef]

theorem fresh_child_has_no_cache (c : Child) (site : Site)
    (empty : handles site.parent c.name site.found = []) :
    visitChild c site = childCallback c {site.fresh with previous := none} ⟨[], []⟩ := by
  simp [visitChild, reuseBlock, empty]

theorem stale_child_retained (c : Child) (site : Site) (h : Nat)
    (one : handles site.parent c.name site.found = [h]) (force : site.force = true)
    (diff : ((linkSource (site.link h)).replace "\n" " ").toLower ≠
      (childNode c).source.toLower) :
    visitChild c site = .forced (site.existing h).2 := by
  simp [visitChild, reuseBlock, one, force, diff]

theorem child_hit_keeps_graph (c : Child) (e : Environment) (old : Graph)
    (hit : sameState e (serialized (if c.barrel then .barrel else .delay)
      (explicitArgs (if c.barrel then .barrel else .delay) c.size c.async)) = .hit)
    (hm : c.barrel = false → e.mask = "delay_slr") :
    childCallback c e old = .retained old := by
  cases hb : c.barrel
  · simp [childCallback, hb, callback, maskType, hm hb, show sameState e (serialized .delay
      (explicitArgs .delay c.size c.async)) = .hit from by simpa [hb] using hit]
  · simp [childCallback, hb, callback, show sameState e (serialized .barrel
      (explicitArgs .barrel c.size c.async)) = .hit from by simpa [hb] using hit]


theorem child_keys_exact (g : Generator) (n : Nat) (a : Bool) :
    explicitArgs g n a = [textValue (sizeName g), number n, textValue "async",
      textValue (if a then "on" else "off")] := by cases a <;> rfl

theorem child_resolution (g : Generator) (n : Nat) (a : Bool) (pre : List Step) :
    (resolveCall g (serialized g (explicitArgs g n a)) pre).redraw = some ⟨n, a⟩ := by
  cases g <;> cases a <;> rfl

theorem child_rebuilt_on_miss (c : Child) (e : Environment) (old : Graph)
    (hm : e.mask = maskType (if c.barrel then .barrel else .delay))
    (miss : sameState e (serialized (if c.barrel then .barrel else .delay)
      (explicitArgs (if c.barrel then .barrel else .delay) c.size c.async)) = .miss) :
    let g := if c.barrel then Generator.barrel else Generator.delay
    let xs := serialized g (explicitArgs g c.size c.async)
    childCallback c e old = .rebuilt (expand c) (saveState (deleteLines e) xs) := by
  cases hb : c.barrel <;>
    simp [hb] at hm miss <;>
    simp [childCallback, hb, callback, hm, miss, child_resolution, expand]

theorem square_generated_on_miss (n : Nat) (a : Bool) (e : Environment) (sites : String → Site)
    (hm : e.mask = "square_transposer")
    (miss : sameState e (serialized .square (explicitArgs .square n a)) = .miss) :
    (squareCallback e (explicitArgs .square n a) sites).drawing = some (generatedGraph n a) := by
  simp [squareCallback, callback, hm, maskType, miss, child_resolution]

theorem replace_mismatched_child (c : Child) (site : Site) (h : Nat)
    (one : handles site.parent c.name site.found = [h]) (force : site.force = false)
    (diff : ((linkSource (site.link h)).replace "\n" " ").toLower ≠
      (childNode c).source.toLower) :
    visitChild c site = childCallback c {site.fresh with previous := none} ⟨[], []⟩ := by
  simp [visitChild, reuseBlock, one, force, diff]

theorem child_outcomes (x : Graph) (u : UserData) :
    (ChildResult.retained x).ok = true ∧ (ChildResult.rebuilt x (.write u true)).ok = true ∧
    (ChildResult.forced x).ok = false ∧ ChildResult.failed.ok = false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem child_error_blocks_save (e : Environment) (args : List Value) (sites : String → Site)
    (p : Parameters) (h : (callback .square e args).redraw = some p) (c : Child)
    (hc : c ∈ children p.nInputs.toNat p.async)
    (hf : (visitChild c (sites c.name)).ok = false) :
    (squareCallback e args sites).saved = none := by
  rw [typed_square_redraw _ _ _ _ h]
  have hbad : ¬(children p.nInputs.toNat p.async).all
      (fun d => (visitChild d (sites d.name)).ok) = true := by
    intro hall
    have := List.all_eq_true.mp hall c hc
    simp [hf] at this
  simp [visitChildren_all_ok, hbad]

/-- The visit trace includes exactly the successful traversal prefix and the
first failing call. Its tail is independent of all later sites. -/
theorem first_child_error_stops_redraw (e : Environment) (args : List Value) (sites : String → Site)
    (p : Parameters) (h : (callback .square e args).redraw = some p)
    (prior : List Child) (c : Child) (rest : List Child)
    (order : children p.nInputs.toNat p.async = prior ++ c :: rest)
    (before : ∀ d ∈ prior, (visitChild d (sites d.name)).isError = false)
    (err : (visitChild c (sites c.name)).isError = true) :
    (squareCallback e args sites).visits =
      prior.map (fun d => (d.name, visitChild d (sites d.name))) ++
        [(c.name, visitChild c (sites c.name))] ∧
    (squareCallback e args sites).saved = none := by
  rw [typed_square_redraw _ _ _ _ h]
  simp [order, visitChildren_prefix sites prior _ before, visitChildren, err, child_error_not_ok _ err]

/-- Two distinct direct dsync handles abort every populated redraw before
the barrel or any lane delay is visited. -/
theorem duplicate_dsync_stops_redraw (e : Environment) (args : List Value) (sites : String → Site)
    (p : Parameters) (h : (callback .square e args).redraw = some p) (hn : 0 < p.nInputs)
    (dup : 2 ≤ (handles (sites "dsync").parent "dsync" (sites "dsync").found).length) :
    (squareCallback e args sites).visits = [("dsync", .failed)] ∧
    (squareCallback e args sites).saved = none := by
  let first : Child := ⟨"dsync", false, syncDelay p.nInputs.toNat, p.async, [370,52,400,78]⟩
  have fail : visitChild first (sites first.name) = .failed := by
    unfold visitChild reuseBlock
    change 2 ≤ (handles (sites first.name).parent first.name (sites first.name).found).length at dup
    cases hs : handles (sites first.name).parent first.name (sites first.name).found with
    | nil => simp [hs] at dup
    | cons x xs =>
      cases xs with
      | nil => simp [hs] at dup
      | cons => rfl
  have nz : (p.nInputs.toNat == 0) = false := by simp; omega
  rw [typed_square_redraw _ _ _ _ h]
  simp only [children, nz, Bool.false_eq_true, ↓reduceIte, List.cons_append]
  dsimp only [first] at fail
  simp [visitChildren, fail, ChildResult.isError, ChildResult.ok]

end Casper.Blocks.SquareTransposer
