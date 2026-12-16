import CasperLean.Core.Ports
import CasperLean.Blocks.MirrorSpectrumFullConfig
import CasperLean.Blocks.MirrorSpectrumFullArithmetic
import CasperLean.Blocks.MirrorSpectrumFullHistory
import Mathlib.Data.Nat.Find

/-! Source-shaped ports, routing, unconditional pipelines and scalar mux bank.
The interpreter uses the generated paths' input indices and primitive parameters.
It is a represented circuit interpreter, not the repository's Netlist.run.
-/
namespace CasperLean.MirrorSpectrumFull

open Casper.BusNegateFull (tap tap_history Event)

abbrev Stream := Fin 4

/-! The generated graph keeps the actual parent wiring and expands the selector
replica and two-input mux children. Conjugation is composed at the source's
munge/expand/real-delay/imaginary-negate/join boundaries; the imported child
contract supplies the permutation, arithmetic, and registered-history proofs.
Subsystem input and output ports have distinct nodes, so reachability must cross
the internal graph and cannot jump from a child input to its output. -/
inductive GraphNode where
  | sync | syncDelay0 | counter | threshold | relational | syncDelay1 | syncOut
  | en | enDelay0 | enDelay1 | dvalid
  | direct (stream : Stream) | directDelay (stream : Stream)
  | reordered (stream : Stream) | dataOut (stream : Stream)
  | conjIn (stream : Stream) | conjMungeIn (stream : Stream)
  | conjExpand (stream : Stream) | conjRealDelay (stream : Stream)
  | conjImagNegate (stream : Stream) | conjJoin (stream : Stream)
  | conjMungeOut (stream : Stream) | conjOut (stream : Stream)
  | replicaIn (stream : Stream) | replicaReg (stream : Stream) (stage node : Nat)
  | replicaJoin (stream : Stream) | replicaOut (stream : Stream)
  | muxSel (stream : Stream) | muxDirect (stream : Stream)
  | muxReordered (stream : Stream) | muxSelExpand (stream : Stream)
  | muxDirectExpand (stream : Stream) | muxReorderedExpand (stream : Stream)
  | muxLane (stream : Stream) (lane : Nat)
  | muxJoin (stream : Stream) | muxOut (stream : Stream)
  deriving DecidableEq, Repr

structure GraphWire where
  source : GraphNode
  sourcePort : Nat := 1
  target : GraphNode
  targetPort : Nat := 1
  deriving DecidableEq, Repr

def wire (source target : GraphNode) (sourcePort : Nat := 1)
    (targetPort : Nat := 1) : GraphWire := ⟨source, sourcePort, target, targetPort⟩

def controlNodes : List GraphNode :=
  [.sync, .syncDelay0, .counter, .threshold, .relational, .syncDelay1, .syncOut]

def asyncNodes : List GraphNode := [.en, .enDelay0, .enDelay1, .dvalid]

def pathStaticNodes (k : Stream) : List GraphNode :=
  [.direct k, .directDelay k, .reordered k, .dataOut k,
   .conjIn k, .conjMungeIn k, .conjExpand k, .conjRealDelay k,
   .conjImagNegate k, .conjJoin k, .conjMungeOut k, .conjOut k,
   .replicaIn k, .replicaJoin k, .replicaOut k,
   .muxSel k, .muxDirect k, .muxReordered k, .muxSelExpand k,
   .muxDirectExpand k, .muxReorderedExpand k, .muxJoin k, .muxOut k]

def controlWires : List GraphWire :=
  [wire .sync .syncDelay0, wire .syncDelay0 .counter,
   wire .counter .relational, wire .threshold .relational 1 2,
   wire .syncDelay0 .syncDelay1, wire .syncDelay1 .syncOut]

def asyncWires : List GraphWire :=
  [wire .en .enDelay0, wire .enDelay0 .counter 1 2,
   wire .enDelay0 .enDelay1, wire .enDelay1 .dvalid]

def pathStaticWires (k : Stream) : List GraphWire :=
  [wire (.direct k) (.directDelay k), wire (.directDelay k) (.muxDirect k),
   wire (.reordered k) (.conjIn k), wire (.conjIn k) (.conjMungeIn k),
   wire (.conjMungeIn k) (.conjExpand k),
   wire (.conjExpand k) (.conjRealDelay k),
   wire (.conjExpand k) (.conjImagNegate k) 2,
   wire (.conjRealDelay k) (.conjJoin k),
   wire (.conjImagNegate k) (.conjJoin k) 1 2,
   wire (.conjJoin k) (.conjMungeOut k), wire (.conjMungeOut k) (.conjOut k),
   wire (.conjOut k) (.muxReordered k),
   wire .relational (.replicaIn k),
   wire (.replicaJoin k) (.replicaOut k), wire (.replicaOut k) (.muxSel k),
   wire (.muxSel k) (.muxSelExpand k),
   wire (.muxDirect k) (.muxDirectExpand k),
   wire (.muxReordered k) (.muxReorderedExpand k),
   wire (.muxJoin k) (.muxOut k), wire (.muxOut k) (.dataOut k)]

structure Inputs where
  sync : Nat → Bool
  en : Nat → Bool
  direct : Nat → Stream → Nat
  reordered : Nat → Stream → Nat

structure InputWidths where
  direct : Stream → Nat
  reordered : Stream → Nat

def InputWidths.Compatible (w : InputWidths) (c : Circuit) : Prop :=
  ∀ k, c.totalWidth ≤ w.direct k ∧ c.child.totalWidth ≤ w.reordered k

inductive Side where
  | direct
  | reordered
  deriving DecidableEq, Repr

/-- Ghost identity is separate from payload and absent from physical ports. -/
structure Origin where
  clock : Nat
  stream : Stream
  side : Side
  deriving DecidableEq, Repr

structure Datum where
  origin : Option Origin
  value : Except Nat Nat
  deriving DecidableEq, Repr

def initialDatum : Datum := ⟨none, .ok 0⟩
def normalizeDatum (width : Nat) (d : Datum) : Datum :=
  ⟨d.origin, d.value.map (fun bits => bits % 2 ^ width)⟩

structure Outputs where
  sync : Bool
  valid : Option Bool
  data : Stream → Datum

def outputWidth (count componentWidth : Nat) : Nat := 2 * count * componentWidth

/-- Scalar muxes operate separately on corresponding complex fields. -/
def selectFields : List Bool → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | s :: ss, a :: aa, b :: bb => (if s then b else a) :: selectFields ss aa bb
  | _, _, _ => []

theorem selectFields_uniform (n width a b : Nat) (s : Bool) :
    selectFields (List.replicate n s)
      (Casper.busFields (List.replicate n width) a)
      (Casper.busFields (List.replicate n width) b) =
      Casper.busFields (List.replicate n width) (if s then b else a) := by
  induction n generalizing a b with
  | zero => simp [selectFields]
  | succ n ih =>
    cases s <;> simp [List.replicate_succ, selectFields, Casper.busFields_cons, ih]

def muxDatum (count componentWidth : Nat) (selectors : List Bool) (a b : Datum) : Datum :=
  let selected := if selectors.headD false then b else a
  { origin := selected.origin
    value := match a.value, b.value with
      | .ok av, .ok bv => .ok (Casper.concat (selectFields selectors
          (Casper.busFields (List.replicate count (2 * componentWidth)) av)
          (Casper.busFields (List.replicate count (2 * componentWidth)) bv)))
      | _, _ => selected.value.map (fun bits => bits % 2 ^ outputWidth count componentWidth) }

theorem muxDatum_uniform (count componentWidth : Nat) (hc : 0 < count)
    (s : Bool) (a b : Datum) :
    muxDatum count componentWidth (List.replicate count s) a b =
      normalizeDatum (outputWidth count componentWidth) (if s then b else a) := by
  have hh : (List.replicate count s).head?.getD false = s := by
    cases count with
    | zero => omega
    | succ n => simp [List.replicate_succ]
  have hw : (List.replicate count (2 * componentWidth)).sum =
      outputWidth count componentWidth := by
    simp [outputWidth, Nat.mul_comm, Nat.mul_left_comm]
  cases a with
  | mk ao av =>
    cases b with
    | mk bo bv =>
      cases av <;> cases bv <;> cases s <;>
        simp [muxDatum, hh, selectFields_uniform, Casper.concat_busFields, hw,
          normalizeDatum, Except.map]

/-- Exact integer floor of the source's replication root. The positive-depth
root is bounded by count, so the finite greatest-element search is complete. -/
def fanoutFloorRoot (count latency : Nat) : Nat :=
  Nat.findGreatest (fun radix => radix ^ latency ≤ count) count

def fanoutCeilRoot (count latency : Nat) : Nat :=
  let lower := fanoutFloorRoot count latency
  if lower ^ latency = count then lower else lower + 1

theorem fanoutFloorRoot_spec (count latency : Nat) (hc : 0 < count) :
    (fanoutFloorRoot count latency) ^ latency ≤ count ∧
    ∀ radix ≤ count, radix ^ latency ≤ count → radix ≤ fanoutFloorRoot count latency := by
  constructor
  · exact Nat.findGreatest_spec (P := fun radix => radix ^ latency ≤ count)
      (m := 1) (by omega) (by simpa using (show 1 ≤ count by omega))
  · intro radix hr hp
    exact Nat.le_findGreatest hr hp

theorem fanoutFloorRoot_positive (count latency : Nat) (hc : 0 < count) :
    0 < fanoutFloorRoot count latency := by
  apply Nat.findGreatest_pos.mpr
  exact ⟨1, by decide, by omega, by simpa using (show 1 ≤ count by omega)⟩

theorem fanoutCeilRoot_positive (count latency : Nat) (hc : 0 < count) :
    0 < fanoutCeilRoot count latency := by
  have h := fanoutFloorRoot_positive count latency hc
  dsimp only [fanoutCeilRoot]
  split <;> omega

/-- Nominal stage counts from bus_replicate's floor-root first stage and
ceil-root later stages, capped at count with an exact final stage. The product
is the closed form of repeatedly multiplying and capping by count. Actual
MATLAB floating-root rounding remains an external numeric boundary;
fanoutNode_correct covers arbitrary intermediate stage counts. -/
def fanoutWidth (count latency stage : Nat) : Nat :=
  if stage = 0 then 1 else if stage = latency then count
  else min count (fanoutFloorRoot count latency * fanoutCeilRoot count latency ^ (stage - 1))

theorem fanoutWidth_positive (count latency stage : Nat) (hc : 0 < count) :
    0 < fanoutWidth count latency stage := by
  have hf := fanoutFloorRoot_positive count latency hc
  have hg := fanoutCeilRoot_positive count latency hc
  unfold fanoutWidth
  split_ifs <;> first | omega | exact lt_min hc (by positivity)

/-- Capping selector depth changes the root fanout, not just its final stage. -/
theorem capped_fanout_stage_counts :
    fanoutWidth 16 2 1 = 4 ∧ fanoutWidth 16 2 2 = 16 ∧
    fanoutWidth 16 1 1 = 16 ∧ fanoutWidth 1 0 0 = 1 := by decide

/-- Every generated modulo predecessor refers to an existing previous-stage
node. This discharges graph validity without a leaf-correctness hypothesis. -/
theorem fanout_parent_in_range (count latency stage node : Nat) (hc : 0 < count) :
    node % fanoutWidth count latency stage < fanoutWidth count latency stage :=
  Nat.mod_lt _ (fanoutWidth_positive count latency stage hc)

def replicaStageNodes (c : Circuit) (k : Stream) (stage : Nat) : List GraphNode :=
  (List.range (fanoutWidth c.count c.selectLatency (stage + 1))).map
    (GraphNode.replicaReg k stage)

def pathNodes (c : Circuit) (k : Stream) : List GraphNode :=
  pathStaticNodes k ++
    (List.range c.selectLatency).flatMap (replicaStageNodes c k) ++
    (List.range c.count).map (GraphNode.muxLane k)

def replicaPredecessor (c : Circuit) (k : Stream) (stage node : Nat) : GraphNode :=
  if stage = 0 then .replicaIn k
  else .replicaReg k (stage - 1) (node % fanoutWidth c.count c.selectLatency stage)

def replicaStageWires (c : Circuit) (k : Stream) (stage : Nat) : List GraphWire :=
  (List.range (fanoutWidth c.count c.selectLatency (stage + 1))).map
    (fun node => wire (replicaPredecessor c k stage node) (.replicaReg k stage node))

def replicaLeaf (c : Circuit) (k : Stream) (lane : Nat) : GraphNode :=
  if c.selectLatency = 0 then .replicaIn k
  else .replicaReg k (c.selectLatency - 1) lane

def laneWires (c : Circuit) (k : Stream) (lane : Nat) : List GraphWire :=
  [wire (replicaLeaf c k lane) (.replicaJoin k) 1 (lane + 1),
   wire (.muxSelExpand k) (.muxLane k lane) (lane + 1) 1,
   wire (.muxDirectExpand k) (.muxLane k lane) (lane + 1) 2,
   wire (.muxReorderedExpand k) (.muxLane k lane) (lane + 1) 3,
   wire (.muxLane k lane) (.muxJoin k) 1 (lane + 1)]

def pathWires (c : Circuit) (k : Stream) : List GraphWire :=
  pathStaticWires k ++
    (List.range c.selectLatency).flatMap (replicaStageWires c k) ++
    (List.range c.count).flatMap (laneWires c k)

def generatedNodes (c : Circuit) : List GraphNode :=
  controlNodes ++ (if c.async then asyncNodes else []) ++
    (List.finRange 4).flatMap (pathNodes c)

def generatedWires (c : Circuit) : List GraphWire :=
  controlWires ++ (if c.async then asyncWires else []) ++
    (List.finRange 4).flatMap (pathWires c)

/-- All node-generation bounds, including conditional sideband ports. -/
def NodePresent (c : Circuit) : GraphNode → Prop
  | .en | .enDelay0 | .enDelay1 | .dvalid => c.async = true
  | .replicaReg _ stage node =>
      stage < c.selectLatency ∧ node < fanoutWidth c.count c.selectLatency (stage + 1)
  | .muxLane _ lane => lane < c.count
  | _ => True

def inputArity (c : Circuit) : GraphNode → Nat
  | .sync | .en | .threshold | .direct _ | .reordered _ => 0
  | .counter => if c.async then 2 else 1
  | .relational | .conjJoin _ => 2
  | .muxLane _ _ => 3
  | .replicaJoin _ | .muxJoin _ => c.count
  | _ => 1

def outputArity (c : Circuit) : GraphNode → Nat
  | .syncOut | .dvalid | .dataOut _ => 0
  | .conjExpand _ => 2
  | .muxSelExpand _ | .muxDirectExpand _ | .muxReorderedExpand _ => c.count
  | _ => 1

def WirePresent (c : Circuit) (w : GraphWire) : Prop :=
  NodePresent c w.source ∧ NodePresent c w.target ∧
  0 < w.sourcePort ∧ w.sourcePort ≤ outputArity c w.source ∧
  0 < w.targetPort ∧ w.targetPort ≤ inputArity c w.target

/-- Directed wire reachability, with every step witnessed by a generated wire.
The public-output theorems below use a nonempty route and name its final driver. -/
inductive WireReachable (wires : List GraphWire) : GraphNode → GraphNode → Prop where
  | refl (node : GraphNode) : WireReachable wires node node
  | step {a b z : GraphNode} (sp tp : Nat)
      (edge : wire a b sp tp ∈ wires) (rest : WireReachable wires b z) :
      WireReachable wires a z

structure ControlPath where
  bits : Nat
  firstDelay : Nat
  secondDelay : Nat
  asynchronous : Bool
  deriving DecidableEq, Repr

structure DataPath where
  inputStream : Stream
  count : Nat
  componentWidth : Nat
  directDelay : Nat
  conjugator : ComplexConjFull.Circuit
  selectorDelay : Nat
  muxDelay : Nat
  deriving DecidableEq, Repr

structure Drawing where
  inputPorts : List (String × Nat)
  outputPorts : List (String × Nat)
  control : ControlPath
  paths : Stream → DataPath
  nodes : List GraphNode
  wires : List GraphWire

def compilePath (c : Circuit) (k : Stream) : DataPath :=
  { inputStream := k, count := c.count, componentWidth := c.parentWidth
    directDelay := c.directLatency, conjugator := c.child
    selectorDelay := c.selectLatency, muxDelay := 1 }

def compile (c : Circuit) : Drawing :=
  { inputPorts := [("sync", 1), ("din0", 2), ("reo_in0", 3), ("din1", 4),
      ("reo_in1", 5), ("din2", 6), ("reo_in2", 7), ("din3", 8), ("reo_in3", 9)] ++
      (if c.async then [("en", 10)] else [])
    outputPorts := [("sync_out", 1), ("dout0", 2), ("dout1", 3), ("dout2", 4), ("dout3", 5)] ++
      (if c.async then [("dvalid", 6)] else [])
    control := ⟨c.fftBits, c.preLatency, 1 + c.selectLatency, c.async⟩
    paths := compilePath c
    nodes := generatedNodes c
    wires := generatedWires c }

theorem compile_interface (c : Circuit) :
    (compile c).inputPorts.length = (if c.async then 10 else 9) ∧
    (compile c).outputPorts.length = (if c.async then 6 else 5) := by
  cases h : c.async <;> simp [compile, h]

theorem compile_paths (c : Circuit) (k : Stream) :
    (compile c).paths k =
      ⟨k, c.count, c.parentWidth, c.directLatency, c.child, c.selectLatency, 1⟩ := rfl

theorem no_stream_alias (c : Circuit) (i j : Stream) :
    ((compile c).paths i).inputStream = ((compile c).paths j).inputStream ↔ i = j := Iff.rfl

def delayedControls (p : ControlPath) (x : Inputs) (t : Nat) : Control :=
  ⟨tap p.firstDelay false x.sync t,
    if p.asynchronous then tap p.firstDelay false x.en t else true⟩

def comparator (p : ControlPath) (x : Inputs) (t : Nat) : Bool :=
  decide (2 ^ (p.bits - 1) < counter p.bits (delayedControls p x) t)

def directAt (p : DataPath) (w : InputWidths) (x : Inputs) (t : Nat) : Datum :=
  tap p.directDelay initialDatum
    (fun s => ⟨some ⟨s, p.inputStream, .direct⟩,
      .ok (cropMSB (w.direct p.inputStream) (outputWidth p.count p.componentWidth)
        (x.direct s p.inputStream))⟩) t

/-- Actual accepted complex_conj source-branch interpreter; all input clocks
are present, so its optional-current gate cannot suppress an observation. -/
def conjugateAt (p : DataPath) (w : InputWidths) (x : Inputs) (t : Nat) : Datum :=
  match ComplexConjFull.run (w.reordered p.inputStream) p.conjugator
      (fun s => some (x.reordered s p.inputStream)) t with
  | none => initialDatum
  | some e =>
      ⟨e.origin.map (fun s => ⟨s, p.inputStream, .reordered⟩),
        e.value.map (cropMSB p.conjugator.totalWidth (outputWidth p.count p.componentWidth))⟩

def runPath (p : DataPath) (control : ControlPath) (w : InputWidths) (x : Inputs) (t : Nat) : Datum :=
  tap p.muxDelay initialDatum (fun s =>
    muxDatum p.count p.componentWidth
      (replicateSelect p.count p.selectorDelay (fanoutWidth p.count p.selectorDelay)
        (comparator control x) s)
      (directAt p w x s) (conjugateAt p w x s)) t

def runDrawing (d : Drawing) (w : InputWidths) (x : Inputs) (t : Nat) : Outputs :=
  { sync := tap d.control.secondDelay false
      (fun s => tap d.control.firstDelay false x.sync s) t
    valid := if d.control.asynchronous then some (tap d.control.secondDelay false
      (fun s => tap d.control.firstDelay false x.en s) t) else none
    data := fun k => runPath (d.paths k) d.control w x t }

def run (c : Circuit) (w : InputWidths) (x : Inputs) (t : Nat) : Outputs :=
  runDrawing (compile c) w x t

/-- Closed independent histories use input controls at their source clocks. -/
def inputControls (c : Circuit) (x : Inputs) (t : Nat) : Control :=
  ⟨if c.preLatency ≤ t then x.sync (t - c.preLatency) else false,
    if c.async then (if c.preLatency ≤ t then x.en (t - c.preLatency) else false) else true⟩

def selectionSpec (c : Circuit) (x : Inputs) (t : Nat) : Bool :=
  if c.selectLatency ≤ t then
    decide (2 ^ (c.fftBits - 1) < counterSpec c.fftBits (inputControls c x) (t - c.selectLatency))
  else false

def directSpec (c : Circuit) (w : InputWidths) (x : Inputs) (k : Stream) (t : Nat) : Datum :=
  if c.directLatency ≤ t then
    ⟨some ⟨t - c.directLatency, k, .direct⟩,
      .ok (cropMSB (w.direct k) c.totalWidth (x.direct (t - c.directLatency) k))⟩
  else initialDatum

def reorderedSpec (c : Circuit) (w : InputWidths) (x : Inputs) (k : Stream) (t : Nat) : Datum :=
  if c.child.latency ≤ t then
    ⟨some ⟨t - c.child.latency, k, .reordered⟩,
      conjSpec (w.reordered k) c (x.reordered (t - c.child.latency) k)⟩
  else initialDatum

def dataSpec (c : Circuit) (w : InputWidths) (x : Inputs) (k : Stream) : Nat → Datum
  | 0 => initialDatum
  | t + 1 => normalizeDatum c.totalWidth
      (if selectionSpec c x t then reorderedSpec c w x k t else directSpec c w x k t)

def specification (c : Circuit) (w : InputWidths) (x : Inputs) (t : Nat) : Outputs :=
  { sync := if c.totalLatency ≤ t then x.sync (t - c.totalLatency) else false
    valid := if c.async then some (if c.totalLatency ≤ t then x.en (t - c.totalLatency) else false)
      else none
    data := fun k => dataSpec c w x k t }

theorem controls_correct (c : Circuit) (x : Inputs) :
    delayedControls (compile c).control x = inputControls c x := by
  funext t
  simp [delayedControls, compile, inputControls, tap_history]

theorem selector_correct (c : Circuit) (x : Inputs) (t : Nat) :
    tap c.selectLatency false (comparator (compile c).control x) t = selectionSpec c x t := by
  simp only [tap_history, comparator, controls_correct, counter_correct]
  rfl

theorem direct_correct (c : Circuit) (w : InputWidths) (x : Inputs) (k : Stream) (t : Nat) :
    directAt (compilePath c k) w x t = directSpec c w x k t := by
  simp [directAt, compilePath, tap_history, directSpec, outputWidth, Circuit.totalWidth]

theorem conjugate_correct (c : Circuit) (hc : c.Valid) (w : InputWidths)
    (x : Inputs) (k : Stream) (t : Nat) :
    conjugateAt (compilePath c k) w x t = reorderedSpec c w x k t := by
  simp only [conjugateAt, compilePath, ComplexConjFull.run_eq_runClock,
    ComplexConjFull.runClock_history, Casper.BusNegateFull.presentGate_some]
  by_cases h : c.child.latency ≤ t
  · simp [h, reorderedSpec, conjSpec, outputWidth, Circuit.totalWidth,
      ComplexConjFull.drawing_correct _ c.child (child_valid c hc)]
  · simp [h, reorderedSpec, initialDatum, Except.map, cropMSB]

theorem runPath_correct (c : Circuit) (hc : c.Valid) (w : InputWidths)
    (x : Inputs) (k : Stream) (t : Nat) :
    runPath (compilePath c k) (compile c).control w x t = dataSpec c w x k t := by
  cases t with
  | zero => simp [runPath, compilePath, tap_history, dataSpec]
  | succ t =>
    unfold runPath
    change tap 1 initialDatum _ (t + 1) = _
    rw [Casper.BusNegateFull.tap_delivery]
    simp only [compilePath, replicateSelect_correct]
    rw [muxDatum_uniform _ _ (count_pos c hc)]
    rw [selector_correct]
    change normalizeDatum c.totalWidth
      (if selectionSpec c x t then conjugateAt (compilePath c k) w x t
       else directAt (compilePath c k) w x t) = _
    rw [conjugate_correct c hc, direct_correct]
    rfl

/-- All generated paths, every clock, every input/control history, every
supported configuration. Width compatibility is separately checked by the
resolved entrypoint; algebraic refinement itself is total. -/
theorem complete_contract (c : Circuit) (hc : c.Valid) (w : InputWidths)
    (x : Inputs) (t : Nat) : run c w x t = specification c w x t := by
  have hdelay : c.preLatency + (1 + c.selectLatency) = c.totalLatency := by
    have hb := delay_balance c hc
    simp only [Circuit.totalLatency]
    omega
  unfold run runDrawing specification
  simp only [compile]
  rw [delay_composition, hdelay, tap_history]
  have hen : tap (1 + c.selectLatency) false
      (fun s => tap c.preLatency false x.en s) t =
      if c.totalLatency ≤ t then x.en (t - c.totalLatency) else false := by
    rw [delay_composition, hdelay, tap_history]
  rw [hen]
  congr 1
  funext k
  exact runPath_correct c hc w x k t

end CasperLean.MirrorSpectrumFull


namespace CasperLean.MirrorSpectrumFull
namespace Simulink
open Casper.Simulink

variable (c : Circuit) (w : InputWidths)

/-- The two banks can inherit different widths on each of their four wires. -/
def inputs : Ports :=
  join (join ⟨Fin 4, fun k => packed (w.direct k), true⟩
             ⟨Fin 4, fun k => packed (w.reordered k), true⟩)
    (bus (PLift (c.async = true)) flagTy)

def outputs : Ports :=
  join (bus (Fin 4) (packed c.totalWidth)) (bus (PLift (c.async = true)) flagTy)

def encode (x : Casper.Simulink.Stream (inputs c w)) : Inputs :=
  { sync := pulses x
    en := fun t => if h : c.async then (x t).data (.inr ⟨h⟩) != 0 else true
    direct := fun t k => ((x t).data (.inl (.inl k))).toNat
    reordered := fun t k => ((x t).data (.inl (.inr k))).toNat }

def decode (y : Outputs) : PortFrame (outputs c) :=
  ⟨fun i => BitVec.ofNat _ (Sum.elim (fun k => (y.data k).value.toOption.getD 0)
    (fun _ => (y.valid.getD false).toNat) i), y.sync⟩

def block : SimulinkBlock (inputs c w) (outputs c) :=
  ⟨fun x => decode c ∘ run c w (encode c w x)⟩

theorem spec (hc : c.Valid) :
    Spec (block c w) (fun x => decode c ∘ specification c w (encode c w x)) := by
  intro x
  funext t
  exact congrArg (decode c) (complete_contract c hc w (encode c w x) t)

theorem sync (hc : c.Valid) : SyncContract (block c w) c.totalLatency := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec c w hc x]
  funext t
  change (specification c w (encode c w x) t).sync = _
  rfl

end Simulink
end CasperLean.MirrorSpectrumFull
