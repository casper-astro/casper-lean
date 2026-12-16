import CasperLean.Core.Ports
import CasperLean.Blocks.ParallelToSerialConverterConfig
import CasperLean.Blocks.ParallelToSerialConverterContract

/-!
# Generated source graph and executable child composition

This is an explicit interpreter for the represented, finite slice/mux/register
chain, with parameterized nodes and wiring. It is not `Netlist.run`. The
theorems below bridge the generated graph interpreter to the independently
specified register-chain semantics; no child refinement is assumed.

Source: initializer lines 27–73 and library systems 34 and 50 at the pinned
mlib_devel revision. Source transcription and vendor execution remain external
correspondence boundaries, documented in the family contract.
-/

namespace Casper.ParallelToSerial

inductive ControlWire where
  | ld | shift | either | disabled
  deriving DecidableEq, Repr

def ControlWire.read {n w : Nat} (wire : ControlWire) (input : Input n w) : Bool :=
  match wire with
  | .ld => input.ld
  | .shift => input.shift
  | .either => input.ld || input.shift
  | .disabled => false

inductive PrevWire (n : Nat) where
  | filler
  | stage (index : Fin n)
  deriving DecidableEq, Repr

def PrevWire.read {n w : Nat} (wire : PrevWire n) (state : State n w) : BitVec w :=
  match wire with
  | .filler => 0
  | .stage index => state index

/-- Each node records its actual slice parameter, mux control, register enable,
initial value and previous-data connection. Width is the type parameter `w`. -/
structure ChildNode (n w : Nat) where
  bit0 : Nat
  select : ControlWire
  enable : ControlWire
  previous : PrevWire n
  init : BitVec w
  deriving DecidableEq, Repr

structure SourceGraph (n w : Nat) where
  children : Fin n → ChildNode n w
  output : Option (Fin n)

def generatedGraph (o : ChunkOrder) (n w : Nat) : SourceGraph n w :=
  { children := fun i =>
      { bit0 := stageLane o n i.val * w
        select := .ld
        enable := .either
        previous := if h : i.val = 0 then .filler
          else .stage ⟨i.val - 1, by omega⟩
        init := 0 }
    output := if h : 0 < n then some ⟨n - 1, by omega⟩ else none }

/-- Interpret a child from the represented parameters and wires, rather than
silently calling the chain implementation being verified. -/
def executeChild {n w : Nat} (node : ChildNode n w) (state : State n w)
    (input : Input n w) (i : Fin n) : BitVec w :=
  let sliced := BitVec.ofNat w (input.pin.toNat / 2 ^ node.bit0)
  let selected := mux (node.select.read input) (node.previous.read state) sliced
  register (node.enable.read input) (state i) selected

def graphStep {n w : Nat} (graph : SourceGraph n w) (state : State n w)
    (input : Input n w) : State n w :=
  fun i => executeChild (graph.children i) state input i

def graphRun {n w : Nat} (graph : SourceGraph n w)
    (inputs : Nat → Input n w) : Nat → State n w
  | 0 => fun i => (graph.children i).init
  | t + 1 => graphStep graph (graphRun graph inputs t) (inputs t)

def graphOutput {n w : Nat} (graph : SourceGraph n w)
    (inputs : Nat → Input n w) (t : Nat) : Option (BitVec w) :=
  graph.output.map (graphRun graph inputs t)

structure WireMetadata where
  width : Nat
  signed : Bool
  binaryPoint : Int
  boolean : Bool
  deriving DecidableEq, Repr

def outputMetadata (w : Nat) : WireMetadata := ⟨w, false, 0, false⟩
def publicInputPorts : List (Nat × String) := [(1, "pin"), (2, "ld"), (3, "shift")]
def publicOutputPorts : List (Nat × String) := [(1, "sout")]
def childInputPorts : List (Nat × String) :=
  [(1, "sel"), (2, "prev"), (3, "pin"), (4, "reg_en")]

theorem interface_complete :
    publicInputPorts = [(1, "pin"), (2, "ld"), (3, "shift")] ∧
    publicOutputPorts = [(1, "sout")] ∧
    childInputPorts = [(1, "sel"), (2, "prev"), (3, "pin"), (4, "reg_en")] := by
  decide

theorem output_metadata (w : Nat) :
    (outputMetadata w).width = w ∧ (outputMetadata w).signed = false ∧
    (outputMetadata w).binaryPoint = 0 ∧ (outputMetadata w).boolean = false := by
  simp [outputMetadata]

theorem generated_child_parameters (o : ChunkOrder) (n w : Nat) (i : Fin n) :
    ((generatedGraph o n w).children i).bit0 = stageLane o n i.val * w ∧
    ((generatedGraph o n w).children i).select = .ld ∧
    ((generatedGraph o n w).children i).enable = .either ∧
    ((generatedGraph o n w).children i).init = 0 := by
  simp [generatedGraph]

theorem generated_previous_zero (o : ChunkOrder) {n w : Nat} (h : 0 < n) :
    ((generatedGraph o n w).children ⟨0, h⟩).previous = .filler := by
  simp [generatedGraph]

theorem generated_previous_succ (o : ChunkOrder) {n w : Nat} (i : Nat) (hi : i + 1 < n) :
    ((generatedGraph o n w).children ⟨i + 1, hi⟩).previous =
      .stage ⟨i, by omega⟩ := by simp [generatedGraph]

theorem generated_output (o : ChunkOrder) {n w : Nat} (h : 0 < n) :
    (generatedGraph o n w).output = some ⟨n - 1, by omega⟩ := by
  simp [generatedGraph, h]

theorem generated_empty (o : ChunkOrder) (w : Nat) : (generatedGraph o 0 w).output = none := rfl

/-- Every generated slice lies wholly inside the packed pin, with no assumption
on the payload or data equality. -/
theorem generated_slice_in_bounds (o : ChunkOrder) (n w : Nat) (i : Fin n) :
    ((generatedGraph o n w).children i).bit0 + w ≤ n * w := by
  simp only [generatedGraph]
  have h := Nat.mul_le_mul_right w (Nat.succ_le_of_lt (stageLane_lt o i.isLt))
  simpa [Nat.succ_mul] using h

theorem generated_plan_offset (d : DrawingPlan) (i : Fin d.count) :
    ((generatedGraph d.order d.count d.width).children i).bit0 =
      d.offsets[i.val]'(by rw [plan_offsets_length]; exact i.isLt) := by
  rw [plan_offset _ _ i.isLt]
  rfl

/-- The source-generated mux/register wiring realizes one executable chain
transition. This proof unfolds the actual child parameters and connections. -/
theorem generated_step (o : ChunkOrder) {n w : Nat} (state : State n w) (input : Input n w) :
    graphStep (generatedGraph o n w) state input = step o state input := by
  funext i
  simp only [graphStep, executeChild, generatedGraph, ControlWire.read, step,
    chainStep, childStep, slice, previous]
  split <;> simp_all [PrevWire.read]

theorem generated_run (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (t : Nat) :
    graphRun (generatedGraph o n w) inputs t = run o inputs t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [graphRun, ih, generated_step, run_successor]

theorem generated_output_run (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (t : Nat) :
    graphOutput (generatedGraph o n w) inputs t = output o inputs t := by
  unfold graphOutput
  rw [generated_run]
  simp only [generatedGraph, output]
  split <;> rfl

/-- Principal source-structure-to-independent-specification bridge: arbitrary
finite prefixes of every input/control history, all registers, all sizes. -/
theorem generated_contract (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (t : Nat) :
    graphRun (generatedGraph o n w) inputs t = wordSpec o inputs t := by
  rw [generated_run, run_contract]

theorem generated_public_contract (o : ChunkOrder) {n w : Nat} (hn : 0 < n)
    (inputs : Nat → Input n w) (t : Nat) :
    graphOutput (generatedGraph o n w) inputs t =
      some (wordSpec o inputs t ⟨n - 1, by omega⟩) := by
  rw [generated_output_run, output_contract o hn]

theorem generated_output_bound (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w)
    (t : Nat) (value : BitVec w)
    (_h : graphOutput (generatedGraph o n w) inputs t = some value) :
    value.toNat < 2 ^ w := value.isLt

/-! Structural expansion of the same executable SourceGraph. The scope 0
names the parent, and k > 0 names shifter_unit k. Inside scope k, the name
"unit" denotes its subsystem boundary. Every source has one output port. -/

inductive Component where
  | input (port : Nat)
  | output (port : Nat)
  | logicalOr (inputs latency : Nat)
  | filler (value width : Nat) (signed : Bool) (bp period : Nat)
  | shifter (width bit0 : Nat)
  | sliceLSB (width bit0 : Nat) (boolean : Bool)
  | fullMux (inputs latency : Nat) (enabled : Bool)
  | register (init : Nat) (enabled reset : Bool)

abbrev BlockId := Nat × String
abbrev Node := BlockId × Component
abbrev Wire := BlockId × BlockId × Nat

def unitNodes {n w : Nat} (k : Nat) (c : ChildNode n w) : List Node :=
  [((k, "unit"), .shifter w c.bit0)] ++
  childInputPorts.map (fun p => ((k, p.2), .input p.1)) ++
  [((k, "Slice"), .sliceLSB w c.bit0 false), ((k, "Mux2"), .fullMux 2 0 false),
   ((k, "Register1"), .register c.init.toNat true false), ((k, "dout"), .output 1)]

def generatedNodes {n w : Nat} (g : SourceGraph n w) : List Node :=
  publicInputPorts.map (fun p => ((0, p.2), .input p.1)) ++
  publicOutputPorts.map (fun p => ((0, p.2), .output p.1)) ++
  [((0, "Logical"), .logicalOr 2 0), ((0, "filler"), .filler 0 w false 0 1)] ++
  (List.finRange n).flatMap fun i => unitNodes (i.val + 1) (g.children i)

def ControlWire.source : ControlWire → BlockId
  | .ld => (0, "ld")
  | .shift => (0, "shift")
  | .either => (0, "Logical")
  | .disabled => (0, "disabled")

def PrevWire.source {n : Nat} : PrevWire n → BlockId
  | .filler => (0, "filler")
  | .stage i => (i.val + 1, "unit")

def unitWires {n w : Nat} (k : Nat) (c : ChildNode n w) : List Wire :=
  [(c.select.source, (k, "unit"), 1), (c.previous.source, (k, "unit"), 2),
   ((0, "pin"), (k, "unit"), 3), (c.enable.source, (k, "unit"), 4),
   ((k, "pin"), (k, "Slice"), 1), ((k, "sel"), (k, "Mux2"), 1),
   ((k, "prev"), (k, "Mux2"), 2), ((k, "Slice"), (k, "Mux2"), 3),
   ((k, "Mux2"), (k, "Register1"), 1), ((k, "reg_en"), (k, "Register1"), 2),
   ((k, "Register1"), (k, "dout"), 1)]

def generatedWires {n w : Nat} (g : SourceGraph n w) : List Wire :=
  [((0, "ld"), (0, "Logical"), 1), ((0, "shift"), (0, "Logical"), 2)] ++
  (List.finRange n).flatMap (fun i => unitWires (i.val + 1) (g.children i)) ++
  g.output.toList.map (fun i => ((i.val + 1, "unit"), (0, "sout"), 1))

structure Drawing where
  nodes : List Node
  wires : List Wire
  label : String

def realize (d : DrawingPlan) : Drawing :=
  let g := generatedGraph d.order d.count d.width
  ⟨generatedNodes g, generatedWires g, d.order.label⟩

/-- Independent one-based source equations. Equality of the complete lists
rules out extra nodes, omitted subgraphs and extra drivers as well as gaps. -/
def Complete (o : ChunkOrder) (n w : Nat) (drawing : Drawing) : Prop :=
  drawing.label = (if o = .lsb then "LSB-first" else "MSB-first") ∧
  drawing.nodes =
    [((0, "pin"), .input 1), ((0, "ld"), .input 2), ((0, "shift"), .input 3),
     ((0, "sout"), .output 1), ((0, "Logical"), .logicalOr 2 0),
     ((0, "filler"), .filler 0 w false 0 1)] ++
    (List.finRange n).flatMap (fun i =>
      let k := i.val + 1
      let offset := (if o = .lsb then n - k else k - 1) * w
      [((k, "unit"), .shifter w offset), ((k, "sel"), .input 1),
       ((k, "prev"), .input 2), ((k, "pin"), .input 3), ((k, "reg_en"), .input 4),
       ((k, "Slice"), .sliceLSB w offset false), ((k, "Mux2"), .fullMux 2 0 false),
       ((k, "Register1"), .register 0 true false), ((k, "dout"), .output 1)]) ∧
  drawing.wires =
    [((0, "ld"), (0, "Logical"), 1), ((0, "shift"), (0, "Logical"), 2)] ++
    (List.finRange n).flatMap (fun i =>
      let k := i.val + 1
      let prev := if k = 1 then (0, "filler") else (k - 1, "unit")
      [((0, "ld"), (k, "unit"), 1), (prev, (k, "unit"), 2),
       ((0, "pin"), (k, "unit"), 3), ((0, "Logical"), (k, "unit"), 4),
       ((k, "pin"), (k, "Slice"), 1), ((k, "sel"), (k, "Mux2"), 1),
       ((k, "prev"), (k, "Mux2"), 2), ((k, "Slice"), (k, "Mux2"), 3),
       ((k, "Mux2"), (k, "Register1"), 1), ((k, "reg_en"), (k, "Register1"), 2),
       ((k, "Register1"), (k, "dout"), 1)]) ++
    [((n, "unit"), (0, "sout"), 1)]

theorem generated_complete (o : ChunkOrder) (n w : Nat) (hn : 0 < n) :
    Complete o n w (realize ⟨o, n, w⟩) := by
  refine ⟨by cases o <;> rfl, ?_, ?_⟩
  · dsimp only [realize, generatedNodes]
    apply congrArg (fun f : Fin n → List Node =>
      (publicInputPorts.map (fun p => ((0, p.2), Component.input p.1)) ++
       publicOutputPorts.map (fun p => ((0, p.2), Component.output p.1)) ++
       [((0, "Logical"), Component.logicalOr 2 0), ((0, "filler"), Component.filler 0 w false 0 1)]) ++
       (List.finRange n).flatMap f)
    funext i
    have ho : stageLane o n i.val = (if o = .lsb then n - (i.val + 1) else i.val + 1 - 1) := by
      cases o <;> simp [stageLane] <;> omega
    simp only [unitNodes, generatedGraph, ho]
    rfl
  · dsimp only [realize, generatedWires]
    rw [generated_output o hn]
    simp only [Option.toList_some, List.map_cons, List.map_nil, Nat.sub_add_cancel hn]
    apply congrArg (fun f : Fin n → List Wire =>
      [((0, "ld"), (0, "Logical"), 1), ((0, "shift"), (0, "Logical"), 2)] ++
      (List.finRange n).flatMap f ++ [((n, "unit"), (0, "sout"), 1)])
    funext i
    by_cases hi : i.val = 0
    · simp [unitWires, generatedGraph, hi, ControlWire.source, PrevWire.source]
    · simp [unitWires, generatedGraph, hi, ControlWire.source, PrevWire.source,
        Nat.sub_add_cancel (show 1 ≤ i.val by omega)]

/-- A missing drawing represents no known complete graph, including a
partially rewired editor. On a hit even an unknown old drawing is retained. -/
structure Editor where
  cache : Cache
  drawing : Option Drawing

inductive Action where
  | checkMask | checkWidths | checkOrder | checkCache
  | munge | expire | deleteLines | restorePorts | createFiller | sizeFiller (w : Nat)
  | connect | clean | annotate (s : String) | save

structure EditResult where
  editor : Editor
  actions : List Action

def checksBeforeError : InitError → List Action
  | .wrongMask => [.checkMask]
  | .badOrder => [.checkMask, .checkWidths, .checkOrder]
  | _ => [.checkMask, .checkWidths]

/-- The interruption point models failure during destructive rewiring.
Only successful completion installs a known graph and saves its key. -/
def edit (mask : Bool) (args : Arguments) (hash : HashKey) (old : Editor)
    (library hasFiller interrupted : Bool) : EditResult :=
  let checks : List Action := [.checkMask, .checkWidths, .checkOrder, .checkCache]
  match initializeResolved mask args hash old.cache with
  | .rejected e => ⟨old, checksBeforeError e⟩
  | .unchanged => ⟨old, checks⟩
  | .rebuilt d =>
    let started := checks ++ [.munge, .expire, .deleteLines]
    let cleared : Editor := ⟨invalidate old.cache, none⟩
    if interrupted then ⟨cleared, started⟩
    else
      let built := realize d
      let filler := if hasFiller then [] else [Action.createFiller]
      ⟨⟨saveState hash library args, some built⟩, started ++ [.restorePorts] ++ filler ++
        [.sizeFiller d.width, .connect, .clean, .annotate built.label, .save]⟩

theorem validation_before_rebuild (mask : Bool) (args : Arguments) (hash : HashKey) (old : Editor)
    (lib filler stop : Bool) (h : ¬ ∃ d, Accepted mask args d) :
    ∃ e, initializeResolved mask args hash old.cache = .rejected e ∧
      (edit mask args hash old lib filler stop).editor = old ∧
      (edit mask args hash old lib filler stop).actions =
        match e with
        | .wrongMask => [.checkMask]
        | .badOrder => [.checkMask, .checkWidths, .checkOrder]
        | _ => [.checkMask, .checkWidths] := by
  cases hv : validate mask args with
  | ok d => exact False.elim (h ⟨d, (drawing_partition _ _ _).mp hv⟩)
  | error e =>
    have hr := (initialize_partition mask args hash old.cache).1 e |>.mpr hv
    refine ⟨e, hr, ?_, ?_⟩
    · simp [edit, hr]
    · cases e <;> simp [edit, hr, checksBeforeError]

/-- Regardless of order or cache contents, all incompatible widths fail
before a cache lookup, deletion, cleanup, attribute change or save. -/
theorem invalid_widths_preserve (args : Arguments) (hash : HashKey) (old : Editor)
    (lib filler stop : Bool)
    (h : ¬ ∃ n w, Legal n w ∧
      integerValue (requestedWidth args "pin_width") = some (↑(n * w) : Int) ∧
      integerValue (requestedWidth args "sout_width") = some (w : Int)) :
    edit true args hash old lib filler stop = ⟨old, [.checkMask, .checkWidths]⟩ := by
  have impossible (p w : Nat) (hp : checkedWidth (requestedWidth args "pin_width") = some p)
      (hs : checkedWidth (requestedWidth args "sout_width") = some w)
      (hm : ¬p % w ≠ 0) (hst : ¬p / w > 1023) : False := by
    have hv : drawingPlan (requestedWidth args "pin_width")
        (requestedWidth args "sout_width") (.chars "MSB-first") = .ok ⟨.msb, p / w, w⟩ := by
      simp only [drawingPlan, hp, hs, hm, hst, ↓reduceIte]
      rfl
    obtain ⟨hl, ep, es, _⟩ := runnable_dimensions _ _ _ _ hv
    exact h ⟨_, _, hl, ep, es⟩
  cases hp : checkedWidth (requestedWidth args "pin_width") with
  | none => simp [edit, initializeResolved, validate, drawingPlan, hp, checksBeforeError]
  | some p =>
    cases hs : checkedWidth (requestedWidth args "sout_width") with
    | none => simp [edit, initializeResolved, validate, drawingPlan, hp, hs, checksBeforeError]
    | some w =>
      by_cases hm : p % w ≠ 0
      · simp [edit, initializeResolved, validate, drawingPlan, hp, hs, hm, checksBeforeError]
      by_cases hst : p / w > 1023
      · simp [edit, initializeResolved, validate, drawingPlan, hp, hs, hm, hst, checksBeforeError]
      exact False.elim (impossible p w hp hs hm hst)

theorem hit_retains_graph (args : Arguments) (hash : HashKey) (old : Editor)
    (lib filler stop : Bool) (d : DrawingPlan) (h : Accepted true args d)
    (hit : sameStateExact hash old.cache args = true) :
    edit true args hash old lib filler stop =
      ⟨old, [.checkMask, .checkWidths, .checkOrder, .checkCache]⟩ := by
  have hr := (initialize_partition true args hash old.cache).2.1.mpr ⟨⟨d, h⟩, hit⟩
  simp [edit, hr]

theorem interrupted_miss (args : Arguments) (hash : HashKey) (old : Editor)
    (lib filler : Bool) (d : DrawingPlan) (h : Accepted true args d)
    (miss : sameStateExact hash old.cache args = false) :
    edit true args hash old lib filler true = ⟨⟨invalidate old.cache, none⟩,
      [.checkMask, .checkWidths, .checkOrder, .checkCache, .munge, .expire, .deleteLines]⟩ ∧
    ∀ next, sameStateExact hash (edit true args hash old lib filler true).editor.cache next =
      false := by
  have hr := ((initialize_partition true args hash old.cache).2.2 d).mpr ⟨h, miss⟩
  simp [edit, hr, fun next => (invalidate_contract hash old.cache next).2.2]

/-- At every legal cache miss the saved object is precisely the expansion of
the executable graph. Both the legacy port repair and filler paths are covered. -/
theorem rebuild_contract (args : Arguments) (hash : HashKey) (old : Editor)
    (lib filler : Bool) (d : DrawingPlan) (h : Accepted true args d)
    (miss : sameStateExact hash old.cache args = false) :
    edit true args hash old lib filler false =
      ⟨⟨saveState hash lib args, some (realize d)⟩,
       [.checkMask, .checkWidths, .checkOrder, .checkCache, .munge, .expire, .deleteLines,
        .restorePorts] ++ (if filler then [] else [.createFiller]) ++
       [.sizeFiller d.width, .connect, .clean, .annotate d.order.label, .save]⟩ ∧
    Complete d.order d.count d.width (realize d) ∧
    (generatedGraph d.order d.count d.width).output =
      some ⟨d.count - 1, Nat.sub_lt h.2.1.1 (by decide)⟩ := by
  have hr := ((initialize_partition true args hash old.cache).2.2 d).mpr ⟨h, miss⟩
  exact ⟨by rw [edit]; simp only [hr, Bool.false_eq_true, ↓reduceIte]; rfl,
    generated_complete _ _ _ h.2.1.1, generated_output _ h.2.1.1⟩

/-- For a legal width pair, an invalid order aborts even on an exact hit. -/
theorem invalid_order_preserves (args : Arguments) (hash : HashKey) (old : Editor)
    (lib filler stop : Bool) {n w : Nat} (h : Legal n w)
    (hp : integerValue (requestedWidth args "pin_width") = some (↑(n * w) : Int))
    (hs : integerValue (requestedWidth args "sout_width") = some (w : Int))
    (ho : ∀ o : ChunkOrder, requestedOrder args ≠ .chars o.label) :
    initializeResolved true args hash old.cache = .rejected .badOrder ∧
    edit true args hash old lib filler stop =
      ⟨old, [.checkMask, .checkWidths, .checkOrder]⟩ := by
  have hd : decodeOrder (requestedOrder args) = none := by
    cases he : decodeOrder (requestedOrder args) with
    | none => rfl
    | some o => exact False.elim (ho o ((decode_order_iff _ _).mp he))
  obtain ⟨hn, hmax, hw, hwmax, hpmax⟩ := h
  have a := (checked_width_iff _ _).mpr ⟨hp, Nat.mul_pos hn hw, hpmax⟩
  have b := (checked_width_iff _ _).mpr ⟨hs, hw, hwmax⟩
  have hr : initializeResolved true args hash old.cache = .rejected .badOrder := by
    simp [initializeResolved, validate, drawingPlan, a, b, Nat.mul_div_left _ hw,
      Nat.not_lt.mpr hmax, hd]
  exact ⟨hr, by simp [edit, hr, checksBeforeError]⟩

end Casper.ParallelToSerial

namespace Casper.ParallelToSerial
namespace Simulink
open Casper.Simulink

inductive Pin | pin | ld | shift

def inputs (n w : Nat) : Ports :=
  ⟨Pin, fun
    | .pin => packed (n * w)
    | .ld | .shift => flagTy, false⟩

def outputs (w : Nat) : Ports := noSync (single (packed w))

def pins {n w : Nat} (x : Stream (inputs n w)) (t : Nat) : Input n w :=
  ⟨(x t).data .pin, (x t).data .ld == 1, (x t).data .shift == 1⟩

def block (o : ChunkOrder) (n w : Nat) : SimulinkBlock (inputs n w) (outputs w) :=
  ⟨fun x t => ⟨fun _ => (graphOutput (generatedGraph o n w) (pins x) t).getD 0, false⟩⟩

theorem spec (o : ChunkOrder) (n w : Nat) (hn : 0 < n) :
    Complete o n w (realize ⟨o, n, w⟩) ∧
    ∀ (x : Stream (inputs n w)) t, ((block o n w).run x t).data () =
      wordSpec o (pins x) t ⟨n - 1, by omega⟩ := by
  refine ⟨generated_complete o n w hn, fun x t => ?_⟩
  exact congrArg (fun y : Option (BitVec w) => y.getD 0)
    (generated_public_contract o hn (pins x) t)

end Simulink
end Casper.ParallelToSerial
