import CasperLean.Blocks.BusAccumulatorComplete

/-!
Execution of the generated lane-wire descriptors, and an explicit incoming-bus
width interface for the MSB-relative Slice profile. This remains a Lean circuit
interpreter, not an execution theorem for MATLAB or a vendor netlist evaluator.
Enable targets port two without reset and port three with reset.
-/

namespace Casper.BusAccumulator

def wireMatches (source destination : Node) (destinationPort : Nat) (edge : Edge) : Bool :=
  decide (edge.source = source ∧ edge.destination = destination ∧
    edge.destinationPort = destinationPort)

/-- Routing follows the generated edge list; the source port is read from the
selected descriptor, rather than replaced by the destination lane index. -/
def findLaneWire (c : Config) (i : Nat) (source : Node) (destinationPort : Nat) : Option Edge :=
  (laneEdges c i).find? (wireMatches source (.accumulator i) destinationPort)

theorem data_wire_lookup (c : Config) (i : Nat) :
    findLaneWire c i .dataSplit 1 = some ⟨.dataSplit, i + 1, .accumulator i, 1⟩ := by
  cases hr : c.reset <;> cases he : c.enable <;>
    simp [findLaneWire, laneEdges, wireMatches, enableDestination, hr, he]

theorem reset_wire_lookup (c : Config) (i : Nat) :
    findLaneWire c i .resetSplit 2 =
      if c.reset then some ⟨.resetSplit, controlOwner c i + 1, .accumulator i, 2⟩ else none := by
  cases hr : c.reset <;> cases he : c.enable <;>
    simp [findLaneWire, laneEdges, wireMatches, enableDestination, hr, he]

theorem enable_wire_lookup (c : Config) (i : Nat) :
    findLaneWire c i .enableSplit (if c.reset then 3 else 2) =
      if c.enable then some ⟨.enableSplit, controlOwner c i + 1, .accumulator i, if c.reset then 3 else 2⟩ else none := by
  cases hr : c.reset <;> cases he : c.enable <;>
    simp [findLaneWire, laneEdges, wireMatches, enableDestination, hr, he]

theorem join_wire_lookup (c : Config) (i : Nat) :
    (laneEdges c i).find? (wireMatches (.accumulator i) .join (i + 1)) =
      some ⟨.accumulator i, 1, .join, i + 1⟩ := by
  cases hr : c.reset <;> cases he : c.enable <;>
    simp [laneEdges, wireMatches, hr, he]

theorem lane_wires_in_drawing (c : Config) (i : Fin c.lanes.length) (edge : Edge)
    (h : edge ∈ laneEdges c i.val) : edge ∈ drawingEdges c := by
  have hn : c.lanes.isEmpty = false := by
    cases hl : c.lanes with
    | nil => have hi := i.isLt; simp [hl] at hi
    | cons lane rest => simp
  have hm : edge ∈ (List.range c.lanes.length).flatMap (laneEdges c) :=
    List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, h⟩
  simp [drawingEdges, hn, hm]

theorem misc_wires_in_drawing (c : Config) (hm : c.misc = true)
    (hn : c.lanes.isEmpty = false) :
    Edge.mk (.input .misci) 1 .miscDelay 1 ∈ drawingEdges c ∧
    Edge.mk .miscDelay 1 (.output .misco) 1 ∈ drawingEdges c := by
  simp [drawingEdges, hm, hn]

/-- The data expander has one-based output ports. The impossible port zero and
an absent port produce zero only in this total helper; the lookup theorem proves
that the generated data route always chooses an existing positive port. -/
def splitDataPort (c : Config) (port word : Nat) : Int :=
  if port = 0 then 0 else
    match c.lanes[port - 1]? with
    | none => 0
    | some lane => decodeBits lane.kind lane.inputWidth
        (sliceBits word lane.inputWidth (inputOffset c (port - 1)))

def splitControlPort (c : Config) (port word : Nat) : Bool :=
  sliceBits word 1 (c.logicalCount - 1 - (port - 1)) == 1

def routedData (c : Config) (i : Nat) (a : Frame) : Int :=
  match findLaneWire c i .dataSplit 1 with
  | none => 0
  | some edge => splitDataPort c edge.sourcePort a.data

def routedReset (c : Config) (i : Nat) (a : Frame) : Bool :=
  match findLaneWire c i .resetSplit 2 with
  | none => false
  | some edge => splitControlPort c edge.sourcePort a.resets

def routedEnable (c : Config) (i : Nat) (a : Frame) : Bool :=
  match findLaneWire c i .enableSplit (if c.reset then 3 else 2) with
  | none => true
  | some edge => splitControlPort c edge.sourcePort a.enables

theorem routed_data_exact (c : Config) (i : Fin c.lanes.length) (a : Frame) :
    routedData c i.val a = laneInput c i a.data := by
  simp [routedData, data_wire_lookup, splitDataPort, laneInput]


theorem routed_reset_exact (c : Config) (i : Nat) (a : Frame) :
    routedReset c i a = resetAt c i a := by
  cases hr : c.reset <;>
    simp [routedReset, reset_wire_lookup, splitControlPort, resetAt, controlBit, hr]

theorem routed_enable_exact (c : Config) (i : Nat) (a : Frame) :
    routedEnable c i a = enableAt c i a := by
  cases he : c.enable <;>
    simp [routedEnable, enable_wire_lookup, splitControlPort, enableAt, controlBit, he]

/-- A direct interpretation of each generated accumulator's data/control
routes. The primitive and independent misc register are those of Complete. -/
def routedStep (c : Config) (s : State c) (a : Frame) : State c where
  cells := fun i => laneStep c.lanes[i] (routedReset c i.val a) (routedEnable c i.val a)
    s.ticks (routedData c i.val a) (s.cells i)
  ticks := s.ticks + 1
  miscRegister := if c.misc && !c.lanes.isEmpty then some a.misc else none

theorem routedStep_eq_step (c : Config) (s : State c) (a : Frame) :
    routedStep c s a = step c s a := by
  have hc : (fun i : Fin c.lanes.length =>
      laneStep c.lanes[i] (routedReset c i.val a) (routedEnable c i.val a)
        s.ticks (routedData c i.val a) (s.cells i)) =
      (fun i : Fin c.lanes.length =>
      laneStep c.lanes[i] (resetAt c i.val a) (enableAt c i.val a)
        s.ticks (laneInput c i a.data) (s.cells i)) := by
    funext i
    rw [routed_reset_exact, routed_enable_exact, routed_data_exact]
  unfold routedStep step
  rw [hc]

def routedRunFrom (c : Config) : State c → List Frame → State c
  | s, [] => s
  | s, a :: rest => routedRunFrom c (routedStep c s a) rest

def routedRun (c : Config) (history : List Frame) : State c :=
  routedRunFrom c (initial c) history

theorem routedRunFrom_eq_runFrom (c : Config) (s : State c) (history : List Frame) :
    routedRunFrom c s history = runFrom c s history := by
  induction history generalizing s with
  | nil => rfl
  | cons a rest ih => simp [routedRunFrom, runFrom, routedStep_eq_step, ih]

theorem routedRun_eq_run (c : Config) (history : List Frame) :
    routedRun c history = run c history :=
  routedRunFrom_eq_runFrom c (initial c) history

def readAccumulatorOutput (c : Config) (s : State c) (node : Node) (port : Nat) : Cell :=
  match node with
  | .accumulator j =>
      if h : j < c.lanes.length then
        if port = 1 then s.cells ⟨j, h⟩ else initialCell
      else initialCell
  | _ => initialCell

def joinedCell (c : Config) (s : State c) (i : Nat) : Cell :=
  match (laneEdges c i).find? (wireMatches (.accumulator i) .join (i + 1)) with
  | none => initialCell
  | some edge => readAccumulatorOutput c s edge.source edge.sourcePort

theorem joined_cell_exact (c : Config) (s : State c) (i : Fin c.lanes.length) :
    joinedCell c s i.val = s.cells i := by
  simp [joinedCell, join_wire_lookup, readAccumulatorOutput, i.isLt]

/-- Output bus composition consumes the accumulator nodes and output ports
selected by the generated join descriptors, in destination-port order. -/
def routedOutput (c : Config) (s : State c) : Output :=
  output c { s with cells := fun i => joinedCell c s i.val }

theorem routedOutput_eq_output (c : Config) (s : State c) :
    routedOutput c s = output c s := by
  have h : (fun i : Fin c.lanes.length => joinedCell c s i.val) = s.cells := by
    funext i
    exact joined_cell_exact c s i
  simp [routedOutput, h]

theorem routed_complete_contract (c : Config) (history : List Frame) :
    output c (routedRun c history) = publicContract c history := by
  rw [routedRun_eq_run]
  exact complete_contract c history

theorem routed_output_complete_contract (c : Config) (history : List Frame) :
    routedOutput c (routedRun c history) = publicContract c history := by
  rw [routedOutput_eq_output]
  exact routed_complete_contract c history

/-- Declared physical incoming widths. Widths are not inferred from payload
values: leading zeroes do not change which bit is the input MSB. -/
structure BusWidths where
  data : Nat
  reset : Nat
  enable : Nat
  deriving DecidableEq, Repr

def requiredDataWidth (c : Config) : Nat := (c.lanes.map Lane.inputWidth).sum

def WidthsLegal (c : Config) (widths : BusWidths) : Prop :=
  c.lanes.isEmpty = true ∨
    requiredDataWidth c ≤ widths.data ∧
    (c.reset = true → c.logicalCount ≤ widths.reset) ∧
    (c.enable = true → c.logicalCount ≤ widths.enable)

inductive InterfaceError where
  | dataTooNarrow (required provided : Nat)
  | resetTooNarrow (required provided : Nat)
  | enableTooNarrow (required provided : Nat)
  deriving DecidableEq, Repr

/-- This is a formal interface admission check, not a claim that the parent
initializer explicitly checks physical signal widths. An empty graph has no
ports; absent reset/enable ports impose no width requirement. -/
def widthCheck (c : Config) (widths : BusWidths) : Except InterfaceError Unit := do
  if c.lanes.isEmpty then return ()
  if widths.data < requiredDataWidth c then
    throw (.dataTooNarrow (requiredDataWidth c) widths.data)
  if c.reset = true ∧ widths.reset < c.logicalCount then
    throw (.resetTooNarrow c.logicalCount widths.reset)
  if c.enable = true ∧ widths.enable < c.logicalCount then
    throw (.enableTooNarrow c.logicalCount widths.enable)
  return ()

theorem widthCheck_success (c : Config) (widths : BusWidths) (h : WidthsLegal c widths) :
    widthCheck c widths = .ok () := by
  rcases h with hempty | ⟨hd, hr, he⟩
  · simp [widthCheck, hempty, pure, Except.pure]
  · have hd' : ¬ widths.data < requiredDataWidth c := by omega
    have hr' : ¬ (c.reset = true ∧ widths.reset < c.logicalCount) := by
      rintro ⟨hreset, hw⟩
      have := hr hreset
      omega
    have he' : ¬ (c.enable = true ∧ widths.enable < c.logicalCount) := by
      rintro ⟨henable, hw⟩
      have := he henable
      omega
    simp [widthCheck, hd', hr', he', pure, Except.pure]

theorem widthCheck_empty (c : Config) (widths : BusWidths) (h : c.lanes.isEmpty = true) :
    widthCheck c widths = .ok () := by simp [widthCheck, h, pure, Except.pure]

theorem widthCheck_success_iff (c : Config) (widths : BusWidths) :
    widthCheck c widths = .ok () ↔ WidthsLegal c widths := by
  constructor
  · intro h
    by_cases hempty : c.lanes.isEmpty = true
    · exact Or.inl hempty
    · have hd : requiredDataWidth c ≤ widths.data := by
        by_cases bad : widths.data < requiredDataWidth c
        · simp [widthCheck, hempty, bad, bind, pure, Except.bind, Except.pure] at h
        · omega
      have hd' : ¬ widths.data < requiredDataWidth c := by omega
      have hr : c.reset = true → c.logicalCount ≤ widths.reset := by
        intro hreset
        by_cases bad : widths.reset < c.logicalCount
        · simp [widthCheck, hempty, hd', hreset, bad, bind, pure, Except.bind,
            Except.pure] at h
        · omega
      have hr' : ¬ (c.reset = true ∧ widths.reset < c.logicalCount) := by
        rintro ⟨hreset, bad⟩
        have := hr hreset
        omega
      have he : c.enable = true → c.logicalCount ≤ widths.enable := by
        intro henable
        by_cases bad : widths.enable < c.logicalCount
        · simp [widthCheck, hempty, hd', hr', henable, bad, bind, pure,
            Except.bind, Except.pure] at h
        · omega
      exact Or.inr ⟨hd, hr, he⟩
  · exact widthCheck_success c widths

theorem data_underwidth (c : Config) (widths : BusWidths)
    (hn : c.lanes.isEmpty = false) (h : widths.data < requiredDataWidth c) :
    widthCheck c widths = .error (.dataTooNarrow (requiredDataWidth c) widths.data) := by
  simp [widthCheck, hn, h, bind, pure, Except.bind, Except.pure] <;> rfl

theorem reset_underwidth (c : Config) (widths : BusWidths)
    (hn : c.lanes.isEmpty = false) (hd : requiredDataWidth c ≤ widths.data)
    (hr : c.reset = true) (h : widths.reset < c.logicalCount) :
    widthCheck c widths = .error (.resetTooNarrow c.logicalCount widths.reset) := by
  have hd' : ¬ widths.data < requiredDataWidth c := by omega
  simp [widthCheck, hn, hd', hr, h, bind, pure, Except.bind, Except.pure] <;> rfl

theorem enable_underwidth (c : Config) (widths : BusWidths)
    (hn : c.lanes.isEmpty = false) (hd : requiredDataWidth c ≤ widths.data)
    (hr : c.reset = true → c.logicalCount ≤ widths.reset)
    (he : c.enable = true) (h : widths.enable < c.logicalCount) :
    widthCheck c widths = .error (.enableTooNarrow c.logicalCount widths.enable) := by
  have hd' : ¬ widths.data < requiredDataWidth c := by omega
  have hr' : ¬ (c.reset = true ∧ widths.reset < c.logicalCount) := by
    rintro ⟨hreset, hw⟩
    have := hr hreset
    omega
  simp [widthCheck, hn, hd', hr', he, h, bind, pure, Except.bind, Except.pure] <;> rfl

def dataGap (c : Config) (widths : BusWidths) : Nat := widths.data - requiredDataWidth c
def resetGap (c : Config) (widths : BusWidths) : Nat := widths.reset - c.logicalCount
def enableGap (c : Config) (widths : BusWidths) : Nat := widths.enable - c.logicalCount

/-- Keep the requested most significant portion of each physical bus. Low
padding bits are ignored. Bits above the declared physical width are the usual
natural-number residue extension, not additional physical input bits. -/
def alignFrame (c : Config) (widths : BusWidths) (a : Frame) : Frame where
  data := a.data / 2 ^ dataGap c widths
  resets := a.resets / 2 ^ resetGap c widths
  enables := a.enables / 2 ^ enableGap c widths
  misc := a.misc

def alignHistory (c : Config) (widths : BusWidths) (history : List Frame) : List Frame :=
  history.map (alignFrame c widths)

theorem sliceBits_shift (word width offset gap : Nat) :
    sliceBits (word / 2 ^ gap) width offset = sliceBits word width (gap + offset) := by
  simp [sliceBits, Nat.div_div_eq_div_mul, Nat.pow_add]

theorem aligned_data_slice (c : Config) (widths : BusWidths) (i : Fin c.lanes.length)
    (a : Frame) :
    laneInput c i (alignFrame c widths a).data =
      decodeBits c.lanes[i].kind c.lanes[i].inputWidth
        (sliceBits a.data c.lanes[i].inputWidth (dataGap c widths + inputOffset c i.val)) := by
  simp [laneInput, alignFrame, sliceBits_shift]

theorem aligned_reset_slice (c : Config) (widths : BusWidths) (i : Nat) (a : Frame) :
    resetAt c i (alignFrame c widths a) =
      (c.reset && (sliceBits a.resets 1
        (resetGap c widths + (c.logicalCount - 1 - controlOwner c i)) == 1)) := by
  simp [resetAt, controlBit, alignFrame, sliceBits_shift]

theorem aligned_enable_slice (c : Config) (widths : BusWidths) (i : Nat) (a : Frame) :
    enableAt c i (alignFrame c widths a) =
      (!c.enable || (sliceBits a.enables 1
        (enableGap c widths + (c.logicalCount - 1 - controlOwner c i)) == 1)) := by
  simp [enableAt, controlBit, alignFrame, sliceBits_shift]

def inputPrefixWidth (c : Config) (i : Nat) : Nat :=
  ((c.lanes.take (i + 1)).map Lane.inputWidth).sum

theorem input_width_partition (c : Config) (i : Nat) :
    inputPrefixWidth c i + inputOffset c i = requiredDataWidth c := by
  unfold inputPrefixWidth inputOffset requiredDataWidth
  rw [← List.sum_append, ← List.map_append, List.take_append_drop]

theorem data_gap_msb_offset (c : Config) (widths : BusWidths) (i : Nat)
    (h : requiredDataWidth c ≤ widths.data) :
    dataGap c widths + inputOffset c i = widths.data - inputPrefixWidth c i := by
  have hp := input_width_partition c i
  unfold dataGap
  omega

/-- With admitted width, alignment computes the literal physical-MSB slice:
shift by physical width minus the cumulative input widths through this lane. -/
theorem physical_data_slice (c : Config) (widths : BusWidths) (i : Fin c.lanes.length)
    (a : Frame) (h : requiredDataWidth c ≤ widths.data) :
    laneInput c i (alignFrame c widths a).data =
      decodeBits c.lanes[i].kind c.lanes[i].inputWidth
        (sliceBits a.data c.lanes[i].inputWidth (widths.data - inputPrefixWidth c i.val)) := by
  rw [aligned_data_slice, data_gap_msb_offset c widths i.val h]

theorem control_gap_msb_offset (provided required owner : Nat)
    (hw : required ≤ provided) (ho : owner < required) :
    (provided - required) + (required - 1 - owner) = provided - 1 - owner := by omega

theorem alignHistory_length (c : Config) (widths : BusWidths) (history : List Frame) :
    (alignHistory c widths history).length = history.length := by simp [alignHistory]

theorem exact_width_alignment (c : Config) (a : Frame) :
    alignFrame c ⟨requiredDataWidth c, c.logicalCount, c.logicalCount⟩ a = a := by
  cases a
  simp [alignFrame, dataGap, resetGap, enableGap]

def runInterface (c : Config) (widths : BusWidths) (history : List Frame) :
    Except InterfaceError Output := do
  widthCheck c widths
  return routedOutput c (routedRun c (alignHistory c widths history))

theorem interface_complete_contract (c : Config) (widths : BusWidths) (history : List Frame)
    (h : WidthsLegal c widths) :
    runInterface c widths history = .ok (publicContract c (alignHistory c widths history)) := by
  simp [runInterface, widthCheck_success c widths h, routed_output_complete_contract,
    Functor.map, Except.map]

theorem interface_underwidth (c : Config) (widths : BusWidths) (history : List Frame)
    (hn : c.lanes.isEmpty = false) (h : widths.data < requiredDataWidth c) :
    runInterface c widths history = .error (.dataTooNarrow (requiredDataWidth c) widths.data) := by
  simp [runInterface, data_underwidth c widths hn h, Functor.map, Except.map]

theorem exact_widths_legal (c : Config) :
    WidthsLegal c ⟨requiredDataWidth c, c.logicalCount, c.logicalCount⟩ := by
  exact Or.inr ⟨Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩

theorem exact_width_interface_contract (c : Config) (history : List Frame) :
    runInterface c ⟨requiredDataWidth c, c.logicalCount, c.logicalCount⟩ history =
      .ok (publicContract c history) := by
  have h := interface_complete_contract c
    ⟨requiredDataWidth c, c.logicalCount, c.logicalCount⟩ history (exact_widths_legal c)
  have hf : alignFrame c ⟨requiredDataWidth c, c.logicalCount, c.logicalCount⟩ =
      fun a => a := by
    funext a
    exact exact_width_alignment c a
  simpa [alignHistory, hf] using h

theorem empty_widths_admitted (r : RawConfig) (widths : BusWidths) :
    widthCheck (emptyConfig r) widths = .ok () := by
  simp [widthCheck, emptyConfig, pure, Except.pure]

theorem absent_control_widths_irrelevant (c : Config) (widths : BusWidths)
    (hr : c.reset = false) (he : c.enable = false)
    (hd : requiredDataWidth c ≤ widths.data) :
    widthCheck c widths = .ok () := by
  apply widthCheck_success
  exact Or.inr ⟨hd, by simp [hr], by simp [he]⟩

theorem wider_bus_selects_high_bits :
    sliceBits (171 / 2 ^ 4) 4 0 = 10 ∧ sliceBits 171 4 0 = 11 := by decide

def widerWitnessConfig : Config :=
  ⟨[⟨4, 4, 0, .unsigned, .wrap⟩], 1, false, false, false, false⟩

theorem wider_interface_productive :
    runInterface widerWitnessConfig ⟨8, 0, 0⟩ [⟨171, 0, 0, 99⟩] =
      .ok ⟨[some 10], some 10, none, 1⟩ := by rfl

theorem narrow_interface_rejected :
    runInterface widerWitnessConfig ⟨3, 0, 0⟩ [⟨5, 0, 0, 99⟩] =
      .error (.dataTooNarrow 4 3) := by rfl

/- Each child has its own local port namespace. Parent split port i+1 is
the child's i-th outport and parent join port i+1 is its i-th inport.
The two numbers on a Slice are the width and signed MSB displacement. -/
inductive Device where
  | port (number : Nat)
  | arbitrary (formats : List InputFormat)
  | equal (count : Nat) (format : InputFormat)
  | create (count : Nat)
  | acc (parameters : List (String × String))
  | delay (latency : Nat)
  | slice (width : Nat) (bit1 : Int) (boolean : Bool)
  | reinterpret (kind : InputKind) (point : Int)
  | concat (count : Nat)
  deriving DecidableEq, Repr

abbrev Instance := Node × Device

def beforeBits (c : Config) (i : Nat) : Nat :=
  ((c.lanes.take i).map Lane.inputWidth).sum

def splitNodes (bus : InputPort) (i offset : Nat) (f : InputFormat) : List Instance :=
  [(.slice bus i, .slice f.width (-Int.ofNat offset) (f.kind == .boolean))] ++
  (if f.kind == .boolean then [] else [(.cast bus i, .reinterpret f.kind f.point)]) ++
  [(.expandOut bus i, .port (i+1))]

def splitWires (bus : InputPort) (i : Nat) (kind : InputKind) : List Edge :=
  [⟨.expandIn bus, 1, .slice bus i, 1⟩] ++
  if kind == .boolean then [⟨.slice bus i, 1, .expandOut bus i, 1⟩]
  else [⟨.slice bus i, 1, .cast bus i, 1⟩, ⟨.cast bus i, 1, .expandOut bus i, 1⟩]

def controlNodes (bus : InputPort) (split : Node) (n : Nat) : List Instance :=
  [(split, .equal n ⟨1, 0, .boolean⟩), (.expandIn bus, .port 1)] ++
  (List.range n).flatMap fun i => splitNodes bus i i ⟨1, 0, .boolean⟩

def controlWires (bus : InputPort) (n : Nat) : List Edge :=
  (List.range n).flatMap fun i => splitWires bus i .boolean

def laneNodes (c : Config) (i : Fin c.lanes.length) : List Instance :=
  let l := c.lanes[i]
  splitNodes .din i.val (beforeBits c i.val) (laneInputFormat l) ++
  [(.accumulator i.val, .acc (accumulatorParameters c l)),
   (.packIn i.val, .port (i.val+1)), (.packCast i.val, .reinterpret .unsigned 0)]

def childLaneWires (c : Config) (i : Fin c.lanes.length) : List Edge :=
  splitWires .din i.val c.lanes[i].kind ++
  [⟨.packIn i.val, 1, .packCast i.val, 1⟩] ++
  (if c.lanes.length > 1 then [⟨.packCast i.val, 1, .concat, i.val+1⟩]
   else [⟨.packCast i.val, 1, .packOut, 1⟩])

def generatedNodes (c : Config) : List Instance :=
  if c.lanes.isEmpty then [] else
  ((inputPorts c).zipIdx 1).map (fun p => (.input p.1, .port p.2)) ++
  ((outputPorts c).zipIdx 1).map (fun p => (.output p.1, .port p.2)) ++
  [(.dataSplit, .arbitrary (c.lanes.map laneInputFormat)), (.expandIn .din, .port 1),
   (.join, .create c.lanes.length), (.packOut, .port 1)] ++
  (if c.reset then controlNodes .rst .resetSplit c.logicalCount else []) ++
  (if c.enable then controlNodes .en .enableSplit c.logicalCount else []) ++
  (if c.misc then [(.miscDelay, .delay 1)] else []) ++
  (if c.lanes.length > 1 then [(.concat, .concat c.lanes.length)] else []) ++
  (List.finRange c.lanes.length).flatMap (laneNodes c)

def generatedWires (c : Config) : List Edge :=
  if c.lanes.isEmpty then [] else
  drawingEdges c ++
  (if c.reset then controlWires .rst c.logicalCount else []) ++
  (if c.enable then controlWires .en c.logicalCount else []) ++
  (if c.lanes.length > 1 then [⟨.concat, 1, .packOut, 1⟩] else []) ++
  (List.finRange c.lanes.length).flatMap (childLaneWires c)

/-- Port allocation independently by prefix count. -/
def portPlan (c : Config) : List Instance :=
  [(.input .din, .port 1)] ++
  (if c.reset then [(.input .rst, .port 2)] else []) ++
  (if c.enable then [(.input .en, .port (if c.reset then 3 else 2))] else []) ++
  (if c.misc then [(.input .misci, .port (2 + c.reset.toNat + c.enable.toNat))] else []) ++
  [(.output .dout, .port 1)] ++
  (if c.misc then [(.output .misco, .port 2)] else [])

theorem public_port_numbers (c : Config) (hn : c.lanes.isEmpty = false) :
    ((inputPorts c).zipIdx 1).map (fun p => (Node.input p.1, Device.port p.2)) ++
    ((outputPorts c).zipIdx 1).map (fun p => (Node.output p.1, Device.port p.2)) =
      portPlan c := by
  cases hr : c.reset <;> cases he : c.enable <;> cases hm : c.misc <;>
    simp [inputPorts, outputPorts, portPlan, hn, hr, he, hm]

theorem control_chains_exact (bus : InputPort) (split : Node) (n : Nat) :
    controlNodes bus split n =
      [(split, .equal n ⟨1, 0, .boolean⟩), (.expandIn bus, .port 1)] ++
      (List.range n).flatMap (fun i =>
        [(.slice bus i, .slice 1 (-Int.ofNat i) true), (.expandOut bus i, .port (i+1))]) ∧
    controlWires bus n = (List.range n).flatMap (fun i =>
      [⟨.expandIn bus, 1, .slice bus i, 1⟩, ⟨.slice bus i, 1, .expandOut bus i, 1⟩]) :=
  ⟨rfl, rfl⟩

theorem lane_chain_exact (c : Config) (i : Fin c.lanes.length) :
    let l := c.lanes[i]
    let j := i.val
    laneNodes c i =
      [(.slice .din j, .slice l.inputWidth (-Int.ofNat ((c.lanes.take j).map Lane.inputWidth).sum)
        (l.kind == .boolean))] ++
      (if l.kind == .boolean then [] else [(.cast .din j, .reinterpret l.kind l.binaryPoint)]) ++
      [(.expandOut .din j, .port (j+1)),
       (.accumulator j, .acc [("rst", if c.reset then "on" else "off"),
        ("en", if c.enable then "on" else "off"), ("hasbypass", if c.reset then "on" else "off"),
        ("overflow", match l.overflow with
          | .wrap => "Wrap" | .saturate => "Saturate" | .flag => "Flag as error"),
        ("n_bits", toString l.outputWidth)]),
       (.packIn j, .port (j+1)), (.packCast j, .reinterpret .unsigned 0)] ∧
    childLaneWires c i =
      [⟨.expandIn .din, 1, .slice .din j, 1⟩] ++
      (if l.kind == .boolean then [⟨.slice .din j, 1, .expandOut .din j, 1⟩]
       else [⟨.slice .din j, 1, .cast .din j, 1⟩, ⟨.cast .din j, 1, .expandOut .din j, 1⟩]) ++
      [⟨.packIn j, 1, .packCast j, 1⟩] ++
      (if c.lanes.length > 1 then [⟨.packCast j, 1, .concat, j+1⟩]
       else [⟨.packCast j, 1, .packOut, 1⟩]) := by
  dsimp only
  cases ho : c.lanes[i.val].overflow <;>
    simp [laneNodes, childLaneWires, splitNodes, splitWires, beforeBits, laneInputFormat,
      accumulatorParameters, switchText, overflowText, ho]

theorem parent_wires_exact (c : Config) (hn : c.lanes.isEmpty = false) :
    drawingEdges c =
      [⟨.input .din, 1, .dataSplit, 1⟩] ++
      (if c.reset then [⟨.input .rst, 1, .resetSplit, 1⟩] else []) ++
      (if c.enable then [⟨.input .en, 1, .enableSplit, 1⟩] else []) ++
      (List.range c.lanes.length).flatMap (fun i =>
        let owner := if c.complex then i / 2 else i
        [⟨.dataSplit, i+1, .accumulator i, 1⟩, ⟨.accumulator i, 1, .join, i+1⟩] ++
        (if c.reset then [⟨.resetSplit, owner+1, .accumulator i, 2⟩] else []) ++
        (if c.enable then [⟨.enableSplit, owner+1, .accumulator i, if c.reset then 3 else 2⟩] else [])) ++
      [⟨.join, 1, .output .dout, 1⟩] ++
      (if c.misc then [⟨.input .misci, 1, .miscDelay, 1⟩,
        ⟨.miscDelay, 1, .output .misco, 1⟩] else []) := by
  unfold drawingEdges laneEdges
  cases hr : c.reset <;> simp [controlOwner, enableDestination, hn]

/-- Exact lists fix cardinality and exclude extra edges. The component
equalities above cover every sublist, including single-lane direct packing. -/
theorem generated_graph_exact (c : Config) (hn : c.lanes.isEmpty = false) :
    generatedNodes c = portPlan c ++
      [(.dataSplit, .arbitrary (c.lanes.map fun l => ⟨l.inputWidth, l.binaryPoint, l.kind⟩)),
       (.expandIn .din, .port 1), (.join, .create c.lanes.length), (.packOut, .port 1)] ++
      (if c.reset then controlNodes .rst .resetSplit c.logicalCount else []) ++
      (if c.enable then controlNodes .en .enableSplit c.logicalCount else []) ++
      (if c.misc then [(.miscDelay, .delay 1)] else []) ++
      (if c.lanes.length > 1 then [(.concat, .concat c.lanes.length)] else []) ++
      (List.finRange c.lanes.length).flatMap (laneNodes c) ∧
    generatedWires c = drawingEdges c ++
      (if c.reset then controlWires .rst c.logicalCount else []) ++
      (if c.enable then controlWires .en c.logicalCount else []) ++
      (if c.lanes.length > 1 then [⟨.concat, 1, .packOut, 1⟩] else []) ++
      (List.finRange c.lanes.length).flatMap (childLaneWires c) := by
  unfold generatedNodes generatedWires
  rw [hn, public_port_numbers c hn]
  exact ⟨rfl, rfl⟩

theorem no_empty_graph_artifacts (c : Config) (hn : c.lanes.isEmpty = true) :
    generatedNodes c = [] ∧ generatedWires c = [] := by
  simp [generatedNodes, generatedWires, hn]

theorem generated_lane_connected (c : Config) (i : Fin c.lanes.length) :
    (∀ node ∈ laneNodes c i, node ∈ generatedNodes c) ∧
    (∀ wire ∈ childLaneWires c i, wire ∈ generatedWires c) ∧
    (∀ wire ∈ laneEdges c i.val, wire ∈ generatedWires c) := by
  have hn : c.lanes.isEmpty = false := by
    have hi := i.isLt
    cases h : c.lanes with
    | nil => simp [h] at hi
    | cons => rfl
  rw [(generated_graph_exact c hn).1, (generated_graph_exact c hn).2]
  refine ⟨?_, ?_, ?_⟩
  · intro node h
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, by simp, h⟩)
  · intro wire h
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, by simp, h⟩)
  · intro wire h
    simp [lane_wires_in_drawing c i wire h]

theorem resolved_enable_route (r : RawConfig) (c : Config) (h : resolve r = .ok c)
    (i : Fin c.lanes.length) (he : c.enable = true) :
    controlOwner c i.val < c.logicalCount ∧
    requestedEnablePort c = some (if c.reset then 3 else 2) ∧
    Edge.mk .enableSplit (controlOwner c i.val + 1) (.accumulator i.val)
      (if c.reset then 3 else 2) ∈ generatedWires c := by
  refine ⟨resolved_control_owner_in_range r c h _ i.isLt, ?_,
    (generated_lane_connected c i).2.2 _ (lane_enable_edge c i.val he)⟩
  rw [enable_port_agrees]
  simp [compactEnablePort, he]

theorem generated_slice_exact (r : RawConfig) (c : Config) (h : resolve r = .ok c)
    (i : Fin c.lanes.length) (w : BusWidths) (hw : requiredDataWidth c ≤ w.data) (a : Frame) :
    let l := c.lanes[i]
    let k := beforeBits c i.val
    k + l.inputWidth ≤ 2^53 ∧
    (Node.slice .din i.val, Device.slice l.inputWidth (-Int.ofNat k) (l.kind == .boolean))
      ∈ generatedNodes c ∧
    routedData c i.val (alignFrame c w a) = decodeBits l.kind l.inputWidth
      (sliceBits a.data l.inputWidth (w.data - (k + l.inputWidth))) := by
  dsimp only
  have hp : inputPrefixWidth c i.val = beforeBits c i.val + c.lanes[i].inputWidth := by
    unfold inputPrefixWidth beforeBits
    rw [List.take_succ_eq_append_getElem i.isLt, List.map_append, List.sum_append]
    simp
  refine ⟨?_, (generated_lane_connected c i).1 _ (by simp [laneNodes, splitNodes, laneInputFormat]), ?_⟩
  · rw [← hp]
    have hb : requiredDataWidth c ≤ 2^53 := (resolved_slice_range r c h).1
    have := input_width_partition c i.val
    omega
  · rw [routed_data_exact, physical_data_slice c w i a hw, hp]

def inputCode : InputKind → Int
  | .unsigned => 0
  | .signed => 1
  | .boolean => 2
  | .discard => 9

def LegalLane (l : Lane) : Prop :=
  InputFormatValid (laneInputFormat l) ∧ l.kind ≠ .discard ∧ 0 < l.outputWidth

theorem valid_input_decodes (l : Lane) (i : Nat) (h : LegalLane l) :
    resolveInput i l.inputWidth l.binaryPoint (inputCode l.kind) = .ok (laneInputFormat l) := by
  rcases l with ⟨w, o, p, k, m⟩
  simp only [LegalLane, InputFormatValid, laneInputFormat] at h
  rcases h with ⟨⟨hw, hp, hb⟩, hk, _⟩
  cases k with
  | unsigned => simpa [laneInputFormat, inputCode, configKind, configKindCode] using
      config_input_resolves i (w : Int) p false (by omega) hp
  | signed => simpa [laneInputFormat, inputCode, configKind, configKindCode] using
      config_input_resolves i (w : Int) p true (by omega) hp
  | boolean =>
    obtain ⟨rfl, rfl⟩ := hb rfl
    rfl
  | discard => exact (hk rfl).elim

theorem legal_inputs_resolve (ls : List Lane) (index budget : Nat)
    (hv : ∀ l ∈ ls, LegalLane l) (hw : (ls.map Lane.inputWidth).sum ≤ budget) :
    resolveInputsFrom ls.length index (ls.map fun l => (l.inputWidth : Int))
      (ls.map Lane.binaryPoint) (ls.map fun l => inputCode l.kind) budget =
      .ok (ls.map laneInputFormat) := by
  induction ls generalizing index budget with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons] at hw
    have hb : ¬ budget < l.inputWidth := by omega
    have rest := ih (index+1) (budget-l.inputWidth)
      (fun k h => hv k (List.mem_cons_of_mem l h)) (by omega)
    simp [resolveInputsFrom, hb, valid_input_decodes l index (hv l (by simp)),
      rest, bind, pure, Except.bind, Except.pure]

theorem legal_lanes_resolve (ls : List Lane) (reset enable : Bool)
    (index ports : Nat) (prior : Option Overflow)
    (hv : ∀ l ∈ ls, LegalLane l) (hc : index + ls.length ≤ ports) :
    resolveLanes reset enable ports index prior (ls.map laneInputFormat)
      (ls.map fun l => (l.outputWidth : Int)) (ls.map fun l => configOverflowCode l.overflow) =
      .ok ls := by
  induction ls generalizing index prior with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.length_cons] at hc
    have hb : ¬ ports ≤ index := by omega
    have hw := (hv l (by simp)).2.2
    have rest := ih (index+1) (some l.overflow) (fun k h => hv k (List.mem_cons_of_mem l h)) (by omega)
    simp [resolveLanes, config_overflow_resolves, Nat.ne_of_gt hw, hb, enable_port_present_of,
      rest, bind, pure, Except.bind, Except.pure, laneInputFormat]

/-- A source-facing sufficient domain. The count and all five comparisons
read only the original mask arrays. The lane list may be heterogeneous and
the output pattern may have a shorter period than the input descriptors. -/
structure LegalLayout (r : RawConfig) (ls : List Lane) : Prop where
  nonempty : r.nBitsIn.isEmpty = false
  valid : preflight r = .ok ()
  count : ls.length = sourcePhysical r
  lanes : ∀ l ∈ ls, LegalLane l
  budget : (ls.map Lane.inputWidth).sum ≤ 2^53
  widths : ∀ i : Fin ls.length, sourceEntry r r.nBitsIn i.val = some (ls[i].inputWidth : Int)
  points : ∀ i : Fin ls.length, sourceEntry r r.binPtIn i.val = some ls[i].binaryPoint
  kinds : ∀ i : Fin ls.length, sourceEntry r r.typeIn i.val = some (inputCode ls[i].kind)
  outputs : ∀ i : Fin ls.length, sourceEntry r r.nBitsOut i.val = some (ls[i].outputWidth : Int)
  modes : ∀ i : Fin ls.length, sourceEntry r r.overflows i.val = some (configOverflowCode ls[i].overflow)

def layoutConfig (r : RawConfig) (ls : List Lane) : Config :=
  ⟨ls, sourceCount r, r.reset, r.enable, r.complex, r.misc⟩

theorem populated_lane_map (r : RawConfig) (ls : List Lane) (hc : ls.length = sourcePhysical r)
    (a b : IntArray) (f : Lane → Int) (hp : Populated r a b)
    (h : ∀ i : Fin ls.length, sourceEntry r a i.val = some (f ls[i])) :
    b.values = ls.map f := by
  apply List.ext_getElem
  · rw [List.length_map, hp.1, hc]
  intro i hi hj
  rw [List.length_map] at hj
  obtain ⟨x, hx, he⟩ := hp.2 i (by rwa [← hc])
  rw [List.getElem?_eq_getElem hi] at hx
  rw [List.getElem_map]
  exact (Option.some.inj hx).trans (Option.some.inj (he.symm.trans (h ⟨i, hj⟩)))

theorem legal_layout_resolves (r : RawConfig) (ls : List Lane) (h : LegalLayout r ls) :
    resolve r = .ok (layoutConfig r ls) := by
  have hp : ((ls.map laneInputFormat).filter fun f => f.kind != .discard) =
      ls.map laneInputFormat := by
    apply List.filter_eq_self.mpr
    intro f hf
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hf
    simp [laneInputFormat, (h.lanes _ hl).2.1]
  have hn : normalizeConfig r = .ok (normalizedRows r) := by simp [normalizeConfig, h.valid]
  obtain ⟨hc, hw, hb, ht, ho, hf⟩ := normalized_source_entries r _ hn
  have widths := populated_lane_map r ls h.count _ _ (fun l => (l.inputWidth : Int)) hw h.widths
  have points := populated_lane_map r ls h.count _ _ Lane.binaryPoint hb h.points
  have kinds := populated_lane_map r ls h.count _ _ (fun l => inputCode l.kind) ht h.kinds
  have outputs := populated_lane_map r ls h.count _ _ (fun l => (l.outputWidth : Int)) ho h.outputs
  have modes := populated_lane_map r ls h.count _ _ (fun l => configOverflowCode l.overflow) hf h.modes
  have count := h.count
  unfold sourcePhysical at count
  simp only [resolve, h.nonempty, Bool.false_eq_true, ↓reduceIte, bind, pure, Except.bind,
    Except.pure, normalizeConfig, h.valid, resolveInputs, hc, ← count, widths, points, kinds,
    outputs, modes, legal_inputs_resolve ls 0 sliceLimit h.lanes h.budget, hp, List.length_map,
    legal_lanes_resolve ls r.reset r.enable 0 ls.length none h.lanes (by omega)]
  rfl

theorem legal_layout_contract (r : RawConfig) (ls : List Lane) (h : LegalLayout r ls)
    (widths : BusWidths) (history : List Frame) (hw : WidthsLegal (layoutConfig r ls) widths) :
    let c := layoutConfig r ls
    resolve r = .ok c ∧
    (∀ i : Fin ls.length, r.enable = true →
      Edge.mk .enableSplit (controlOwner c i.val + 1) (.accumulator i.val)
        (if r.reset then 3 else 2) ∈ generatedWires c) ∧
    runInterface c widths history = .ok (publicContract c (alignHistory c widths history)) := by
  have hs := legal_layout_resolves r ls h
  exact ⟨hs, fun i he => (resolved_enable_route r _ hs i he).2.2,
    interface_complete_contract _ _ _ hw⟩

end Casper.BusAccumulator
