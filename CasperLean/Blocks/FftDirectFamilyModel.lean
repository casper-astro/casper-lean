import CasperLean.Blocks.FftDirectFamilyConfig
import CasperLean.Blocks.ButterflyDirectFamilyContract
import CasperLean.Blocks.ButterflyDirectFamilyTiming

/-!
Source-ordered, clock-indexed execution of the resolved `fft_direct` network.
Each represented butterfly is the accepted executable child, not an assumed
FFT oracle.  Child Option values retain their model-fill/error information.
When a child wire is undefined, an explicit universally quantified completion
environment supplies its physical continuation.  No zero-fill choice is hidden
at an inter-block boundary, and every pre-completion wire remains inspectable.

Bus expansion uses the declared MSB-relative Slice interpretation.  The source
helper leaves the vendor Slice mode unset; this convention remains an external
implementation-correspondence boundary.
-/
namespace Casper.FftDirectFamily

/-- A resolved source request.  The only child hypotheses are equations of the
actual executable resolver, scoped to exactly the generated stage/group range.
The total child function is a harmless extension outside that finite range. -/
structure Network where
  source : Parameters
  sourceReady : ReadyForChildren source
  aliasFree : AliasFreeInterface source
  child : Nat → Nat → ButterflyDirectFamily.Config
  childReady : ∀ stage group, stage < stageCount source → group < 2 ^ stage →
    ButterflyDirectFamily.resolve (stageParameters source stage group) = .ready (child stage group)

structure Input where
  data : Nat → Nat → Nat
  sync : Bool := false
  shift : Nat := 0
  enable : Bool := true

/-- Resolved coefficient data is inherited from the accepted child. Undefined
wire completions are arbitrary data/control histories, never correctness laws. -/
structure Environment (network : Network) where
  coefficients : (stage group : Nat) →
    ButterflyDirectFamily.TwiddleEnvironment (network.child stage group).twiddle
  dataCompletion : Nat → Nat → Bool → Nat → Nat
  controlCompletion : Nat → Nat → Bool → Nat → Bool

structure Wires where
  a : Option ButterflyDirectFamily.PackedWord
  b : Option ButterflyDirectFamily.PackedWord
  sync : Option Bool
  enable : Option Bool
  shift : Bool
  deriving DecidableEq, Repr

/-- Source bus_create concatenates its numbered inputs most significant first. -/
def packUniform (width : Nat) : List Nat → Nat
  | [] => 0
  | value :: rest => (value % 2 ^ width) * 2 ^ (width * rest.length) +
      packUniform width rest

def entryComponentWordWidth (p : Parameters) : Nat := (2 * effectiveInputWidth p).toNat

def firstHalfLanes (p : Parameters) : Nat := streamCount p * 2 ^ (stageCount p - 1)

/-- Public port numbering is stream-major; the concatenating buses are
sample-major with streams adjacent.  `second` selects the upper sample half. -/
def entryValues (p : Parameters) (input : Input) (second : Bool) : List Nat :=
  (List.range (firstHalfLanes p)).map fun index =>
    input.data (index % streamCount p)
      (index / streamCount p + if second then 2 ^ (stageCount p - 1) else 0)

def entryBus (p : Parameters) (input : Input) (second : Bool) : ButterflyDirectFamily.PackedWord :=
  ⟨entryComponentWordWidth p * firstHalfLanes p,
   packUniform (entryComponentWordWidth p) (entryValues p input second)⟩

def readShiftBit (value stage : Nat) : Bool := decide (value / 2 ^ stage % 2 = 1)

def initialWires (p : Parameters) (input : Input) : Wires :=
  { a := some (entryBus p input false), b := some (entryBus p input true),
    sync := some input.sync,
    enable := some (if p.async then input.enable else true),
    shift := readShiftBit input.shift 0 }

/-- MSB-relative Slice geometry of the repaired stage plan. -/
def sliceWire (width index : Nat) (wire : Option ButterflyDirectFamily.PackedWord) : Option ButterflyDirectFamily.PackedWord :=
  wire.map fun word =>
    ⟨width, (word.bits / 2 ^ (word.width - index * width - width)) % 2 ^ width⟩

def selectedButterflyBus (group : Nat) (output : ButterflyDirectFamily.Output) : Option ButterflyDirectFamily.PackedWord :=
  if group % 2 = 0 then output.plus else output.minus

/-- For stage s+1, group g selects plus or minus from stage s group floor(g/2),
then splits that bus into two source-requested equal-width halves. -/
def internalWires (p : Parameters) (stage group : Nat) (previous : ButterflyDirectFamily.Output)
    (input : Input) : Wires :=
  { a := sliceWire (intermediateHalfWidth p stage) 0
      (selectedButterflyBus group previous)
    b := sliceWire (intermediateHalfWidth p stage) 1
      (selectedButterflyBus group previous)
    sync := previous.sync
    enable := if p.async then previous.valid.getD none else some true
    shift := readShiftBit input.shift (stage + 1) }

/-- Known words are preserved exactly. Only absent wires consult completion.
false/true selects a/b for data and sync/enable for control. -/
def completeWires (network : Network) (env : Environment network)
    (stage group time : Nat) (wires : Wires) : ButterflyDirectFamily.Input :=
  { ai := (wires.a.map (·.bits)).getD (env.dataCompletion stage group false time)
    bi := (wires.b.map (·.bits)).getD (env.dataCompletion stage group true time)
    sync := wires.sync.getD (env.controlCompletion stage group false time)
    enable := wires.enable.getD (env.controlCompletion stage group true time)
    shift := wires.shift }

/-- The recursion follows actual source stage order. Every history is unbounded
in clock; no bounded trace enumeration defines the execution. -/
def stageTrace (network : Network) (env : Environment network) (input : Nat → Input) :
    Nat → Nat → Nat → ButterflyDirectFamily.Output
  | 0, group => ButterflyDirectFamily.execute (network.child 0 group) (env.coefficients 0 group)
      (fun time => completeWires network env 0 group time
        (initialWires network.source (input time)))
  | stage + 1, group => ButterflyDirectFamily.execute (network.child (stage + 1) group)
      (env.coefficients (stage + 1) group)
      (fun time => completeWires network env (stage + 1) group time
        (internalWires network.source stage group
          (stageTrace network env input stage (group / 2) time) (input time)))

def stageWires (network : Network) (env : Environment network) (input : Nat → Input) :
    Nat → Nat → Nat → Wires
  | 0, _group, time => initialWires network.source (input time)
  | stage + 1, group, time => internalWires network.source stage group
      (stageTrace network env input stage (group / 2) time) (input time)

def stageInputs (network : Network) (env : Environment network) (input : Nat → Input)
    (stage group time : Nat) : ButterflyDirectFamily.Input :=
  completeWires network env stage group time
    (stageWires network env input stage group time)

def stageTwiddle (network : Network) (env : Environment network) (input : Nat → Input)
    (stage group : Nat) : Nat → ButterflyDirectFamily.TwiddleOutput :=
  ButterflyDirectFamily.executeTwiddle (network.child stage group) (env.coefficients stage group)
    (stageInputs network env input stage group)

def stageContributors (network : Network) (env : Environment network) (input : Nat → Input)
    (stage group : Nat) : Nat → Option ButterflyDirectFamily.Contributors :=
  ButterflyDirectFamily.contributors (network.child stage group) (stageTwiddle network env input stage group)

def stageFault (network : Network) (env : Environment network) (input : Nat → Input)
    (stage group time : Nat) : Option ButterflyDirectFamily.TwiddleFault :=
  (stageTwiddle network env input stage group time).fault

/-- Mask concatenation retains actual widths, including the floating child's
zero overflow driver with one bit per represented complex lane. -/
def concatenateWords : List (Option ButterflyDirectFamily.PackedWord) → Option ButterflyDirectFamily.PackedWord
  | [] => some ⟨0, 0⟩
  | first :: rest => do
      let high ← first
      let low ← concatenateWords rest
      pure ⟨high.width + low.width,
        (high.bits % 2 ^ high.width) * 2 ^ low.width + low.bits % 2 ^ low.width⟩

def orWords : List (Option ButterflyDirectFamily.PackedWord) → Option ButterflyDirectFamily.PackedWord
  | [] => some ⟨0, 0⟩
  | first :: rest => do
      let a ← first
      let b ← orWords rest
      let width := max a.width b.width
      pure ⟨width, (a.bits ||| b.bits) % 2 ^ width⟩

def stageOverflow (p : Parameters) (traces : Nat → Nat → Nat → ButterflyDirectFamily.Output)
    (stage time : Nat) : Option ButterflyDirectFamily.PackedWord :=
  concatenateWords ((List.range (2 ^ stage)).map fun group =>
    (traces stage group time).overflow)

def aggregateStageOverflow (p : Parameters) (traces : Nat → Nat → Nat → ButterflyDirectFamily.Output)
    (time : Nat) : Option ButterflyDirectFamily.PackedWord :=
  orWords ((List.range (stageCount p)).map fun stage => stageOverflow p traces stage time)

def overflowWideWidth (p : Parameters) : Nat :=
  (if p.floating then 4 else streamCount p) * 2 ^ (stageCount p - 1)

def firstOverflowRegisters (p : Parameters) (traces : Nat → Nat → Nat → ButterflyDirectFamily.Output) :
    Nat → Option ButterflyDirectFamily.PackedWord :=
  ButterflyDirectFamily.pipeline 2 (aggregateStageOverflow p traces) (some ⟨overflowWideWidth p, 0⟩)

def combineStreamMasks (p : Parameters) (wide : Option ButterflyDirectFamily.PackedWord) :
    Option ButterflyDirectFamily.PackedWord :=
  orWords ((List.range (2 ^ (stageCount p - 1))).map fun group =>
    sliceWire (streamCount p) group wide)

def combinedOverflow (p : Parameters) (traces : Nat → Nat → Nat → ButterflyDirectFamily.Output) :
    Nat → Option ButterflyDirectFamily.PackedWord :=
  if stageCount p = 1 then fun time => (traces 0 0 time).overflow
  else ButterflyDirectFamily.pipeline 2
    (fun time => combineStreamMasks p (firstOverflowRegisters p traces time))
    (some ⟨streamCount p, 0⟩)

def firstOverflowState (p : Parameters)
    (traces : Nat → Nat → Nat → ButterflyDirectFamily.Output) (time : Nat) :
    Fin 2 → Option ButterflyDirectFamily.PackedWord :=
  ButterflyDirectFamily.registerState 2 (aggregateStageOverflow p traces)
    (some ⟨overflowWideWidth p, 0⟩) time

def secondOverflowState (p : Parameters)
    (traces : Nat → Nat → Nat → ButterflyDirectFamily.Output) (time : Nat) :
    Fin 2 → Option ButterflyDirectFamily.PackedWord :=
  ButterflyDirectFamily.registerState 2
    (fun prior => combineStreamMasks p (firstOverflowRegisters p traces prior))
    (some ⟨streamCount p, 0⟩) time

structure Output where
  data : Nat → Nat → Option ButterflyDirectFamily.PackedWord
  sync : Option Bool
  overflow : Option ButterflyDirectFamily.PackedWord
  valid : Option (Option Bool)

def finalData (p : Parameters) (traces : Nat → Nat → Nat → ButterflyDirectFamily.Output)
    (time stream bin : Nat) : Option ButterflyDirectFamily.PackedWord :=
  let internalIndex := bitReverse (stageCount p) bin
  sliceWire (finalWordWidth p) stream
    (selectedButterflyBus internalIndex
      (traces (stageCount p - 1) (internalIndex / 2) time))

def publicObservation (p : Parameters) (traces : Nat → Nat → Nat → ButterflyDirectFamily.Output)
    (time : Nat) : Output :=
  { data := finalData p traces time
    sync := (traces (stageCount p - 1) 0 time).sync
    overflow := combinedOverflow p traces time
    valid := if p.async then (traces (stageCount p - 1) 0 time).valid else none }

def execute (network : Network) (env : Environment network) (input : Nat → Input) :
    Nat → Output :=
  publicObservation network.source (stageTrace network env input)

def run (network : Network) (env : Environment network) (input : Nat → Input)
    (length : Nat) : List Output := ButterflyDirectFamily.finiteRun (execute network env input) length

structure ChildObservation where
  wires : Wires
  completed : ButterflyDirectFamily.Input
  output : ButterflyDirectFamily.Output
  contributors : Option ButterflyDirectFamily.Contributors
  twiddleFault : Option ButterflyDirectFamily.TwiddleFault

/-- Model-only diagnostics make undefined wire completion and numerical child
errors visible without inventing a new physical public port. -/
def inspectChild (network : Network) (env : Environment network) (input : Nat → Input)
    (stage group time : Nat) : ChildObservation :=
  { wires := stageWires network env input stage group time
    completed := stageInputs network env input stage group time
    output := stageTrace network env input stage group time
    contributors := stageContributors network env input stage group time
    twiddleFault := stageFault network env input stage group time }

def splitWidthCompatible (p : Parameters) (stage : Nat) (wire : ButterflyDirectFamily.PackedWord) : Prop :=
  wire.width = 2 * intermediateHalfWidth p stage

def finalWidthCompatible (p : Parameters) (wire : ButterflyDirectFamily.PackedWord) : Prop :=
  wire.width = streamCount p * finalWordWidth p

theorem stageTrace_is_child_execution (network : Network) (env : Environment network)
    (input : Nat → Input) (stage group : Nat) :
    stageTrace network env input stage group =
      ButterflyDirectFamily.execute (network.child stage group) (env.coefficients stage group)
        (stageInputs network env input stage group) := by
  cases stage <;> rfl

/-- A node denotes one concrete block. The split and join branch index 0 is
the source's 'a' and 1 is 'b'. Data coordinates use the repaired port labels. -/
inductive Node
  | sync | shift | enable | syncOut | flag | dvalid
  | input (stream lane : Nat)
  | output (stream lane : Nat)
  | join (half : Nat)
  | slice (stage : Nat)
  | butterfly (stage group : Nat)
  | split (stage group half : Nat)
  | syncTerm (group : Nat)
  | enTerm (group : Nat)
  | stageFlag (stage : Nat)
  | flagOr | flagExpand | combine
  deriving DecidableEq

def dataNodeLabel (p : Parameters) : Node → Option String
  | .input s n => some (portLabel p "in" s n)
  | .output s n => some (portLabel p "out" s n)
  | _ => none

def generatedNodes (p : Parameters) : List Node :=
  [.sync, .shift, .syncOut, .flag, .join 0, .join 1] ++
  (if p.async then [.enable, .dvalid] else []) ++
  ((List.range (streamCount p)).flatMap fun s =>
    (List.range (laneCount p)).flatMap fun n => [.input s n, .output s n]) ++
  (if stageCount p = 1 then [] else [.flagOr, .flagExpand, .combine]) ++
  ((List.range (stageCount p)).flatMap fun i =>
    [.slice i] ++ (if stageCount p = 1 then [] else [.stageFlag i]) ++
    ((List.range (stageGroupCount i)).flatMap fun g =>
      [.butterfly i g, .split i g 0, .split i g 1])) ++
  ((List.range (overflowReductionGroups p)).flatMap fun g =>
    if g = 0 then [] else [.syncTerm g] ++ if p.async then [.enTerm g] else [])

/-- One source (with its one-based output port) per input pin, in destination
port order. Source ranges are checked separately in the contract. -/
def generatedInputs (p : Parameters) : Node → List (Node × Nat)
  | .join half => (List.range (firstHalfLanes p)).map fun k =>
      (.input (k % streamCount p) (k / streamCount p + half * 2 ^ (stageCount p - 1)), 1)
  | .slice _ => [(.shift, 1)]
  | .butterfly i g =>
      let parent := Node.butterfly (i-1) (g/2)
      let fromBus := fun k => if i = 0 then (Node.join (k-1), 1)
        else (Node.split (i-1) (g/2) (g%2), k)
      [fromBus 1, fromBus 2, (if i = 0 then (.sync, 1) else (parent, 4)), (.slice i, 1)] ++
        if p.async then [if i = 0 then (.enable, 1) else (parent, 5)] else []
  | .split i g b => [(.butterfly i g, b+1)]
  | .output s n =>
      let idx := finalWireIndex p n
      [(.split (stageCount p - 1) (idx/2) (idx%2), s+1)]
  | .syncOut => [(.butterfly (stageCount p - 1) 0, 4)]
  | .dvalid => [(.butterfly (stageCount p - 1) 0, 5)]
  | .syncTerm g => [(.butterfly (stageCount p - 1) g, 4)]
  | .enTerm g => [(.butterfly (stageCount p - 1) g, 5)]
  | .stageFlag i => (List.range (stageGroupCount i)).map fun g => (.butterfly i g, 3)
  | .flagOr => (List.range (stageCount p)).map fun i => (.stageFlag i, 1)
  | .flagExpand => [(.flagOr, 1)]
  | .combine => (List.range (overflowReductionGroups p)).map fun k => (.flagExpand, k+1)
  | .flag => if stageCount p = 1 then [(.butterfly 0 0, 3)] else [(.combine, 1)]
  | _ => []

/-- Finite adjacency table, keyed by destination node. The list position j
denotes input port j+1. Missing nodes have no row. -/
def generatedWires (p : Parameters) (dst : Node) : Option (List (Node × Nat)) :=
  if dst ∈ generatedNodes p then some (generatedInputs p dst) else none

end Casper.FftDirectFamily
