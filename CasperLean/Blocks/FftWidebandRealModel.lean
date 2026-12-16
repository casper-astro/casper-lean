import CasperLean.Blocks.FftWidebandRealStructure
import CasperLean.Blocks.FftWidebandRealHistory
import CasperLean.Blocks.BiplexCoreFamilyContract
import CasperLean.Blocks.BiRealUnscr4xContract
import CasperLean.Blocks.FftDirectFamilyHistory
import CasperLean.Blocks.FftUnscramblerFamily
import CasperLean.Blocks.RiToCComplete
import CasperLean.Blocks.BusCreateComplete
import CasperLean.Blocks.BusExpandComplete

/-!
The clock interpreter for the source-shaped wideband-real composition.  The
private 4x wrapper here is built from already accepted children.  It is not an
import from the concurrent fft_biplex_real_4x submission.  Primitive policies,
coefficient data and absent-wire completions are explicit inputs; no desired
child output equation occurs in the runtime environment.
-/
namespace Casper.FftWidebandReal

abbrev PackedWord := ButterflyDirectFamily.PackedWord

structure OutputUnscrambler (p : Parameters) where
  config : FftUnscrambler.CircuitConfig
  synchronousEnable : Bool
  ready : FftUnscrambler.resolveCircuit
    (FftUnscrambler.resolvedContext (unscramblerParameters p))
    (unscramblerParameters p) synchronousEnable = .ok config

inductive OutputStage (p : Parameters)
  | bypass (disabled : effectiveUnscramble p = false)
  | reordered (enabled : effectiveUnscramble p = true) (child : OutputUnscrambler p)

/-- All child preconditions are configuration equations or the accepted
children's own resolved configuration records. Physical bus correspondence also
requires RealOutputFits, DirectOutputFits and FinalOutputFits at their interfaces. -/
structure Network where
  source : Parameters
  sourceReady : ReadyForChildren source
  core : Blocks.BiplexCoreFamily.Config
  coreSource : core.source = coreParameters source
  real : BiRealUnscr4x.Config
  realSource : real.raw = realParameters source
  direct : FftDirectFamily.Network
  directSource : direct.source = directParameters source
  outputStage : OutputStage source

structure Input where
  data : Nat → Nat → Nat
  sync : Bool := false
  shift : Nat := 0
  enable : Bool := true

/-- Completion policies apply only to absent observations. Logical OR is
represented by a bitwise OR on one flag per stream after regrouping. -/
structure Environment (network : Network) where
  core : Blocks.BiplexCoreFamily.Environment network.core.stages
  direct : FftDirectFamily.Environment network.direct
  coreDataCompletion : Nat → Bool → Nat
  coreControlCompletion : Nat → Bool → Bool
  realDataCompletion : Nat → Nat → Nat
  directDataCompletion : Nat → Nat → Nat → Nat
  directControlCompletion : Nat → Bool → Bool
  outputInitial : Nat → ReorderFamily.LaneData

def flattenInput (p : Parameters) (input : Nat → Input) (time lane : Nat) : Nat :=
  (input time).data (lane / lanesPerStream p) (lane % lanesPerStream p)

def delayedInput (p : Parameters) (input : Nat → Input) (time lane : Nat) : Nat :=
  clockPipe (inputCycles p) 0 (fun t => flattenInput p input t lane) time

def boundedRealWord (p : Parameters) (bits : Nat) : HW.TV :=
  ⟨{ w := (effectiveInputWidth p).toNat }, bits % 2 ^ (effectiveInputWidth p).toNat⟩

/-- First real input is the high component, second is the low component. -/
def realPair (p : Parameters) (re im : Nat) : HW.TV :=
  let a := boundedRealWord p re
  let b := boundedRealWord p im
  ⟨{ w := a.ty.w + b.ty.w }, a.bits * 2 ^ b.ty.w + b.bits⟩

def pairAt (p : Parameters) (input : Nat → Input) (time group : Nat)
    (odd : Bool) : HW.TV :=
  let base := 4 * group + if odd then 2 else 0
  realPair p (delayedInput p input time base) (delayedInput p input time (base + 1))

def packedPairs (p : Parameters) (input : Nat → Input) (time : Nat)
    (odd : Bool) : Nat :=
  Casper.concat ((List.range (groupCount p)).map fun group =>
    let word := pairAt p input time group odd
    (word.bits, word.ty.w))

def delayedShift (p : Parameters) (input : Nat → Input) :=
  clockPipe (inputCycles p) 0 (fun t => (input t).shift)

def coreInput (p : Parameters) (input : Nat → Input) (time : Nat) :
    Blocks.BiplexCoreFamily.Input :=
  { pol1 := packedPairs p input time false
    pol2 := packedPairs p input time true
    sync := clockPipe (inputCycles p) false (fun t => (input t).sync) time
    shift := delayedShift p input time
    enable := if p.async then
      clockPipe (inputCycles p) false (fun t => (input t).enable) time else true }

def coreTrace (network : Network) (env : Environment network) (input : Nat → Input) :
    Blocks.BiplexCoreFamily.Trace :=
  Blocks.BiplexCoreFamily.execute network.core env.core (coreInput network.source input)

def completeCoreWord (env : Environment network) (trace : Blocks.BiplexCoreFamily.Trace)
    (time : Nat) (second : Bool) : Nat :=
  ((if second then (trace.values time).minus else (trace.values time).plus).map (·.bits)).getD
    (env.coreDataCompletion time second)

def realInput (network : Network) (env : Environment network)
    (trace : Blocks.BiplexCoreFamily.Trace) : BiRealUnscr4x.Inputs :=
  { even := fun time => completeCoreWord env trace time false
    odd := fun time => completeCoreWord env trace time true
    sync := fun time => (trace.values time).sync.getD (env.coreControlCompletion time false)
    en := fun time => if network.source.async then
      ((trace.values time).valid.getD none).getD (env.coreControlCompletion time true)
      else true }

def realTrace (network : Network) (env : Environment network) (input : Nat → Input) :
    BiRealUnscr4x.Wires :=
  BiRealUnscr4x.execute network.real (realInput network env (coreTrace network env input))

def realOutputBus (network : Network) (trace : BiRealUnscr4x.Wires)
    (time lane : Nat) : Option HW.TV :=
  match ((trace.outputs time).data ⟨lane % 4, Nat.mod_lt _ (by decide)⟩).value with
  | .ok bits => some ⟨{ w := network.real.mirror.totalWidth }, bits⟩
  | .error _ => none

def realOutputDivision (p : Parameters) : Blocks.BusExpandMixedLane :=
  ⟨(2 * biplexWidth p).toNat, 0, .unsigned⟩

def realOutputDivisions (p : Parameters) : List Blocks.BusExpandMixedLane :=
  List.replicate (groupCount p) (realOutputDivision p)

/-- Requested MSB-relative Slice geometry. Unset vendor Slice mode is the
same explicitly chosen interpretation as the accepted bus_expand model. -/
def expandedRealWord (network : Network) (trace : BiRealUnscr4x.Wires)
    (time lane : Nat) : Option HW.TV :=
  Blocks.busExpandMixedCycle (realOutputDivisions network.source) (lane / 4)
    (realOutputBus network trace time (lane % 4))

def expandRealLane (network : Network) (env : Environment network)
    (trace : BiRealUnscr4x.Wires) (time lane : Nat) : Nat :=
  ((expandedRealWord network trace time lane).map (·.bits)).getD
    (env.realDataCompletion time lane)

def directInput (network : Network) (env : Environment network) (input : Nat → Input)
    (trace : BiRealUnscr4x.Wires) (time : Nat) : FftDirectFamily.Input :=
  { data := fun stream lane => clockPipe (interstageCycles network.source) 0
      (fun t => expandRealLane network env trace t
        (stream * lanesPerStream network.source + lane)) time
    sync := clockPipe (interstageCycles network.source) false (fun t => (trace.outputs t).sync) time
    shift := delayedShift network.source input time / 2 ^ (biplexStages network.source).toNat %
      2 ^ logLanes network.source
    enable := if network.source.async then
      clockPipe (interstageCycles network.source) false
        (fun t => (trace.outputs t).valid.getD false) time else true }

def directTrace (network : Network) (env : Environment network) (input : Nat → Input) :
    Nat → FftDirectFamily.Output :=
  FftDirectFamily.execute network.direct env.direct
    (directInput network env input (realTrace network env input))

/-- Width requested by each final equal division of the direct child. -/
def directOutputWidth := FftDirectFamily.finalWordWidth

/-- Actual complex bits per stream on one final butterfly branch. stageOutputWidth
uses the last stage's growth/cap decision or the selected floating encoding. -/
def butterflyComplexWidth (d : FftDirectFamily.Parameters) : Nat :=
  (2 * FftDirectFamily.stageOutputWidth d (FftDirectFamily.stageCount d - 1)).toNat

def DirectOutputFits (d : FftDirectFamily.Parameters) : Prop :=
  directOutputWidth d ≤ butterflyComplexWidth d

instance directOutputFitsDecidable (d : FftDirectFamily.Parameters) : Decidable (DirectOutputFits d) :=
  inferInstanceAs (Decidable (directOutputWidth d ≤ butterflyComplexWidth d))

/-- Configured complex slot at the final bus_create. The direct expander's
word width already includes both components. Bypass has no such interface. -/
def finalSlotWidth (p : Parameters) : Nat :=
  2 * (FftUnscrambler.componentWidth (unscramblerParameters p)).toNat

def FinalOutputFits (network : Network) : Prop :=
  effectiveUnscramble network.source = true →
    directOutputWidth network.direct.source = finalSlotWidth network.source

def directBusValue (word : PackedWord) : HW.TV := ⟨{ w := word.width }, word.bits⟩

def directFieldSample (d : FftDirectFamily.Parameters) (stream : Nat) (wire : Option PackedWord) :
    Option HW.TV :=
  Blocks.busExpandFieldSample ⟨directOutputWidth d, 0, .unsigned⟩
    (stream * directOutputWidth d) (wire.map directBusValue)

/-- The actual selected plus/minus bus before the final direct output expander. -/
def finalButterflyBus (d : FftDirectFamily.Network) (env : FftDirectFamily.Environment d)
    (input : Nat → FftDirectFamily.Input) (time bin : Nat) : Option PackedWord :=
  let stage := FftDirectFamily.stageCount d.source - 1
  let index := FftDirectFamily.bitReverse (FftDirectFamily.stageCount d.source) bin
  FftDirectFamily.selectedButterflyBus index
    (FftDirectFamily.stageTrace d env input stage (index / 2) time)

def completeDirectData (env : Environment network) (trace : Nat → FftDirectFamily.Output)
    (time stream lane : Nat) : Nat :=
  ((trace time).data stream lane).map (·.bits) |>.getD
    (env.directDataCompletion time stream lane)

def outputUnscramblerInput (network : Network) (env : Environment network)
    (trace : Nat → FftDirectFamily.Output) : FftUnscrambler.Input :=
  { data := fun time stream lane => clockPipe (interstageCycles network.source) 0
      (fun t => completeDirectData env trace t stream lane) time
    sync := clockPipe (interstageCycles network.source) false (fun t =>
      (trace t).sync.getD (env.directControlCompletion t false))
    enable := if network.source.async then
      clockPipe (interstageCycles network.source) false (fun t =>
        ((trace t).valid.getD none).getD (env.directControlCompletion t true))
      else fun _ => true }

/-- The first group occupies the high bit of the raw packed bus. -/
def groupFlag (p : Parameters) (bits group : Nat) : Bool :=
  bits.testBit (groupCount p - 1 - group)

/-- Flatten an interval of overlapping groups into one stream flag. -/
def streamFlag (p : Parameters) (bits s : Nat) : Bool :=
  (List.range (groupSpan p s)).any fun offset => groupFlag p bits (firstGroup p s + offset)

def regroup (p : Parameters) (bits : Nat) : Nat :=
  if lanesPerStream p = 4 then bits
  else Casper.concat ((List.range (streamCount p)).map fun s => ((streamFlag p bits s).toNat, 1))

def Environment.overflowWidth {network : Network} (_env : Environment network) : Nat :=
  streamCount network.source

def overflowWord (env : Environment network) (a b : Option PackedWord) : Option PackedWord := do
  let x ← a
  let y ← b
  pure ⟨env.overflowWidth, (x.bits ||| regroup network.source y.bits) % 2 ^ env.overflowWidth⟩

def overflowTrace (env : Environment network) (core : Blocks.BiplexCoreFamily.Trace)
    (direct : Nat → FftDirectFamily.Output) : Nat → Option PackedWord :=
  clockPipe 1 (some ⟨env.overflowWidth, 0⟩)
    (fun time => overflowWord env (direct time).overflow (core.values time).overflow)

def retainedData (p : Parameters) (direct : FftDirectFamily.Output) : List (Option PackedWord) :=
  (List.range (streamCount p)).flatMap fun stream =>
    (List.range (outputsPerStream p)).map fun lane => direct.data stream lane

structure Output where
  data : List (Option PackedWord)
  sync : Option Bool
  overflow : Option PackedWord
  valid : Option (Option Bool)

def bypassObservation (p : Parameters) (overflow : Option PackedWord)
    (direct : FftDirectFamily.Output) : Output :=
  { data := retainedData p direct
    sync := direct.sync
    overflow := overflow
    valid := if p.async then direct.valid else none }

def reorderedObservation (overflow : Option PackedWord) (output : FftUnscrambler.Output) : Output :=
  { data := output.data.map fun word => some ⟨word.width, word.bits⟩
    sync := some output.sync
    overflow := overflow
    valid := output.valid.map some }

/-- Total interpreter projection. At the reordered hardware port the width-preserving
registers and the child packer agree on word boundaries under FinalOutputFits. -/
def observe (network : Network) (env : Environment network)
    (core : Blocks.BiplexCoreFamily.Trace) (direct : Nat → FftDirectFamily.Output) :
    Nat → Output :=
  match network.outputStage with
  | .bypass _ => fun time =>
      bypassObservation network.source (overflowTrace env core direct time) (direct time)
  | .reordered _ child => fun time =>
      reorderedObservation (overflowTrace env core direct time)
        (FftUnscrambler.runAt child.config (outputUnscramblerInput network env direct)
          env.outputInitial time)

/-- Named internal wires are inspectable; no Optional-to-physical-valid claim
is hidden by the public projection. -/
structure Execution where
  core : Blocks.BiplexCoreFamily.Trace
  real : BiRealUnscr4x.Wires
  direct : Nat → FftDirectFamily.Output
  output : Nat → Output

def execution (network : Network) (env : Environment network) (input : Nat → Input) : Execution :=
  { core := coreTrace network env input
    real := realTrace network env input
    direct := directTrace network env input
    output := observe network env (coreTrace network env input) (directTrace network env input) }

def execute (network : Network) (env : Environment network) (input : Nat → Input) : Nat → Output :=
  (execution network env input).output

def run (network : Network) (env : Environment network) (input : Nat → Input)
    (length : Nat) : List Output := finiteTrace (execute network env input) length

theorem input_shift_delivery (p : Parameters) (input : Nat → Input) (event : Nat) :
    (coreInput p input (event + inputCycles p)).shift = (input event).shift :=
  clockPipe_delivery _ _ _ _

theorem direct_shift_slice (network : Network) (env : Environment network)
    (input : Nat → Input) (trace : BiRealUnscr4x.Wires) (time : Nat) :
    (directInput network env input trace time).shift =
      delayedShift network.source input time / 2 ^ (biplexStages network.source).toNat %
        2 ^ logLanes network.source := rfl


/-- Exact downstream resolver observations for an active parent request.
The optional final child is evaluated only when that child is generated.
These diagnostics preserve inherited failures; they do not recast them as
parent validation errors or claim that a non-generated child was invoked. -/
structure ChildDiagnostics where
  core : Blocks.BiplexCoreFamily.Resolution
  real : BiRealUnscr4x.Compilation
  direct : FftDirectFamily.SourceResolution
  output : Option (Except FftUnscrambler.CallbackResult FftUnscrambler.CircuitConfig)

def diagnoseChildren (p : Parameters) (synchronousEnable : Bool) : ChildDiagnostics :=
  { core := Blocks.BiplexCoreFamily.resolve (coreParameters p)
    real := BiRealUnscr4x.compile (realParameters p)
    direct := FftDirectFamily.resolveSource (FftDirectFamily.activeContext (directParameters p))
      (directParameters p)
    output := if effectiveUnscramble p then
      some (FftUnscrambler.resolveCircuit (FftUnscrambler.resolvedContext (unscramblerParameters p))
        (unscramblerParameters p) synchronousEnable) else none }

/-- Ordered interpretation of the individual direct requests. A schedule fault or
non-ready butterfly selects its exact location and result. Only a ready butterfly
advances to the rest of the cells. -/
def DirectCellsOutcome : List FftDirectFamily.StageCell → FftDirectFamily.SourceResolution → Prop
  | [], result => result = .stages .ready
  | cell :: rest, result =>
    match cell.request with
    | .scheduleIndexFailure stage => result = .stages (.scheduleIndexFailure stage)
    | .child parameters =>
      match ButterflyDirectFamily.resolve parameters with
      | .ready _ => DirectCellsOutcome rest result
      | other => result = .stages (.childResult cell.stage cell.group other)

private theorem direct_cells_outcome (cells : List FftDirectFamily.StageCell)
    (result : FftDirectFamily.SourceResolution) :
    result = .stages (FftDirectFamily.resolveStageCells cells) ↔
      DirectCellsOutcome cells result := by
  induction cells with
  | nil => rfl
  | cons cell rest ih =>
    cases hr : cell.request with
    | scheduleIndexFailure stage =>
      simp only [DirectCellsOutcome, FftDirectFamily.resolveStageCells, hr]
    | child parameters =>
      cases hc : ButterflyDirectFamily.resolve parameters <;>
        simp only [DirectCellsOutcome, FftDirectFamily.resolveStageCells, hr, hc, ih]

/-- The direct child classifies its own geometry, mask and multiplier errors.
A successful plan then visits its stage cells in source order. -/
theorem direct_diagnostics_exhaustive (p : Parameters) (constant : Bool)
    (result : FftDirectFamily.SourceResolution) :
    let d := directParameters p
    result = (diagnoseChildren p constant).direct ↔
      match FftDirectFamily.buildRequest (FftDirectFamily.activeContext d) d with
      | .planned _ => DirectCellsOutcome (FftDirectFamily.sourceStageCells d) result
      | other => result = .request other := by
  change result = FftDirectFamily.resolveSource (FftDirectFamily.activeContext (directParameters p))
    (directParameters p) ↔ _
  generalize directParameters p = d
  unfold FftDirectFamily.resolveSource
  cases FftDirectFamily.buildRequest (FftDirectFamily.activeContext d) d <;>
    simp only [direct_cells_outcome]

def FinalChildOutcome (u : FftUnscrambler.Parameters) (constant : Bool)
    (result : Option (Except FftUnscrambler.CallbackResult FftUnscrambler.CircuitConfig)) : Prop :=
  if u.fftSize = 0 then result = some (.error .zeroNoop)
  else if ¬FftUnscrambler.ParentValid u then result = some (.error .parentError)
  else if FftUnscrambler.componentWidth u ≤ 0 then
    result = some (.error (.redraw (.boundary .nonpositiveComponentWidth)))
  else match ReorderFamily.resolve (FftUnscrambler.reorderParameters u) with
    | .ready child => result = some (.ok (FftUnscrambler.circuitConfig u constant child))
    | other => result = some (.error (.redraw (.children u other)))

private theorem final_child_outcome (u : FftUnscrambler.Parameters) (constant : Bool)
    (result : Option (Except FftUnscrambler.CallbackResult FftUnscrambler.CircuitConfig)) :
    result = some (FftUnscrambler.resolveCircuit (FftUnscrambler.resolvedContext u) u constant) ↔
      FinalChildOutcome u constant result := by
  by_cases hz : u.fftSize = 0
  · simp [FinalChildOutcome, FftUnscrambler.resolveCircuit, FftUnscrambler.callback, FftUnscrambler.resolvedContext, hz]
  by_cases hv : FftUnscrambler.ParentValid u
  · by_cases hw : FftUnscrambler.componentWidth u ≤ 0
    · simp [FinalChildOutcome, FftUnscrambler.resolveCircuit, FftUnscrambler.callback,
        FftUnscrambler.resolvedContext, FftUnscrambler.plan, hz, hv, hw]
    · cases h : ReorderFamily.resolve (FftUnscrambler.reorderParameters u) <;>
        simp [FinalChildOutcome, FftUnscrambler.resolveCircuit, FftUnscrambler.callback,
          FftUnscrambler.resolvedContext, FftUnscrambler.plan, hz, hv, hw, h]
  · simp [FinalChildOutcome, FftUnscrambler.resolveCircuit, FftUnscrambler.callback, FftUnscrambler.resolvedContext, hz, hv]

/-- No final child at p=1 or when unscrambling is off. Otherwise the
signed callback guards and reorder result characterize each outcome. -/
theorem optional_child_diagnostics_exhaustive (p : Parameters) (constant : Bool)
    (result : Option (Except FftUnscrambler.CallbackResult FftUnscrambler.CircuitConfig)) :
    result = (diagnoseChildren p constant).output ↔
      if p.nInputs = 1 ∨ p.unscramble = false then result = none
      else FinalChildOutcome (unscramblerParameters p) constant result := by
  by_cases one : p.nInputs = 1
  · simp [diagnoseChildren, effectiveUnscramble, one]
  cases flag : p.unscramble <;>
    simp [diagnoseChildren, effectiveUnscramble, one, flag, final_child_outcome]

end Casper.FftWidebandReal
