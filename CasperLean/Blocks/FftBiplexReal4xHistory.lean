import CasperLean.Blocks.BiplexCoreFamilyContract
import CasperLean.Blocks.BiRealUnscr4xProgress

/-!
Control delivery through the accepted core cascade and the accepted real
unscrambler. Service is stated at the original parent input. In particular,
the downstream enable assumption is proved from the actual core valid wires;
it is never supplied as an assumption about the internal child output.

The unconditional child contracts retain the complete startup observations.
The timing lemmas here identify every input clock after the explicit fill
latency, including arbitrary stalls and synchronization histories. Control
latency is intentionally separate from numerical data latency: the accepted
fixed butterfly source does not include both adder pipeline banks in its
control delay.
-/
namespace Casper.Blocks.FftBiplexReal4x.History

def decodedValid (value : BiplexCoreFamily.StageOutput) : Bool :=
  (value.valid.getD none).getD false

def frontValidLatency (stage : FftStageNFamily.Config) : Nat :=
  (stage.fan + stage.bram) + stage.mux + (stage.fan + stage.bram)

def stageValidLatency (stage : FftStageNFamily.Config)
    (coefficients : FftStageNFamily.CoefficientData stage) : Nat :=
  frontValidLatency stage +
    Casper.ButterflyDirectFamily.twiddleLatency stage.butterfly coefficients +
    Casper.ButterflyDirectFamily.controlTailCycles stage.butterfly

theorem stage_front_valid_delivery (stage : FftStageNFamily.Config)
    (input : Nat → FftStageNFamily.Input)
    (asynchronous : stage.source.async = true) (event : Nat) :
    FftStageNFamily.enableToButterfly stage input
      (event + frontValidLatency stage) = (input event).enable := by
  have enables : FftStageNFamily.inputEnable stage input = fun t => (input t).enable := by
    funext t
    simp only [FftStageNFamily.inputEnable, asynchronous, ↓reduceIte]
  simp only [FftStageNFamily.enableToButterfly, FftStageNFamily.muxEnable,
    FftStageNFamily.frontEnable, asynchronous, ↓reduceIte,
    FftStageNFamily.clockDelay, enables]
  rw [Casper.ButterflyDirectFamily.pipeline_compose,
    Casper.ButterflyDirectFamily.pipeline_compose]
  exact Casper.ButterflyDirectFamily.pipeline_delivery _ _ _ event

theorem butterfly_valid_delivery (c : Casper.ButterflyDirectFamily.Config)
    (coefficients : Casper.ButterflyDirectFamily.TwiddleEnvironment c.twiddle)
    (input : Nat → Casper.ButterflyDirectFamily.Input) (event : Nat) :
    (Casper.ButterflyDirectFamily.execute c coefficients input
      (event + (Casper.ButterflyDirectFamily.twiddleLatency c coefficients +
        Casper.ButterflyDirectFamily.controlTailCycles c))).valid =
      if c.source.async then some (some (input event).enable) else none := by
  have delivered := (Casper.ButterflyDirectFamily.sideband_delivery c input
    (Casper.ButterflyDirectFamily.executeTwiddle c coefficients input)
    (event + Casper.ButterflyDirectFamily.twiddleLatency c coefficients)).2
  rw [(Casper.ButterflyDirectFamily.twiddle_delivery_sidebands c coefficients input event).2]
    at delivered
  cases asynchronous : c.source.async <;>
    simpa [Casper.ButterflyDirectFamily.execute, asynchronous, Nat.add_assoc] using delivered

theorem stage_valid_delivery (stage : FftStageNFamily.Config)
    (policy : FftStageNFamily.Policy)
    (coefficients : FftStageNFamily.CoefficientData stage)
    (input : Nat → FftStageNFamily.Input)
    (asynchronous : stage.source.async = true) (event : Nat) :
    (FftStageNFamily.execute stage policy coefficients input
      (event + stageValidLatency stage coefficients)).valid =
      some (some (input event).enable) := by
  let childInput := FftStageNFamily.butterflyInput
    (FftStageNFamily.executeFront stage policy input)
  have childAsync : stage.butterfly.source.async = true :=
    (BiplexCoreFamily.stage_butterfly_async stage).trans asynchronous
  have front : (childInput (event + frontValidLatency stage)).enable =
      (input event).enable := stage_front_valid_delivery stage input asynchronous event
  have delivered := butterfly_valid_delivery stage.butterfly coefficients childInput
    (event + frontValidLatency stage)
  change (Casper.ButterflyDirectFamily.execute stage.butterfly coefficients childInput
    (event + stageValidLatency stage coefficients)).valid = _
  simpa only [childAsync, ↓reduceIte, front, stageValidLatency, Nat.add_assoc] using delivered

def cascadeValidLatency : {stages : List FftStageNFamily.Config} →
    BiplexCoreFamily.Environment stages → Nat
  | _, .nil => 0
  | _, @BiplexCoreFamily.Environment.cons stage _ _ coefficients tail =>
      stageValidLatency stage coefficients + cascadeValidLatency tail

/-- Every generated core stage forwards an enable after its own concrete
control pipeline. Arbitrary numerical coefficients and primitive selector
policies cannot change this sideband delivery law. -/
theorem cascade_valid_delivery {stages : List FftStageNFamily.Config}
    (environment : BiplexCoreFamily.Environment stages) :
    (∀ stage, stage ∈ stages → stage.source.async = true) →
    ∀ (shift : Nat → Nat) (previous : BiplexCoreFamily.Trace) (event : Nat),
    decodedValid ((BiplexCoreFamily.cascade environment true shift previous).values
      (event + cascadeValidLatency environment)) = decodedValid (previous.values event) := by
  induction environment with
  | nil =>
      intro _ shift previous event
      simp only [BiplexCoreFamily.cascade, cascadeValidLatency, Nat.add_zero]
  | @cons stage rest policy coefficients tail ih =>
      intro modes shift previous event
      have mode : stage.source.async = true := modes stage (by simp)
      have child := stage_valid_delivery stage policy coefficients
        (BiplexCoreFamily.connect true shift previous.values) mode event
      have step : decodedValid
          ((BiplexCoreFamily.executeStage stage policy coefficients true shift previous).values
            (event + stageValidLatency stage coefficients)) =
          decodedValid (previous.values event) := by
        change ((FftStageNFamily.execute stage policy coefficients
          (BiplexCoreFamily.connect true shift previous.values)
          (event + stageValidLatency stage coefficients)).valid.getD none).getD false = _
        rw [child]
        rfl
      have tailDelivery := ih
        (fun child present => modes child (List.mem_cons_of_mem stage present)) shift
        (BiplexCoreFamily.executeStage stage policy coefficients true shift previous)
        (event + stageValidLatency stage coefficients)
      simpa only [BiplexCoreFamily.cascade, cascadeValidLatency, Nat.add_assoc]
        using tailDelivery.trans step

def coreValidLatency (c : BiplexCoreFamily.Config)
    (environment : BiplexCoreFamily.Environment c.stages) : Nat :=
  cascadeValidLatency (BiplexCoreFamily.normalizeEnvironment c.source.nInputs.toNat environment)

theorem core_valid_delivery (c : BiplexCoreFamily.Config)
    (environment : BiplexCoreFamily.Environment c.stages)
    (input : Nat → BiplexCoreFamily.Input)
    (asynchronous : c.source.async = true) (event : Nat) :
    decodedValid ((BiplexCoreFamily.execute c environment input).values
      (event + coreValidLatency c environment)) = (input event).enable := by
  have delivered := cascade_valid_delivery
    (BiplexCoreFamily.normalizeEnvironment c.source.nInputs.toNat environment)
    (fun stage present => (c.stage_async stage present).trans asynchronous)
    (fun t => (input t).shift) (BiplexCoreFamily.seedTrace c.source input) event
  simpa only [BiplexCoreFamily.execute, coreValidLatency, asynchronous,
    decodedValid, BiplexCoreFamily.seedTrace, BiplexCoreFamily.seedValues,
    ↓reduceIte, Option.getD_some] using delivered

def RootService (input : Nat → BiplexCoreFamily.Input) : Prop :=
  ∃ start, ∀ t, start ≤ t → (input t).enable = true

theorem core_eventual_valid (c : BiplexCoreFamily.Config)
    (environment : BiplexCoreFamily.Environment c.stages)
    (input : Nat → BiplexCoreFamily.Input)
    (asynchronous : c.source.async = true) (service : RootService input) :
    ∃ start, ∀ t, start ≤ t →
      decodedValid ((BiplexCoreFamily.execute c environment input).values t) = true := by
  obtain ⟨start, enabled⟩ := service
  refine ⟨start + coreValidLatency c environment, ?_⟩
  intro t late
  have clock : t - coreValidLatency c environment + coreValidLatency c environment = t := by
    omega
  rw [← clock, core_valid_delivery c environment input asynchronous]
  exact enabled _ (by omega)

/-- Source ports are connected without an extra parent register. The missing
optional word/control convention is explicit at the accepted-child boundary. -/
def coreOutputInputs (trace : BiplexCoreFamily.Trace) : Casper.BiRealUnscr4x.Inputs :=
  { sync := fun t => (trace.values t).sync.getD false
    en := fun t => decodedValid (trace.values t)
    even := fun t => BiplexCoreFamily.wordBits (trace.values t).plus
    odd := fun t => BiplexCoreFamily.wordBits (trace.values t).minus }

/-- The service used by the unscrambler is discharged from the original
parent enable history and the generated core/unscrambler mode agreement. -/
theorem source_service_reaches_unscrambler (c : BiplexCoreFamily.Config)
    (environment : BiplexCoreFamily.Environment c.stages)
    (input : Nat → BiplexCoreFamily.Input) (u : Casper.BiRealUnscr4x.Config)
    (mode : Casper.BiRealUnscr4x.asynchronous u.raw = c.source.async)
    (service : RootService input) :
    Casper.BiRealUnscr4x.Progress.InputService u
      (coreOutputInputs (BiplexCoreFamily.execute c environment input)) := by
  cases asynchronous : c.source.async with
  | false =>
      refine ⟨0, ?_⟩
      intro t _
      simp only [Casper.BiRealUnscr4x.inputEnable, mode, asynchronous,
        Bool.false_eq_true, ↓reduceIte]
  | true =>
      obtain ⟨start, enabled⟩ := core_eventual_valid c environment input asynchronous service
      refine ⟨start, ?_⟩
      intro t late
      simpa only [Casper.BiRealUnscr4x.inputEnable, mode, asynchronous, ↓reduceIte,
        coreOutputInputs] using enabled t late

/-- Exact post-fill validity for every original input clock. The accumulated
core delay and the accepted unscrambler delay are both source control delays;
the overflow output intentionally does not traverse the latter. -/
theorem composed_valid_delivery (c : BiplexCoreFamily.Config)
    (environment : BiplexCoreFamily.Environment c.stages)
    (input : Nat → BiplexCoreFamily.Input) (u : Casper.BiRealUnscr4x.Config)
    (mode : Casper.BiRealUnscr4x.asynchronous u.raw = c.source.async) (event : Nat) :
    (Casper.BiRealUnscr4x.run u
      (coreOutputInputs (BiplexCoreFamily.execute c environment input))
      (event + coreValidLatency c environment + Casper.BiRealUnscr4x.validLatency u)).valid =
      if u.mirror.async then
        some (if c.source.async then (input event).enable else true) else none := by
  have delivered := (Casper.BiRealUnscr4x.productive_history u
    (coreOutputInputs (BiplexCoreFamily.execute c environment input))
    (event + coreValidLatency c environment)).1
  cases asynchronous : c.source.async with
  | false =>
      simpa only [Casper.BiRealUnscr4x.inputEnable, mode, asynchronous,
        Bool.false_eq_true, ↓reduceIte]
        using delivered
  | true =>
      simpa only [Casper.BiRealUnscr4x.inputEnable, mode, asynchronous, ↓reduceIte,
        coreOutputInputs, core_valid_delivery c environment input asynchronous event]
        using delivered

/-- All four streams eventually carry complete admitted ancestry from
arbitrarily late core-output clocks, under service at the parent input. The
payload relation includes the child's actual numerical transformations.
Root-input ancestry inside each core-output event is retained separately by
the core cascade Lineage tree; arbitrary reset histories do not imply global
conservation of every event. -/
theorem composed_productive_ancestry (c : BiplexCoreFamily.Config)
    (environment : BiplexCoreFamily.Environment c.stages)
    (input : Nat → BiplexCoreFamily.Input) (u : Casper.BiRealUnscr4x.Config)
    (mode : Casper.BiRealUnscr4x.asynchronous u.raw = c.source.async)
    (service : RootService input) (cutoff : Nat) :
    let x := coreOutputInputs (BiplexCoreFamily.execute c environment input)
    ∃ fill, ∀ t, fill ≤ t → ∀ k : Casper.BiRealUnscr4x.Stream,
      ∃ event : Casper.BiRealUnscr4x.Identity.PublicEvents,
        Casper.BiRealUnscr4x.Identity.publicIdentity u x k t = some event ∧
        Casper.BiRealUnscr4x.Progress.PairAfter cutoff event.component.pair ∧
        Casper.BiRealUnscr4x.Identity.Admitted u x event.component.pair ∧
        event.mirror.stream = k ∧
        ((Casper.BiRealUnscr4x.run u x t).data k).value =
          Casper.BiRealUnscr4x.Identity.publicValue u x event :=
  Casper.BiRealUnscr4x.Progress.whole_parent_productive_contract u
    (coreOutputInputs (BiplexCoreFamily.execute c environment input))
    (source_service_reaches_unscrambler c environment input u mode service) cutoff

theorem continuous_input_is_service (input : Nat → BiplexCoreFamily.Input)
    (enabled : ∀ t, (input t).enable = true) : RootService input :=
  ⟨0, fun t _ => enabled t⟩

theorem validity_clock_is_injective (c : BiplexCoreFamily.Config)
    (environment : BiplexCoreFamily.Environment c.stages)
    (u : Casper.BiRealUnscr4x.Config) (first second : Nat)
    (same : first + coreValidLatency c environment + Casper.BiRealUnscr4x.validLatency u =
      second + coreValidLatency c environment + Casper.BiRealUnscr4x.validLatency u) :
    first = second := by omega

theorem validity_clock_preserves_order (c : BiplexCoreFamily.Config)
    (environment : BiplexCoreFamily.Environment c.stages)
    (u : Casper.BiRealUnscr4x.Config) (first second : Nat) :
    first + coreValidLatency c environment + Casper.BiRealUnscr4x.validLatency u <
      second + coreValidLatency c environment + Casper.BiRealUnscr4x.validLatency u ↔
      first < second := by omega

end Casper.Blocks.FftBiplexReal4x.History
