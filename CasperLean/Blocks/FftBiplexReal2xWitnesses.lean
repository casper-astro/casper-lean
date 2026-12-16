import CasperLean.Blocks.FftBiplexReal2xContract
import CasperLean.Blocks.BiplexCoreFamilyWitnesses

/-! Satisfiability, service, and distinguishing input/lineage witnesses. The
source's selected events and arithmetic ancestry remain explicit: merely
zero-filling an absent core word never counts as a live original event. -/
namespace Casper.FftBiplexReal2x
open Casper.HW Casper.Blocks

def twoLaneParameters : Parameters :=
  { nInputs := 2, fftSize := 2, inputBitWidth := 4, binPt := 0,
    coeffBitWidth := 4, quantization := "Truncate", overflow := "Wrap" }

def distinctInput (_ : Nat) : Input :=
  { real := fun index => index + 1, sync := false, shift := 0, enable := true }

theorem distinct_input_legal : LegalInput twoLaneParameters distinctInput := by
  intro t index hi
  change index < 8 at hi
  change index + 1 < 16
  omega

/-- All eight independent public real ports affect the correct bus, in the
source's MSB-first lane order. This distinguishes both stream and lane swaps. -/
theorem two_lane_packing_witness :
    (packedInput twoLaneParameters (distinctInput 0) false).bits = 4694 ∧
    (packedInput twoLaneParameters (distinctInput 0) true).bits = 13432 ∧
    (packedInput twoLaneParameters (distinctInput 0) false).ty.w = 16 ∧
    (packedInput twoLaneParameters (distinctInput 0) true).ty.w = 16 := by
  decide +kernel

theorem two_lane_configuration_resolves :
    ∃ c, resolve twoLaneParameters = .ready c := by
  apply resolvedConfig_exists
  decide +kernel

theorem selector_invalid_after_normalization (p : Parameters) (s : Selectors)
    (hc : p.cached = false) (hm : p.maskMatches = true) (hs : 0 < p.fftSize)
    (hn : p.nInputs ≠ 0) (i : Nat)
    (hi : BiplexCoreFamily.multiplierStopIndex
      (BiplexCoreFamily.normalizeMultiplierSpec p.fftSize.toNat (s.mult.map multCode)) = some i) :
    resolve (decoded p s) = .invalidMultiplier (i+1) :=
  illegal_code_before_drawing (decoded p s) hc hm hs hn i hi

def cappedParameters : Parameters :=
  { twoLaneParameters with inputBitWidth := 8, bitgrowth := true, maxBits := 4 }

theorem narrow_cap_prevents_stage_creation :
    resolve cappedParameters = .coreResult (.sourceFailure 0 .maxBitsBelowInput) := by
  rfl

def Live : Lineage → Prop
  | .input _ _ _ => True
  | .startup => False
  | .absentCore _ _ => False
  | .arithmetic _ _ _ a br bi => Live a ∧ Live br ∧ Live bi

theorem public_lineage_live (lane : Nat) (lineage : BiplexCoreFamily.Lineage)
    (rooted : BiplexCoreFamily.Rooted lineage) : Live (publicLineage lane lineage) := by
  induction lineage with
  | input clock odd => trivial
  | startup => exact False.elim rooted
  | absentWire clock odd => exact False.elim rooted
  | arithmetic stage odd clock a br bi ia ir ii =>
    exact ⟨ia rooted.1, ir rooted.2.1, ii rooted.2.2⟩

/-- This service premise contains input admissions and local scheduling,
never a word-presence or desired-output assertion. The imported core theorem
discharges all internal arithmetic and scheduling dependencies. -/
theorem core_service_produces_live_ancestry (c : Config)
    (environment : BiplexCoreFamily.Environment c.core.stages) (x : Nat → Input)
    (clock lane : Nat) (_laneBound : lane < c.source.nInputs.toNat)
    (_fits : StageOneFits c.source) (odd : Bool)
    (service : BiplexCoreFamily.ControlServiceTree c.core.source (coreInput c.source x)
      (BiplexCoreFamily.normalizeEnvironment c.core.source.nInputs.toNat environment) clock odd) :
    (BiplexCoreFamily.selectedWord ((coreTrace c environment x).values clock) odd).isSome = true ∧
    Live (originLineage (coreTrace c environment x) lane (some (odd, clock))) := by
  have produced := BiplexCoreFamily.public_rooted_production c.core environment
    (coreInput c.source x) clock odd service
  refine ⟨produced.1, ?_⟩
  simp only [originLineage, coreTrace, produced.1, if_true]
  exact public_lineage_live lane _ produced.2

/-- Useful operation of the postprocessor after one actual core-valid service
event, even if later enable/sync values are arbitrary. Live-root ancestry is
separately certified by core_service_produces_live_ancestry. -/
theorem postprocessor_service_progress (c : Config)
    (environment : BiplexCoreFamily.Environment c.core.stages) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (s : Nat)
    (service : BiRealUnscr2x.inputEnable c.unscr
      (unscrInput c (coreTrace c environment x)) s = true) (u : Nat) :
    ∃ value, (BiRealUnscr2x.run c.unscr (unscrInput c (coreTrace c environment x)) ei oi
      (s + ReorderFamily.outputDelay c.unscr.odd + 1 + u + BiRealUnscr2x.latency c.unscr)).data =
      some value :=
  BiRealUnscr2x.data_progress_after_service c.unscr (Nat.ne_of_gt c.lanes_positive)
    (unscrInput c (coreTrace c environment x)) ei oi s service u

/-- No unstated enable premise is needed in synchronous mode. Every resolved
configuration has modeled numeric production for arbitrarily large clocks. -/
theorem synchronous_unbounded_data (c : Config) (synchronous : c.source.async = false)
    (environment : BiplexCoreFamily.Environment c.core.stages) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) :
    ∀ n, ∃ t value, n ≤ t ∧
      (BiRealUnscr2x.run c.unscr (unscrInput c (coreTrace c environment x)) ei oi t).data = some value := by
  intro n
  have hs : BiRealUnscr2x.inputEnable c.unscr
      (unscrInput c (coreTrace c environment x)) 0 = true := by
    simp [BiRealUnscr2x.inputEnable, c.unscr_async, synchronous]
  obtain ⟨value, hv⟩ := postprocessor_service_progress c environment x ei oi 0 hs n
  exact ⟨_, value, by omega, hv⟩

/-- Numerical production is delivered to every configured public output lane.
This presence statement does not identify startup data as live ancestry. -/
theorem postprocessor_service_public_progress (c : Config)
    (environment : BiplexCoreFamily.Environment c.core.stages) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (s : Nat)
    (service : BiRealUnscr2x.inputEnable c.unscr
      (unscrInput c (coreTrace c environment x)) s = true) (u : Nat) :
    ∀ odd lane, lane < c.source.nInputs.toNat → ∃ word,
      (execution c environment x ei oi
        (s + ReorderFamily.outputDelay c.unscr.odd + 1 + u + BiRealUnscr2x.latency c.unscr)).pols
        odd lane = some word := by
  obtain ⟨value, present⟩ := postprocessor_service_progress c environment x ei oi s service u
  intro odd lane bound
  obtain ⟨word, hw, _⟩ := present_data_public_lanes c environment x ei oi
    _ value present odd lane bound
  exact ⟨word, hw⟩

theorem synchronous_unbounded_public (c : Config) (synchronous : c.source.async = false)
    (environment : BiplexCoreFamily.Environment c.core.stages) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) :
    ∀ lower, ∃ clock, lower ≤ clock ∧
      ∀ odd lane, lane < c.source.nInputs.toNat → ∃ word,
        (execution c environment x ei oi clock).pols odd lane = some word := by
  intro lower
  obtain ⟨clock, value, bound, present⟩ :=
    synchronous_unbounded_data c synchronous environment x ei oi lower
  refine ⟨clock, bound, ?_⟩
  intro odd lane hl
  obtain ⟨word, hw, _⟩ := present_data_public_lanes c environment x ei oi
    clock value present odd lane hl
  exact ⟨word, hw⟩

theorem small_size_reorder_delays_match :
    ReorderFamily.outputDelay usefulConfig.unscr.even =
      ReorderFamily.outputDelay usefulConfig.unscr.odd :=
  wrapper_reorder_alignment usefulConfig

def reorderReadDelay (c : ReorderFamily.Resolved) : Nat :=
  c.readLatency + if c.mode == .doubleBuffer then 1 else 0

def reorderReadSlot (c : ReorderFamily.Resolved) (w : ReorderFamily.WireTrace)
    (clock : Nat) : ReorderFamily.Address :=
  (if c.mode == .doubleBuffer then !(w.physical clock).writeBank else false,
    (w.physical clock).readAddress % ReorderFamily.frameLength c)

/-- Input-memory scheduling, not an assertion about an output. The selected
write may carry any payload; only its original input identity matters here. -/
def ReorderInputService (c : ReorderFamily.Resolved)
    (x : Nat → ReorderFamily.Input) (initial : Nat → ReorderFamily.LaneData)
    (clock event : Nat) : Prop :=
  let w := ReorderFamily.executionWires c x initial
  reorderReadDelay c ≤ clock ∧
    ∃ written : ReorderFamily.Write ReorderFamily.Address ReorderFamily.LaneData,
      ReorderFamily.latestWrite
        (ReorderFamily.writesBefore w.dataWrite (clock - reorderReadDelay c))
        (reorderReadSlot c w (clock - reorderReadDelay c)) = some written ∧
      written.eventId = event

theorem reorder_input_service_origin (c : ReorderFamily.Resolved)
    (x : Nat → ReorderFamily.Input) (initial : Nat → ReorderFamily.LaneData)
    (clock event : Nat) (service : ReorderInputService c x initial clock event) :
    (ReorderFamily.circuitAt c x initial clock).origin = some event := by
  let w := ReorderFamily.executionWires c x initial
  have contract := ReorderFamily.circuit_refines_source c x initial
  rcases service with ⟨ready, written, latest, identity⟩
  change (w.output clock).origin = some event
  rw [contract.outputOrigin_eq]
  change (ReorderFamily.clockDelay _ (reorderReadDelay c) w.rawData clock).origin = some event
  simp only [ReorderFamily.clockDelay, if_neg (Nat.not_lt.mpr ready)]
  rw [contract.rawData_eq]
  change (ReorderFamily.historyCell _ w.dataWrite (clock - reorderReadDelay c)
    (reorderReadSlot c w (clock - reorderReadDelay c))).origin = some event
  delta ReorderFamily.historyCell
  dsimp only [w]
  rw [latest]
  exact congrArg some identity

/-- The parent has two source selection branches. A self event uses the
current even word twice. Otherwise the second word is the latest enabled odd
reorder event. Both constructors require input-side core production trees. -/
inductive SourceService (c : Config)
    (environment : BiplexCoreFamily.Environment c.core.stages) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (clock : Nat) : Bool → Nat → Nat → Prop
  | self (event : Nat) (fits : StageOneFits c.source)
      (selected : BiRealUnscr2x.counterSpec c.unscr
        (BiRealUnscr2x.evenOutput c.unscr (unscrInput c (coreTrace c environment x)) ei) clock = 0)
      (memory : ReorderInputService c.unscr.even
        (BiRealUnscr2x.childInput c.unscr (unscrInput c (coreTrace c environment x)) false)
        (BiRealUnscr2x.childInitial ei) clock event)
      (core : BiplexCoreFamily.ControlServiceTree c.core.source (coreInput c.source x)
        (BiplexCoreFamily.normalizeEnvironment c.core.source.nInputs.toNat environment) event false) :
      SourceService c environment x ei oi clock false event event
  | odd (evenEvent oddEvent oddClock : Nat) (fits : StageOneFits c.source)
      (selected : BiRealUnscr2x.counterSpec c.unscr
        (BiRealUnscr2x.evenOutput c.unscr (unscrInput c (coreTrace c environment x)) ei) clock ≠ 0)
      (latest : BiRealUnscr2x.latestEnabled
        (BiRealUnscr2x.oddEnable c.unscr
          (BiRealUnscr2x.oddOutput c.unscr (unscrInput c (coreTrace c environment x)) oi)) clock =
        some oddClock)
      (evenMemory : ReorderInputService c.unscr.even
        (BiRealUnscr2x.childInput c.unscr (unscrInput c (coreTrace c environment x)) false)
        (BiRealUnscr2x.childInitial ei) clock evenEvent)
      (oddMemory : ReorderInputService c.unscr.odd
        (BiRealUnscr2x.childInput c.unscr (unscrInput c (coreTrace c environment x)) true)
        (BiRealUnscr2x.childInitial oi) oddClock oddEvent)
      (evenCore : BiplexCoreFamily.ControlServiceTree c.core.source (coreInput c.source x)
        (BiplexCoreFamily.normalizeEnvironment c.core.source.nInputs.toNat environment) evenEvent false)
      (oddCore : BiplexCoreFamily.ControlServiceTree c.core.source (coreInput c.source x)
        (BiplexCoreFamily.normalizeEnvironment c.core.source.nInputs.toNat environment) oddEvent true) :
      SourceService c environment x ei oi clock true evenEvent oddEvent

theorem source_service_selects_pair (c : Config)
    (environment : BiplexCoreFamily.Environment c.core.stages) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (clock evenEvent oddEvent : Nat) (odd : Bool)
    (service : SourceService c environment x ei oi clock odd evenEvent oddEvent) :
    ∃ pair : BiRealUnscr2x.BusEvent × BiRealUnscr2x.BusEvent,
      BiRealUnscr2x.pairSpec c.unscr
        (BiRealUnscr2x.evenOutput c.unscr (unscrInput c (coreTrace c environment x)) ei)
        (BiRealUnscr2x.oddOutput c.unscr (unscrInput c (coreTrace c environment x)) oi) clock =
          some pair ∧
      BiRealUnscr2x.originPair pair = (some (false, evenEvent), some (odd, oddEvent)) := by
  cases service with
  | self event fits selected memory core =>
      have origin := reorder_input_service_origin _ _ _ _ _ memory
      let even := BiRealUnscr2x.outputEvent c.unscr false
        (BiRealUnscr2x.evenOutput c.unscr (unscrInput c (coreTrace c environment x)) ei clock)
      refine ⟨(even, even), ?_, ?_⟩
      · simp [even, BiRealUnscr2x.pairSpec, BiRealUnscr2x.selectedSpec, selected]
      · simpa [even, BiRealUnscr2x.originPair, BiRealUnscr2x.outputEvent,
          BiRealUnscr2x.evenOutput] using
          congrArg (fun o => (o.map (fun k => (false, k)), o.map (fun k => (false, k)))) origin
  | odd evenEvent oddEvent oddClock fits selected latest evenMemory oddMemory evenCore oddCore =>
      have evenOrigin := reorder_input_service_origin _ _ _ _ _ evenMemory
      have oddOrigin := reorder_input_service_origin _ _ _ _ _ oddMemory
      let even := BiRealUnscr2x.outputEvent c.unscr false
        (BiRealUnscr2x.evenOutput c.unscr (unscrInput c (coreTrace c environment x)) ei clock)
      let selectedOdd := BiRealUnscr2x.outputEvent c.unscr true
        (BiRealUnscr2x.oddOutput c.unscr (unscrInput c (coreTrace c environment x)) oi oddClock)
      refine ⟨(even, selectedOdd), ?_, ?_⟩
      · simp [even, selectedOdd, BiRealUnscr2x.pairSpec, BiRealUnscr2x.selectedSpec,
          BiRealUnscr2x.oddSpec, selected, latest]
      · simp [even, selectedOdd, BiRealUnscr2x.originPair, BiRealUnscr2x.outputEvent,
          BiRealUnscr2x.evenOutput, BiRealUnscr2x.oddOutput, evenOrigin, oddOrigin]

theorem source_service_live (c : Config)
    (environment : BiplexCoreFamily.Environment c.core.stages) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (clock evenEvent oddEvent lane : Nat)
    (hl : lane < c.source.nInputs.toNat) (odd : Bool)
    (service : SourceService c environment x ei oi clock odd evenEvent oddEvent) :
    Live (originLineage (coreTrace c environment x) lane (some (false, evenEvent))) ∧
    Live (originLineage (coreTrace c environment x) lane (some (odd, oddEvent))) := by
  cases service with
  | self event fits selected memory core =>
      have live := (core_service_produces_live_ancestry c environment x _ lane hl fits false core).2
      exact ⟨live, live⟩
  | odd evenEvent oddEvent oddClock fits selected latest evenMemory oddMemory evenCore oddCore =>
      exact ⟨(core_service_produces_live_ancestry c environment x evenEvent lane hl fits false evenCore).2,
        (core_service_produces_live_ancestry c environment x oddEvent lane hl fits true oddCore).2⟩

/-- Arbitrary source-serviced executions reach the actual parent result with
the accepted numerical formula and original-public-input ancestry. No startup
memory value or absent-word substitution is accepted as a live origin. -/
theorem source_service_data_and_live_origins (c : Config)
    (environment : BiplexCoreFamily.Environment c.core.stages) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (clock evenEvent oddEvent : Nat) (odd : Bool)
    (service : SourceService c environment x ei oi clock odd evenEvent oddEvent) :
    ∃ pair : BiRealUnscr2x.BusEvent × BiRealUnscr2x.BusEvent,
      BiRealUnscr2x.pairSpec c.unscr
        (BiRealUnscr2x.evenOutput c.unscr (unscrInput c (coreTrace c environment x)) ei)
        (BiRealUnscr2x.oddOutput c.unscr (unscrInput c (coreTrace c environment x)) oi) clock = some pair ∧
      BiRealUnscr2x.originPair pair = (some (false, evenEvent), some (odd, oddEvent)) ∧
      (BiRealUnscr2x.run c.unscr (unscrInput c (coreTrace c environment x)) ei oi
        (clock + BiRealUnscr2x.latency c.unscr)).data = some (BiRealUnscr2x.formula c.unscr pair) ∧
      HilbertFamily.FixedContract (HilbertFamily.halfRange (c.unscr.width - 1))
        (BiRealUnscr2x.decodePair c.unscr pair) (BiRealUnscr2x.formula c.unscr pair) ∧
      ∀ lane, lane < c.source.nInputs.toNat →
        (execution c environment x ei oi (clock + BiRealUnscr2x.latency c.unscr)).origins lane =
          some (originLineage (coreTrace c environment x) lane (some (false, evenEvent)),
            originLineage (coreTrace c environment x) lane (some (odd, oddEvent))) ∧
        Live (originLineage (coreTrace c environment x) lane (some (false, evenEvent))) ∧
        Live (originLineage (coreTrace c environment x) lane (some (odd, oddEvent))) := by
  obtain ⟨pair, hp, ho⟩ := source_service_selects_pair c environment x ei oi
    clock evenEvent oddEvent odd service
  have alignment := BiRealUnscr2x.data_origin_alignment c.unscr
    (Nat.ne_of_gt c.lanes_positive) _ _ clock pair hp
  refine ⟨pair, hp, ho, alignment.1, BiRealUnscr2x.exact_numerical_formula c.unscr pair, ?_⟩
  intro lane hl
  refine ⟨?_, source_service_live c environment x ei oi clock evenEvent oddEvent lane hl odd service⟩
  simp only [execution, observe, if_pos hl]
  change (BiRealUnscr2x.parentRun c.unscr _ _ _).origins.map _ = _
  rw [alignment.2, ho]
  rfl

/-- Strengthened public conclusion: both buses reach every configured output
lane at the same clock, with exact slice law and live original ancestry. -/
theorem source_service_public_production (c : Config)
    (environment : BiplexCoreFamily.Environment c.core.stages) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (clock evenEvent oddEvent : Nat) (odd : Bool)
    (service : SourceService c environment x ei oi clock odd evenEvent oddEvent) :
    ∃ pair : BiRealUnscr2x.BusEvent × BiRealUnscr2x.BusEvent,
      BiRealUnscr2x.pairSpec c.unscr
        (BiRealUnscr2x.evenOutput c.unscr (unscrInput c (coreTrace c environment x)) ei)
        (BiRealUnscr2x.oddOutput c.unscr (unscrInput c (coreTrace c environment x)) oi) clock = some pair ∧
      BiRealUnscr2x.originPair pair = (some (false, evenEvent), some (odd, oddEvent)) ∧
      HilbertFamily.FixedContract (HilbertFamily.halfRange (c.unscr.width - 1))
        (BiRealUnscr2x.decodePair c.unscr pair) (BiRealUnscr2x.formula c.unscr pair) ∧
      ∀ lane, lane < c.source.nInputs.toNat →
        (∃ a b,
          (execution c environment x ei oi (clock + BiRealUnscr2x.latency c.unscr)).pols false lane = some a ∧
          (execution c environment x ei oi (clock + BiRealUnscr2x.latency c.unscr)).pols true lane = some b ∧
          BusExpandFieldWord (outputLane c.source) (lane * (2 * (outputWidth c.source).toNat))
            (wordToTV (BiRealUnscr2x.packWord c.unscr (BiRealUnscr2x.formula c.unscr pair).even)) a ∧
          BusExpandFieldWord (outputLane c.source) (lane * (2 * (outputWidth c.source).toNat))
            (wordToTV (BiRealUnscr2x.packWord c.unscr (BiRealUnscr2x.formula c.unscr pair).odd)) b) ∧
        (execution c environment x ei oi (clock + BiRealUnscr2x.latency c.unscr)).origins lane =
          some (originLineage (coreTrace c environment x) lane (some (false, evenEvent)),
            originLineage (coreTrace c environment x) lane (some (odd, oddEvent))) ∧
        Live (originLineage (coreTrace c environment x) lane (some (false, evenEvent))) ∧
        Live (originLineage (coreTrace c environment x) lane (some (odd, oddEvent))) := by
  obtain ⟨pair, selected, events, hd, hn, ho⟩ := source_service_data_and_live_origins c environment x ei oi
    clock evenEvent oddEvent odd service
  refine ⟨pair, selected, events, hn, ?_⟩
  intro lane hl
  obtain ⟨a, ha, af, _⟩ := present_data_public_lanes c environment x ei oi
    (clock + BiRealUnscr2x.latency c.unscr) (BiRealUnscr2x.formula c.unscr pair) hd false lane hl
  obtain ⟨b, hb, bf, _⟩ := present_data_public_lanes c environment x ei oi
    (clock + BiRealUnscr2x.latency c.unscr) (BiRealUnscr2x.formula c.unscr pair) hd true lane hl
  exact ⟨⟨a, b, ha, hb, af, bf⟩, ho lane hl⟩

def productiveInput (clock : Nat) : Input :=
  { real := fun index => if index = 0 then 1 else if index = 2 then 2 else 0,
    sync := decide (clock = 0), shift := 0, enable := true }

theorem productive_input_legal : LegalInput usefulConfig.source productiveInput := by
  intro clock index bound
  change (if index = 0 then 1 else if index = 2 then 2 else 0) < 8
  split <;> (try split) <;> decide

theorem productive_input_core_exact :
    coreInput usefulConfig.source productiveInput = BiplexCoreFamily.usefulInput := by
  funext clock
  rfl


def smallClassConfig (three growth hardcode shift async : Bool) : Config :=
  (resolvedConfig (smallParameters three growth hardcode shift async)).get (by
    obtain ⟨c, ready⟩ := small_configuration_classes_resolve three growth hardcode shift async
    simp [resolvedConfig, ready])

theorem small_class_resolved (three growth hardcode shift async : Bool) :
    resolve (smallParameters three growth hardcode shift async) =
      .ready (smallClassConfig three growth hardcode shift async) := by
  obtain ⟨c, ready⟩ := small_configuration_classes_resolve three growth hardcode shift async
  simp [smallClassConfig, resolvedConfig, ready]

theorem small_class_source (three growth hardcode shift async : Bool) :
    (smallClassConfig three growth hardcode shift async).source =
      smallParameters three growth hardcode shift async :=
  resolve_source _ _ (small_class_resolved three growth hardcode shift async)

theorem small_class_input_legal (three growth hardcode shift async : Bool) :
    LegalInput (smallClassConfig three growth hardcode shift async).source productiveInput := by
  rw [small_class_source]
  intro clock index bound
  change (if index = 0 then 1 else if index = 2 then 2 else 0) < 8
  split <;> (try split) <;> decide

theorem small_class_input_nonzero (clock : Nat) :
    (productiveInput clock).real 0 = 1 ∧ (productiveInput clock).real 2 = 2 ∧
      (productiveInput clock).enable = true := by
  exact ⟨rfl, rfl, rfl⟩

theorem small_class_stage_checks (three growth hardcode shift async : Bool) :
    BiplexCoreFamily.allStagesAdmissibleCheck
      (smallClassConfig three growth hardcode shift async).core.stages = true := by
  cases three <;> cases growth <;> cases hardcode <;> cases shift <;> cases async <;>
    decide +kernel

theorem small_class_numeric_admissibility (three growth hardcode shift async : Bool) :
    BiplexCoreFamily.EndpointAdmissible
      (smallClassConfig three growth hardcode shift async).core.stages :=
  BiplexCoreFamily.checkedConfig_endpoint_admissible _
    (small_class_stage_checks three growth hardcode shift async)

theorem small_class_core_numeric_progress (three growth hardcode shift async : Bool)
    (environment : BiplexCoreFamily.Environment
      (smallClassConfig three growth hardcode shift async).core.stages)
    (input : Nat → Input) (event : Nat) :
    let c := smallClassConfig three growth hardcode shift async
    let normalized := BiplexCoreFamily.normalizeEnvironment c.core.source.nInputs.toNat environment
    ((coreTrace c environment input).values
      (event + BiplexCoreFamily.finalArithmeticLatency normalized)).plus.isSome = true ∧
    ((coreTrace c environment input).values
      (event + BiplexCoreFamily.finalArithmeticLatency normalized)).minus.isSome = true :=
  BiplexCoreFamily.public_numeric_progress _ environment
    (small_class_numeric_admissibility three growth hardcode shift async) _ event

/-- The one postprocessor admission is checked on the actual parent's child
valid wiring. This control-only check does not inspect numerical payloads. -/
theorem small_class_postprocessor_service (three growth hardcode shift async : Bool) :
    let c := smallClassConfig three growth hardcode shift async
    BiRealUnscr2x.inputEnable c.unscr
      (unscrInput c (coreTrace c (BiplexCoreFamily.zeroCoefficientEnvironment c.core.stages)
        productiveInput)) 64 = true := by
  cases three <;> cases growth <;> cases hardcode <;> cases shift <;> cases async <;>
    decide +kernel

/-- Every represented small class produces modeled numerical words at both
public lane buses at arbitrarily late clocks. Rootedness and valid alignment
are not inferred from mere numerical presence. -/
theorem small_class_public_numeric_progress (three growth hardcode shift async : Bool) :
    let c := smallClassConfig three growth hardcode shift async
    let environment := BiplexCoreFamily.zeroCoefficientEnvironment c.core.stages
    let initial : Nat → ReorderFamily.Word := fun _ => BiRealUnscr2x.zeroBus c.unscr
    ∀ lower, ∃ clock, lower ≤ clock ∧
      ∀ lane, lane < c.source.nInputs.toNat → ∃ a b,
        (execution c environment productiveInput initial initial clock).pols false lane = some a ∧
        (execution c environment productiveInput initial initial clock).pols true lane = some b := by
  dsimp only
  let c := smallClassConfig three growth hardcode shift async
  let environment := BiplexCoreFamily.zeroCoefficientEnvironment c.core.stages
  let initial : Nat → ReorderFamily.Word := fun _ => BiRealUnscr2x.zeroBus c.unscr
  intro lower
  obtain ⟨value, present⟩ := postprocessor_service_progress c environment productiveInput
    initial initial 64 (small_class_postprocessor_service three growth hardcode shift async) lower
  refine ⟨64 + ReorderFamily.outputDelay c.unscr.odd + 1 + lower + BiRealUnscr2x.latency c.unscr,
    by omega, ?_⟩
  intro lane bound
  obtain ⟨a, ha, _⟩ := present_data_public_lanes c environment productiveInput initial initial
    _ value present false lane bound
  obtain ⟨b, hb, _⟩ := present_data_public_lanes c environment productiveInput initial initial
    _ value present true lane bound
  exact ⟨a, b, ha, hb⟩


def productiveEnvironment : BiplexCoreFamily.Environment usefulConfig.core.stages :=
  BiplexCoreFamily.zeroCoefficientEnvironment usefulConfig.core.stages

def productiveFirstStage : BiplexCoreFamily.StageConfig :=
  usefulConfig.core.stages[0]'(by decide)

def productiveSecondStage : BiplexCoreFamily.StageConfig :=
  usefulConfig.core.stages[1]'(by decide)

def productiveFirstPolicy : BiplexCoreFamily.StagePolicy :=
  { FftStageNFamily.conventionalPolicy productiveFirstStage with
    overflowInputWidth := usefulConfig.core.source.nInputs.toNat }

def productiveSecondPolicy : BiplexCoreFamily.StagePolicy :=
  { FftStageNFamily.conventionalPolicy productiveSecondStage with
    overflowInputWidth := BiplexCoreFamily.overflowWidthAfter
      usefulConfig.core.source.nInputs.toNat productiveFirstStage }

def productiveFirstCoefficients : BiplexCoreFamily.StageCoefficients productiveFirstStage :=
  FftStageNFamily.zeroCoefficients productiveFirstStage.butterfly.twiddle

def productiveSecondCoefficients : BiplexCoreFamily.StageCoefficients productiveSecondStage :=
  FftStageNFamily.zeroCoefficients productiveSecondStage.butterfly.twiddle

def productiveRootTrace : BiplexCoreFamily.Trace :=
  BiplexCoreFamily.seedTrace usefulConfig.core.source (coreInput usefulConfig.source productiveInput)

def productiveFirstInput : Nat → FftStageNFamily.Input :=
  BiplexCoreFamily.connect usefulConfig.core.source.async
    (fun t => (productiveInput t).shift) productiveRootTrace.values

def productiveFirstTrace : BiplexCoreFamily.Trace :=
  BiplexCoreFamily.executeStage productiveFirstStage productiveFirstPolicy productiveFirstCoefficients
    usefulConfig.core.source.async (fun t => (productiveInput t).shift) productiveRootTrace

def productiveSecondInput : Nat → FftStageNFamily.Input :=
  BiplexCoreFamily.connect usefulConfig.core.source.async
    (fun t => (productiveInput t).shift) productiveFirstTrace.values

theorem productive_two_stage_execution :
    coreTrace usefulConfig productiveEnvironment productiveInput =
      BiplexCoreFamily.executeStage productiveSecondStage productiveSecondPolicy productiveSecondCoefficients
        usefulConfig.core.source.async (fun t => (productiveInput t).shift) productiveFirstTrace := by
  rfl

/-- The literal bytes are shared with the accepted core table, but this
equation checks every row against this parent's own first-stage interpreter. -/
theorem productive_first_table_correct :
    ∀ t : Fin 16, BiplexCoreFamily.usefulFirstTable t.val = productiveFirstTrace.values t.val := by
  decide +kernel

def productiveFirstCache (t : Nat) : BiplexCoreFamily.StageOutput :=
  if t < 16 then BiplexCoreFamily.usefulFirstTable t else productiveFirstTrace.values t

theorem productive_first_cache_eq : productiveFirstCache = productiveFirstTrace.values := by
  funext t
  by_cases h : t < 16
  · simpa [productiveFirstCache, h] using productive_first_table_correct ⟨t, h⟩
  · simp [productiveFirstCache, h]

def productiveSecondCachedInput : Nat → FftStageNFamily.Input :=
  BiplexCoreFamily.connect usefulConfig.core.source.async
    (fun t => (productiveInput t).shift) productiveFirstCache

theorem productive_second_input_cached : productiveSecondInput = productiveSecondCachedInput := by
  unfold productiveSecondInput productiveSecondCachedInput
  rw [productive_first_cache_eq]

def productiveCoreCached : Nat → BiplexCoreFamily.StageOutput :=
  FftStageNFamily.execute productiveSecondStage productiveSecondPolicy productiveSecondCoefficients
    productiveSecondCachedInput

theorem productive_core_values_cached :
    (coreTrace usefulConfig productiveEnvironment productiveInput).values = productiveCoreCached := by
  rw [productive_two_stage_execution]
  change FftStageNFamily.execute productiveSecondStage productiveSecondPolicy productiveSecondCoefficients
    productiveSecondInput = productiveCoreCached
  rw [productive_second_input_cached]
  rfl

theorem productive_first_arithmetic_admissible :
    BiplexCoreFamily.ArithmeticAdmissible productiveFirstStage.butterfly ∧
      BiplexCoreFamily.TwiddleAdmissible productiveFirstStage.butterfly.twiddle :=
  BiplexCoreFamily.stageAdmissibleCheck_sound productiveFirstStage (by decide +kernel)

theorem productive_second_arithmetic_admissible :
    BiplexCoreFamily.ArithmeticAdmissible productiveSecondStage.butterfly ∧
      BiplexCoreFamily.TwiddleAdmissible productiveSecondStage.butterfly.twiddle :=
  BiplexCoreFamily.stageAdmissibleCheck_sound productiveSecondStage (by decide +kernel)

theorem productive_first_service_six :
    BiplexCoreFamily.FrontAService productiveFirstStage productiveFirstPolicy productiveFirstInput ⟨1, false⟩ 4 ∧
    BiplexCoreFamily.FrontBService productiveFirstStage productiveFirstPolicy productiveFirstInput ⟨3, false⟩ 4 := by
  constructor
  · refine ⟨2, ⟨1, rfl, ?_, rfl⟩, ?_⟩
    · decide +kernel
    · change FftStageNFamily.QueueService
        (FftStageNFamily.backEnableSpec productiveFirstStage productiveFirstInput) 2 2 4
      unfold FftStageNFamily.QueueService
      decide +kernel
  · exact ⟨4, rfl, ⟨3, rfl, by decide +kernel, rfl⟩⟩

theorem productive_first_service_seven :
    BiplexCoreFamily.FrontAService productiveFirstStage productiveFirstPolicy productiveFirstInput ⟨2, false⟩ 5 ∧
    BiplexCoreFamily.FrontBService productiveFirstStage productiveFirstPolicy productiveFirstInput ⟨4, false⟩ 5 := by
  constructor
  · refine ⟨3, ⟨2, rfl, ?_, rfl⟩, ?_⟩
    · decide +kernel
    · change FftStageNFamily.QueueService
        (FftStageNFamily.backEnableSpec productiveFirstStage productiveFirstInput) 2 3 5
      unfold FftStageNFamily.QueueService
      decide +kernel
  · exact ⟨5, rfl, ⟨4, rfl, by decide +kernel, rfl⟩⟩

theorem productive_first_tree_six (second : Bool) :
    BiplexCoreFamily.ControlServiceTree usefulConfig.core.source (coreInput usefulConfig.source productiveInput)
      (.cons productiveFirstPolicy productiveFirstCoefficients .nil) 6 second := by
  exact BiplexCoreFamily.ControlServiceTree.step .nil productiveFirstStage productiveFirstPolicy
    productiveFirstCoefficients 4 ⟨1, false⟩ ⟨3, false⟩ second
    productive_first_arithmetic_admissible.1 productive_first_arithmetic_admissible.2
    productive_first_service_six.1 productive_first_service_six.2
    (.root 1 false (Or.inr rfl)) (.root 3 false (Or.inr rfl))

theorem productive_first_tree_seven (second : Bool) :
    BiplexCoreFamily.ControlServiceTree usefulConfig.core.source (coreInput usefulConfig.source productiveInput)
      (.cons productiveFirstPolicy productiveFirstCoefficients .nil) 7 second := by
  exact BiplexCoreFamily.ControlServiceTree.step .nil productiveFirstStage productiveFirstPolicy
    productiveFirstCoefficients 5 ⟨2, false⟩ ⟨4, false⟩ second
    productive_first_arithmetic_admissible.1 productive_first_arithmetic_admissible.2
    productive_first_service_seven.1 productive_first_service_seven.2
    (.root 2 false (Or.inr rfl)) (.root 4 false (Or.inr rfl))

theorem productive_second_service :
    BiplexCoreFamily.FrontAService productiveSecondStage productiveSecondPolicy productiveSecondInput ⟨6, false⟩ 8 ∧
    BiplexCoreFamily.FrontBService productiveSecondStage productiveSecondPolicy productiveSecondInput ⟨7, false⟩ 8 := by
  rw [productive_second_input_cached]
  constructor
  · refine ⟨7, ⟨6, rfl, ?_, rfl⟩, ?_⟩
    · decide +kernel
    · change FftStageNFamily.QueueService
        (FftStageNFamily.backEnableSpec productiveSecondStage productiveSecondCachedInput) 1 7 8
      unfold FftStageNFamily.QueueService
      decide +kernel
  · exact ⟨8, rfl, ⟨7, rfl, by decide +kernel, rfl⟩⟩

/-- Explicit admitted public-input service tree; no data or lineage result
appears in any premise. This establishes the nonvacuity of core production. -/
theorem productive_core_service (second : Bool) :
    BiplexCoreFamily.ControlServiceTree usefulConfig.core.source (coreInput usefulConfig.source productiveInput)
      (BiplexCoreFamily.normalizeEnvironment usefulConfig.core.source.nInputs.toNat productiveEnvironment)
      15 second := by
  change BiplexCoreFamily.ControlServiceTree usefulConfig.core.source (coreInput usefulConfig.source productiveInput)
    (BiplexCoreFamily.appendEnvironment (.cons productiveFirstPolicy productiveFirstCoefficients .nil)
      (.cons productiveSecondPolicy productiveSecondCoefficients .nil)) 15 second
  exact BiplexCoreFamily.ControlServiceTree.step
    (.cons productiveFirstPolicy productiveFirstCoefficients .nil)
    productiveSecondStage productiveSecondPolicy productiveSecondCoefficients 8 ⟨6, false⟩ ⟨7, false⟩ second
    productive_second_arithmetic_admissible.1 productive_second_arithmetic_admissible.2
    productive_second_service.1 productive_second_service.2
    (productive_first_tree_six false) (productive_first_tree_seven false)

def productiveChildCachedInput : Nat → BiRealUnscr2x.Input :=
  unscrInput usefulConfig ⟨productiveCoreCached, fun _ _ => .startup⟩

theorem productive_child_input_cached :
    unscrInput usefulConfig (coreTrace usefulConfig productiveEnvironment productiveInput) =
      productiveChildCachedInput := by
  funext t
  unfold productiveChildCachedInput unscrInput
  rw [productive_core_values_cached]

/-- A short explicit prefix at the two packed child wires. Only the wire
payload and controls are cached; ghost input ancestry is never cached or erased. -/
def productiveChildTable (t : Nat) : BiRealUnscr2x.Input :=
  { sync := decide (t = 14), en := decide (11 ≤ t),
    even := ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 97, 128, 0, 256, 0, 128, 0, 256, 0, 128].getD t 0,
      10, false, 0⟩,
    odd := ⟨if t = 14 then 127 else 0, 10, false, 0⟩ }

theorem productive_child_table_fields : ∀ t : Fin 24,
    (productiveChildTable t.val).sync = (productiveChildCachedInput t.val).sync ∧
    (productiveChildTable t.val).en = (productiveChildCachedInput t.val).en ∧
    (productiveChildTable t.val).even = (productiveChildCachedInput t.val).even ∧
    (productiveChildTable t.val).odd = (productiveChildCachedInput t.val).odd := by
  decide +kernel

theorem child_input_ext (a b : BiRealUnscr2x.Input)
    (sync : a.sync = b.sync) (en : a.en = b.en)
    (even : a.even = b.even) (odd : a.odd = b.odd) : a = b := by
  cases a
  cases b
  simp_all

theorem productive_child_table_correct (t : Fin 24) :
    productiveChildTable t.val = productiveChildCachedInput t.val := by
  have fields := productive_child_table_fields t
  exact child_input_ext _ _ fields.1 fields.2.1 fields.2.2.1 fields.2.2.2

def productiveChildCache (t : Nat) : BiRealUnscr2x.Input :=
  if t < 24 then productiveChildTable t else
    unscrInput usefulConfig (coreTrace usefulConfig productiveEnvironment productiveInput) t

theorem productive_child_cache_eq : productiveChildCache =
    unscrInput usefulConfig (coreTrace usefulConfig productiveEnvironment productiveInput) := by
  funext t
  by_cases h : t < 24
  · simp only [productiveChildCache, if_pos h, productive_child_input_cached]
    exact productive_child_table_correct ⟨t, h⟩
  · simp [productiveChildCache, h]

def productiveInitial (_ : Nat) : ReorderFamily.Word := BiRealUnscr2x.zeroBus usefulConfig.unscr

/-- The original core event15 is written after input latency at clock18,
read pre-edge at clock20, and appears after read latency at clock21, and is selected by the parent's self
branch. The unrestricted stored payload is a consequence of that schedule. -/
theorem productive_source_service :
    SourceService usefulConfig productiveEnvironment productiveInput productiveInitial productiveInitial
      21 false 15 15 := by
  apply SourceService.self 15
  · decide
  · rw [← productive_child_cache_eq]
    decide +kernel
  · rw [← productive_child_cache_eq]
    refine ⟨by decide, ⟨⟨(false, 0), fun _ => ⟨128, 10, false, 0⟩, 15⟩, ?_, rfl⟩⟩
    rfl
  · exact productive_core_service false

theorem productive_packed_result :
    (BiRealUnscr2x.run usefulConfig.unscr productiveChildCache productiveInitial productiveInitial 24).pol13 =
      some ⟨128, 10, false, 0⟩ ∧
    (BiRealUnscr2x.run usefulConfig.unscr productiveChildCache productiveInitial productiveInitial 24).pol24 =
      some ⟨0, 10, false, 0⟩ ∧
    (BiRealUnscr2x.run usefulConfig.unscr productiveChildCache productiveInitial productiveInitial 24).dvalid =
      some true := by
  decide +kernel

theorem productive_public_words :
    (execution usefulConfig productiveEnvironment productiveInput productiveInitial productiveInitial 24).pols false 0 =
      some ⟨{ w := 10 }, 128⟩ ∧
    (execution usefulConfig productiveEnvironment productiveInput productiveInitial productiveInitial 24).pols true 0 =
      some ⟨{ w := 10 }, 0⟩ ∧
    (execution usefulConfig productiveEnvironment productiveInput productiveInitial productiveInitial 24).dvalid =
      some true := by
  constructor
  · change expandLane usefulConfig.source
      (BiRealUnscr2x.run usefulConfig.unscr
        (unscrInput usefulConfig (coreTrace usefulConfig productiveEnvironment productiveInput))
        productiveInitial productiveInitial 24).pol13 0 = _
    rw [← productive_child_cache_eq, productive_packed_result.1]
    decide +kernel
  constructor
  · change expandLane usefulConfig.source
      (BiRealUnscr2x.run usefulConfig.unscr
        (unscrInput usefulConfig (coreTrace usefulConfig productiveEnvironment productiveInput))
        productiveInitial productiveInitial 24).pol24 0 = _
    rw [← productive_child_cache_eq, productive_packed_result.2.1]
    decide +kernel
  · change (BiRealUnscr2x.run usefulConfig.unscr
      (unscrInput usefulConfig (coreTrace usefulConfig productiveEnvironment productiveInput))
      productiveInitial productiveInitial 24).dvalid = _
    rw [← productive_child_cache_eq]
    exact productive_packed_result.2.2

/-- A legal nonzero public input history executes the complete wrapper and
produces a nonzero public word with a second present word, actual valid=true,
and two live original-input ancestry trees. The source service is constructed
above; no desired child result is assumed. -/
theorem nonzero_end_to_end_execution :
    LegalInput usefulConfig.source productiveInput ∧
    (productiveInput 1).real 0 = 1 ∧ (productiveInput 1).real 2 = 2 ∧
    (execution usefulConfig productiveEnvironment productiveInput productiveInitial productiveInitial 24).pols false 0 =
      some ⟨{ w := 10 }, 128⟩ ∧
    (execution usefulConfig productiveEnvironment productiveInput productiveInitial productiveInitial 24).pols true 0 =
      some ⟨{ w := 10 }, 0⟩ ∧
    (execution usefulConfig productiveEnvironment productiveInput productiveInitial productiveInitial 24).dvalid = some true ∧
    ∃ a b,
      (execution usefulConfig productiveEnvironment productiveInput productiveInitial productiveInitial 24).origins 0 =
        some (a, b) ∧ Live a ∧ Live b := by
  obtain ⟨_, _, _, _, _, origins⟩ := source_service_data_and_live_origins usefulConfig productiveEnvironment
    productiveInput productiveInitial productiveInitial 21 15 15 false productive_source_service
  exact ⟨productive_input_legal, rfl, rfl, productive_public_words.1,
    productive_public_words.2.1, productive_public_words.2.2, _, _, origins 0 (by decide)⟩

/-- Three pulses on pol0 and pol1 distinguish the aligned streams and the
order of the Hilbert operands. Control histories are those of productiveInput. -/
def oddPairInput (t : Nat) : Input :=
  { productiveInput t with real := fun i =>
      if i = 1 ∧ t = 2 then 2 else if i = 0 ∧ t = 1 then 2 else if i = 0 ∧ t = 3 then 3 else (productiveInput t).real i }

theorem odd_pair_input_legal : LegalInput usefulConfig.source oddPairInput := by
  intro t i _
  change (if i = 1 ∧ t = 2 then 2 else if i = 0 ∧ t = 1 then 2 else if i = 0 ∧ t = 3 then 3 else
    if i = 0 then 1 else if i = 2 then 2 else 0) < 8
  repeat' split
  all_goals decide

def oddPairFirstTrace : BiplexCoreFamily.Trace :=
  BiplexCoreFamily.executeStage productiveFirstStage productiveFirstPolicy productiveFirstCoefficients
    usefulConfig.core.source.async (fun t => (oddPairInput t).shift)
    (BiplexCoreFamily.seedTrace usefulConfig.core.source (coreInput usefulConfig.source oddPairInput))

def oddPairFirstTable (t : Nat) : BiplexCoreFamily.StageOutput :=
  let base := { BiplexCoreFamily.usefulFirstTable t with overflow := (oddPairFirstTrace.values t).overflow }
  if t = 6 then { base with
    plus := some ⟨8, 80⟩, minus := some ⟨8, 240⟩ }
  else if t = 7 then { base with
    plus := some ⟨8, 34⟩, minus := some ⟨8, 2⟩ }
  else base

theorem odd_pair_first_prefix : ∀ t : Fin 16,
    oddPairFirstTable t.val = oddPairFirstTrace.values t.val := by decide +kernel

def oddPairSecondInput := BiplexCoreFamily.connect usefulConfig.core.source.async
  (fun t => (oddPairInput t).shift)
  (fun t => if t < 16 then oddPairFirstTable t else oddPairFirstTrace.values t)

theorem odd_pair_second_input_eq :
    BiplexCoreFamily.connect usefulConfig.core.source.async (fun t => (oddPairInput t).shift)
      oddPairFirstTrace.values = oddPairSecondInput := by
  have values : (fun t => if t < 16 then oddPairFirstTable t else oddPairFirstTrace.values t) =
      oddPairFirstTrace.values := by
    funext t
    split
    · exact odd_pair_first_prefix ⟨t, by assumption⟩
    · rfl
  unfold oddPairSecondInput
  rw [values]

def oddPairChildTable (t : Nat) : BiRealUnscr2x.Input :=
  let base := productiveChildTable t
  if t = 15 then { base with even := ⟨226, 10, false, 0⟩, odd := ⟨126, 10, false, 0⟩ }
  else if t = 16 then { base with even := ⟨32, 10, false, 0⟩, odd := ⟨928, 10, false, 0⟩ }
  else base

def oddPairChildCache (t : Nat) : BiRealUnscr2x.Input :=
  if t < 23 then oddPairChildTable t
  else unscrInput usefulConfig (coreTrace usefulConfig productiveEnvironment oddPairInput) t

theorem odd_pair_child_cache_eq : oddPairChildCache =
    unscrInput usefulConfig (coreTrace usefulConfig productiveEnvironment oddPairInput) := by
  let values := FftStageNFamily.execute productiveSecondStage productiveSecondPolicy
    productiveSecondCoefficients oddPairSecondInput
  have hv : (coreTrace usefulConfig productiveEnvironment oddPairInput).values = values := by
    change FftStageNFamily.execute productiveSecondStage productiveSecondPolicy productiveSecondCoefficients
      (BiplexCoreFamily.connect usefulConfig.core.source.async (fun t => (oddPairInput t).shift)
        oddPairFirstTrace.values) = values
    rw [odd_pair_second_input_eq]
  let child := unscrInput usefulConfig ⟨values, fun _ _ => .startup⟩
  have fields : ∀ k : Fin 23, (oddPairChildTable k.val).sync = (child k.val).sync ∧
      (oddPairChildTable k.val).en = (child k.val).en ∧
      (oddPairChildTable k.val).even = (child k.val).even ∧
      (oddPairChildTable k.val).odd = (child k.val).odd := by
    dsimp only [child, values]
    decide +kernel
  funext t
  by_cases h : t < 23
  · rw [oddPairChildCache, if_pos h]
    have f := fields ⟨t, h⟩
    calc
      oddPairChildTable t = child t := child_input_ext _ _ f.1 f.2.1 f.2.2.1 f.2.2.2
      _ = _ := by dsimp only [child, unscrInput]; rw [hv]
  · simp [oddPairChildCache, h]

theorem odd_pair_first_trees (second : Bool) :
    let tree := BiplexCoreFamily.ControlServiceTree usefulConfig.core.source
      (coreInput usefulConfig.source oddPairInput) (.cons productiveFirstPolicy productiveFirstCoefficients .nil)
    tree 6 second ∧ tree 7 second := by
  constructor
  · exact BiplexCoreFamily.ControlServiceTree.step (p := usefulConfig.core.source)
      (input := coreInput usefulConfig.source oddPairInput) .nil productiveFirstStage productiveFirstPolicy
      productiveFirstCoefficients 4 ⟨1, false⟩ ⟨3, false⟩ second
      productive_first_arithmetic_admissible.1 productive_first_arithmetic_admissible.2
      productive_first_service_six.1 productive_first_service_six.2
      (.root 1 false (Or.inr rfl)) (.root 3 false (Or.inr rfl))
  · exact BiplexCoreFamily.ControlServiceTree.step (p := usefulConfig.core.source)
      (input := coreInput usefulConfig.source oddPairInput) .nil productiveFirstStage productiveFirstPolicy
      productiveFirstCoefficients 5 ⟨2, false⟩ ⟨4, false⟩ second
      productive_first_arithmetic_admissible.1 productive_first_arithmetic_admissible.2
      productive_first_service_seven.1 productive_first_service_seven.2
      (.root 2 false (Or.inr rfl)) (.root 4 false (Or.inr rfl))

theorem odd_pair_core_trees (second : Bool) :
    let tree := BiplexCoreFamily.ControlServiceTree usefulConfig.core.source
      (coreInput usefulConfig.source oddPairInput)
      (BiplexCoreFamily.normalizeEnvironment usefulConfig.core.source.nInputs.toNat productiveEnvironment)
    tree 16 second := by
  let input := BiplexCoreFamily.connect usefulConfig.core.source.async
    (fun t => (oddPairInput t).shift) oddPairFirstTrace.values
  have cached : input = oddPairSecondInput := odd_pair_second_input_eq
  refine BiplexCoreFamily.ControlServiceTree.step (p := usefulConfig.core.source)
    (input := coreInput usefulConfig.source oddPairInput)
    (.cons productiveFirstPolicy productiveFirstCoefficients .nil)
    productiveSecondStage productiveSecondPolicy productiveSecondCoefficients 9 ⟨6, true⟩ ⟨7, true⟩ second
    productive_second_arithmetic_admissible.1 productive_second_arithmetic_admissible.2
    ?_ ?_ (odd_pair_first_trees true).1 (odd_pair_first_trees true).2
  · change BiplexCoreFamily.FrontAService productiveSecondStage productiveSecondPolicy input ⟨6, true⟩ 9
    rw [cached]
    refine ⟨8, ⟨7, rfl, by decide +kernel, ?_⟩, ?_⟩
    · change FftStageNFamily.QueueService (FftStageNFamily.frontEnableSpec productiveSecondStage oddPairSecondInput) 1 6 7
      unfold FftStageNFamily.QueueService
      decide +kernel
    · change FftStageNFamily.QueueService (FftStageNFamily.backEnableSpec productiveSecondStage oddPairSecondInput) 1 8 9
      unfold FftStageNFamily.QueueService
      decide +kernel
  · change BiplexCoreFamily.FrontBService productiveSecondStage productiveSecondPolicy input ⟨7, true⟩ 9
    rw [cached]
    refine ⟨9, rfl, ⟨8, rfl, by decide +kernel, ?_⟩⟩
    change FftStageNFamily.QueueService (FftStageNFamily.frontEnableSpec productiveSecondStage oddPairSecondInput) 1 7 8
    unfold FftStageNFamily.QueueService
    decide +kernel

theorem distinct_odd_source_service :
    SourceService usefulConfig productiveEnvironment oddPairInput productiveInitial productiveInitial
      22 true 16 16 := by
  apply SourceService.odd 16 16 21
  · decide
  · rw [← odd_pair_child_cache_eq]
    decide +kernel
  · rw [← odd_pair_child_cache_eq]
    decide +kernel
  · rw [← odd_pair_child_cache_eq]
    exact ⟨by decide, ⟨⟨(false, 1), fun _ => ⟨32, 10, false, 0⟩, 16⟩, rfl, rfl⟩⟩
  · rw [← odd_pair_child_cache_eq]
    exact ⟨by decide, ⟨⟨(false, 1), fun _ => ⟨928, 10, false, 0⟩, 16⟩, rfl, rfl⟩⟩
  · exact odd_pair_core_trees false
  · exact odd_pair_core_trees true

theorem distinct_odd_public_result :
    let core := coreTrace usefulConfig productiveEnvironment oddPairInput
    let out := execution usefulConfig productiveEnvironment oddPairInput productiveInitial productiveInitial 25
    let a := originLineage core 0 (some (false, 16))
    let b := originLineage core 0 (some (true, 16))
    LegalInput usefulConfig.source oddPairInput ∧
    out.pols false 0 = some ⟨{w := 10}, 992⟩ ∧ out.pols true 0 = some ⟨{w := 10}, 30⟩ ∧
    out.dvalid = some true ∧ out.origins 0 = some (a, b) ∧ Live a ∧ Live b := by
  obtain ⟨_, _, _, _, _, origins⟩ := source_service_data_and_live_origins usefulConfig productiveEnvironment
    oddPairInput productiveInitial productiveInitial 22 16 16 true distinct_odd_source_service
  refine ⟨odd_pair_input_legal, ?_, ?_, ?_, origins 0 (by decide)⟩
  all_goals simp only [execution, observe, ← odd_pair_child_cache_eq]
  all_goals decide +kernel


/-- Changing the threshold selects the parent BRAM-map branch at FFTSize2,
without requiring a deep core merely to reach that branch. -/
def bramMapOnParameters : Parameters :=
  { smallParameters false true false false false with coeffsBitLimit := 1 }

def bramMapOnConfig : Config :=
  (resolvedConfig bramMapOnParameters).get (by decide +kernel)

theorem bram_map_on_resolved :
    resolve bramMapOnParameters = .ready bramMapOnConfig := by rfl

theorem bram_map_on_source : bramMapOnConfig.source = bramMapOnParameters :=
  resolve_source _ _ bram_map_on_resolved

/-- This certifies the selected source parameters and accepted child drawings.
It makes no claim that a logical memory corresponds to one particular FPGA RAM. -/
theorem bram_map_on_child_branch :
    bramMap bramMapOnParameters = true ∧
    (unscrParameters bramMapOnParameters).bramMap = "on" ∧
    bramMapOnConfig.unscr.even.raw.bramMap = true ∧
    bramMapOnConfig.unscr.odd.raw.bramMap = true ∧
    bramMapOnConfig.unscr.even.mode = .identity ∧
    bramMapOnConfig.unscr.odd.mode = .inplaceTwo ∧
    bramMapOnConfig.source.fftSize = 2 ∧
    bramMapOnConfig.source.nInputs = 1 ∧
    bramMapOnConfig.unscr.width = 5 := by
  decide +kernel

theorem bram_map_on_input_legal :
    LegalInput bramMapOnConfig.source productiveInput := by
  rw [bram_map_on_source]
  intro clock index bound
  change (if index = 0 then 1 else if index = 2 then 2 else 0) < 8
  split <;> (try split) <;> decide

theorem bram_map_on_arithmetic_admissible :
    BiplexCoreFamily.EndpointAdmissible bramMapOnConfig.core.stages :=
  BiplexCoreFamily.checkedConfig_endpoint_admissible _ (by decide +kernel)

/-- Both public complex outputs produce numerical words at arbitrarily late
clocks in the actual complete wrapper with the BRAM-map selection enabled. -/
theorem bram_map_on_public_numeric_progress
    (environment : BiplexCoreFamily.Environment bramMapOnConfig.core.stages)
    (ei oi : Nat → ReorderFamily.Word) :
    ∀ lower, ∃ clock, lower ≤ clock ∧ ∀ odd, ∃ word,
      (execution bramMapOnConfig environment productiveInput ei oi clock).pols odd 0 = some word := by
  intro lower
  obtain ⟨clock, bound, present⟩ := synchronous_unbounded_public bramMapOnConfig (by rfl)
    environment productiveInput ei oi lower
  exact ⟨clock, bound, fun odd => present odd 0 (by decide)⟩

def twoLaneConfig : Config :=
  (resolvedConfig twoLaneParameters).get (by
    obtain ⟨c, ready⟩ := two_lane_configuration_resolves
    simp [resolvedConfig, ready])

theorem two_lane_resolved : resolve twoLaneParameters = .ready twoLaneConfig := by
  obtain ⟨c, ready⟩ := two_lane_configuration_resolves
  simp [twoLaneConfig, resolvedConfig, ready]

theorem two_lane_source : twoLaneConfig.source = twoLaneParameters :=
  resolve_source _ _ two_lane_resolved

theorem two_lane_input_legal : LegalInput twoLaneConfig.source distinctInput := by
  rw [two_lane_source]
  exact distinct_input_legal

def twoLaneSecondStage := twoLaneConfig.core.stages[1]'(by decide +kernel)

/-- Stage two selects bit one. Equal unsigned codes on differently sized
wires therefore have different physical Slice results. -/
theorem two_lane_shift_width_witness :
    let x := fun t => { distinctInput t with shift := 1 }
    StageOneFits twoLaneConfig.source ∧ LegalInput twoLaneConfig.source x ∧
    (¬ ShiftDriverFits twoLaneConfig.source x (fun _ => ⟨{ w := 1 }, 1⟩)) ∧
    ShiftDriverFits twoLaneConfig.source x (fun _ => ⟨{ w := 2 }, 1⟩) ∧
    twoLaneConfig.source.fftSize = 2 ∧ twoLaneConfig.source.hardcodeShifts = false ∧
    twoLaneSecondStage.source.fftStage = 2 ∧
    (Prim.sliceL 1 (twoLaneSecondStage.source.fftStage - 1) true false).evalComb [⟨{ w := 1 }, 1⟩] = none ∧
    (Prim.sliceL 1 (twoLaneSecondStage.source.fftStage - 1) true false).evalComb [⟨{ w := 2 }, 1⟩] =
      some ⟨{ w := 1, bool := true }, 0⟩ ∧
    FftStageNFamily.shiftToButterfly twoLaneSecondStage (fun t => { shift := (x t).shift }) 0 = false := by
  refine ⟨Or.inl (by decide +kernel), two_lane_input_legal, ?_, ?_, ?_⟩
  · intro driver
    rw [two_lane_source] at driver
    exact (by decide : ¬ (2 : Nat) ≤ 1) (driver 0).1
  · rw [two_lane_source]
    intro t
    exact ⟨Nat.le_refl 2, fun _ => rfl⟩
  · decide +kernel

theorem two_lane_resolved_geometry :
    twoLaneConfig.unscr.lanes = 2 ∧ twoLaneConfig.unscr.width = 4 ∧
      twoLaneConfig.source.async = false := by
  decide +kernel

/-- The same clock contains all four public complex-lane words. The inputs
use all eight distinct real ports, whose exact packing is already certified
by two_lane_packing_witness. This is numerical presence, not rootedness. -/
theorem two_lane_public_numeric_progress
    (environment : BiplexCoreFamily.Environment twoLaneConfig.core.stages)
    (ei oi : Nat → ReorderFamily.Word) :
    ∀ lower, ∃ clock, lower ≤ clock ∧
      ∀ odd lane, lane < 2 → ∃ word,
        (execution twoLaneConfig environment distinctInput ei oi clock).pols odd lane = some word := by
  intro lower
  obtain ⟨clock, bound, present⟩ := synchronous_unbounded_public twoLaneConfig
    two_lane_resolved_geometry.2.2 environment distinctInput ei oi lower
  refine ⟨clock, bound, ?_⟩
  intro odd lane laneBound
  apply present odd lane
  rw [two_lane_source]
  exact laneBound


end Casper.FftBiplexReal2x
