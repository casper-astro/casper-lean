import CasperLean.Core.Ports
import CasperLean.Blocks.PfbFirGenericSemantics

/-!
Public complete contract for the represented fixed-point wrapper. Source
classification, the executable composition, independent state/history formulas,
and the scalar rounding/saturation relation remain separately visible. This
module asserts no execution of MATLAB, vendor primitives or generated HDL.
-/
namespace Casper.PfbFirGeneric

/-- The public fixed-point contract quantifies arbitrary histories and clock
indices. Every arithmetic clause uses the accepted independent rounding and
saturation relation; no child-output correctness assumption is a premise. -/
theorem complete_contract (policy : ResetPolicy) (c : Resolved)
    (coefficients : Coefficients) (x : History) (t : Nat) (hv : c.Valid)
    (hfold : c.coefficientFolded = (bindCoefficientFolding c coefficients).coefficientFolded) :
    execute policy c coefficients x t = specification policy c coefficients x t ∧
    executePacket policy c coefficients x t = packetSpecification policy c coefficients x t ∧
    (Casper.PfbFirTaps.historyStorage (tapsConfig c) = .ram →
    Casper.PfbFirTaps.MachineInvariant (tapsConfig c)
      (referenceHistory policy c coefficients x) t
      (Casper.PfbFirTaps.run (tapsConfig c) (executableHistory policy c coefficients x) t)) ∧
    (∀ lane, Casper.BusConvertFamily.ConversionContract (quantizer c) .saturate c.outputWidth
      (scaledBinaryPoint c) (outputBinaryPoint c)
      (Casper.PfbFirTaps.laneSumSpec (tapsConfig c)
        (referenceHistory policy c coefficients x) t lane)
      (some (scalarBits c (Casper.PfbFirTaps.laneSumSpec (tapsConfig c)
        (referenceHistory policy c coefficients x) t lane)))) ∧
    totalLatency c = 2 * (c.fanLatency + c.bramLatency) + c.multLatency +
      Casper.PfbFirTaps.ceilLog2 c.taps * c.addLatency + c.convLatency ∧
    (c.coefficientFolded = true ↔ Casper.PfbFirCoeffGen.SymmetricCoefficients
      ((coefficientConfig c).taps * (coefficientConfig c).points)
      (fun k => Casper.PfbFirCoeffGen.quantizedInteger c.coeffWidth
        (coefficients k).1 (coefficients k).2)) := by
  rcases hv with ⟨_, _, ht, _, hd, hc, hw, _⟩
  have htp : 0 < c.taps := by omega
  refine ⟨public_outputs_correct policy c coefficients x t htp hd hc,
    packet_contract policy c coefficients x t htp hd hc,
    state_contract policy c coefficients x t htp,
    fun lane => scalar_conversion_contract c _ hw, total_latency_formula c, ?_⟩
  rw [hfold]
  exact Casper.PfbFirCoeffGen.computeFolded_iff_quantized_symmetric (coefficientConfig c) coefficients

theorem configuration_coverage (raw : RawConfig) (growth : GrowthResolution) :
    SourceContract raw growth (plan raw growth) := source_planner_complete raw growth

/-- Regression at the old first-overflow depth: the repaired decoder emits
Boolean enables for every bank, without evaluating one-hot binary64 powers. -/
theorem write_decoder_safe_at_28 (c : Resolved)
    (h : Casper.PfbFirTaps.addressWidth (tapsConfig c) = 28) :
    Casper.PfbFirTaps.bankCount (tapsConfig c) = 2048 ∧
    ∀ selector bank we valid,
      (Casper.PfbFirTaps.writeGate we valid
        (Casper.PfbFirTaps.bankCount (tapsConfig c)) selector bank).toNat ≤ 1 := by
  exact ⟨by simp [Casper.PfbFirTaps.bankCount, h], write_decoder_bounded c⟩

/-- The source-level domain discharges every width and child-domain premise of
the behavioral theorem. The MATLAB numeric resolver is an explicit argument. -/
theorem source_fixed_complete (raw : RawConfig) (growth : GrowthResolution)
    (hf : Casper.PfbFirTaps.floatEnabled raw.floatingPoint = false)
    (ha : SourceAdmissible raw growth) (policy : ResetPolicy)
    (coefficients : Coefficients) (x : History) (t : Nat)
    (hfold : raw.coefficientFolded =
      (bindCoefficientFolding (resolve raw growth) coefficients).coefficientFolded) :
    plan raw growth = .fixed (resolve raw growth) ∧
    execute policy (resolve raw growth) coefficients x t =
      specification policy (resolve raw growth) coefficients x t ∧
    (resolve raw growth).coefficientFolded =
      Casper.PfbFirCoeffGen.computeFolded (coefficientConfig (resolve raw growth)) coefficients := by
  have hv := resolve_valid raw growth ha
  exact ⟨fixed_plan raw growth hf ha,
    (complete_contract policy (resolve raw growth) coefficients x t hv hfold).1, hfold⟩

theorem public_output_shape_and_bounds (policy : ResetPolicy) (c : Resolved)
    (coefficients : Coefficients) (x : History) (t : Nat) (hv : c.Valid)
    (words : List Nat) (h : (execute policy c coefficients x t).data = some words) :
    words.length = portCount c ∧ ∀ word ∈ words, word < 2 ^ outputPortWidth c := by
  rcases hv with ⟨_, _, ht, _, hd, hc, _⟩
  rw [public_outputs_correct policy c coefficients x t (by omega) hd hc] at h
  unfold specification outputStageSpecification at h
  split at h
  · have he := Option.some.inj h
    rw [← he]
    exact ⟨external_shape _ _, external_word_fit _ _⟩
  · simp at h

/-- Input-side service and no intervening resynchronization suffice for a
public sync observation. The conditions concern the closed, delayed input
history, including coefficient-pipeline fill; they do not assume an output. -/
theorem sync_delivery (policy : ResetPolicy) (c : Resolved)
    (coefficients : Coefficients) (x : History) (n t : Nat)
    (ht : 0 < c.taps) (hd : 0 < Casper.PfbFirTaps.syncLength (tapsConfig c))
    (hs : Casper.PfbFirTaps.acceptedSyncIn (tapsConfig c)
      (referenceHistory policy c coefficients x) n = true)
    (hq : ∀ j, n < j → j < t → Casper.PfbFirTaps.acceptedSyncIn (tapsConfig c)
      (referenceHistory policy c coefficients x) j = false)
    (hservice : Casper.PfbFirTaps.serviceCount (tapsConfig c)
      (referenceHistory policy c coefficients x) (n + 1) +
      Casper.PfbFirTaps.syncLength (tapsConfig c) ≤
      Casper.PfbFirTaps.serviceCount (tapsConfig c) (referenceHistory policy c coefficients x) t) :
    ∃ u, n < u ∧ u < t ∧
      (execute policy c coefficients x (u + tapLatency c + c.convLatency)).syncOut = some true := by
  obtain ⟨u, hnu, hut, hu⟩ := Casper.PfbFirTaps.sync_progress (tapsConfig c)
    (referenceHistory policy c coefficients x) n t ht hd hs hq hservice
  refine ⟨u, hnu, hut, ?_⟩
  simp only [execute, outputStage, Casper.PfbFirTaps.registers_clock,
    Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel_right, child_history_correct]
  exact hu


/-- One external sync at clock zero, with uninterrupted enable. -/
def singleSyncInput : History := fun t =>
  ⟨fun _ _ => 1, decide (t = 0), true⟩

/-- Once the coefficient pipeline fills, every cycle supplies a tap service
event. This is independent of coefficient payloads and reset-policy choice. -/
theorem single_sync_enabled_after_fill (policy : ResetPolicy) (c : Resolved)
    (coefficients : Coefficients) (k : Nat) :
    Casper.PfbFirTaps.enabled (tapsConfig c)
      (referenceHistory policy c coefficients singleSyncInput)
      (coefficientLatency c + k) = true := by
  have hn : ¬ coefficientLatency c + k < coefficientLatency c := by omega
  cases ha : c.asyncMode <;>
    simp [Casper.PfbFirTaps.enabled, tapsConfig, referenceHistory,
      singleSyncInput, ha, hn]

/-- No assumption about output behavior: this equation counts input service
after the coefficient-pipeline fill interval. -/
theorem single_sync_service_after_fill (policy : ResetPolicy) (c : Resolved)
    (coefficients : Coefficients) (k : Nat) :
    Casper.PfbFirTaps.serviceCount (tapsConfig c)
      (referenceHistory policy c coefficients singleSyncInput)
      (coefficientLatency c + k) =
    Casper.PfbFirTaps.serviceCount (tapsConfig c)
      (referenceHistory policy c coefficients singleSyncInput)
      (coefficientLatency c) + k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hen := single_sync_enabled_after_fill policy c coefficients k
      change Casper.PfbFirTaps.serviceCount (tapsConfig c)
          (referenceHistory policy c coefficients singleSyncInput)
          (coefficientLatency c + k) +
          (if Casper.PfbFirTaps.enabled (tapsConfig c)
            (referenceHistory policy c coefficients singleSyncInput)
            (coefficientLatency c + k) = true then 1 else 0) =
        Casper.PfbFirTaps.serviceCount (tapsConfig c)
          (referenceHistory policy c coefficients singleSyncInput)
          (coefficientLatency c) + (k + 1)
      rw [hen, if_pos rfl, ih, Nat.add_assoc]

/-- Every valid resolved geometry and both asynchronous/synchronous modes have
a concrete legal history delivering a public sync, regardless of coefficients.
The witness is the single external trigger at clock zero with enable always on.
The source uses Boolean bank-write decoders at every admitted depth.
-/
theorem productive_sync_family (policy : ResetPolicy) (c : Resolved)
    (coefficients : Coefficients) (hv : c.Valid) :
    ∃ t, (execute policy c coefficients singleSyncInput t).syncOut = some true := by
  have ht : 4 ≤ c.taps := hv.2.2.1
  have hd : 0 < Casper.PfbFirTaps.syncLength (tapsConfig c) := by
    unfold Casper.PfbFirTaps.syncLength Casper.PfbFirTaps.depth
    apply Nat.mul_pos
    · exact Nat.two_pow_pos _
    · change 0 < c.taps - 1
      omega
  have hs : Casper.PfbFirTaps.acceptedSyncIn (tapsConfig c)
      (referenceHistory policy c coefficients singleSyncInput) (coefficientLatency c) = true := by
    simp [Casper.PfbFirTaps.acceptedSyncIn, referenceHistory, singleSyncInput]
  have hq : ∀ j, coefficientLatency c < j →
      j < coefficientLatency c + (1 + Casper.PfbFirTaps.syncLength (tapsConfig c)) →
      Casper.PfbFirTaps.acceptedSyncIn (tapsConfig c)
        (referenceHistory policy c coefficients singleSyncInput) j = false := by
    intro j hj _
    have hfill : ¬ j < coefficientLatency c := by omega
    have hne : j - coefficientLatency c ≠ 0 := by omega
    simp [Casper.PfbFirTaps.acceptedSyncIn, referenceHistory, singleSyncInput, hfill, hne]
  have hservice :
      Casper.PfbFirTaps.serviceCount (tapsConfig c)
        (referenceHistory policy c coefficients singleSyncInput)
        (coefficientLatency c + 1) +
        Casper.PfbFirTaps.syncLength (tapsConfig c) ≤
      Casper.PfbFirTaps.serviceCount (tapsConfig c)
        (referenceHistory policy c coefficients singleSyncInput)
        (coefficientLatency c + (1 + Casper.PfbFirTaps.syncLength (tapsConfig c))) := by
    rw [single_sync_service_after_fill policy c coefficients 1,
      single_sync_service_after_fill policy c coefficients
        (1 + Casper.PfbFirTaps.syncLength (tapsConfig c))]
    omega
  obtain ⟨u, _, _, hu⟩ := sync_delivery policy c coefficients singleSyncInput
    (coefficientLatency c)
    (coefficientLatency c + (1 + Casper.PfbFirTaps.syncLength (tapsConfig c)))
    (by omega) hd hs hq hservice
  exact ⟨u + tapLatency c + c.convLatency, hu⟩

/-- Markers pass through the coefficient and conversion registers. Fill
contributes no raw sync, regardless of the initial enable level. -/
theorem periodic_sync (policy : ResetPolicy) (c : Resolved) (coefficients : Coefficients)
    (x : History) (hs : ∀ j, (x j).sync = decide (j % PfbFirTaps.depth (tapsConfig c) = 0))
    (he : ∀ j, (x j).en = true) (t : Nat) :
    (execute policy c coefficients x
      (coefficientLatency c + t + tapLatency c + c.convLatency)).syncOut =
    some (decide (PfbFirTaps.syncLength (tapsConfig c) ≤ t ∧
      t % PfbFirTaps.depth (tapsConfig c) = 0)) := by
  simp only [execute, outputStage, PfbFirTaps.registers_clock, Nat.le_add_left,
    ↓reduceIte, Nat.add_sub_cancel_right, child_history_correct]
  apply PfbFirTaps.periodic_sync_after_fill
  · intro j hj; simp [referenceHistory, hj]
  · intro j
    rw [Nat.add_comm, (child_input_alignment policy c coefficients x j).2.1]
    exact hs j
  · intro j
    rw [Nat.add_comm]
    simp [PfbFirTaps.enabled, (child_input_alignment policy c coefficients x j).2.2, he]

/-- With the hardware reset-first policy the coefficient address and the
delayed tap phase agree after a reset, independently of all stall gaps.
The alternate enable-first policy need not accept an idle reset. -/
theorem phase_alignment_after_reset (c : Resolved) (coefficients : Coefficients)
    (x : History) (n t : Nat) (hs : (x n).sync = true) (hnt : n < t) :
    PfbFirTaps.phaseExec (tapsConfig c) (referenceHistory .resetFirst c coefficients x)
      (coefficientLatency c + t) =
    PfbFirCoeffGen.counter .resetFirst (coefficientConfig c)
      (fun j => (x j).sync) (fun j => (x j).en) t := by
  have hd : PfbFirTaps.depth (tapsConfig c) = (coefficientConfig c).depth := by
    simp [PfbFirTaps.depth, tapsConfig, coefficientConfig,
      PfbFirCoeffGen.Config.depth, PfbFirCoeffGen.Config.phaseBits, Int.toNat_sub]
  induction t with
  | zero => omega
  | succ t ih =>
    have hr : (referenceHistory .resetFirst c coefficients x
        (coefficientLatency c + t)).sync = (x t).sync := by
      rw [Nat.add_comm]; exact (child_input_alignment _ _ _ _ _).2.1
    have hen : PfbFirTaps.enabled (tapsConfig c) (referenceHistory .resetFirst c coefficients x)
        (coefficientLatency c + t) = PfbFirCoeffGen.enabled (coefficientConfig c)
          (fun j => (x j).en) t := by
      rw [Nat.add_comm]
      cases ha : c.asyncMode <;> simp [PfbFirTaps.enabled, tapsConfig, referenceHistory,
        PfbFirCoeffGen.enabled, coefficientConfig, ha]
    rw [← Nat.add_assoc, PfbFirTaps.phaseExec, PfbFirCoeffGen.counter, hr, hen, hd]
    have hrst : PfbFirCoeffGen.resets .resetFirst (coefficientConfig c)
        (fun j => (x j).sync) (fun j => (x j).en) t = (x t).sync := by
      simp [PfbFirCoeffGen.resets]
    rw [hrst]
    by_cases h : n = t
    · subst t; simp [hs]
    · rw [ih (by omega)]

/-- Count external enable beats before the given wall clock. -/
def enabledBeats (x : History) : Nat → Nat
  | 0 => 0
  | t + 1 => enabledBeats x t + if (x t).en then 1 else 0

theorem service_after_fill (policy : ResetPolicy) (c : Resolved) (coefficients : Coefficients)
    (x : History) (ha : c.asyncMode = true) (t : Nat) :
    let h := referenceHistory policy c coefficients x
    PfbFirTaps.serviceCount (tapsConfig c) h (coefficientLatency c + t) =
    PfbFirTaps.serviceCount (tapsConfig c) h (coefficientLatency c) + enabledBeats x t := by
  dsimp only
  induction t with
  | zero => simp [enabledBeats]
  | succ t ih =>
    rw [← Nat.add_assoc, PfbFirTaps.serviceCount, ih, enabledBeats, Nat.add_assoc]
    simp [PfbFirTaps.enabled, tapsConfig, ha, referenceHistory]

/-- An idle marker fires at the end of the last phase on the completing
enabled beat, with arbitrary stalls and no intervening phase reset. The
sync and valid wires do not depend on the coefficient reset policy. -/
theorem idle_sync_fires_in_phase (policy : ResetPolicy) (c : Resolved)
    (coefficients : Coefficients) (x : History) (n t : Nat)
    (ha : c.asyncMode = true) (ht : 1 < c.taps)
    (hidle : (x n).sync = true ∧ (x n).en = false)
    (hn : n < t) (hq : ∀ j, n < j → j < t → (x j).sync = false)
    (he : (x t).en = true)
    (hc : enabledBeats x t + 1 = enabledBeats x (n + 1) + PfbFirTaps.syncLength (tapsConfig c)) :
    let h := referenceHistory policy c coefficients x
    let u := coefficientLatency c + t
    (execute policy c coefficients x (u + tapLatency c + c.convLatency)).syncOut = some true ∧
    (execute policy c coefficients x (u + tapLatency c + c.convLatency)).valid = some true ∧
    PfbFirTaps.phaseExec (tapsConfig c) h u = PfbFirTaps.depth (tapsConfig c) - 1 ∧
    PfbFirTaps.phaseExec (tapsConfig c) h (u + 1) = 0 := by
  have h := PfbFirTaps.idle_sync_fires_in_phase (tapsConfig c)
    (referenceHistory policy c coefficients x) (coefficientLatency c + n)
    (coefficientLatency c + t) ha ht
    (by simp [referenceHistory, ha, hidle]) (by omega)
    (by
      intro j hj hjt
      have hf : ¬j < coefficientLatency c := by omega
      simp only [referenceHistory, hf, ↓reduceIte]
      exact hq _ (by omega) (by omega))
    (by simp [referenceHistory, ha, he])
    (by
      rw [Nat.add_assoc (coefficientLatency c) n 1, service_after_fill policy c coefficients x ha,
        service_after_fill policy c coefficients x ha]
      omega)
  simp only [execute, outputStage, PfbFirTaps.registers_clock, Nat.le_add_left,
    ↓reduceIte, Nat.add_sub_cancel_right, child_history_correct]
  exact h.2.2.2

def idleSyncInput : History := fun t =>
  ⟨fun _ _ => 1, decide (t = 0), decide (0 < t)⟩

theorem idle_sync_productive_family (policy : ResetPolicy) (c : Resolved)
    (coefficients : Coefficients) (hv : c.Valid) (ha : c.asyncMode = true) :
    let L := PfbFirTaps.syncLength (tapsConfig c)
    (execute policy c coefficients idleSyncInput
      (coefficientLatency c + L + tapLatency c + c.convLatency)).syncOut = some true := by
  have ht : 4 ≤ c.taps := hv.2.2.1
  have hp : 0 < PfbFirTaps.syncLength (tapsConfig c) :=
    Nat.mul_pos (PfbFirTaps.depth_pos _) (by change 0 < c.taps - 1; omega)
  have hb : ∀ t, enabledBeats idleSyncInput t = t - 1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [enabledBeats, ih]
      cases t <;> simp [idleSyncInput]
  exact (idle_sync_fires_in_phase policy c coefficients idleSyncInput 0 _ ha (by omega)
    (by decide) hp (by intro j hj _; simp [idleSyncInput, Nat.ne_of_gt hj])
    (by simp [idleSyncInput, hp]) (by rw [hb, hb]; omega)).1

def productiveInput : History := fun _ => ⟨fun _ _ => 1, false, true⟩

/-- A legal productive stream exists at every valid exact-integer geometry,
with the repaired tap-history and bank-write implementation. -/
theorem productive_family (policy : ResetPolicy) (c : Resolved)
    (coefficients : Coefficients) (hv : c.Valid) :
    ∃ x : History, (∀ t, (x t).en = true) ∧ ∀ t,
      (executePacket policy c coefficients x
        (t + coefficientLatency c + postLatency c)).bind Packet.origin = some t ∧
      (c.asyncMode = true → (execute policy c coefficients x
        (t + coefficientLatency c + postLatency c)).valid = some true) := by
  rcases hv with ⟨_, _, ht, _, hd, hc, _⟩
  have htp : 0 < c.taps := by omega
  refine ⟨productiveInput, fun _ => rfl, ?_⟩
  intro t
  refine ⟨output_identity policy c coefficients productiveInput t htp hd hc, ?_⟩
  intro ha
  exact output_progress policy c coefficients productiveInput t htp hd hc ha rfl

/-- Repeated input service gives unbounded public deliveries; no output-side
fairness or assumed eventual result is required. -/
theorem valid_unbounded_progress (policy : ResetPolicy) (c : Resolved)
    (coefficients : Coefficients) (x : History) (hv : c.Valid)
    (ha : c.asyncMode = true) (service : ∀ n, ∃ t, n ≤ t ∧ (x t).en = true) :
    ∀ n, ∃ t, n ≤ t ∧ (execute policy c coefficients x t).valid = some true := by
  rcases hv with ⟨_, _, ht, _, hd, hc, _⟩
  have htp : 0 < c.taps := by omega
  intro n
  obtain ⟨t, hnt, he⟩ := service n
  exact ⟨t + coefficientLatency c + postLatency c, by omega,
    output_progress policy c coefficients x t htp hd hc ha he⟩

def smallWitness (complexData asyncMode : Bool) (quantization : Quantization) : Resolved :=
  { streams := 1, inputExp := 0, pfbExp := 2, taps := 4,
    dataWidth := 4, coeffWidth := 4, outputWidth := 4, gainBits := 0,
    complexData := complexData, asyncMode := asyncMode,
    fanLatency := if asyncMode then 1 else 0, bramLatency := 0,
    multLatency := 0, addLatency := 0, convLatency := 0,
    quantization := quantization, coefficientArea := true,
    delayOptimization := "Area", window := "userwindow",
    fwidthNumerator := 1, fwidthDenominator := 1 }

theorem small_witness_valid (complexData asyncMode : Bool) (q : Quantization) :
    (smallWitness complexData asyncMode q).Valid := by
  have hw : "userwindow" ∈ windowOptions := by decide
  cases complexData <;> cases asyncMode <;>
    simp [Resolved.Valid, smallWitness, coefficientMemoryWidth, tapMemoryWidth,
      components, componentsPerLane, dataLanes, phaseLanes, hw]

theorem rounding_and_sign_witness :
    scalarBits (smallWitness false false .truncate) 20 = 2 ∧
    scalarBits (smallWitness false false .nearestAway) 20 = 3 ∧
    scalarBits (smallWitness false false .nearestEven) 20 = 2 ∧
    scalarBits (smallWitness false false .truncate) (-20) = 13 ∧
    scalarBits (smallWitness false false .nearestAway) (-20) = 13 ∧
    scalarBits (smallWitness false false .nearestEven) (-20) = 14 := by decide

/-- At an output scale of 1/8, 60/64 rounds to the unrepresentable
positive endpoint under both nearest modes. -/
theorem positive_full_scale_saturation_witness :
    scalarBits (smallWitness false false .nearestAway) 60 = 7 ∧
    scalarBits (smallWitness false false .nearestEven) 60 = 7 ∧
    scalarBits (smallWitness false false .truncate) 128 = 7 ∧
    scalarBits (smallWitness false false .truncate) (-128) = 8 := by decide

def routingWitness : Resolved :=
  { smallWitness false false .truncate with streams := 2, inputExp := 1 }

theorem tap_reverse_stream_repeat_witness :
    coefficientReorder routingWitness ((List.range 8).map (BitVec.ofNat 4)) =
      [6, 6, 7, 7, 4, 4, 5, 5, 2, 2, 3, 3, 0, 0, 1, 1] := by decide

theorem complex_coefficient_repeat_witness :
    coefficientReorder { routingWitness with complexData := true }
      ((List.range 8).map (BitVec.ofNat 4)) =
      [6, 6, 6, 6, 7, 7, 7, 7, 4, 4, 4, 4, 5, 5, 5, 5,
       2, 2, 2, 2, 3, 3, 3, 3, 0, 0, 0, 0, 1, 1, 1, 1] := by decide


/-! ## Universal generated-graph completeness -/

/-- The complete fixed-mode graph agrees exactly with the independently
source-derived fixed wrapper wires, including optional asynchronous ports. -/
theorem generated_fixed_wires_agree (c : Resolved) :
    generatedWires c false = fixedSourceWires c := by
  cases ha : c.asyncMode <;>
    simp [generatedWires, generatedCommonWires, generatedOutputWires,
      generatedAsyncWires, generatedDataWires, fixedSourceWires,
      fixedControlWires, asynchronousWires, ha]

theorem generated_data_nodes (c : Resolved) (floating : Bool) (stream phase : Nat)
    (hs : stream < c.streams) (hp : phase < phaseLanes c) :
    .inputData stream phase ∈ generatedNodes c floating ∧
    .outputData stream phase ∈ generatedNodes c floating := by
  have hi : SourceNode.inputData stream phase ∈ generatedDataNodes c := by
    simp only [generatedDataNodes, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨stream, hs, phase, hp, Or.inl rfl⟩
  have ho : SourceNode.outputData stream phase ∈ generatedDataNodes c := by
    simp only [generatedDataNodes, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨stream, hs, phase, hp, Or.inr rfl⟩
  exact ⟨List.mem_append_right _ hi, List.mem_append_right _ ho⟩

theorem generated_lane_port_bound (c : Resolved) (stream phase : Nat)
    (hs : stream < c.streams) (hp : phase < phaseLanes c) :
    0 < phase * c.streams + stream + 1 ∧
    phase * c.streams + stream + 1 ≤ dataLanes c := by
  have hm := Nat.mul_le_mul_right c.streams (Nat.succ_le_of_lt hp)
  simp only [Nat.succ_mul] at hm
  unfold dataLanes
  rw [Nat.mul_comm c.streams]
  omega

theorem generated_common_endpoints (c : Resolved) (floating : Bool) (w : SourceWire)
    (hw : w ∈ generatedCommonWires) : WireEndpointsExist c floating w := by
  simp only [generatedCommonWires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases ha : c.asyncMode <;>
    simp [WireEndpointsExist, GeneratedOutputEndpoint, GeneratedInputEndpoint,
      generatedNodes, generatedBaseNodes, generatedOutputArity, generatedInputArity, ha]

theorem generated_output_endpoints (c : Resolved) (floating : Bool) (w : SourceWire)
    (hw : w ∈ generatedOutputWires floating) : WireEndpointsExist c floating w := by
  cases floating with
  | false =>
    simp only [generatedOutputWires, Bool.false_eq_true, ↓reduceIte,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;>
      cases ha : c.asyncMode <;>
      simp [WireEndpointsExist, GeneratedOutputEndpoint, GeneratedInputEndpoint,
        generatedNodes, generatedBaseNodes, generatedOutputArity, generatedInputArity, ha]
  | true =>
    simp only [generatedOutputWires, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;>
      cases ha : c.asyncMode <;>
      simp [WireEndpointsExist, GeneratedOutputEndpoint, GeneratedInputEndpoint,
        generatedNodes, generatedBaseNodes, generatedOutputArity, generatedInputArity, ha]

theorem generated_async_endpoints (c : Resolved) (floating : Bool) (w : SourceWire)
    (ha : c.asyncMode = true) (hw : w ∈ generatedAsyncWires floating) :
    WireEndpointsExist c floating w := by
  cases floating with
  | false =>
    simp only [generatedAsyncWires, Bool.false_eq_true, ↓reduceIte, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | (rfl | rfl) <;>
      simp [WireEndpointsExist, GeneratedOutputEndpoint, GeneratedInputEndpoint,
        generatedNodes, generatedBaseNodes, generatedOutputArity, generatedInputArity, ha]
  | true =>
    simp only [generatedAsyncWires, ↓reduceIte, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | rfl <;>
      simp [WireEndpointsExist, GeneratedOutputEndpoint, GeneratedInputEndpoint,
        generatedNodes, generatedBaseNodes, generatedOutputArity, generatedInputArity, ha]

theorem generated_data_endpoints (c : Resolved) (floating : Bool) (w : SourceWire)
    (hw : w ∈ generatedDataWires c) : WireEndpointsExist c floating w := by
  simp only [generatedDataWires, List.mem_flatMap, List.mem_range] at hw
  obtain ⟨stream, hs, phase, hp, hw⟩ := hw
  obtain ⟨hi, ho⟩ := generated_data_nodes c floating stream phase hs hp
  obtain ⟨hpos, hbound⟩ := generated_lane_port_bound c stream phase hs hp
  simp only [dataPortWires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;>
    simp only [WireEndpointsExist, GeneratedOutputEndpoint, GeneratedInputEndpoint,
      generatedOutputArity, generatedInputArity]
  · exact ⟨⟨hi, by decide, by decide⟩,
      ⟨by simp [generatedNodes, generatedBaseNodes], hpos, hbound⟩⟩
  · exact ⟨⟨by simp [generatedNodes, generatedBaseNodes], hpos, hbound⟩,
      ⟨ho, by decide, by decide⟩⟩

/-- Every generated wire has an existing output endpoint and an existing input
endpoint, with positive numbered ports within the corresponding node arities.
No validity or output-correctness hypothesis is needed for this stronger result. -/
theorem generated_wire_endpoints (c : Resolved) (floating : Bool) (w : SourceWire)
    (hw : w ∈ generatedWires c floating) : WireEndpointsExist c floating w := by
  simp only [generatedWires, List.mem_append] at hw
  rcases hw with ((hc | ho) | ha) | hd
  · exact generated_common_endpoints c floating w hc
  · exact generated_output_endpoints c floating w ho
  · cases h : c.asyncMode with
    | false => simp [h] at ha
    | true => exact generated_async_endpoints c floating w h (by simpa [h] using ha)
  · exact generated_data_endpoints c floating w hd

theorem generated_input_wire (c : Resolved) (floating : Bool) (stream phase : Nat)
    (hs : stream < c.streams) (hp : phase < phaseLanes c) :
    ((.inputData stream phase, 1), (.busCreate, phase * c.streams + stream + 1)) ∈
      generatedWires c floating := by
  apply List.mem_append_right
  simp only [generatedDataWires, List.mem_flatMap, List.mem_range,
    dataPortWires, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨stream, hs, phase, hp, Or.inl rfl⟩

theorem generated_data_driver_wire (c : Resolved) (floating : Bool) (stream phase : Nat)
    (hs : stream < c.streams) (hp : phase < phaseLanes c) :
    ((.busExpand, phase * c.streams + stream + 1), (.outputData stream phase, 1)) ∈
      generatedWires c floating := by
  apply List.mem_append_right
  simp only [generatedDataWires, List.mem_flatMap, List.mem_range,
    dataPortWires, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨stream, hs, phase, hp, Or.inr rfl⟩

/-- Every public data, sync, and enabled valid output has a real internal driver.
The public-output predicate is independent of the generated lists, so deleting
nodes or drivers cannot discharge this theorem by an empty quantifier. -/
theorem generated_public_outputs_driven (c : Resolved) (floating : Bool)
    (output : SourceNode) (ho : PublicOutput c output) :
    ConcreteDriver c floating output := by
  cases output <;> simp only [PublicOutput] at ho
  all_goals try contradiction
  case syncOut =>
    cases hf : floating with
    | false =>
      have hw : ((SourceNode.syncDelay, 1), (.syncOut, 1)) ∈ generatedWires c false := by
        simp [generatedWires, generatedOutputWires]
      exact ⟨(.syncDelay, 1), hw, generated_wire_endpoints c false _ hw, trivial⟩
    | true =>
      have hw : ((SourceNode.taps, 1), (.syncOut, 1)) ∈ generatedWires c true := by
        simp [generatedWires, generatedOutputWires]
      exact ⟨(.taps, 1), hw, generated_wire_endpoints c true _ hw, trivial⟩
  case validOut =>
    cases hf : floating with
    | false =>
      have hw : ((SourceNode.validDelay, 1), (.validOut, 1)) ∈ generatedWires c false := by
        simp [generatedWires, generatedAsyncWires, ho]
      exact ⟨(.validDelay, 1), hw, generated_wire_endpoints c false _ hw, trivial⟩
    | true =>
      have hw : ((SourceNode.taps, 3), (.validOut, 1)) ∈ generatedWires c true := by
        simp [generatedWires, generatedAsyncWires, ho]
      exact ⟨(.taps, 3), hw, generated_wire_endpoints c true _ hw, trivial⟩
  case outputData stream phase =>
    have hw := generated_data_driver_wire c floating stream phase ho.1 ho.2
    exact ⟨(.busExpand, phase * c.streams + stream + 1), hw,
      generated_wire_endpoints c floating _ hw, trivial⟩

theorem generated_taps_to_expand_path (c : Resolved) (floating : Bool) :
    BoundaryPath c floating .taps .busExpand := by
  cases floating with
  | false =>
    apply BoundaryPath.join (b := .scale)
    · apply BoundaryPath.wire (source := (.taps, 2)) (target := (.scale, 1))
      simp [generatedWires, generatedOutputWires]
    · apply BoundaryPath.join (b := .convert)
      · apply BoundaryPath.wire (source := (.scale, 1)) (target := (.convert, 1))
        simp [generatedWires, generatedOutputWires]
      · apply BoundaryPath.wire (source := (.convert, 1)) (target := (.busExpand, 1))
        simp [generatedWires, generatedOutputWires]
  | true =>
    apply BoundaryPath.wire (source := (.taps, 2)) (target := (.busExpand, 1))
    simp [generatedWires, generatedOutputWires]

/-- The proof follows input → packer → coefficient data pipeline → taps →
fixed scaling/conversion or floating bypass → expander → public output. -/
theorem generated_data_path (c : Resolved) (floating : Bool) (stream phase : Nat)
    (hs : stream < c.streams) (hp : phase < phaseLanes c) :
    BoundaryPath c floating (.inputData stream phase) (.outputData stream phase) := by
  apply BoundaryPath.join (b := .busCreate)
  · exact BoundaryPath.wire (generated_input_wire c floating stream phase hs hp)
  · apply BoundaryPath.join (b := .coefficients)
    · apply BoundaryPath.wire (source := (.busCreate, 1)) (target := (.coefficients, 2))
      simp [generatedWires, generatedCommonWires]
    · apply BoundaryPath.join (b := .taps)
      · apply BoundaryPath.wire (source := (.coefficients, 2)) (target := (.taps, 2))
        simp [generatedWires, generatedCommonWires]
      · apply BoundaryPath.join (b := .busExpand)
        · exact generated_taps_to_expand_path c floating
        · exact BoundaryPath.wire (generated_data_driver_wire c floating stream phase hs hp)

theorem generated_sync_path (c : Resolved) (floating : Bool) :
    BoundaryPath c floating .sync .syncOut := by
  apply BoundaryPath.join (b := .coefficients)
  · apply BoundaryPath.wire (source := (.sync, 1)) (target := (.coefficients, 1))
    simp [generatedWires, generatedCommonWires]
  · apply BoundaryPath.join (b := .taps)
    · apply BoundaryPath.wire (source := (.coefficients, 1)) (target := (.taps, 1))
      simp [generatedWires, generatedCommonWires]
    · cases floating with
      | false =>
        apply BoundaryPath.join (b := .syncDelay)
        · apply BoundaryPath.wire (source := (.taps, 1)) (target := (.syncDelay, 1))
          simp [generatedWires, generatedOutputWires]
        · apply BoundaryPath.wire (source := (.syncDelay, 1)) (target := (.syncOut, 1))
          simp [generatedWires, generatedOutputWires]
      | true =>
        apply BoundaryPath.wire (source := (.taps, 1)) (target := (.syncOut, 1))
        simp [generatedWires, generatedOutputWires]

theorem generated_async_path (c : Resolved) (floating : Bool) (ha : c.asyncMode = true) :
    BoundaryPath c floating .enable .validOut := by
  apply BoundaryPath.join (b := .coefficients)
  · apply BoundaryPath.wire (source := (.enable, 1)) (target := (.coefficients, 3))
    simp [generatedWires, generatedAsyncWires, ha]
  · apply BoundaryPath.join (b := .taps)
    · apply BoundaryPath.wire (source := (.coefficients, 4)) (target := (.taps, 4))
      simp [generatedWires, generatedAsyncWires, ha]
    · cases floating with
      | false =>
        apply BoundaryPath.join (b := .validDelay)
        · apply BoundaryPath.wire (source := (.taps, 3)) (target := (.validDelay, 1))
          simp [generatedWires, generatedAsyncWires, ha]
        · apply BoundaryPath.wire (source := (.validDelay, 1)) (target := (.validOut, 1))
          simp [generatedWires, generatedAsyncWires, ha]
      | true =>
        apply BoundaryPath.wire (source := (.taps, 3)) (target := (.validOut, 1))
        simp [generatedWires, generatedAsyncWires, ha]

theorem generated_coefficient_path (c : Resolved) (floating : Bool) :
    BoundaryPath c floating .coefficients .coefficientMunge ∧
    BoundaryPath c floating .coefficientMunge .taps := by
  constructor
  · apply BoundaryPath.wire (source := (.coefficients, 3)) (target := (.coefficientMunge, 1))
    simp [generatedWires, generatedCommonWires]
  · apply BoundaryPath.wire (source := (.coefficientMunge, 1)) (target := (.taps, 3))
    simp [generatedWires, generatedCommonWires]

theorem generated_graph_nonempty (c : Resolved) (floating : Bool) :
    generatedNodes c floating ≠ [] ∧ generatedWires c floating ≠ [] ∧
    PublicOutput c .syncOut ∧ ConcreteDriver c floating .syncOut := by
  have hn : SourceNode.syncOut ∈ generatedNodes c floating := by
    simp [generatedNodes, generatedBaseNodes]
  have hw : ((SourceNode.sync, 1), (.coefficients, 1)) ∈ generatedWires c floating := by
    simp [generatedWires, generatedCommonWires]
  exact ⟨fun h => by simp [h] at hn, fun h => by simp [h] at hw, trivial,
    generated_public_outputs_driven c floating .syncOut trivial⟩

/-- Universal Gate G1 wrapper certificate. It holds for every resolved shape,
and therefore for every legal source configuration in either arithmetic mode. -/
theorem structural_complete_contract (c : Resolved) (floating : Bool) :
    (∀ w ∈ generatedWires c floating, WireEndpointsExist c floating w) ∧
    (∀ output, PublicOutput c output → ConcreteDriver c floating output) ∧
    (∀ stream phase, stream < c.streams → phase < phaseLanes c →
      BoundaryPath c floating (.inputData stream phase) (.outputData stream phase)) ∧
    BoundaryPath c floating .sync .syncOut ∧
    (c.asyncMode = true → BoundaryPath c floating .enable .validOut) ∧
    (BoundaryPath c floating .coefficients .coefficientMunge ∧
      BoundaryPath c floating .coefficientMunge .taps) ∧
    (generatedNodes c floating ≠ [] ∧ generatedWires c floating ≠ [] ∧
      PublicOutput c .syncOut ∧ ConcreteDriver c floating .syncOut) :=
  ⟨generated_wire_endpoints c floating, generated_public_outputs_driven c floating,
   generated_data_path c floating, generated_sync_path c floating,
   generated_async_path c floating, generated_coefficient_path c floating,
   generated_graph_nonempty c floating⟩

end Casper.PfbFirGeneric

namespace Casper.PfbFirGeneric
namespace Simulink
open Casper.Simulink

open PfbFirCoeffGen.Simulink in
/-- Bind the native coefficient interface to the full ROM interpreter. -/
instance : Readout PfbFirCoeffGen.ResetPolicy where
  run policy c ty rom initial x t :=
    let y := PfbFirCoeffGen.run policy c rom initial (data c ty x) (pulses x) (enabled c ty x) t
    ⟨y.data, y.coefficients, y.valid, y.sync, rfl, rfl, rfl⟩

open PfbFirCoeffGen.Simulink in
/-- All coefficient-generator pins agree with the independent ROM history. -/
theorem coefficient_spec (policy : ResetPolicy) (c : PfbFirCoeffGen.Config) (ty : HW.Ty)
    (rom : PfbFirCoeffGen.ROM c) (initial : BitVec ty.w) :
    Spec (block policy c ty rom initial) (fun x t =>
      let y := PfbFirCoeffGen.specification policy c rom initial
        (data c ty x) (pulses x) (enabled c ty x) t
      frame c ty y.data y.coefficients y.valid y.sync) :=
  fun x => funext fun t => congrArg
    (fun y : PfbFirCoeffGen.Output c (BitVec ty.w) => frame c ty y.data y.coefficients y.valid y.sync)
    (PfbFirCoeffGen.run_contract policy c rom initial (data c ty x) (pulses x) (enabled c ty x) t)

def control (c : Resolved) : Ports := bus (Fin c.asyncMode.toNat) flagTy

def inputs (c : Resolved) : Ports :=
  join (bus (Grid c.streams (phaseLanes c)) (packed (inputPortWidth c))) (control c)

def resultTy (c : Resolved) : HW.Ty :=
  let r := fixedOutputRequests c
  { w := r.expandedWidth, bp := r.expandedPoint, arith := if r.expandedSigned then .signed else .unsigned }

def outputs (c : Resolved) : Ports :=
  join (bus (Grid c.streams (phaseLanes c)) (resultTy c)) (control c)

def encode (c : Resolved) (x : Stream (inputs c)) : History := fun t =>
  let data := gridAt (m := c.streams) (n := phaseLanes c) (w := inputPortWidth c)
    ⟨fun i => (x t).data (.inl i), (x t).sync⟩
  ⟨data, (x t).sync,
   if h : 0 < c.asyncMode.toNat then ((x t).data (.inr ⟨0, h⟩)).getLsbD 0 else true⟩

def decode (c : Resolved) (y : Output) : PortFrame (outputs c) :=
  ⟨Casper.Simulink.sumCase (fun i => BitVec.ofNat (outputPortWidth c)
      (((y.data.getD [])[publicPort c i.1 i.2]?).getD 0))
    (fun _ => BitVec.ofBool (y.valid.getD false)), y.syncOut.getD false⟩

def block (policy : ResetPolicy) (c : Resolved) (coefficients : Coefficients) :
    SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => decode c (execute policy c coefficients (encode c x) t)⟩

theorem spec (policy : ResetPolicy) (c : Resolved) (coefficients : Coefficients) (hv : c.Valid)
    (hfold : c.coefficientFolded = (bindCoefficientFolding c coefficients).coefficientFolded) :
    Spec (block policy c coefficients)
      (fun x t => decode c (specification policy c coefficients (encode c x) t)) :=
  fun x => funext fun t => congrArg (decode c)
    (complete_contract policy c coefficients (encode c x) t hv hfold).1

end Simulink
end Casper.PfbFirGeneric
