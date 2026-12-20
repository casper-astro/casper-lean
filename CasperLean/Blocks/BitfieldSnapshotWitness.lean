import CasperLean.Blocks.BitfieldSnapshotContract
import CasperLean.Blocks.SnapshotFamilyWitness

/-!
Useful operation and distinguishing witnesses for the regenerated wrapper.
The service history supplies an ordinary software arm pulse at the wrapper's
resolved delay, followed by an input trigger and continuous write service.
Only control-register equivalence is used to lift the accepted child witness;
payloads, metadata and memory remain covered by the independent full contract.
-/
namespace Casper.Blocks.BitfieldSnapshot

/-- Finite-width source data, with the software arm pulse aligned to pipeline fill. -/
def serviceInput (c : CircuitConfig) (delay t : Nat) : Inputs where
  data := (normalized c.raw.primary).widths.map (fun w => chunk w.toNat (t + 7))
  extra := (normalized c.raw.extra).widths.map (fun w => chunk w.toNat (t + 100))
  write := true
  trigger := decide (2 ≤ t)
  control := if t = delay then 1 else 0

theorem service_chunks_fit (ws : List Int) (value : Nat)
    (h : ∀ w ∈ ws, 0 ≤ w) :
    (ws.map (fun w => chunk w.toNat value)).map
      (fun x => Int.ofNat x.width) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons]
    congr 1
    · exact Int.toNat_of_nonneg (h w (by simp))
    · exact ih (fun q hq => h q (by simp [hq]))

theorem service_primary_shape (c : CircuitConfig) (delay t : Nat)
    (h : ∀ w ∈ (normalized c.raw.primary).widths, 0 ≤ w) :
    fieldsFit (normalized c.raw.primary) (serviceInput c delay t).data :=
  service_chunks_fit _ _ h

theorem service_extra_shape (c : CircuitConfig) (delay t : Nat)
    (h : ∀ w ∈ (normalized c.raw.extra).widths, 0 ≤ w) :
    fieldsFit (normalized c.raw.extra) (serviceInput c delay t).extra :=
  service_chunks_fit _ _ h

/-- These are configuration and input-type premises only. The same source mask
and finite word shapes hold throughout the constructed unbounded history. -/
theorem service_typed_from_configuration (c : CircuitConfig) (delay : Nat)
    (hr : sourceResolution c.raw = .resolved (normalized c.raw.primary)
      (if c.raw.snapshot.value then some (normalized c.raw.extra) else none))
    (hp : vendorIssue (normalized c.raw.primary) = none)
    (hd : SnapshotFamily.dimensionIssue (childRaw c.raw) = none)
    (hwp : ∀ w ∈ (normalized c.raw.primary).widths, 0 ≤ w)
    (he : c.raw.snapshot.value = true →
      vendorIssue (normalized c.raw.extra) = none ∧
        ∀ w ∈ (normalized c.raw.extra).widths, 0 ≤ w) :
    SourceTyped c (serviceInput c delay) := by
  refine ⟨normalized c.raw.primary,
    if c.raw.snapshot.value then some (normalized c.raw.extra) else none,
    hr, hp, hd, fun t => service_primary_shape c delay t hwp, ?_⟩
  cases hv : c.raw.snapshot.value with
  | false => simp [hv]
  | true =>
    simp only [hv, Bool.true_eq, ↓reduceIte]
    exact ⟨(he hv).1, fun t => service_extra_shape c delay t (he hv).2⟩

/-- The seven input values that can affect storage write-request production. -/
structure ControlInputs where
  write : Bool
  trigger : Bool
  stop : Bool
  arm : Bool
  circular : Bool
  control : Nat
  triggerOffset : Nat

def controlInputs (i : SnapshotFamily.Inputs) : ControlInputs :=
  ⟨i.write, i.trigger, i.stop, i.arm, i.circular, i.control, i.triggerOffset⟩

/-- Exact backwards closure of storage-write control, including DRAM phase and
pulse production. Data, extra values and status-only registers are absent. -/
def controlRelevant (r : SnapshotFamily.Register) : Prop :=
  r ∈ [.armD1, .armD2, .triggerMode, .validMode, .armed, .go,
    .offsetCount, .offsetCountD1, .offsetParamD1, .offsetEnable,
    .offsetCompare, .offsetGo, .stopModeD1, .stopMode, .stopSeen, .stopCont,
    .count, .active, .writeGate, .initD1, .initD2, .contD1, .wrapPrev,
    .storageWrite, .dramPhase, .dramPulse, .dramPulseD1, .dramWe,
    .offsetWe1, .offsetWe2, .offsetWe3, .offsetWe4, .offsetWe5,
    .offsetStop1, .offsetStop2, .offsetStop3, .offsetStop4, .offsetStop5,
    .offsetInit1, .offsetInit2, .offsetInit3, .offsetInit4, .offsetInit5,
    .offsetCirc1, .offsetCirc2, .offsetCirc3, .offsetCirc4, .offsetCirc5,
    .stopWe1, .stopWe2, .stopGo1, .stopGo2, .stopInit1, .stopInit2]

def ControlRelated (a b : SnapshotFamily.Bank) : Prop :=
  ∀ r, controlRelevant r → a r = b r

/-- The backward closure is proved from the scalar equations, rather than
assumed as a child-correctness or output-production hypothesis. -/
theorem control_next_congr (c : SnapshotFamily.CircuitConfig) (t s : Nat)
    (i j : SnapshotFamily.Inputs) (a b : SnapshotFamily.Bank)
    (hi : controlInputs i = controlInputs j) (hb : ControlRelated a b) :
    ControlRelated (SnapshotFamily.equationNext c t i a)
      (SnapshotFamily.equationNext c s j b) := by
  have hw : i.write = j.write := congrArg ControlInputs.write hi
  have hg : i.trigger = j.trigger := congrArg ControlInputs.trigger hi
  have hs : i.stop = j.stop := congrArg ControlInputs.stop hi
  have ha : i.arm = j.arm := congrArg ControlInputs.arm hi
  have hc : i.circular = j.circular := congrArg ControlInputs.circular hi
  have hp : i.control = j.control := congrArg ControlInputs.control hi
  have hoff : i.triggerOffset = j.triggerOffset :=
    congrArg ControlInputs.triggerOffset hi
  have h_armD1 := hb .armD1 (by simp [controlRelevant])
  have h_armD2 := hb .armD2 (by simp [controlRelevant])
  have h_triggerMode := hb .triggerMode (by simp [controlRelevant])
  have h_validMode := hb .validMode (by simp [controlRelevant])
  have h_armed := hb .armed (by simp [controlRelevant])
  have h_go := hb .go (by simp [controlRelevant])
  have h_offsetCount := hb .offsetCount (by simp [controlRelevant])
  have h_offsetCountD1 := hb .offsetCountD1 (by simp [controlRelevant])
  have h_offsetParamD1 := hb .offsetParamD1 (by simp [controlRelevant])
  have h_offsetEnable := hb .offsetEnable (by simp [controlRelevant])
  have h_offsetCompare := hb .offsetCompare (by simp [controlRelevant])
  have h_offsetGo := hb .offsetGo (by simp [controlRelevant])
  have h_stopModeD1 := hb .stopModeD1 (by simp [controlRelevant])
  have h_stopMode := hb .stopMode (by simp [controlRelevant])
  have h_stopSeen := hb .stopSeen (by simp [controlRelevant])
  have h_stopCont := hb .stopCont (by simp [controlRelevant])
  have h_count := hb .count (by simp [controlRelevant])
  have h_active := hb .active (by simp [controlRelevant])
  have h_writeGate := hb .writeGate (by simp [controlRelevant])
  have h_initD1 := hb .initD1 (by simp [controlRelevant])
  have h_initD2 := hb .initD2 (by simp [controlRelevant])
  have h_contD1 := hb .contD1 (by simp [controlRelevant])
  have h_wrapPrev := hb .wrapPrev (by simp [controlRelevant])
  have h_storageWrite := hb .storageWrite (by simp [controlRelevant])
  have h_dramPhase := hb .dramPhase (by simp [controlRelevant])
  have h_dramPulse := hb .dramPulse (by simp [controlRelevant])
  have h_dramPulseD1 := hb .dramPulseD1 (by simp [controlRelevant])
  have h_dramWe := hb .dramWe (by simp [controlRelevant])
  have h_offsetWe1 := hb .offsetWe1 (by simp [controlRelevant])
  have h_offsetWe2 := hb .offsetWe2 (by simp [controlRelevant])
  have h_offsetWe3 := hb .offsetWe3 (by simp [controlRelevant])
  have h_offsetWe4 := hb .offsetWe4 (by simp [controlRelevant])
  have h_offsetWe5 := hb .offsetWe5 (by simp [controlRelevant])
  have h_offsetStop1 := hb .offsetStop1 (by simp [controlRelevant])
  have h_offsetStop2 := hb .offsetStop2 (by simp [controlRelevant])
  have h_offsetStop3 := hb .offsetStop3 (by simp [controlRelevant])
  have h_offsetStop4 := hb .offsetStop4 (by simp [controlRelevant])
  have h_offsetStop5 := hb .offsetStop5 (by simp [controlRelevant])
  have h_offsetInit1 := hb .offsetInit1 (by simp [controlRelevant])
  have h_offsetInit2 := hb .offsetInit2 (by simp [controlRelevant])
  have h_offsetInit3 := hb .offsetInit3 (by simp [controlRelevant])
  have h_offsetInit4 := hb .offsetInit4 (by simp [controlRelevant])
  have h_offsetInit5 := hb .offsetInit5 (by simp [controlRelevant])
  have h_offsetCirc1 := hb .offsetCirc1 (by simp [controlRelevant])
  have h_offsetCirc2 := hb .offsetCirc2 (by simp [controlRelevant])
  have h_offsetCirc3 := hb .offsetCirc3 (by simp [controlRelevant])
  have h_offsetCirc4 := hb .offsetCirc4 (by simp [controlRelevant])
  have h_offsetCirc5 := hb .offsetCirc5 (by simp [controlRelevant])
  have h_stopWe1 := hb .stopWe1 (by simp [controlRelevant])
  have h_stopWe2 := hb .stopWe2 (by simp [controlRelevant])
  have h_stopGo1 := hb .stopGo1 (by simp [controlRelevant])
  have h_stopGo2 := hb .stopGo2 (by simp [controlRelevant])
  have h_stopInit1 := hb .stopInit1 (by simp [controlRelevant])
  have h_stopInit2 := hb .stopInit2 (by simp [controlRelevant])
  have hb_write : (SnapshotFamily.sourceBasic c t i a).write =
      (SnapshotFamily.sourceBasic c s j b).write := by
    simp [SnapshotFamily.sourceBasic, SnapshotFamily.sourceWrite, hw, h_validMode, h_dramWe]
  have hb_go : (SnapshotFamily.sourceBasic c t i a).go =
      (SnapshotFamily.sourceBasic c s j b).go := by
    simp [SnapshotFamily.sourceBasic, h_go]
  have hb_stop : (SnapshotFamily.sourceBasic c t i a).stop =
      (SnapshotFamily.sourceBasic c s j b).stop := by
    simp [SnapshotFamily.sourceBasic, hs]
  have hb_init : (SnapshotFamily.sourceBasic c t i a).init =
      (SnapshotFamily.sourceBasic c s j b).init := by
    simp [SnapshotFamily.sourceBasic, SnapshotFamily.sourceInit, h_armD1, h_armD2]
  have ho_write : (SnapshotFamily.sourceOffset c t i a).write =
      (SnapshotFamily.sourceOffset c s j b).write := by
    cases ho : c.raw.offset <;>
      simp [SnapshotFamily.sourceOffset, ho, hb_write, h_offsetWe5]
  have ho_go : (SnapshotFamily.sourceOffset c t i a).go =
      (SnapshotFamily.sourceOffset c s j b).go := by
    cases ho : c.raw.offset <;>
      simp [SnapshotFamily.sourceOffset, ho, hb_go, h_offsetGo]
  have ho_stop : (SnapshotFamily.sourceOffset c t i a).stop =
      (SnapshotFamily.sourceOffset c s j b).stop := by
    cases ho : c.raw.offset <;>
      simp [SnapshotFamily.sourceOffset, ho, hb_stop, h_offsetStop5]
  have ho_init : (SnapshotFamily.sourceOffset c t i a).init =
      (SnapshotFamily.sourceOffset c s j b).init := by
    cases ho : c.raw.offset <;>
      simp [SnapshotFamily.sourceOffset, ho, hb_init, h_offsetInit5]
  have hd_write : (SnapshotFamily.sourceAddressInput c t i a).write =
      (SnapshotFamily.sourceAddressInput c s j b).write := by
    cases hcirc : SnapshotFamily.effectiveCircular c.raw <;>
      simp [SnapshotFamily.sourceAddressInput, hcirc, ho_write, h_stopWe2]
  have hd_go : (SnapshotFamily.sourceAddressInput c t i a).go =
      (SnapshotFamily.sourceAddressInput c s j b).go := by
    cases hcirc : SnapshotFamily.effectiveCircular c.raw <;>
      simp [SnapshotFamily.sourceAddressInput, hcirc, ho_go, h_stopGo2]
  have hd_stop : (SnapshotFamily.sourceAddressInput c t i a).stop =
      (SnapshotFamily.sourceAddressInput c s j b).stop := by
    cases hcirc : SnapshotFamily.effectiveCircular c.raw <;>
      simp [SnapshotFamily.sourceAddressInput, hcirc, ho_stop, h_stopCont]
  have hd_init : (SnapshotFamily.sourceAddressInput c t i a).init =
      (SnapshotFamily.sourceAddressInput c s j b).init := by
    cases hcirc : SnapshotFamily.effectiveCircular c.raw <;>
      simp [SnapshotFamily.sourceAddressInput, hcirc, ho_init, h_stopInit2]
  intro r hr
  cases r <;> simp [controlRelevant] at hr
  all_goals
    simp [SnapshotFamily.equationNext, SnapshotFamily.sourceWrite,
      SnapshotFamily.sourceTrigger, SnapshotFamily.sourceInit,
      SnapshotFamily.sourceArm, SnapshotFamily.sourceCirc, SnapshotFamily.sourceStopCirc,
      SnapshotFamily.controlBit, SnapshotFamily.sourceRequest,
      SnapshotFamily.sourceWrap, hw, hg, hs, ha, hc, hp, hoff,
      hb_write, hb_go, hb_stop, hb_init, ho_write, ho_go, ho_stop, ho_init,
      hd_write, hd_go, hd_stop, hd_init,
      h_armD1, h_armD2, h_triggerMode, h_validMode, h_armed, h_go, h_offsetCount, h_offsetCountD1, h_offsetParamD1, h_offsetEnable, h_offsetCompare, h_offsetGo, h_stopModeD1, h_stopMode, h_stopSeen, h_stopCont, h_count, h_active, h_writeGate, h_initD1, h_initD2, h_contD1, h_wrapPrev, h_storageWrite, h_dramPhase, h_dramPulse, h_dramPulseD1, h_dramWe, h_offsetWe1, h_offsetWe2, h_offsetWe3, h_offsetWe4, h_offsetWe5, h_offsetStop1, h_offsetStop2, h_offsetStop3, h_offsetStop4, h_offsetStop5, h_offsetInit1, h_offsetInit2, h_offsetInit3, h_offsetInit4, h_offsetInit5, h_offsetCirc1, h_offsetCirc2, h_offsetCirc3, h_offsetCirc4, h_offsetCirc5, h_stopWe1, h_stopWe2, h_stopGo1, h_stopGo2, h_stopInit1, h_stopInit2]

/-- With no arm, trigger or write service the write-control closure is stable.
Other registers may fill with idle payloads; they are not incorrectly reset. -/
theorem idle_control_fixed (c : SnapshotFamily.CircuitConfig) (t : Nat) :
    ControlRelated
      (SnapshotFamily.equationNext c t ({} : SnapshotFamily.Inputs)
        SnapshotFamily.initialBank) SnapshotFamily.initialBank := by
  intro r hr
  cases r <;> simp [controlRelevant] at hr
  all_goals
    cases hd : SnapshotFamily.isDram c.raw <;>
      cases ho : c.raw.offset <;>
      cases hcc : SnapshotFamily.effectiveCircular c.raw <;>
      simp [SnapshotFamily.equationNext, SnapshotFamily.sourceAddressInput,
      SnapshotFamily.sourceOffset, SnapshotFamily.sourceBasic,
      SnapshotFamily.sourceWrite, SnapshotFamily.sourceTrigger,
      SnapshotFamily.sourceInit, SnapshotFamily.sourceArm,
      SnapshotFamily.sourceCirc, SnapshotFamily.sourceStopCirc, SnapshotFamily.controlBit,
      SnapshotFamily.sourceRequest, SnapshotFamily.sourceWrap,
      SnapshotFamily.initialBank, SnapshotFamily.scalar,
      SnapshotFamily.flag, SnapshotFamily.truth, hd, ho, hcc]

theorem idle_control_next (c : SnapshotFamily.CircuitConfig) (t : Nat)
    (i : SnapshotFamily.Inputs) (b : SnapshotFamily.Bank)
    (hi : controlInputs i = controlInputs ({} : SnapshotFamily.Inputs))
    (hb : ControlRelated b SnapshotFamily.initialBank) :
    ControlRelated (SnapshotFamily.equationNext c t i b)
      SnapshotFamily.initialBank := by
  have h := control_next_congr c t t i {} b SnapshotFamily.initialBank hi hb
  exact fun r hr => (h r hr).trans (idle_control_fixed c t r hr)

theorem service_idle_inputs (c : CircuitConfig) (t : Nat)
    (ht : t < effectiveDelay c.raw) :
    controlInputs (routedInput c (serviceInput c (effectiveDelay c.raw)) t) =
      controlInputs ({} : SnapshotFamily.Inputs) := by
  have hp : delayedPayload c (serviceInput c (effectiveDelay c.raw)) t = zeroPayload :=
    pipeline_startup zeroPayload
      (fun k => packPayload (serviceInput c (effectiveDelay c.raw) k)) _ t ht
  simp [routedInput, route, hp, controlInputs, serviceInput, zeroPayload,
    Nat.ne_of_lt ht]

theorem service_filled_inputs (c : CircuitConfig) (k : Nat) :
    controlInputs (routedInput c (serviceInput c (effectiveDelay c.raw))
      (effectiveDelay c.raw + k)) =
      controlInputs (SnapshotFamily.productiveInput k) := by
  have hp : delayedPayload c (serviceInput c (effectiveDelay c.raw))
      (effectiveDelay c.raw + k) =
      packPayload (serviceInput c (effectiveDelay c.raw) k) := by
    simpa [Nat.add_comm] using
      aligned_payload c (serviceInput c (effectiveDelay c.raw)) k
  simp [routedInput, route, hp, controlInputs, serviceInput, packPayload,
    SnapshotFamily.productiveInput]

theorem service_idle_controls (c : CircuitConfig)
    (t : Nat) (ht : t ≤ effectiveDelay c.raw) :
    ControlRelated
      (SnapshotFamily.equationRun (childConfig c)
        (routedInput c (serviceInput c (effectiveDelay c.raw))) t)
      SnapshotFamily.initialBank := by
  induction t with
  | zero => exact fun _ _ => rfl
  | succ t ih =>
    apply idle_control_next (childConfig c) t _ _
    · exact service_idle_inputs c t (by omega)
    · exact ih (by omega)

/-- A time translation of the productive child's control state, for every delay.
The prefix invariant was proved above; no run-state or output assumption is used. -/
theorem service_control_translation (c : CircuitConfig) (k : Nat) :
    ControlRelated
      (SnapshotFamily.equationRun (childConfig c)
        (routedInput c (serviceInput c (effectiveDelay c.raw)))
        (effectiveDelay c.raw + k))
      (SnapshotFamily.equationRun (childConfig c) SnapshotFamily.productiveInput k) := by
  induction k with
  | zero =>
    intro r hr
    exact service_idle_controls c (effectiveDelay c.raw) (Nat.le_refl _) r hr
  | succ k ih =>
    simpa [SnapshotFamily.equationRun, Nat.add_assoc] using
      control_next_congr (childConfig c) (effectiveDelay c.raw + k) k
        (routedInput c (serviceInput c (effectiveDelay c.raw))
          (effectiveDelay c.raw + k))
        (SnapshotFamily.productiveInput k) _ _ (service_filled_inputs c k) ih

/-- Useful capture for every represented BRAM configuration and every wrapper
delay. Only a positive, 32-bit-representable byte step is required; the history
itself is constructed from input-side arm/trigger/write service. -/
theorem productive_all_delays (c : CircuitConfig)
    (hd : SnapshotFamily.isDram (childRaw c.raw) = false)
    (hstep : 0 < SnapshotFamily.byteStep (childConfig c))
    (hstep32 : SnapshotFamily.byteStep (childConfig c) < 2 ^ 32) :
    let u := serviceInput c (effectiveDelay c.raw)
    let t := effectiveDelay c.raw + 5 +
      5 * SnapshotFamily.boolNat (childRaw c.raw).offset +
      2 * SnapshotFamily.boolNat (SnapshotFamily.effectiveCircular (childRaw c.raw))
    (observation c u t).write = true ∧
    storageOrigins c u t = [some 3] ∧
    (run c u (t + 1)).memory
        ((observation c u t).address % 2 ^ SnapshotFamily.sampleBits (childConfig c)) =
      SnapshotFamily.narrow (SnapshotFamily.dataBits (childConfig c))
        (observation c u t).data := by
  let u := serviceInput c (effectiveDelay c.raw)
  let k := 5 + 5 * SnapshotFamily.boolNat (childRaw c.raw).offset +
    2 * SnapshotFamily.boolNat (SnapshotFamily.effectiveCircular (childRaw c.raw))
  let t := effectiveDelay c.raw + k
  have hp := SnapshotFamily.productive_parameterized (childConfig c) hd hstep hstep32
  have hb := service_control_translation c k
  have hw : (observation c u t).write = true := by
    change SnapshotFamily.truth ((SnapshotFamily.machineRun (childConfig c)
      (routedInput c u) t).bank .storageWrite) = true
    rw [SnapshotFamily.bank_contract]
    rw [hb .storageWrite (by simp [controlRelevant])]
    rw [← SnapshotFamily.bank_contract]
    exact hp.1
  have ht : t = 3 + effectiveDelay c.raw +
      (SnapshotFamily.plan (childRaw c.raw)).delayToStorage := by
    simp [t, k, SnapshotFamily.plan]
    omega
  have hi : storageOrigins c u t = [some 3] := by
    rw [ht]
    exact storage_identity c u 3 hd
  have hm : (run c u (t + 1)).memory
      ((observation c u t).address % 2 ^ SnapshotFamily.sampleBits (childConfig c)) =
      SnapshotFamily.narrow (SnapshotFamily.dataBits (childConfig c))
        (observation c u t).data := by
    exact SnapshotFamily.memory_write_delivery (childConfig c) t (routedInput c u t)
      (run c u t) hd hw
  simpa [t, k, Nat.add_assoc] using And.intro hw (And.intro hi hm)

/-- The standard 32-bit BRAM class has a productive capture for every sample
exponent, every Boolean mode, and every integer wrapper delay. Source and vendor
domain diagnostics are kept separate; no legality of an out-of-range exponent
is asserted by this executable-model witness. -/
theorem productive_boolean_modes (samples delay : Int)
    (o cc v a ec dsp legacy : Bool) :
    let c : CircuitConfig :=
      { raw :=
          { snapshot :=
              { nsamples := samples
                offset := o
                circap := cc
                value := v
                extArm := a
                extCirc := ec
                useDsp48 := dsp }
            delay := delay
            legacy := legacy } }
    (observation c (serviceInput c (effectiveDelay c.raw))
      (effectiveDelay c.raw + 5 +
        5 * SnapshotFamily.boolNat (childRaw c.raw).offset +
        2 * SnapshotFamily.boolNat (SnapshotFamily.effectiveCircular (childRaw c.raw)))).write = true := by
  dsimp only
  exact (productive_all_delays _ (by rfl) (by change 0 < 4; decide)
    (by change 4 < 2 ^ 32; decide)).1

/-- Every supported BRAM word size has a simple, nonempty, source-valid field
layout. Integer sample exponents and delays are retained without coercion. -/
def bramWitnessConfig (samples width delay : Int)
    (o cc v a ec dsp legacy : Bool) : CircuitConfig :=
  { raw :=
      { snapshot :=
          { nsamples := samples
            dataWidth := width
            offset := o
            circap := cc
            value := v
            extArm := a
            extCirc := ec
            useDsp48 := dsp }
        delay := delay
        legacy := legacy
        primary := {names := ["sample"], widths := [width], bps := [0], types := [0]}
        extra := {names := ["sample"], widths := [32], bps := [0], types := [0]} } }

theorem known_width_positive (width : Int)
    (hw : SnapshotFamily.knownDataWidth width = true) : 0 < width := by
  have h : width = 8 ∨ width = 16 ∨ width = 32 ∨ width = 64 ∨ width = 128 := by
    simpa [SnapshotFamily.knownDataWidth, or_assoc] using hw
  rcases h with h | h | h | h | h <;> omega

/-- Legal, useful histories exist for the complete supported-width BRAM class,
including every Boolean mode, every integer delay and every dimension-valid
sample exponent. Both mask checks and child width obligations are discharged. -/
theorem bram_service_source_typed (samples width delay : Int)
    (hw : SnapshotFamily.knownDataWidth width = true)
    (hn : SnapshotFamily.bramLowAddressBits width < samples)
    (hs : samples + SnapshotFamily.widthByteBits width ≤ 30)
    (o cc v a ec dsp legacy : Bool) :
    let c := bramWitnessConfig samples width delay o cc v a ec dsp legacy
    SourceTyped c (serviceInput c (effectiveDelay c.raw)) := by
  let c := bramWitnessConfig samples width delay o cc v a ec dsp legacy
  have hp := singleton_field_witness width 0 (known_width_positive width hw)
  have he := singleton_field_witness 32 0 (by decide)
  have hd : SnapshotFamily.dimensionIssue (childRaw c.raw) = none := by
    simpa [c, bramWitnessConfig, childRaw] using
      SnapshotFamily.bram_parameterized_dimension_witness samples width hw hn hs
        o (cc || (!legacy && ec)) v (!legacy && a) (!legacy && ec) false dsp
  apply service_typed_from_configuration c (effectiveDelay c.raw)
  · simpa [c, bramWitnessConfig, sourceResolution, resolveExtra, checkNamedFields, SnapshotFamily.isDram, normalized, normalize,
      hp.1, he.1] using
      (show (if v then
          Resolution.resolved
            {names := ["sample"], widths := [width], bps := [0], types := [0]}
            (some {names := ["sample"], widths := [32], bps := [0], types := [0]})
        else Resolution.resolved
          {names := ["sample"], widths := [width], bps := [0], types := [0]} none) =
        Resolution.resolved
          {names := ["sample"], widths := [width], bps := [0], types := [0]}
          (if v then some {names := ["sample"], widths := [32], bps := [0], types := [0]}
            else none) from by cases v <;> rfl)
  · simpa [c, bramWitnessConfig, normalized, normalize] using hp.2
  · exact hd
  · simpa [c, bramWitnessConfig, normalized, normalize] using
      (show ∀ w ∈ [width], (0 : Int) ≤ w from by
        intro w h
        have hh : w = width := by simpa using h
        rw [hh]
        have hpos := known_width_positive width hw
        omega)
  · intro _
    constructor
    · simpa [c, bramWitnessConfig, normalized, normalize] using he.2
    · simp [c, bramWitnessConfig, normalized, normalize]

theorem bram_service_byte_step (samples width delay : Int)
    (hw : SnapshotFamily.knownDataWidth width = true)
    (o cc v a ec dsp legacy : Bool) :
    let c := bramWitnessConfig samples width delay o cc v a ec dsp legacy
    0 < SnapshotFamily.byteStep (childConfig c) ∧
      SnapshotFamily.byteStep (childConfig c) < 2 ^ 32 := by
  have h : width = 8 ∨ width = 16 ∨ width = 32 ∨ width = 64 ∨ width = 128 := by
    simpa [SnapshotFamily.knownDataWidth, or_assoc] using hw
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    simp [bramWitnessConfig, childConfig, childRaw, SnapshotFamily.byteStep,
      SnapshotFamily.dimensions, SnapshotFamily.effectiveWidth, SnapshotFamily.isDram]

/-- A single existential packages legality, real write production, distinct
external event identity and actual logical-memory commitment. -/
theorem source_typed_productive_witness (samples width delay : Int)
    (hw : SnapshotFamily.knownDataWidth width = true)
    (hn : SnapshotFamily.bramLowAddressBits width < samples)
    (hs : samples + SnapshotFamily.widthByteBits width ≤ 30)
    (o cc v a ec dsp legacy : Bool) :
    let c := bramWitnessConfig samples width delay o cc v a ec dsp legacy
    ∃ u : Nat → Inputs, SourceTyped c u ∧ ∃ t : Nat,
      (observation c u t).write = true ∧ storageOrigins c u t = [some 3] ∧
      (run c u (t + 1)).memory
          ((observation c u t).address % 2 ^ SnapshotFamily.sampleBits (childConfig c)) =
        SnapshotFamily.narrow (SnapshotFamily.dataBits (childConfig c))
          (observation c u t).data := by
  let c := bramWitnessConfig samples width delay o cc v a ec dsp legacy
  have hb := bram_service_byte_step samples width delay hw o cc v a ec dsp legacy
  refine ⟨serviceInput c (effectiveDelay c.raw),
    bram_service_source_typed samples width delay hw hn hs o cc v a ec dsp legacy,
    effectiveDelay c.raw + 5 +
      5 * SnapshotFamily.boolNat (childRaw c.raw).offset +
      2 * SnapshotFamily.boolNat (SnapshotFamily.effectiveCircular (childRaw c.raw)), ?_⟩
  exact productive_all_delays c (by rfl) hb.1 hb.2

/-- DRAM mode produces a modeled internal command after an input-only service
history for every delay. The missing pinned external child, its ready input,
and external delivery are not asserted by this theorem. -/
theorem dram_productive_all_delays (c : CircuitConfig)
    (hd : SnapshotFamily.isDram (childRaw c.raw) = true) :
    (observation c (serviceInput c (effectiveDelay c.raw))
      (effectiveDelay c.raw + 9 +
        5 * SnapshotFamily.boolNat (childRaw c.raw).offset +
        2 * SnapshotFamily.boolNat (SnapshotFamily.effectiveCircular (childRaw c.raw)))).write = true := by
  let k := 9 + 5 * SnapshotFamily.boolNat (childRaw c.raw).offset +
    2 * SnapshotFamily.boolNat (SnapshotFamily.effectiveCircular (childRaw c.raw))
  have hp := SnapshotFamily.dram_productive_parameterized (childConfig c) hd
  have hb := service_control_translation c k
  have h : (observation c (serviceInput c (effectiveDelay c.raw))
      (effectiveDelay c.raw + k)).write = true := by
    change SnapshotFamily.truth ((SnapshotFamily.machineRun (childConfig c)
      (routedInput c (serviceInput c (effectiveDelay c.raw)))
      (effectiveDelay c.raw + k)).bank .storageWrite) = true
    rw [SnapshotFamily.bank_contract]
    rw [hb .storageWrite (by simp [controlRelevant])]
    rw [← SnapshotFamily.bank_contract]
    exact hp.1
  simpa [k, Nat.add_assoc] using h

/-- A source-valid DRAM wrapper uses the callback's 64-bit primary width.
The accepted child independently resolves its DRAM transport width. DIMM and
clock values are passed through unchanged and do not affect model legality. -/
def dramWitnessConfig (samples dimm clock delay : Int)
    (o cc v a ec dsp legacy : Bool) : CircuitConfig :=
  { raw :=
      { snapshot :=
          { storage := "dram"
            nsamples := samples
            dataWidth := 64
            dramDimm := dimm
            dramClock := clock
            offset := o
            circap := cc
            value := v
            extArm := a
            extCirc := ec
            useDsp48 := dsp }
        delay := delay
        legacy := legacy
        primary := {names := ["sample"], widths := [64], bps := [0], types := [0]}
        extra := {names := ["sample"], widths := [32], bps := [0], types := [0]} } }

/-- Every DRAM wrapper is rejected before parsing fields, even for valid geometry. -/
theorem dram_service_rejected (samples dimm clock delay : Int)
    (o cc v a ec dsp legacy : Bool) :
    let c := dramWitnessConfig samples dimm clock delay o cc v a ec dsp legacy
    sourceResolution c.raw = .dramUnsupported := rfl

/-- Public source-typed histories cannot inhabit the rejected DRAM configuration. -/
theorem dram_no_source_typed_history (c : CircuitConfig)
    (hd : SnapshotFamily.isDram c.raw.snapshot = true) (u : Nat → Inputs) :
    ¬ SourceTyped c u := by
  intro h
  have hn := source_typed_excludes_dram c u h
  rw [hd] at hn
  cases hn

/-- Both full 64-bit fields survive latent pair packing into 72-bit slots. -/
theorem latent_dram_packing_lossless (hi lo : Nat) (hh : hi < 2^64) (hl : lo < 2^64) :
    (SnapshotFamily.narrow 144 ⟨hi*2^72+lo,[]⟩).bits = hi*2^72+lo ∧
    (SnapshotFamily.narrow 144 ⟨hi*2^72+lo,[]⟩).bits / 2^72 = hi ∧
    (SnapshotFamily.narrow 144 ⟨hi*2^72+lo,[]⟩).bits % 2^64 = lo :=
  SnapshotFamily.dram_packing_preserves_full_samples hi lo hh hl

/-- A signed 16-bit field is packed by its raw two's-complement code.
The following Boolean remains the least significant bit; no numeric rescale occurs. -/
theorem signed_raw_order_witness :
    pack [chunk 16 65535, chunk 1 1] = 131071 ∧
    pack [chunk 16 65535, chunk 1 0] = 131070 ∧
    pack [chunk 1 1, chunk 16 0] = 65536 := by decide

theorem extra_packing_order_witness :
    pack [chunk 30 3, chunk 2 2] = 14 ∧
    pack [chunk 2 2, chunk 30 3] = 2147483651 := by decide

theorem startup_and_delivery_witness :
    pipeline 0 (fun t => t + 1) 2 0 = 0 ∧
    pipeline 0 (fun t => t + 1) 2 1 = 0 ∧
    pipeline 0 (fun t => t + 1) 2 2 = 1 ∧
    pipeline 0 (fun t => t + 1) 2 3 = 2 := by decide

theorem nonpositive_delay_observes_current (c : CircuitConfig) (u : Nat → Inputs)
    (t : Nat) (h : c.raw.delay ≤ 0) :
    delayedPayload c u t = packPayload (u t) := by
  simp [delayedPayload, negative_delay_bypasses c.raw h, pipeline]

/-- A concrete current-arm/delayed-trigger distinction, with one simultaneous
external arm and an unfilled two-clock data pipeline. -/
theorem arm_is_not_delayed_witness :
    let c : CircuitConfig :=
      {raw := {snapshot := {extArm := true, extCirc := true}, delay := 2}}
    let u : Nat → Inputs := fun _ =>
      {data := [chunk 8 9], write := true, trigger := true, arm := true, circular := true}
    (routedInput c u 0).arm = true ∧
    (routedInput c u 0).circular = true ∧
    (routedInput c u 0).trigger = false ∧
    (routedInput c u 0).write = false ∧
    (routedInput c u 2).trigger = true := by decide

/-- The stored extra Convert cannot be substituted for regeneration: its one
additional clock is observable on an impulse without any numeric ambiguity. -/
theorem stored_extra_cast_counterexample :
    let impulse : Nat → Nat := fun t => if t = 0 then 1 else 0
    pipeline 0 impulse (2 + regeneratedExtraCastLatency) 2 = 1 ∧
    pipeline 0 impulse (2 + storedExtraCastLatency) 2 = 0 := by decide


/-- The master drives each of the five slave arm pins directly. The local
software arm bit is clear. Payloads, delays and bank widths may differ. -/
theorem multi_bank_zero_skew_slave_arming (master : CircuitConfig) (u : Nat → Inputs)
    (slave : Fin 5 → CircuitConfig) (v : Fin 5 → Nat → Inputs)
    (ext : ∀ i, (childRaw (slave i).raw).extArm = true)
    (quiet : ∀ i t, SnapshotFamily.controlBit (inputSpec (slave i) (v i) t) 0 = 0)
    (wire : ∀ i t, (v i t).arm = armOut master u t) (i : Fin 5) (t : Nat) :
    armOut (slave i) (v i) t = armOut master u t ∧
    SnapshotFamily.sourceInit (run (slave i) (v i) t).bank =
      SnapshotFamily.sourceInit (run master u t).bank := by
  have h : ∀ k, armOut (slave i) (v i) k = armOut master u k := by
    intro k
    rw [armOut_contract, SnapshotFamily.sourceArm, quiet]
    simp [childConfig, inputSpec, ext, wire]
  refine ⟨h t, ?_⟩
  have d1 (j : CircuitConfig) (x : Nat → Inputs) (k : Nat) :
      (run j x (k+1)).bank .armD1 = SnapshotFamily.flag (armOut j x k) := by
    rw [(full_contract j x).1, armOut_contract]; rfl
  have d2 (j : CircuitConfig) (x : Nat → Inputs) (k : Nat) :
      (run j x (k+1)).bank .armD2 = (run j x k).bank .armD1 := by
    rw [(full_contract j x).1, (full_contract j x).1]; rfl
  cases t with
  | zero => rfl
  | succ k =>
    unfold SnapshotFamily.sourceInit
    rw [d2, d2, d1, d1, h]
    cases k with
    | zero => rfl
    | succ k => rw [d1, d1, h]

end Casper.Blocks.BitfieldSnapshot
