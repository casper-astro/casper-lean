import CasperLean.Blocks.DdsResolved
import CasperLean.Blocks.DdsNumerics

/-!
# DDS lane interleaving, original-frequency phase and reduced constant phase

The phase is independently indexed by `lane + reset-age * num_lo`. It is
connected to the executed modular counter, including the child's four-fold
low-width rescaling. For the constant branch (`CASPER-063` fix), the iterative
overflow-free reduced `phaseAccum` is proved to stay in `[0, 2*pi)` and to
produce exact trigonometric and quantized reference equality with the unreduced
phase `2*pi*freq*lane/freq_div`.
-/

namespace Casper.Dds

def eventIndex (lanes lane clock : Nat) : Nat := lane + clock * lanes

def phaseNumerator (p : Request) (reset : Reset) (lane t : Nat) : Int :=
  ((lane : Int) + (Casper.Blocks.LoOscFamily.age reset t : Int) * p.numLo) * p.freq

def originalPhase (p : Request) (reset : Reset) (lane t : Nat) : Int :=
  floorMod (phaseNumerator p reset lane t) p.freqDiv

def phaseScale (p : Request) : Int := if (widthGuess p : Int) < 3 then 4 else 1

theorem residue_affine (a b n d : Int) :
    (a % d + n * (b % d)) % d = (a + n * b) % d := by
  simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]

/-- A zero parent step makes the original-frequency phase constant for every
lane and reset history, without requiring a power-of-two denominator or any
word-width and latency assumptions. -/
theorem constant_original_phase (p : Request) (hd : 0 < p.freqDiv)
    (hs : counterStep p = 0) (reset : Reset) (lane t : Nat) :
    originalPhase p reset lane t = counterStart p lane := by
  have hd' : 0 ≤ p.freqDiv := le_of_lt hd
  have hs' : (p.numLo * p.freq) % p.freqDiv = 0 := by
    simpa only [counterStep,
      floorMod_nonnegative_divisor (p.numLo * p.freq) p.freqDiv hd'] using hs
  have hp : phaseNumerator p reset lane t =
      (lane : Int) * p.freq +
        (Casper.Blocks.LoOscFamily.age reset t : Int) * (p.numLo * p.freq) := by
    unfold phaseNumerator
    ring
  calc
    originalPhase p reset lane t =
        ((lane : Int) * p.freq +
          (Casper.Blocks.LoOscFamily.age reset t : Int) * (p.numLo * p.freq)) %
          p.freqDiv := by
      rw [originalPhase, floorMod_nonnegative_divisor _ _ hd', hp]
    _ = ((lane : Int) * p.freq) % p.freqDiv := by
      simpa only [hs', mul_zero, add_zero, Int.emod_emod] using
        (residue_affine ((lane : Int) * p.freq) (p.numLo * p.freq)
          (Casper.Blocks.LoOscFamily.age reset t : Int) p.freqDiv).symm
    _ = counterStart p lane :=
      (floorMod_nonnegative_divisor ((lane : Int) * p.freq) p.freqDiv hd').symm

theorem denominator_eq_modulus (p : Request) (h : OscillatorDomain p) :
    Casper.Blocks.LoOscFamily.modulus (widthGuess p) = p.freqDiv := by
  exact h.1.2.symm

theorem original_phase_counter (p : Request) (h : OscillatorDomain p)
    (reset : Reset) (lane t : Nat) :
    Casper.Blocks.LoOscFamily.counter (widthGuess p) (counterStart p lane)
      (counterStep p) reset t = originalPhase p reset lane t := by
  have hd : 0 ≤ p.freqDiv := le_of_lt h.1.1
  rw [Casper.Blocks.LoOscFamily.counter_eq_phaseSpec]
  unfold Casper.Blocks.LoOscFamily.phaseSpec
  rw [denominator_eq_modulus p h]
  simp only [counterStart, counterStep, originalPhase, floorMod_nonnegative_divisor _ _ hd]
  rw [residue_affine]
  congr 1
  unfold phaseNumerator
  ring

theorem effective_counter_phase (p : Request) (h : OscillatorDomain p)
    (reset : Reset) (lane t : Nat) :
    Casper.Blocks.LoOscFamily.counter (oscillatorParams p h).width
      ((oscillatorParams p h).start lane) (oscillatorParams p h).step reset t =
      phaseScale p * originalPhase p reset lane t := by
  have fields := oscillator_resolved_fields p h lane
  rw [fields.2.2.2.1, fields.2.2.2.2.1, fields.2.2.2.2.2]
  by_cases hl : (widthGuess p : Int) < 3
  · simp only [hl, ite_true, phaseScale]
    rw [Casper.Blocks.LoOscFamily.counter_widen_two, original_phase_counter p h]
  · simp only [hl, ite_false, phaseScale, one_mul]
    exact original_phase_counter p h reset lane t

theorem original_phase_range (p : Request) (h : OscillatorDomain p)
    (reset : Reset) (lane t : Nat) :
    0 ≤ originalPhase p reset lane t ∧ originalPhase p reset lane t < p.freqDiv := by
  rw [← original_phase_counter p h]
  rw [← denominator_eq_modulus p h]
  exact Casper.Blocks.LoOscFamily.counter_range _ _ _ _ _

/-- Independent physical ROM address, including the low-width scale factor. -/
theorem effective_address_phase (p : Request) (h : OscillatorDomain p)
    (reset : Reset) (lane t : Nat) :
    (Casper.Blocks.LoOscFamily.specAddress (oscillatorParams p h).width
      ((oscillatorParams p h).start lane) (oscillatorParams p h).step reset t).val =
      (phaseScale p * originalPhase p reset lane t).toNat := by
  rw [Casper.Blocks.LoOscFamily.specAddress_val]
  rw [← Casper.Blocks.LoOscFamily.counter_eq_phaseSpec,
    effective_counter_phase p h]

theorem no_reset_phase (p : Request) (_h : OscillatorDomain p) (lane t : Nat) :
    originalPhase p (fun _ => false) lane t =
      floorMod (((lane : Int) + (t : Int) * p.numLo) * p.freq) p.freqDiv := by
  simp [originalPhase, phaseNumerator, Casper.Blocks.LoOscFamily.age_never_reset]

theorem reset_phase (p : Request) (reset : Reset) (lane t : Nat) (hr : reset t = true) :
    originalPhase p reset lane (t + 1) = counterStart p lane := by
  simp [originalPhase, phaseNumerator, counterStart,
    Casper.Blocks.LoOscFamily.age_reset reset t hr]

theorem eventIndex_lane (lanes lane clock : Nat) (h : lane < lanes) :
    eventIndex lanes lane clock % lanes = lane := by
  simp [eventIndex, Nat.add_mod, Nat.mod_eq_of_lt h]

theorem eventIndex_clock (lanes lane clock : Nat) (h : lane < lanes) :
    eventIndex lanes lane clock / lanes = clock := by
  have hp : 0 < lanes := by omega
  simp only [eventIndex]
  rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h, Nat.zero_add]

/-- Equal payloads cannot hide a swapped lane or a duplicated request. -/
theorem eventIndex_injective (lanes i j n m : Nat) (hi : i < lanes) (hj : j < lanes) :
    eventIndex lanes i n = eventIndex lanes j m ↔ i = j ∧ n = m := by
  constructor
  · intro he
    have hmod := congrArg (fun x => x % lanes) he
    have hdiv := congrArg (fun x => x / lanes) he
    rw [eventIndex_lane _ _ _ hi, eventIndex_lane _ _ _ hj] at hmod
    rw [eventIndex_clock _ _ _ hi, eventIndex_clock _ _ _ hj] at hdiv
    exact ⟨hmod, hdiv⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem eventIndex_complete (lanes sample : Nat) (hl : 0 < lanes) :
    sample % lanes < lanes ∧
      eventIndex lanes (sample % lanes) (sample / lanes) = sample := by
  refine ⟨Nat.mod_lt _ hl, ?_⟩
  simpa [eventIndex, Nat.mul_comm] using Nat.mod_add_div sample lanes

theorem phase_event_identity (p : Request) (h : 0 < p.numLo) (lane t : Nat) :
    phaseNumerator p (fun _ => false) lane t =
      (eventIndex (laneCount p) lane t : Int) * p.freq := by
  have hp := (positive_lane_count p h).2
  simp [phaseNumerator, Casper.Blocks.LoOscFamily.age_never_reset, eventIndex, hp]

/-- Exact waveform word at the original DDS frequency and reset-age event,
with internally constructed finite reference tables and explicit policies. -/
theorem raw_oscillator_reference_delivery (p : Request) (h : OscillatorDomain p)
    (rounding : Casper.Blocks.SincosFamily.Rounding)
    (overflow : Casper.Blocks.SincosFamily.Overflow) (reset : Reset)
    (port : Port) (request : Nat) (hl : port.lane < laneCount p) :
    outputAt (oscillatorCircuit (oscillatorParams p h)
      (referenceOscImages (oscillatorParams p h) rounding overflow)) (portInputs reset)
      port (request + p.latency.toNat) =
      some (.oscillator port.lane
        ⟨.data (Casper.Blocks.LoOscFamily.word (oscChild (oscillatorParams p h) port.lane)
          (Casper.Blocks.SincosFamily.referenceWord
            (Casper.Blocks.LoOscFamily.referenceExpression
              (oscChild (oscillatorParams p h) port.lane) port.waveform)
            p.nBits.toNat (p.nBits - 1) rounding overflow
            (phaseScale p * originalPhase p reset port.lane request).toNat).val),
          some request⟩) := by
  have hb : (p.nBits.toNat : Int) = p.nBits := by have hp := h.2.1; omega
  have result := oscillator_reference_delivery (oscillatorParams p h) rounding overflow
    reset port request hl
  rw [effective_address_phase p h] at result
  simpa [oscillatorParams, Casper.Blocks.LoOscFamily.resolvedConfig, oscillatorRaw, hb]
    using result

noncomputable def constantPhase (p : Request) (lane : Nat) : Real :=
  2 * Real.pi * (p.freq : Real) * (lane : Real) / (p.freqDiv : Real)

/-- Exact mathematical phase corresponding to `2*pi*(double(phase_index)/double(freq_div))`
in `dds_init.m` line 91 (`CASPER-063` fix), using the iterative modular accumulator. -/
noncomputable def constantReducedPhase (p : Request) (lane : Nat) : Real :=
  2 * Real.pi * ((phaseAccum p lane : Int) : Real) / (p.freqDiv : Real)

theorem constant_reduced_phase_range (p : Request) (hd : 0 < p.freqDiv) (lane : Nat) :
    0 ≤ constantReducedPhase p lane ∧ constantReducedPhase p lane < 2 * Real.pi := by
  have hacc := phaseAccum_eq_counterStart p hd lane
  have hd0 : 0 ≤ p.freqDiv := le_of_lt hd
  have hmod : 0 ≤ counterStart p lane ∧ counterStart p lane < p.freqDiv := by
    rw [counterStart, floorMod_nonnegative_divisor _ _ hd0]
    exact ⟨Int.emod_nonneg _ (ne_of_gt hd), Int.emod_lt_of_pos _ hd⟩
  have hpi : (0 : Real) < 2 * Real.pi := by positivity
  have hdr : (0 : Real) < (p.freqDiv : Real) := by exact_mod_cast hd
  have hlo : (0 : Real) ≤ (phaseAccum p lane : Real) := by
    rw [hacc]; exact_mod_cast hmod.1
  have hhi : (phaseAccum p lane : Real) < (p.freqDiv : Real) := by
    rw [hacc]; exact_mod_cast hmod.2
  unfold constantReducedPhase
  constructor
  · exact div_nonneg (mul_nonneg (le_of_lt hpi) hlo) (le_of_lt hdr)
  · rw [div_lt_iff₀ hdr]
    exact mul_lt_mul_of_pos_left hhi hpi

/-- Reducing `lane * freq` modulo `freq_div` via `phaseAccum` preserves exact
sine and cosine values for every lane and positive divisor (`CASPER-063` fix). -/
theorem constant_reduced_phase_trig_eq (p : Request) (hd : 0 < p.freqDiv) (lane : Nat) :
    Real.sin (constantReducedPhase p lane) = Real.sin (constantPhase p lane) ∧
    Real.cos (constantReducedPhase p lane) = Real.cos (constantPhase p lane) := by
  have hacc := phaseAccum_eq_counterStart p hd lane
  have hd0 : 0 ≤ p.freqDiv := le_of_lt hd
  have hdr : (p.freqDiv : Real) ≠ 0 := by exact_mod_cast ne_of_gt hd
  set q : Int := ((lane : Int) * p.freq) / p.freqDiv
  have hdiv : ((lane : Int) * p.freq) = p.freqDiv * q + phaseAccum p lane := by
    rw [hacc, counterStart, floorMod_nonnegative_divisor _ _ hd0]
    linarith [Int.emod_add_mul_ediv ((lane : Int) * p.freq) p.freqDiv]
  have hdivR : ((lane : Real) * (p.freq : Real)) =
      (p.freqDiv : Real) * (q : Real) + (phaseAccum p lane : Real) := by
    exact_mod_cast hdiv
  have hshift : constantPhase p lane = constantReducedPhase p lane + (q : Real) * (2 * Real.pi) := by
    unfold constantPhase constantReducedPhase
    have hnum : 2 * Real.pi * (p.freq : Real) * (lane : Real) =
        2 * Real.pi * ((lane : Real) * (p.freq : Real)) := by ring
    rw [hnum, hdivR]
    field_simp [hdr]
    ring
  rw [hshift, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  exact ⟨rfl, rfl⟩

/-- Exact reference coefficient equality between reduced and unreduced constant phases. -/
theorem constant_reduced_phase_reference_eq (p : Request) (hd : 0 < p.freqDiv)
    (fractionBits lane : Nat) :
    Casper.LoConst.reference fractionBits (constantReducedPhase p lane) =
      Casper.LoConst.reference fractionBits (constantPhase p lane) := by
  have ht := constant_reduced_phase_trig_eq p hd lane
  simp [Casper.LoConst.reference, ht.1, ht.2]

theorem raw_constant_reference (p : Request) (fractionBits : Nat) (ins : Inputs)
    (lane t : Nat) (hl : lane < laneCount p) (hw : p.nBits = (fractionBits : Int) + 1)
    (_hd : p.freqDiv ≠ 0) :
    outputAt (constantCircuit (constantParams p)
      (referenceConstants fractionBits (constantPhase p))) ins ⟨lane, .sine⟩ t =
      some (.constant lane t (Casper.LoConst.value
        (Casper.LoConst.reference fractionBits (constantPhase p lane)).sin)) ∧
    outputAt (constantCircuit (constantParams p)
      (referenceConstants fractionBits (constantPhase p))) ins ⟨lane, .cosine⟩ t =
      some (.constant lane t (Casper.LoConst.value
        (Casper.LoConst.reference fractionBits (constantPhase p lane)).cos)) := by
  have result := constant_reference_contract (constantParams p) fractionBits
    (constantPhase p) ins lane t hl hw
  exact ⟨result.1, result.2.1⟩

/-- CASPER-063 positive contract: for every valid constant request, the reduced
modular phase `constantReducedPhase` stays in `[0, 2*pi)`, yields identical
signed Q1.n negative-sine/positive-cosine words to the exact unreduced phase,
and formats child metadata with the reduced `%.17g` expression. -/
theorem raw_constant_reduced_reference (p : Request) (hconst : resolve p = .constants)
    (fractionBits : Nat) (ins : Inputs) (lane t : Nat)
    (hl : lane < laneCount p) (hw : p.nBits = (fractionBits : Int) + 1) :
    let ref := referenceConstants fractionBits (constantReducedPhase p)
    0 ≤ constantReducedPhase p lane ∧ constantReducedPhase p lane < 2 * Real.pi ∧
    outputAt (constantCircuit (constantParams p) ref) ins ⟨lane, .sine⟩ t =
      some (.constant lane t (Casper.LoConst.value
        (Casper.LoConst.reference fractionBits (constantPhase p lane)).sin)) ∧
    outputAt (constantCircuit (constantParams p) ref) ins ⟨lane, .cosine⟩ t =
      some (.constant lane t (Casper.LoConst.value
        (Casper.LoConst.reference fractionBits (constantPhase p lane)).cos)) ∧
    (Casper.LoConst.value (ref lane).sin).val =
      Casper.LoConst.referenceCode fractionBits (-Real.sin (constantPhase p lane)) ∧
    (Casper.LoConst.value (ref lane).cos).val =
      Casper.LoConst.referenceCode fractionBits (Real.cos (constantPhase p lane)) ∧
    (constantRequest (constantParams p) lane).phase = phaseExpression p lane := by
  have hb := (constant_branch_iff p).1 ((resolve_constant_iff p).1 hconst)
  have hd : 0 < p.freqDiv := hb.2.2.2.2.1.1
  have hrange := constant_reduced_phase_range p hd lane
  have href := constant_reduced_phase_reference_eq p hd fractionBits lane
  have htrig := constant_reduced_phase_trig_eq p hd lane
  have hc := constant_reference_contract (constantParams p) fractionBits
    (constantReducedPhase p) ins lane t hl hw
  refine ⟨hrange.1, hrange.2, ?_, ?_, ?_, ?_, rfl⟩
  · simpa [href] using hc.1
  · simpa [href] using hc.2.1
  · simpa [referenceConstants, htrig.1] using hc.2.2.2.2.1
  · simpa [referenceConstants, htrig.2] using hc.2.2.2.2.2

/-- Agreement between `docs/src/blockdocs/Dds.rst` and the executable model:
every valid lane outputs negative sine on `sinX` and positive cosine on `cosX`,
constants have zero latency for all `csp_latency`, and oscillators deliver each
request at `request + csp_latency`. -/
theorem manual_agreement (p : Request) (lane : Nat) :
    (resolve p = .constants → ∀ (fractionBits t : Nat) (ins : Inputs),
      lane < laneCount p → p.nBits = (fractionBits : Int) + 1 →
      originOf (outputAt (constantCircuit (constantParams p)
        (referenceConstants fractionBits (constantReducedPhase p))) ins ⟨lane, .sine⟩ t) =
        some (lane, t) ∧
      originOf (outputAt (constantCircuit (constantParams p)
        (referenceConstants fractionBits (constantReducedPhase p))) ins ⟨lane, .cosine⟩ t) =
        some (lane, t) ∧
      (∀ reset, originalPhase p reset lane t = counterStart p lane)) ∧
    (∀ hosc : resolve p = .oscillators,
      let hd := valid_oscillator_domain p hosc
      0 < p.latency ∧
      ∀ (rounding : Casper.Blocks.SincosFamily.Rounding)
        (overflow : Casper.Blocks.SincosFamily.Overflow) (reset : Reset) (request : Nat),
      lane < laneCount p →
      originOf (outputAt (oscillatorCircuit (oscillatorParams p hd)
        (referenceOscImages (oscillatorParams p hd) rounding overflow))
        (portInputs reset) ⟨lane, .sine⟩ (request + p.latency.toNat)) = some (lane, request) ∧
      originOf (outputAt (oscillatorCircuit (oscillatorParams p hd)
        (referenceOscImages (oscillatorParams p hd) rounding overflow))
        (portInputs reset) ⟨lane, .cosine⟩ (request + p.latency.toNat)) = some (lane, request)) := by
  constructor
  · intro hc fractionBits t ins hl hw
    have hb := (constant_branch_iff p).1 ((resolve_constant_iff p).1 hc)
    have hnb : p.nBits ≠ 0 := by omega
    refine ⟨constant_origin _ _ _ ⟨lane, .sine⟩ t hl hnb,
      constant_origin _ _ _ ⟨lane, .cosine⟩ t hl hnb,
      fun reset => constant_original_phase p hb.2.2.2.2.1.1 hb.2.2.2.2.2.2 reset lane t⟩
  · intro hosc
    have hd := valid_oscillator_domain p hosc
    refine ⟨hd.2.2, fun rounding overflow reset request hl => ?_⟩
    have hlat : (oscillatorParams p hd).latency = p.latency.toNat := by
      have hf := (oscillator_resolved_fields p hd lane).2.2.1
      have hpos := hd.2.2
      omega
    constructor
    · rw [← hlat, oscillator_origin _ _ _ ⟨lane, .sine⟩ _ hl]
      simp
    · rw [← hlat, oscillator_origin _ _ _ ⟨lane, .cosine⟩ _ hl]
      simp

end Casper.Dds
