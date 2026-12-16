import CasperLean.Blocks.MixerContract
import CasperLean.Blocks.DdsArithmetic

/-!
# Mixer phase, alignment shift invariance, coefficient numerics, and reference policies

The exact resolved-word contract covers every finite ROM image and Constant
descriptor. These theorems connect executed coefficients to the original
frequency, prove `CASPER-275` `bram_latency` shift invariance (generalizing
`testMixerLookupLatency` in `test_oscillator_masks.m` to all valid oscillator
configurations and all `bram_latency ≥ 1`), and compose `CASPER-063` reduced
modular constant phases (`[0, 2*pi)`, `%.17g` metadata).
-/

namespace Casper.Mixer

open Casper.HW

def coefficientOrigin (c : Resolved) (ins : Inputs) (lane : Nat)
    (w : Waveform) (t : Nat) : Option (Nat × Nat) :=
  Casper.Dds.originOf (Casper.Dds.outputAt (ddsCircuit c)
    (Casper.Dds.portInputs ins.sync) ⟨lane, w⟩ t)

theorem constant_coefficient_origin (p : Request) (data : ResolvedData p)
    (ins : Inputs) (lane t : Nat) (w : Waveform) (hl : lane < laneCount p)
    (hw : p.nBits ≠ 0) :
    coefficientOrigin (constantConfig p data) ins lane w t = some (lane, t) := by
  unfold coefficientOrigin
  rw [dds_constant_composition]
  exact Casper.Dds.constant_origin _ _ _ _ _ hl hw

theorem oscillator_coefficient_origin (p : Request) (data : ResolvedData p)
    (ins : Inputs) (h : Casper.Dds.OscillatorDomain (ddsRequest p))
    (lane t : Nat) (w : Waveform) (hl : lane < laneCount p) :
    coefficientOrigin (oscillatorConfig p data h) ins lane w t =
      if t < bramLatencyNat p then none else some (lane, t - bramLatencyNat p) := by
  unfold coefficientOrigin
  rw [dds_oscillator_composition, Casper.Dds.oscillator_origin _ _ _ _ _ hl,
    oscillator_dds_latency p h]

/-- `CASPER-275` timing theorem: at `rcmult` input cycle `n + 2 + dataDelay p`,
the aligned oscillator coefficient comes from counter request `n`, the aligned
data comes from `din` cycle `n + 2` (when current input is present), and
`sync_out` delivers `ins.sync (n + 2)` at `(n + 2) + syncLatency p`. -/
theorem data_and_phase_timing (p : Request) (data : ResolvedData p)
    (ins : Inputs) (hr : resolve p = .oscillators)
    (h : Casper.Dds.OscillatorDomain (ddsRequest p))
    (lane n : Nat) (w : Waveform) (hl : lane < laneCount p) :
    alignedCoefficientAt (oscillatorConfig p data h) ins lane w (n + 2 + dataDelay p) =
      some (wordTV (Casper.Blocks.LoOscFamily.word
        (Casper.Dds.oscChild (Casper.Dds.oscillatorParams (ddsRequest p) h) lane)
        (data.dds.images h lane w
          (Casper.Blocks.LoOscFamily.specAddress
            (Casper.Dds.oscillatorParams (ddsRequest p) h).width
            ((Casper.Dds.oscillatorParams (ddsRequest p) h).start lane)
            (Casper.Dds.oscillatorParams (ddsRequest p) h).step
            ins.sync n)).val)) ∧
    syncSpec (syncLatency p) ins.sync (n + 2 + syncLatency p) = ins.sync (n + 2) ∧
    (∀ nowData, ins.data lane (n + 2 + dataDelay p) = some nowData →
      alignedDataAt (oscillatorConfig p data h) ins lane (n + 2 + dataDelay p) =
        ins.data lane (n + 2)) := by
  refine ⟨?_, by simp [syncSpec], ?_⟩
  · rw [aligned_oscillator_coefficient p data ins hr h lane (n + 2 + dataDelay p) w hl]
    have hlt : ¬ n + 2 + dataDelay p < dataDelay p + 2 := by omega
    have hsub : n + 2 + dataDelay p - (dataDelay p + 2) = n := by omega
    simp [hlt, hsub]
  · intro nowData hnow
    rw [alignedData_refinement]
    change wordDelaySpec (dataDelay p) (ins.data lane) (n + 2 + dataDelay p) = _
    simp [wordDelaySpec, hnow]

/-- Reference coefficient data using `CASPER-063` reduced modular constant
phases (`constantReducedPhase`) and exact oscillator ROM reference tables. -/
noncomputable def referenceData (p : Request) (fractionBits : Nat)
    (rounding : Casper.Blocks.SincosFamily.Rounding)
    (overflow : Casper.Blocks.SincosFamily.Overflow)
    (rc ic : Nat → ChildConfig) : ResolvedData p :=
  { dds := {
      constants := Casper.Dds.referenceConstants fractionBits
        (Casper.Dds.constantReducedPhase (ddsRequest p))
      images := fun h => Casper.Dds.referenceOscImages
        (Casper.Dds.oscillatorParams (ddsRequest p) h) rounding overflow }
    realConfig := rc, imagConfig := ic }

/-- Helper: changing `bramLatency` between any two valid positive values leaves
the DDS oscillator `OscParams` identical except for its `latency` field. -/
theorem oscParams_bram_invariance (p : Request) (b1 b2 : Int)
    (h1 : Casper.Dds.OscillatorDomain (ddsRequest { p with bramLatency := b1 }))
    (h2 : Casper.Dds.OscillatorDomain (ddsRequest { p with bramLatency := b2 }))
    (lane : Nat) :
    (Casper.Dds.oscillatorParams (ddsRequest { p with bramLatency := b1 }) h1).lanes =
      (Casper.Dds.oscillatorParams (ddsRequest { p with bramLatency := b2 }) h2).lanes ∧
    (Casper.Dds.oscillatorParams (ddsRequest { p with bramLatency := b1 }) h1).width =
      (Casper.Dds.oscillatorParams (ddsRequest { p with bramLatency := b2 }) h2).width ∧
    (Casper.Dds.oscillatorParams (ddsRequest { p with bramLatency := b1 }) h1).bitWidth =
      (Casper.Dds.oscillatorParams (ddsRequest { p with bramLatency := b2 }) h2).bitWidth ∧
    (Casper.Dds.oscillatorParams (ddsRequest { p with bramLatency := b1 }) h1).start lane =
      (Casper.Dds.oscillatorParams (ddsRequest { p with bramLatency := b2 }) h2).start lane ∧
    (Casper.Dds.oscillatorParams (ddsRequest { p with bramLatency := b1 }) h1).step =
      (Casper.Dds.oscillatorParams (ddsRequest { p with bramLatency := b2 }) h2).step := by
  refine ⟨rfl, ?_, ?_, rfl, rfl⟩
  · simp [Casper.Dds.oscillatorParams, Casper.Blocks.LoOscFamily.resolvedConfig,
      Casper.Blocks.LoOscFamily.effectiveWidth, Casper.Dds.oscillatorRaw,
      Casper.Dds.widthGuess, ddsRequest]
  · simp [Casper.Dds.oscillatorParams, Casper.Blocks.LoOscFamily.resolvedConfig,
      Casper.Dds.oscillatorRaw, ddsRequest]

/-- `CASPER-275` shift invariance (generalizes `testMixerLookupLatency` in
`test_oscillator_masks.m`): changing `bram_latency` from `2` to any `B ≥ 1`
(with the same ROM images via `referenceData`, same `realConfig`/`imagConfig`,
arbitrary `mult_latency ≥ 0`, arbitrary sync, and total data service) shifts
every output uniformly by `d = max(0, B - 2)`:
- `sync_out` at `t + d` equals the `bram_latency = 2` `sync_out` at `t` for all `t`;
- `real<i>` and `imag<i>` at `t + d` equal the `bram_latency = 2` outputs at `t`
  for every `t ≥ mult_latency` (and all `t` when `mult_latency = 0` or `B = 1`). -/
theorem bram_latency_shift_invariance (p : Request) (B : Nat) (hB : 0 < B)
    (fractionBits : Nat)
    (rounding : Casper.Blocks.SincosFamily.Rounding)
    (overflow : Casper.Blocks.SincosFamily.Overflow)
    (rc ic : Nat → ChildConfig) (ins : Inputs)
    (hr2 : resolve { p with bramLatency := 2 } = .oscillators) :
    let p2 := { p with bramLatency := 2 }
    let pB := { p with bramLatency := (B : Int) }
    let d := dataDelay pB
    ∃ (h2 : Casper.Dds.OscillatorDomain (ddsRequest p2))
      (hBdom : Casper.Dds.OscillatorDomain (ddsRequest pB)),
      resolve pB = .oscillators ∧
      d = B - 2 ∧
      (∀ t, outputAt (generate (oscillatorConfig pB
          (referenceData pB fractionBits rounding overflow rc ic) hBdom)) ins .sync (t + d) =
        outputAt (generate (oscillatorConfig p2
          (referenceData p2 fractionBits rounding overflow rc ic) h2)) ins .sync t) ∧
      (∀ lane component t,
        (∀ k, ∃ datum, ins.data lane k = some datum) →
        multiplierLatency p ≤ t →
        outputAt (generate (oscillatorConfig pB
          (referenceData pB fractionBits rounding overflow rc ic) hBdom))
          ins (.data lane component) (t + d) =
        outputAt (generate (oscillatorConfig p2
          (referenceData p2 fractionBits rounding overflow rc ic) h2))
          ins (.data lane component) t) := by
  intro p2 pB d
  obtain ⟨hf_ns, hf_nb, hf_f, hf_pns, hf_pfd, hf_le, _hf_bl, hf_ml, hstepB, h2, _⟩ :=
    oscillator_resolution_facts p2 hr2
  have hrB : resolve pB = .oscillators :=
    oscillators_resolution pB hf_ns hf_nb hf_f hf_pns hf_pfd hf_le
      (by dsimp [pB]; omega) hf_ml hstepB
  obtain ⟨_, _, _, _, _, _, _, _, _, hBdom, _⟩ := oscillator_resolution_facts pB hrB
  have hd_eq : d = B - 2 := by
    change dataDelay pB = B - 2
    have hstepB' : counterStep pB ≠ 0 := hstepB
    unfold dataDelay
    simp only [hstepB', ↓reduceIte]
    dsimp [pB]
    omega
  have hd2 : dataDelay p2 = 0 := ((phase_data_alignment_invariant p2 hr2).2.2.2.2.2.1 rfl).1
  refine ⟨h2, hBdom, hrB, hd_eq, ?_, ?_⟩
  · intro t
    rw [outputAt_eq_publicSpec, outputAt_eq_publicSpec]
    simp only [publicSpec, Resolved.syncLatency, oscillatorConfig, hd2, Nat.add_zero]
    have hml : multiplierLatency pB = multiplierLatency p2 := rfl
    rw [hml]
    change some (Value.sync (syncSpec (multiplierLatency p2 + d) ins.sync (t + d))) =
      some (Value.sync (syncSpec (multiplierLatency p2) ins.sync t))
    congr 2
    unfold syncSpec
    by_cases ht : t < multiplierLatency p2
    · have ht' : t + d < multiplierLatency p2 + d := by omega
      simp [ht, ht']
    · have ht' : ¬ t + d < multiplierLatency p2 + d := by omega
      have hsub : t + d - (multiplierLatency p2 + d) = t - multiplierLatency p2 := by omega
      simp [ht, ht', hsub]
  · intro lane component t hservice ht
    let cB := oscillatorConfig pB (referenceData pB fractionBits rounding overflow rc ic) hBdom
    let c2 := oscillatorConfig p2 (referenceData p2 fractionBits rounding overflow rc ic) h2
    rw [outputAt_eq_publicSpec, outputAt_eq_publicSpec]
    change (if lane < laneCount pB then (laneSpec cB ins lane component (t + d)).map Value.data else none) =
      (if lane < laneCount p2 then (laneSpec c2 ins lane component t).map Value.data else none)
    have hlanes : laneCount pB = laneCount p2 := rfl
    rw [hlanes]
    by_cases hl : lane < laneCount p2
    · simp only [hl, ↓reduceIte]
      congr 1
      have hcoeff_eq : ∀ u, alignedCoefficientSpec cB ins lane (waveform component) (u + d) =
          alignedCoefficientSpec c2 ins lane (waveform component) u := by
        intro u
        rw [← alignedCoefficient_refinement, ← alignedCoefficient_refinement]
        rw [aligned_oscillator_coefficient pB _ ins hrB hBdom lane (u + d) (waveform component) hl,
          aligned_oscillator_coefficient p2 _ ins hr2 h2 lane u (waveform component) hl]
        have hdpB : dataDelay pB = d := rfl
        rw [hdpB, hd2, Nat.zero_add]
        have hsub : u + d - (d + 2) = u - 2 := by omega
        have hinv := oscParams_bram_invariance p (B : Int) 2 hBdom h2 lane
        have hbw : (Casper.Dds.oscillatorParams (ddsRequest pB) hBdom).bitWidth =
            (Casper.Dds.oscillatorParams (ddsRequest p2) h2).bitWidth := hinv.2.2.1
        have hword_eq : ∀ bits,
            Casper.Blocks.LoOscFamily.word
              (Casper.Dds.oscChild (Casper.Dds.oscillatorParams (ddsRequest pB) hBdom) lane) bits =
            Casper.Blocks.LoOscFamily.word
              (Casper.Dds.oscChild (Casper.Dds.oscillatorParams (ddsRequest p2) h2) lane) bits := by
          intro bits
          simp [Casper.Blocks.LoOscFamily.word, Casper.Dds.oscChild, hbw]
        by_cases hu : u < 2
        · have hu' : u + d < d + 2 := by omega
          simp [hu, hu', hword_eq 0]
        · have hu' : ¬ u + d < d + 2 := by omega
          simp only [hu, hu', ↓reduceIte, hsub]
          congr 1
      have hdata_eq : ∀ u, alignedDataSpec cB ins lane (u + d) =
          alignedDataSpec c2 ins lane u := by
        intro u
        obtain ⟨nowD, hnowD⟩ := hservice (u + d)
        unfold alignedDataSpec
        change wordDelaySpec (dataDelay pB) (ins.data lane) (u + d) =
          wordDelaySpec (dataDelay p2) (ins.data lane) u
        have hdpB : dataDelay pB = d := rfl
        rw [hdpB, hd2, wordDelaySpec_zero]
        simp [wordDelaySpec, hnowD]
      have hlatB : cB.latency = multiplierLatency p := rfl
      have hlat2 : c2.latency = multiplierLatency p := rfl
      have hcfg : childConfig cB lane component = childConfig c2 lane component := by
        cases component <;> rfl
      unfold laneSpec
      rw [hlatB, hlat2, hcfg]
      by_cases hL : multiplierLatency p = 0
      · simp only [hL, ↓reduceIte, hdata_eq t, hcoeff_eq t]
      · simp only [hL, ↓reduceIte, Casper.Rcmult.streamLane]
        have hleB : multiplierLatency p ≤ t + d := by omega
        have hsub : t + d - multiplierLatency p = (t - multiplierLatency p) + d := by omega
        rw [hdata_eq t, hcoeff_eq t, hsub, hdata_eq (t - multiplierLatency p),
          hcoeff_eq (t - multiplierLatency p)]
        simp [ht, hleB]
    · simp [hl]

theorem oscillator_state (p : Request) (data : ResolvedData p) (ins : Inputs)
    (h : Casper.Dds.OscillatorDomain (ddsRequest p)) (lane : Nat)
    (hl : lane < laneCount p) :
    let op := Casper.Dds.oscillatorParams (ddsRequest p) h
    (∀ t, Casper.Blocks.LoOscFamily.counter op.width (op.start lane) op.step ins.sync t =
      Casper.Blocks.LoOscFamily.phaseSpec op.width (op.start lane) op.step ins.sync t) ∧
    (∀ w stage, stage ≤ bramLatencyNat p → ∀ t,
      Casper.Blocks.LoOscFamily.romStage (Casper.Dds.oscChild op lane)
        (data.dds.images h lane) ins.sync w stage t =
      Casper.Blocks.LoOscFamily.stageSpec (Casper.Dds.oscChild op lane)
        (data.dds.images h lane) ins.sync w stage t) ∧
    (∀ w stage, stage < bramLatencyNat p →
      Casper.Blocks.LoOscFamily.romStage (Casper.Dds.oscChild op lane)
        (data.dds.images h lane) ins.sync w (stage + 1) 0 =
      some ⟨.data (Casper.Blocks.LoOscFamily.word (Casper.Dds.oscChild op lane) 0), none⟩) ∧
    (∀ w stage, stage < bramLatencyNat p → ∀ t,
      Casper.Blocks.LoOscFamily.romStage (Casper.Dds.oscChild op lane)
        (data.dds.images h lane) ins.sync w (stage + 1) (t + 1) =
      Casper.Blocks.LoOscFamily.romStage (Casper.Dds.oscChild op lane)
        (data.dds.images h lane) ins.sync w stage t) := by
  have hlat := oscillator_dds_latency p h
  have hc := Casper.Dds.oscillator_complete_state
    (Casper.Dds.oscillatorParams (ddsRequest p) h) (data.dds.images h) ins.sync lane hl
  rw [hlat] at hc
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩

theorem original_frequency_phase (p : Request)
    (h : Casper.Dds.OscillatorDomain (ddsRequest p)) (ins : Inputs) (lane t : Nat) :
    (Casper.Blocks.LoOscFamily.specAddress
      (Casper.Dds.oscillatorParams (ddsRequest p) h).width
      ((Casper.Dds.oscillatorParams (ddsRequest p) h).start lane)
      (Casper.Dds.oscillatorParams (ddsRequest p) h).step ins.sync t).val =
      (Casper.Dds.phaseScale (ddsRequest p) *
        Casper.Dds.originalPhase (ddsRequest p) ins.sync lane t).toNat :=
  Casper.Dds.effective_address_phase (ddsRequest p) h ins.sync lane t

/-- Arbitrary sync resets the counter on its edge, so the reset phase is
requested at `s + 1`, exits DDS at `s + 1 + bram_latency`, and arrives at the
`rcmult` coefficient port at `s + 3 + dataDelay p`. Neither the ROM stages nor
the alignment/multiplier stages are flushed by sync. -/
theorem reset_phase_arrival (p : Request) (data : ResolvedData p)
    (ins : Inputs) (h : Casper.Dds.OscillatorDomain (ddsRequest p))
    (lane s : Nat) (w : Waveform) (hl : lane < laneCount p) (hs : ins.sync s = true) :
    coefficientAt (oscillatorConfig p data h) ins lane w (s + 1 + bramLatencyNat p) =
      some (wordTV (Casper.Blocks.LoOscFamily.word
        (Casper.Dds.oscChild (Casper.Dds.oscillatorParams (ddsRequest p) h) lane)
        (data.dds.images h lane w
          (Casper.Blocks.LoOscFamily.counterAddress
            (Casper.Dds.oscillatorParams (ddsRequest p) h).width
            ((Casper.Dds.oscillatorParams (ddsRequest p) h).start lane)
            (Casper.Dds.oscillatorParams (ddsRequest p) h).step
            (fun _ => true) 0)).val)) := by
  have hlat := oscillator_dds_latency p h
  rw [← hlat]
  exact congrArg (fun value : Option Casper.Dds.Sample => value.bind sampleWord)
    (Casper.Dds.oscillator_reset_first_phase (Casper.Dds.oscillatorParams (ddsRequest p) h)
      (data.dds.images h) ins.sync ⟨lane, w⟩ s hl hs)

theorem reset_does_not_flush_coefficient (p : Request) (data : ResolvedData p)
    (ins other : Inputs) (h : Casper.Dds.OscillatorDomain (ddsRequest p))
    (lane n : Nat) (w : Waveform) (hp : ∀ k, k < n → ins.sync k = other.sync k) :
    coefficientAt (oscillatorConfig p data h) ins lane w (n + bramLatencyNat p) =
      coefficientAt (oscillatorConfig p data h) other lane w (n + bramLatencyNat p) := by
  have hlat := oscillator_dds_latency p h
  rw [← hlat]
  exact congrArg (fun value : Option Casper.Dds.Sample => value.bind sampleWord)
    (Casper.Dds.oscillator_reset_does_not_flush (Casper.Dds.oscillatorParams (ddsRequest p) h)
      (data.dds.images h) ins.sync other.sync ⟨lane, w⟩ n hp)

/-- `CASPER-063` positive contract composed through `mixer`: for every valid
constant mixer request, the reduced modular phase stays in `[0, 2*pi)`, yields
the exact same negative-sine and positive-cosine signed Q1.n words as the
unreduced phase `2*pi*freq*lane/freq_div`, and carries the full-precision
`%.17g` DDS child phase expression. -/
theorem reference_constant_coefficients (p : Request) (hconst : resolve p = .constants)
    (fractionBits : Nat)
    (rounding : Casper.Blocks.SincosFamily.Rounding)
    (overflow : Casper.Blocks.SincosFamily.Overflow) (rc ic : Nat → ChildConfig)
    (ins : Inputs) (lane t : Nat) (hl : lane < laneCount p)
    (hw : p.nBits = (fractionBits : Int) + 1) :
    let c := constantConfig p (referenceData p fractionBits rounding overflow rc ic)
    0 ≤ Casper.Dds.constantReducedPhase (ddsRequest p) lane ∧
    Casper.Dds.constantReducedPhase (ddsRequest p) lane < 2 * Real.pi ∧
    (coefficientAt c ins lane .sine t).map TV.val =
      some (Casper.LoConst.referenceCode fractionBits
        (-Real.sin (Casper.Dds.constantPhase (ddsRequest p) lane))) ∧
    (coefficientAt c ins lane .cosine t).map TV.val =
      some (Casper.LoConst.referenceCode fractionBits
        (Real.cos (Casper.Dds.constantPhase (ddsRequest p) lane))) ∧
    (Casper.Dds.constantRequest (Casper.Dds.constantParams (ddsRequest p)) lane).phase =
      Casper.Dds.phaseExpression (ddsRequest p) lane := by
  dsimp only
  have hf := constant_resolution_facts p hconst
  have hn : p.nBits ≠ 0 := by omega
  have hdds := Casper.Dds.raw_constant_reduced_reference (ddsRequest p)
    hf.2.2.2.2.2.2.2.2.2 fractionBits (Casper.Dds.portInputs ins.sync) lane t hl hw
  rw [constant_coefficient p _ ins lane t .sine hl hn,
    constant_coefficient p _ ins lane t .cosine hl hn]
  refine ⟨hdds.1, hdds.2.1, ?_, ?_, hdds.2.2.2.2.2.2⟩
  · exact congrArg some hdds.2.2.2.2.1
  · exact congrArg some hdds.2.2.2.2.2.1

theorem reference_oscillator_coefficient (p : Request)
    (h : Casper.Dds.OscillatorDomain (ddsRequest p)) (fractionBits : Nat)
    (rounding : Casper.Blocks.SincosFamily.Rounding)
    (overflow : Casper.Blocks.SincosFamily.Overflow) (rc ic : Nat → ChildConfig)
    (ins : Inputs) (lane n : Nat) (w : Waveform) (hl : lane < laneCount p) :
    coefficientAt (oscillatorConfig p
      (referenceData p fractionBits rounding overflow rc ic) h)
      ins lane w (n + bramLatencyNat p) =
      some (wordTV (Casper.Blocks.LoOscFamily.word
        (Casper.Dds.oscChild (Casper.Dds.oscillatorParams (ddsRequest p) h) lane)
        (Casper.Blocks.SincosFamily.referenceWord
          (Casper.Blocks.LoOscFamily.referenceExpression
            (Casper.Dds.oscChild (Casper.Dds.oscillatorParams (ddsRequest p) h) lane) w)
          p.nBits.toNat (p.nBits - 1) rounding overflow
          (Casper.Dds.phaseScale (ddsRequest p) *
            Casper.Dds.originalPhase (ddsRequest p) ins.sync lane n).toNat).val)) := by
  exact congrArg (fun value : Option Casper.Dds.Sample => value.bind sampleWord)
    (Casper.Dds.raw_oscillator_reference_delivery (ddsRequest p) h
      rounding overflow ins.sync ⟨lane, w⟩ n hl)

theorem reference_signs (p : Request) (h : Casper.Dds.OscillatorDomain (ddsRequest p))
    (lane address : Nat) :
    Casper.Blocks.SincosFamily.referenceCoefficient
      (Casper.Blocks.LoOscFamily.referenceExpression
        (Casper.Dds.oscChild (Casper.Dds.oscillatorParams (ddsRequest p) h) lane) .sine) address =
      -Real.sin (Casper.Blocks.SincosFamily.phase
        (Casper.Dds.oscillatorParams (ddsRequest p) h).width address) ∧
    Casper.Blocks.SincosFamily.referenceCoefficient
      (Casper.Blocks.LoOscFamily.referenceExpression
        (Casper.Dds.oscChild (Casper.Dds.oscillatorParams (ddsRequest p) h) lane) .cosine) address =
      Real.cos (Casper.Blocks.SincosFamily.phase
        (Casper.Dds.oscillatorParams (ddsRequest p) h).width address) := ⟨rfl, rfl⟩

end Casper.Mixer
