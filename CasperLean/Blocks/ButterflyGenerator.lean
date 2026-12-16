/- Source initializer bridge to the complete extracted butterfly graph. -/
import CasperLean.Blocks.ButterflyGraph
import CasperLean.Blocks.TwiddleSimpleProofs
import CasperLean.Blocks.TwiddleCoeffZeroProofs

namespace Casper.Blocks
open Casper.HW Casper.Fixed

private theorem butterfly_quant_cases (s : String) (q : ℤ) (h : butterflyQuantCode s = .ok q) :
    (s = "Truncate" ∧ q=0) ∨ (s = "Round  (unbiased: +/- Inf)" ∧ q=1) ∨
    (s = "Round  (unbiased: Even Values)" ∧ q=2) := by
  dsimp only [butterflyQuantCode] at h
  split at h <;> simp_all [pure,Except.pure]

private theorem butterfly_overflow_cases (s : String) (o : ℤ) (h : butterflyOverflowCode s = .ok o) :
    (s = "Wrap" ∧ o=0) ∨ (s = "Saturate" ∧ o=1) ∨ (s = "Flag as error" ∧ o=2) := by
  dsimp only [butterflyOverflowCode] at h
  split at h <;> simp_all [pure,Except.pure]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
/-- Every successful fixed-point popup/twiddle resolution leads to the exact
cleaned original graph, for all growth, hardcoded and dynamic shift branches. -/
theorem butterfly_generate_resolved (p : ButterflyP) (ha : p.async = false)
    (hn : p.nInputs ≠ 0) (hf : p.FFTSize ≠ 0) (htt : p.twiddleType ≠ "twiddle_coeff_1")
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (htw : subSem (twiddle p.twiddleType (butterflyTwiddleParams p)) = .ok twSem)
    (q o : ℤ) (hq : butterflyQuantCode p.quantization = .ok q)
    (ho : butterflyOverflowCode p.overflow = .ok o) :
    butterfly p = .ok (butterflyRaw p q o twSem).clean := by
  rcases butterfly_quant_cases p.quantization q hq with hq0 | hq0 | hq0
  all_goals rcases butterfly_overflow_cases p.overflow o ho with ho0 | ho0 | ho0
  all_goals
    obtain ⟨hqstr,rfl⟩ := hq0
    obtain ⟨hostr,rfl⟩ := ho0
    dsimp only [butterflyTwiddleParams] at htw
    simp only [ha,hqstr,hostr] at htw
    simp only [butterfly,ha,hn,hf,htt,Bool.false_eq_true,or_self,↓reduceIte,
      htw,hqstr,hostr,Except.bind,bind,pure,Except.pure]
    unfold butterflyRaw
    simp only [ha,hqstr,hostr,htt,Id.run]
    by_cases hs : ¬p.bitgrowth ∧ ¬p.hardcodeShifts
    · simp only [hs,↓reduceIte]
      congr 4
    · simp only [hs,↓reduceIte]
      by_cases hd : ¬p.bitgrowth ∧ p.downshift
      · simp only [hd,↓reduceIte]
        congr 4
      · simp only [hd,↓reduceIte]
        congr 4

private theorem butterfly_quant_error_cases (s : String) (e : String) (h : butterflyQuantCode s = .error e) :
    s ≠ "Truncate" ∧ s ≠ "Round  (unbiased: +/- Inf)" ∧
    s ≠ "Round  (unbiased: Even Values)" ∧ e = "Unrecognized function or variable 'quant'" := by
  dsimp only [butterflyQuantCode] at h
  split at h <;> simp_all [pure,Except.pure,throw,MonadExcept.throw,throwThe,MonadExceptOf.throw]

private theorem butterfly_overflow_error_cases (s : String) (e : String) (h : butterflyOverflowCode s = .error e) :
    s ≠ "Wrap" ∧ s ≠ "Saturate" ∧ s ≠ "Flag as error" ∧
    e = "Unrecognized function or variable 'of'" := by
  dsimp only [butterflyOverflowCode] at h
  split at h <;> simp_all [pure,Except.pure,throw,MonadExcept.throw,throwThe,MonadExceptOf.throw]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem butterfly_error_quant (p : ButterflyP) (ha : p.async = false) (hn : p.nInputs ≠ 0)
    (hf : p.FFTSize ≠ 0) (htt : p.twiddleType ≠ "twiddle_coeff_1")
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (htw : subSem (twiddle p.twiddleType (butterflyTwiddleParams p)) = .ok twSem)
    (e : String) (hq : butterflyQuantCode p.quantization = .error e) :
    butterfly p = .error e := by
  obtain ⟨hq0,hq1,hq2,rfl⟩ := butterfly_quant_error_cases p.quantization e hq
  dsimp only [butterflyTwiddleParams] at htw
  simp only [ha] at htw
  simp only [butterfly,ha,hn,hf,htt,Bool.false_eq_true,or_self,↓reduceIte,
    htw,Except.bind,bind,pure,Except.pure]
  split <;> simp_all [throw,MonadExcept.throw,throwThe,MonadExceptOf.throw]

theorem butterfly_error_async (p : ButterflyP) (ha : p.async = true) :
    butterfly p = .error "async: not modelled" := by
  simp [butterfly,ha,throw,MonadExcept.throw,throwThe,MonadExceptOf.throw,bind,Except.bind]

theorem butterfly_error_empty (p : ButterflyP) (ha : p.async = false)
    (hz : p.nInputs = 0 ∨ p.FFTSize = 0) :
    butterfly p = .error "block emptied (not modelled)" := by
  simp [butterfly,ha,hz,throw,MonadExcept.throw,throwThe,MonadExceptOf.throw,bind,Except.bind]

theorem butterfly_error_coeff1 (p : ButterflyP) (ha : p.async = false)
    (hn : p.nInputs ≠ 0) (hf : p.FFTSize ≠ 0) (ht : p.twiddleType = "twiddle_coeff_1") :
    butterfly p = .error "twiddle_coeff_1 block (mask) does not have a parameter named 'floating_point'" := by
  simp [butterfly,ha,hn,hf,ht,throw,MonadExcept.throw,throwThe,MonadExceptOf.throw,bind,Except.bind]

theorem butterfly_error_twiddle (p : ButterflyP) (ha : p.async = false)
    (hn : p.nInputs ≠ 0) (hf : p.FFTSize ≠ 0) (ht : p.twiddleType ≠ "twiddle_coeff_1")
    (e : String) (htw : subSem (twiddle p.twiddleType (butterflyTwiddleParams p)) = .error e) :
    butterfly p = .error e := by
  dsimp only [butterflyTwiddleParams] at htw
  simp only [ha] at htw
  simp [butterfly,ha,hn,hf,ht,htw,bind,Except.bind]


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem butterfly_error_overflow (p : ButterflyP) (ha : p.async = false) (hn : p.nInputs ≠ 0)
    (hf : p.FFTSize ≠ 0) (htt : p.twiddleType ≠ "twiddle_coeff_1")
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (htw : subSem (twiddle p.twiddleType (butterflyTwiddleParams p)) = .ok twSem)
    (q : ℤ) (hq : butterflyQuantCode p.quantization = .ok q)
    (e : String) (ho : butterflyOverflowCode p.overflow = .error e) :
    butterfly p = .error e := by
  obtain ⟨ho0,ho1,ho2,rfl⟩ := butterfly_overflow_error_cases p.overflow e ho
  rcases butterfly_quant_cases p.quantization q hq with hq0 | hq0 | hq0
  all_goals
    obtain ⟨hqstr,rfl⟩ := hq0
    dsimp only [butterflyTwiddleParams] at htw
    simp only [ha,hqstr] at htw
    simp only [butterfly,ha,hn,hf,htt,Bool.false_eq_true,or_self,↓reduceIte,
      htw,hqstr,Except.bind,bind,pure,Except.pure]
    split <;> simp_all [throw,MonadExcept.throw,throwThe,MonadExceptOf.throw]



/-- Complete source initializer factorization, including every front-end and
child/popup error path. No condition is imposed on the shift graph decisions. -/
theorem butterfly_eq_raw (p : ButterflyP) :
    butterfly p =
      (if p.async then .error "async: not modelled"
       else if p.nInputs = 0 ∨ p.FFTSize = 0 then .error "block emptied (not modelled)"
       else if p.twiddleType = "twiddle_coeff_1" then
         .error "twiddle_coeff_1 block (mask) does not have a parameter named 'floating_point'"
       else do
         let twSem ← subSem (twiddle p.twiddleType (butterflyTwiddleParams p))
         let quant ← butterflyQuantCode p.quantization
         let ofl ← butterflyOverflowCode p.overflow
         return (butterflyRaw p quant ofl twSem).clean) := by
  cases ha : p.async
  · simp only [Bool.false_eq_true,↓reduceIte]
    by_cases hz : p.nInputs = 0 ∨ p.FFTSize = 0
    · simp only [hz,↓reduceIte,butterfly_error_empty p ha hz]
    · simp only [hz,↓reduceIte]
      have hn : p.nInputs ≠ 0 := by tauto
      have hf : p.FFTSize ≠ 0 := by tauto
      by_cases ht : p.twiddleType = "twiddle_coeff_1"
      · simp only [ht,↓reduceIte,butterfly_error_coeff1 p ha hn hf ht]
      · simp only [ht,↓reduceIte]
        cases hw : subSem (twiddle p.twiddleType (butterflyTwiddleParams p)) with
        | error e =>
          simp only [bind,Except.bind,butterfly_error_twiddle p ha hn hf ht e hw]
        | ok sem =>
          cases hq : butterflyQuantCode p.quantization with
          | error e =>
            simp only [bind,Except.bind,butterfly_error_quant p ha hn hf ht sem hw e hq]
          | ok q =>
            cases ho : butterflyOverflowCode p.overflow with
            | error e =>
              simp only [bind,Except.bind,
                butterfly_error_overflow p ha hn hf ht sem hw q hq e ho]
            | ok o =>
              simp only [bind,Except.bind,pure,Except.pure,
                butterfly_generate_resolved p ha hn hf ht sem hw q o hq ho]
  · simp only [↓reduceIte,butterfly_error_async p ha]


/-- The biplex zero-coefficient path uses the proven actual pass-through runner. -/
theorem butterfly_pass_generate (p : ButterflyP) (ha : p.async = false)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize)
    (hc : p.coeffs = [0]) (hb : p.biplex = true) (q o : ℤ)
    (hq : butterflyQuantCode p.quantization = .ok q)
    (ho : butterflyOverflowCode p.overflow = .ok o) :
    butterfly p = .ok (butterflyRaw p q o (fun ins T => twiddlePassStreams false ins T)).clean := by
  have ht : p.twiddleType = "twiddle_pass_through" := by
    simp [ButterflyP.twiddleType,hc,hb]
  have hne : p.twiddleType ≠ "twiddle_coeff_1" := by rw [ht]; decide
  have htw : subSem (twiddle p.twiddleType (butterflyTwiddleParams p)) =
      .ok (fun ins T => twiddlePassStreams false ins T) := by
    rw [ht]
    have h := twiddlePassThrough_subSem (butterflyTwiddleParams p) (by simpa [butterflyTwiddleParams] using hn)
    simpa [butterflyTwiddleParams,ha] using h
  exact butterfly_generate_resolved p ha (by omega) (by omega) hne _ htw q o hq ho

/-- The non-biplex zero-coefficient path uses the proven actual delayed runner. -/
theorem butterfly_coeff0_generate (p : ButterflyP) (ha : p.async = false)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize)
    (hc : p.coeffs = [0]) (hb : p.biplex = false) (q o : ℤ)
    (hq : butterflyQuantCode p.quantization = .ok q)
    (ho : butterflyOverflowCode p.overflow = .ok o) :
    butterfly p = .ok (butterflyRaw p q o
      (fun ins T => twiddleCoeff0Streams (butterflyTwiddleParams p) ins T)).clean := by
  have ht : p.twiddleType = "twiddle_coeff_0" := by
    simp [ButterflyP.twiddleType,hc,hb]
  have hne : p.twiddleType ≠ "twiddle_coeff_1" := by rw [ht]; decide
  have htw : subSem (twiddle p.twiddleType (butterflyTwiddleParams p)) =
      .ok (fun ins T => twiddleCoeff0Streams (butterflyTwiddleParams p) ins T) := by
    rw [ht]
    exact twiddleCoeff0_subSem (butterflyTwiddleParams p) (by simpa [butterflyTwiddleParams] using hn)
  exact butterfly_generate_resolved p ha (by omega) (by omega) hne _ htw q o hq ho

end Casper.Blocks
