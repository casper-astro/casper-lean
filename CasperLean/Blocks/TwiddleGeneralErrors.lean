/- Exact front-end and child-binding errors of the general twiddle initializer. -/
import CasperLean.Blocks.TwiddleGeneralGenerator

namespace Casper.Blocks
open Casper.HW Casper.Fixed

/-- The source's zero-size case returns an empty graph. -/
theorem twiddleGeneral_empty (p : TwiddleP)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (h : p.nInputs=0 ∨ p.FFTSize=0) :
    twiddleGeneral p override = .ok ⟨[],[],twName⟩ := by
  simp [twiddleGeneral,h,pure,Except.pure]

/-- Floating-point mode is the explicit unsupported source-model branch. -/
theorem twiddleGeneral_error_float (p : TwiddleP)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (hn : p.nInputs≠0) (hf : p.FFTSize≠0) (h : p.floatingPoint=true) :
    twiddleGeneral p override = .error "floating point: not modelled" := by
  simp [twiddleGeneral,hn,hf,h,throw,MonadExcept.throw,throwThe,MonadExceptOf.throw,bind,Except.bind]

/-- A non-opaque coefficient child initialization error propagates unchanged. -/
theorem twiddleGeneral_error_coeff (p : TwiddleP)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (hn : p.nInputs≠0) (hf : p.FFTSize≠0) (hfloat : p.floatingPoint=false) (e : String)
    (h : subSem (coeffGen (twiddleGeneralCoeffParams p) override) = .error e) :
    twiddleGeneral p override = .error e := by
  dsimp only [twiddleGeneralCoeffParams] at h
  simp [twiddleGeneral,hn,hf,hfloat,h,bind,Except.bind]

/-- A multiplier child initialization error propagates before popup parsing. -/
theorem twiddleGeneral_error_mult (p : TwiddleP)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (hn : p.nInputs≠0) (hf : p.FFTSize≠0) (hfloat : p.floatingPoint=false)
    (cg : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (hcg : subSem (coeffGen (twiddleGeneralCoeffParams p) override) = .ok cg) (e : String)
    (h : subSem (busMult (twiddleGeneralMultParams p)) = .error e) :
    twiddleGeneral p override = .error e := by
  dsimp only [twiddleGeneralCoeffParams] at hcg
  dsimp only [twiddleGeneralMultParams] at h
  simp only [Bool.not_eq_true] at h
  simp [twiddleGeneral,hn,hf,hfloat,hcg,h,bind,Except.bind]


private theorem twg_quant_error_cases (s : String) (e : String) (h : twiddleGeneralQuantCode s = .error e) :
    s ≠ "Truncate" ∧ s ≠ "Round  (unbiased: +/- Inf)" ∧
    s ≠ "Round  (unbiased: Even Values)" ∧ e = "Unrecognized function or variable 'quant'" := by
  dsimp only [twiddleGeneralQuantCode] at h
  split at h <;> simp_all [pure,Except.pure,throw,MonadExcept.throw,throwThe,MonadExceptOf.throw]

private theorem twg_overflow_error_cases (s : String) (e : String) (h : twiddleGeneralOverflowCode s = .error e) :
    s ≠ "Wrap" ∧ s ≠ "Saturate" ∧ s ≠ "Flag as error" ∧
    e = "Unrecognized function or variable 'of'" := by
  dsimp only [twiddleGeneralOverflowCode] at h
  split at h <;> simp_all [pure,Except.pure,throw,MonadExcept.throw,throwThe,MonadExceptOf.throw]

private theorem twg_quant_success_cases (s : String) (q : ℤ) (h : twiddleGeneralQuantCode s = .ok q) :
    (s = "Truncate" ∧ q=0) ∨ (s = "Round  (unbiased: +/- Inf)" ∧ q=1) ∨
    (s = "Round  (unbiased: Even Values)" ∧ q=2) := by
  dsimp only [twiddleGeneralQuantCode] at h
  split at h <;> simp_all [pure,Except.pure]

private theorem twg_overflow_success_cases (s : String) (o : ℤ) (h : twiddleGeneralOverflowCode s = .ok o) :
    (s = "Wrap" ∧ o=0) ∨ (s = "Saturate" ∧ o=1) ∨ (s = "Flag as error" ∧ o=2) := by
  dsimp only [twiddleGeneralOverflowCode] at h
  split at h <;> simp_all [pure,Except.pure]

set_option maxRecDepth 10000 in
/-- An unknown quantization popup propagates its source-model error. -/
theorem twiddleGeneral_error_quant (p : TwiddleP)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (hn : p.nInputs≠0) (hf : p.FFTSize≠0) (hfloat : p.floatingPoint=false)
    (cg bm : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (hcg : subSem (coeffGen (twiddleGeneralCoeffParams p) override) = .ok cg)
    (hbm : subSem (busMult (twiddleGeneralMultParams p)) = .ok bm)
    (e : String) (hq : twiddleGeneralQuantCode p.quantization = .error e) :
    twiddleGeneral p override = .error e := by
  obtain ⟨hq0,hq1,hq2,rfl⟩ := twg_quant_error_cases p.quantization e hq
  dsimp only [twiddleGeneralCoeffParams] at hcg
  dsimp only [twiddleGeneralMultParams] at hbm
  simp only [twiddleGeneral,hn,hf,hfloat,Bool.false_eq_true,or_self,↓reduceIte,
    hcg,hbm,Except.bind,bind,pure,Except.pure]
  split <;> simp_all [throw,MonadExcept.throw,throwThe,MonadExceptOf.throw]

set_option maxRecDepth 10000 in
/-- An unknown overflow popup propagates after valid quantization. -/
theorem twiddleGeneral_error_overflow (p : TwiddleP)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (hn : p.nInputs≠0) (hf : p.FFTSize≠0) (hfloat : p.floatingPoint=false)
    (cg bm : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (hcg : subSem (coeffGen (twiddleGeneralCoeffParams p) override) = .ok cg)
    (hbm : subSem (busMult (twiddleGeneralMultParams p)) = .ok bm)
    (q : ℤ) (hq : twiddleGeneralQuantCode p.quantization = .ok q)
    (e : String) (ho : twiddleGeneralOverflowCode p.overflow = .error e) :
    twiddleGeneral p override = .error e := by
  obtain ⟨ho0,ho1,ho2,rfl⟩ := twg_overflow_error_cases p.overflow e ho
  rcases twg_quant_success_cases p.quantization q hq with hq0 | hq0 | hq0
  all_goals
    obtain ⟨hqstr,rfl⟩ := hq0
    dsimp only [twiddleGeneralCoeffParams] at hcg
    dsimp only [twiddleGeneralMultParams] at hbm
    simp only [twiddleGeneral,hn,hf,hfloat,Bool.false_eq_true,or_self,↓reduceIte,
      hcg,hbm,hqstr,Except.bind,bind,pure,Except.pure]
    split <;> simp_all [throw,MonadExcept.throw,throwThe,MonadExceptOf.throw]

set_option maxRecDepth 10000 in
/-- A converter child error is propagated after the two popup codes are parsed. -/
theorem twiddleGeneral_error_convert (p : TwiddleP)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (hn : p.nInputs≠0) (hf : p.FFTSize≠0) (hfloat : p.floatingPoint=false)
    (cg bm : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (hcg : subSem (coeffGen (twiddleGeneralCoeffParams p) override) = .ok cg)
    (hbm : subSem (busMult (twiddleGeneralMultParams p)) = .ok bm)
    (q o : ℤ) (hq : twiddleGeneralQuantCode p.quantization = .ok q)
    (ho : twiddleGeneralOverflowCode p.overflow = .ok o)
    (e : String) (hbc : subSem (busConvert (twiddleGeneralConvertParams p q o)) = .error e) :
    twiddleGeneral p override = .error e := by
  rcases twg_quant_success_cases p.quantization q hq with hq0 | hq0 | hq0
  all_goals rcases twg_overflow_success_cases p.overflow o ho with ho0 | ho0 | ho0
  all_goals
    obtain ⟨hqstr,rfl⟩ := hq0
    obtain ⟨hostr,rfl⟩ := ho0
    dsimp only [twiddleGeneralCoeffParams] at hcg
    dsimp only [twiddleGeneralMultParams] at hbm
    dsimp only [twiddleGeneralConvertParams] at hbc
    simp only [twiddleGeneral,hn,hf,hfloat,Bool.false_eq_true,or_self,↓reduceIte,
      hcg,hbm,hqstr,hostr,hbc,Except.bind,bind,pure,Except.pure]


/-- Complete source factorization preserves empty, unsupported, child and popup
errors in their original evaluation order. -/
theorem twiddleGeneral_eq_raw (p : TwiddleP)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))) :
    twiddleGeneral p override =
      (if p.nInputs=0 ∨ p.FFTSize=0 then .ok ⟨[],[],twName⟩
       else if p.floatingPoint then .error "floating point: not modelled"
       else do
         let cg ← subSem (coeffGen (twiddleGeneralCoeffParams p) override)
         let bm ← subSem (busMult (twiddleGeneralMultParams p))
         let q ← twiddleGeneralQuantCode p.quantization
         let o ← twiddleGeneralOverflowCode p.overflow
         let bc ← subSem (busConvert (twiddleGeneralConvertParams p q o))
         return (twiddleGeneralRaw p q o cg bm bc).clean) := by
  by_cases hz : p.nInputs=0 ∨ p.FFTSize=0
  · simp only [hz,↓reduceIte,twiddleGeneral_empty p override hz]
  · simp only [hz,↓reduceIte]
    have hn : p.nInputs≠0 := by tauto
    have hf : p.FFTSize≠0 := by tauto
    cases hfloat : p.floatingPoint
    · simp only [Bool.false_eq_true,↓reduceIte]
      cases hcg : subSem (coeffGen (twiddleGeneralCoeffParams p) override) with
      | error e =>
        simp only [bind,Except.bind,twiddleGeneral_error_coeff p override hn hf hfloat e hcg]
      | ok cg =>
        cases hbm : subSem (busMult (twiddleGeneralMultParams p)) with
        | error e =>
          simp only [bind,Except.bind,twiddleGeneral_error_mult p override hn hf hfloat cg hcg e hbm]
        | ok bm =>
          cases hq : twiddleGeneralQuantCode p.quantization with
          | error e =>
            simp only [bind,Except.bind,twiddleGeneral_error_quant p override hn hf hfloat cg bm hcg hbm e hq]
          | ok q =>
            cases ho : twiddleGeneralOverflowCode p.overflow with
            | error e =>
              simp only [bind,Except.bind,
                twiddleGeneral_error_overflow p override hn hf hfloat cg bm hcg hbm q hq e ho]
            | ok o =>
              cases hbc : subSem (busConvert (twiddleGeneralConvertParams p q o)) with
              | error e =>
                simp only [hbc,bind,Except.bind,
                  twiddleGeneral_error_convert p override hn hf hfloat cg bm hcg hbm q o hq ho e hbc]
              | ok bc =>
                simp only [hbc,bind,Except.bind,pure,Except.pure,
                  twiddleGeneral_generate_resolved p hn hf hfloat override cg bm bc hcg hbm q o hq ho hbc]
    · simp only [↓reduceIte,twiddleGeneral_error_float p override hn hf hfloat]

end Casper.Blocks
