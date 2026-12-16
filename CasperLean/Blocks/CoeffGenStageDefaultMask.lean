/- Source-computed storage masks for all stock shared/decimated FFT-stage tables. -/
import CasperLean.Blocks.CoeffGenStageDefaultOutput
namespace Casper.Blocks
open Casper.HW

/-- Precisely the three table layouts reached by stock FFT-stage coefficients. -/
def CoeffGenStageDefaultStorage (plan : CoeffGenTablePlan) : Prop :=
  (plan.cosinParams.lookup "store"=some "1" ∧ plan.cosinParams.lookup "pack"=some "off" ∧
    (plan.cosinParams.lookup "bram"=some "distributed RAM" ∨ plan.cosinParams.lookup "bram"=some "BRAM")) ∨
  (plan.cosinParams.lookup "store"=some "1" ∧ plan.cosinParams.lookup "pack"=some "on" ∧
    plan.cosinParams.lookup "bram"=some "BRAM") ∨
  (plan.cosinParams.lookup "store"=some "2" ∧ plan.cosinParams.lookup "pack"=some "off" ∧
    plan.cosinParams.lookup "bram"=some "BRAM")

/-- The actual source plan succeeds and selects one of those layouts; no child semantics
or successful plan is assumed. -/
theorem coeffGenStage_default_plan_storage (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (hwidth : p.coeffBitWidth=18) (hlimit : p.coeffsBitLimit=8)
    (hshare : p.coeffSharing=true) (hdec : p.coeffDecimation=true) :
    ∃ plan, coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan ∧ CoeffGenStageDefaultStorage plan := by
  by_cases hlo : stage≤4
  · have hpow : (2:ℕ)^(stage-1) ≤ 8 := by
      have h := Nat.pow_le_pow_right (n:=2) (by omega) (show stage-1≤3 by omega)
      norm_num at h
      exact h
    have hrat : ((2^(stage-1):ℕ):ℚ) ≤ 8 := by exact_mod_cast hpow
    have hvol : ((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth ≤ (2:ℚ)^p.coeffsBitLimit := by
      push_cast at hrat
      rw [hwidth,hlimit]
      norm_num
      nlinarith
    obtain ⟨pl,hpl,hst,hpack,hbr⟩ :=
      coeffGenStage_shared_plan_exists p stage (by omega) hf hshare (by omega) hvol
    exact ⟨pl,hpl,Or.inl ⟨hst,hpack,Or.inl hbr⟩⟩
  · by_cases hshort : stage≤7
    · have hlo' : 16 ≤ (2:ℕ)^(stage-1) := by
        have h := Nat.pow_le_pow_right (n:=2) (by omega) (show 4 ≤ stage-1 by omega)
        norm_num at h
        exact h
      have hhi' : (2:ℕ)^(stage-1) ≤ 64 := by
        have h := Nat.pow_le_pow_right (n:=2) (by omega) (show stage-1≤6 by omega)
        norm_num at h
        exact h
      have hlow : (16:ℚ) ≤ ((2^(stage-1):ℕ):ℚ) := by exact_mod_cast hlo'
      have hhigh : ((2^(stage-1):ℕ):ℚ) ≤ 64 := by exact_mod_cast hhi'
      have hlarge : (2:ℚ)^p.coeffsBitLimit < ((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth := by
        push_cast at hlow
        rw [hwidth,hlimit]
        norm_num
        nlinarith
      have hsmall : ((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth ≤ (2^9*36 : ℚ)/2 := by
        push_cast at hhigh
        rw [hwidth]
        norm_num
        nlinarith
      have hcan : p.coeffBitWidth*2≤36 := by rw [hwidth]
      obtain ⟨pl,hpl,hst,hpack,hbr⟩ :=
        coeffGenStage_packed_plan_exists p stage (by omega) hf hshare (by omega) hlarge hsmall hcan
      exact ⟨pl,hpl,Or.inr (Or.inl ⟨hst,hpack,hbr⟩)⟩
    · by_cases hmid : stage≤10
      · have hlo' : 128 ≤ (2:ℕ)^(stage-1) := by
          have h := Nat.pow_le_pow_right (n:=2) (by omega) (show 7 ≤ stage-1 by omega)
          norm_num at h
          exact h
        have hhi' : (2:ℕ)^(stage-1) ≤ 512 := by
          have h := Nat.pow_le_pow_right (n:=2) (by omega) (show stage-1≤9 by omega)
          norm_num at h
          exact h
        have hlow : (128:ℚ) ≤ ((2^(stage-1):ℕ):ℚ) := by exact_mod_cast hlo'
        have hhigh : ((2^(stage-1):ℕ):ℚ) ≤ 512 := by exact_mod_cast hhi'
        have hlarge : (2:ℚ)^p.coeffsBitLimit < (((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth)/2 := by
          push_cast at hlow
          rw [hwidth,hlimit]
          norm_num
          nlinarith
        have hsmall : ((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth ≤ (2^9*36 : ℚ)/2 := by
          push_cast at hhigh
          rw [hwidth]
          norm_num
          nlinarith
        have hcan : p.coeffBitWidth*2≤36 := by rw [hwidth]
        obtain ⟨pl,hpl,hst,hpack,hbr⟩ :=
          coeffGenStage_packed_long_plan_exists p stage (by omega) hf hshare hdec (by omega) hlarge hsmall hcan
        exact ⟨pl,hpl,Or.inr (Or.inl ⟨hst,hpack,hbr⟩)⟩
      · by_cases hend : stage=11
        · subst stage
          have hlarge : (2:ℚ)^p.coeffsBitLimit < (((2^(11-1):ℕ):ℚ)*p.coeffBitWidth)/2 := by rw [hwidth,hlimit]; norm_num
          have hmid : (2^9*36 : ℚ)/2 < ((2^(11-1):ℕ):ℚ)*p.coeffBitWidth := by rw [hwidth]; norm_num
          have hmax : ((2^(11-1):ℕ):ℚ)*p.coeffBitWidth ≤ (2^9*36 : ℚ) := by rw [hwidth]; norm_num
          obtain ⟨pl,hpl,hst,hpack,hbr⟩ :=
            coeffGenStage_shared_reversion_plan_exists p 11 (by omega) hf hshare hdec (by omega) hlarge hmid hmax
          exact ⟨pl,hpl,Or.inl ⟨hst,hpack,Or.inr hbr⟩⟩
        · have hlo' : 2048 ≤ (2:ℕ)^(stage-1) := by
            have h := Nat.pow_le_pow_right (n:=2) (by omega) (show 11 ≤ stage-1 by omega)
            norm_num at h
            exact h
          have hlow : (2048:ℚ) ≤ ((2^(stage-1):ℕ):ℚ) := by exact_mod_cast hlo'
          have hlarge : (2:ℚ)^p.coeffsBitLimit < (((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth)/2 := by
            push_cast at hlow
            rw [hwidth,hlimit]
            norm_num
            nlinarith
          have hbig : (2^9*36 : ℚ) ≤ (((2^(stage-1):ℕ):ℚ)*p.coeffBitWidth)/2 := by
            push_cast at hlow
            rw [hwidth]
            norm_num
            nlinarith
          obtain ⟨pl,hpl,hst,hpack,hbr⟩ :=
            coeffGenStage_quarter_plan_exists p stage (by omega) hf hshare hdec (by omega) hlarge hbig
          exact ⟨pl,hpl,Or.inr (Or.inr ⟨hst,hpack,hbr⟩)⟩

end Casper.Blocks
