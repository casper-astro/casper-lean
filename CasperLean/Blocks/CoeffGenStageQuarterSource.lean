/- Reachable unpacked quarter-cycle layout after the source decimates. -/
import CasperLean.Blocks.CoeffGenStagePlan
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- The source retains an unpacked quarter-cycle BRAM when the decimated
volume is at least one full BRAM. -/
theorem coeffGenStage_quarter_plan_exists (p : CoeffGenP) (stage : ℕ) (hs : 2 ≤ stage) (hf : stage ≤ p.FFTSize)
    (hshare : p.coeffSharing=true) (hdec : p.coeffDecimation=true) (hlong : 6<stage-1)
    (hlarge : (2:ℚ)^p.coeffsBitLimit < (((2^(stage-1):ℕ):ℚ) * p.coeffBitWidth)/2)
    (hbig : (2^9*36 : ℚ) ≤ (((2^(stage-1):ℕ):ℚ) * p.coeffBitWidth)/2) :
    ∃ pl, coeffGenTablePlan (coeffGenStageParams p stage) = .ok pl ∧
      pl.cosinParams.lookup "store"=some "2" ∧
      pl.cosinParams.lookup "pack"=some "off" ∧
      pl.cosinParams.lookup "bram"=some "BRAM" := by
  let n := 2^(stage-1)
  have hn : 2≤n := by simpa [n] using (coeffGenStageCoeffs_length stage hs).2
  have hphase := coeffGenConsecutive_phase n hn
  have hlog := coeffGen_log2Pow2_pow (stage-1)
  cases ha : p.async <;> cases hm : p.misc
  all_goals
    simp only [coeffGenTablePlan,coeffGenStageParams,coeffGenStageCoeffs_eq,coeffGenConsecutive_length,
      ha,hm,bind,Except.bind,pure,Except.pure,throw,MonadExcept.throw,throwThe,MonadExceptOf.throw]
    dsimp [n] at hphase
    simp_rw [coeffGenConsecutive_inorder]
    simp only [↓reduceIte]
    try simp_rw [hphase.2.2.2]
    try simp_rw [hphase.1]
    simp only [Int.cast_zero,zero_div,Rat.den_zero,zero_sub,true_and]
    have hp : (2:ℤ)^(stage-1) ≠ 0 := by positivity
    have hmul : (((2^(p.FFTSize-(p.FFTSize-stage)) : ℤ) : ℚ) /
        (((2:ℤ)^(stage-1)) : ℚ)) = 2 := by
      rw [show p.FFTSize-(p.FFTSize-stage)=stage by omega,
        show stage=stage-1+1 by omega,pow_succ]
      push_cast
      have hz : (2:ℚ)^(stage-1) ≠ 0 := by positivity
      field_simp
    simp only [Int.cast_pow,Int.cast_ofNat] at hmul ⊢
    simp only [hp,↓reduceIte,hlog,hmul,coeffGen_log2Pow2_two,
      ne_eq,not_true_eq_false,not_false_eq_true,true_and,false_and,true_or,
      Bool.false_eq_true,Int.toNat_natCast]
    simp only [mul_zero,show (0:ℚ).floor=0 by decide,Int.cast_zero,zero_div,neg_zero,
      Int.reduceLE,true_and]
    have hvolgt : (2:ℚ)^(stage-1)*2*p.coeffBitWidth/2/2 > (2:ℚ)^p.coeffsBitLimit := by
      push_cast at hlarge
      nlinarith
    have hnlt : ¬((2:ℚ)^(stage-1)*2*p.coeffBitWidth/2/2 / (2^9*36) < 1) := by
      push_cast at hbig
      norm_num at hbig ⊢
      nlinarith
    have hnpack : ¬((2:ℚ)^(stage-1)*2*p.coeffBitWidth/2/2 / (2^9*36) ≤ 1/2) := by
      push_cast at hbig
      norm_num at hbig ⊢
      nlinarith
    simp only [Nat.cast_pow,Nat.cast_ofNat] at hvolgt hnlt hnpack ⊢
    have hpq1 : pow2q 1 = 2 := by norm_num [pow2q]
    simp only [hshare,hdec,hlong,hvolgt,hnlt,hnpack,hpq1,
      Int.reduceSub,true_and,and_false,↓reduceIte]
    exact ⟨_,rfl,rfl,rfl,rfl⟩
end Casper.Blocks
