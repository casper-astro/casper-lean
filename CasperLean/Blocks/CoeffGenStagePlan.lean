/- Exact arbitrary FFT-stage lookup plan and generated parent semantics. -/
import CasperLean.Blocks.CoeffGenStageLemmas
import CasperLean.Blocks.CoeffGenTablePlanBridge
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def coeffGenStageParams (p : CoeffGenP) (stage : ℕ) : CoeffGenP :=
 {p with coeffs:=coeffGenStageCoeffs stage, stepPeriod:=p.FFTSize-stage}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- Every legal stage has a successful source plan with the exact fraction-one mask.
The source's storage and packing choices remain as calculated by its original logic. -/
theorem coeffGenStage_plan (p : CoeffGenP) (stage : ℕ) (hs : 2 ≤ stage) (hf : stage ≤ p.FFTSize) :
    ∃ pl, coeffGenTablePlan (coeffGenStageParams p stage) = .ok pl ∧ pl.inorder=true ∧ pl.tableBits=stage-1 ∧
      pl.cosinParams.lookup "fraction"=some "1" ∧
      pl.cosinParams.lookup "table_bits"=some (toString (stage-1)) ∧
      pl.cosinParams.lookup "output0"=some "cos" ∧
      pl.cosinParams.lookup "output1"=some "-sin" ∧
      pl.cosinParams.lookup "phase"=some "0" ∧
      pl.cosinParams.lookup "indep_theta"=none ∧
      pl.cosinParams.lookup "n_bits"=some (toString p.coeffBitWidth) ∧
      pl.cosinParams.lookup "bin_pt"=some (toString (p.coeffBitWidth-1)) ∧
      pl.cosinParams.lookup "bram_latency"=some (toString p.bramLatency) ∧
      pl.cosinParams.lookup "add_latency"=some (toString p.addLatency) ∧
      pl.cosinParams.lookup "mux_latency"=some "1" ∧
      pl.cosinParams.lookup "neg_latency"=some "0" ∧
      pl.cosinParams.lookup "conv_latency"=some (toString p.convLatency) ∧
      pl.cosinParams.lookup "misc"=some (Prim.onOff (p.misc ∨ p.async)) := by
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
    repeat' first | exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | split
/-- The finite source coefficient vector has the shape required by the table initializer. -/
theorem coeffGenStage_as_cons (p : CoeffGenP) (stage : ℕ) (hs : 2 ≤ stage) :
    ∃ a b cs, (coeffGenStageParams p stage).coeffs = a::b::cs := by
  have hl : 2 ≤ (coeffGenStageCoeffs stage).length := (coeffGenStageCoeffs_length stage hs).2
  cases h : coeffGenStageCoeffs stage with
  | nil =>
    rw [h] at hl
    simp at hl
  | cons a rest =>
    rw [h] at hl
    cases ht : rest with
    | nil =>
      rw [ht] at hl
      simp at hl
    | cons b cs => exact ⟨a,b,cs,by simpa [coeffGenStageParams,ht] using h⟩

/-- Any successfully computed stage plan is the actual source drawing. -/
theorem coeffGenStage_generate (p : CoeffGenP) (stage : ℕ) (hs : 2 ≤ stage) (hf : stage ≤ p.FFTSize)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan) :
    coeffGen (coeffGenStageParams p stage) override =
      .ok (coeffGenTableDrawing (coeffGenStageParams p stage) plan override) := by
  obtain ⟨a,b,cs,hcs⟩ := coeffGenStage_as_cons p stage hs
  apply coeffGenTable_generate (coeffGenStageParams p stage) a b cs
    (by simp [coeffGenStageParams]; omega) hcs override plan hp

/-- Actual source generator and optimized runner for arbitrary legal FFT-stage tables. -/
theorem coeffGenStage_sem (p : CoeffGenP) (stage : ℕ) (hs : 2 ≤ stage) (hf : stage ≤ p.FFTSize)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (fuel T : ℕ) (ins : Array CGTableStream) :
    Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) override) ins T =
      coeffGenTableRunStreams ⟨coeffGenStageParams p stage,plan,override⟩ ins T := by
  rw [coeffGenStage_generate p stage hs hf override plan hp]
  exact coeffGenTableDrawing_run ⟨coeffGenStageParams p stage,plan,override⟩ ins T


/-- Each legal stage has a concrete source-generated lookup drawing and its exact run.
No successful-plan or child-semantics hypothesis is required. -/
theorem coeffGenStage_sem_exists (p : CoeffGenP) (stage : ℕ) (hs : 2 ≤ stage) (hf : stage ≤ p.FFTSize)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (fuel T : ℕ) (ins : Array CGTableStream) :
    ∃ plan, coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan ∧
      plan.inorder=true ∧ plan.tableBits=stage-1 ∧
      Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) override) ins T =
        coeffGenTableRunStreams ⟨coeffGenStageParams p stage,plan,override⟩ ins T := by
  obtain ⟨plan,hplan,hinorder,hbits,_⟩ := coeffGenStage_plan p stage hs hf
  exact ⟨plan,hplan,hinorder,hbits,coeffGenStage_sem p stage hs hf override plan hplan fuel T ins⟩

end Casper.Blocks
