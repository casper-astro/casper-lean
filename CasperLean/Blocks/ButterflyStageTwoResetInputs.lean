/- The actual stage-two butterfly child accepts the Boolean reset from sync_delay. -/
import CasperLean.Blocks.ButterflyStageTwoInputs
import CasperLean.Blocks.TwiddleStageTwoResetOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Width/presence conditions for source data and the genuine Boolean reset tag. -/
structure ButterflyStageTwoSyncPrefix (p : ButterflyP) (ins : Array (Array (Option TV))) (T : ℕ)
    (tyA tyB : Ty) (a b : ℕ → ℕ) (rst : ℕ → Bool) : Prop where
  aWidth : tyA.w=2*p.nInputs*p.inputBitWidth
  bWidth : tyB.w=2*p.nInputs*p.inputBitWidth
  aPresent : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none=some ⟨tyA,a s⟩
  bPresent : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨tyB,b s⟩
  resetPresent : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (rst s))

theorem butterflyStageTwo_syncTV_normalized_prefix (p : ButterflyP)
    (ins : Array (Array (Option TV))) (T : ℕ) (tyA tyB : Ty) (a b : ℕ → ℕ) (rst : ℕ → Bool)
    (H : ButterflyStageTwoSyncPrefix p ins T tyA tyB a b rst) :
    ButterflyStageTwoSyncPrefix p (butterflyTwiddleInputs ins T) T tyA tyB a b rst := by
  refine ⟨H.aWidth,H.bWidth,?_,?_,?_⟩
  · intro s hs; rw [butterflyTwiddleInputs_sample ins T 0 s (by omega) hs]; exact H.aPresent s hs
  · intro s hs; rw [butterflyTwiddleInputs_sample ins T 1 s (by omega) hs]; exact H.bPresent s hs
  · intro s hs; rw [butterflyTwiddleInputs_sample ins T 2 s (by omega) hs]; exact H.resetPresent s hs

/-- Actual ordinary A delay and counter-selected, saturated stage-two B rotation. -/
theorem butterflyStageTwo_syncTV_prefix (p : ButterflyP) (ha : p.async=false)
    (hc : p.coeffs=[0,1]) (hstep : p.stepPeriod=p.FFTSize-2)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth) (hbp : p.binPtIn ≤ p.inputBitWidth)
    (hfft : 2 ≤ p.FFTSize) (hm : 0<twiddleStageTwoMca (butterflyTwiddleParams p))
    (hl : 2 ≤ p.bramLatency+p.multLatency+butterflyPassAddL p)
    (q o : ℤ) (ins : Array (Array (Option TV))) (T : ℕ)
    (tyA tyB : Ty) (a b : ℕ → ℕ) (rst : ℕ → Bool)
    (H : ButterflyStageTwoSyncPrefix p ins T tyA tyB a b rst) :
    ButterflyTwiddlePrefix p q o (butterflyStageTwoTwSem p) ins T
      tyA {w:=2*p.nInputs*p.inputBitWidth} (butterflyStageTwoA p a) (butterflyStageTwoB p b rst) := by
  have HI := butterflyStageTwo_syncTV_normalized_prefix p ins T tyA tyB a b rst H
  have htype := butterflyStageTwo_type p hc hstep
  have hl' : 2 ≤ (butterflyTwiddleParams p).bramLatency+(butterflyTwiddleParams p).multLatency+
      (butterflyTwiddleParams p).addLatency := by simpa [butterflyTwiddleParams,butterflyPassAddL] using hl
  refine ⟨H.aWidth,?_,?_,?_⟩
  · simp [butterflyArithmeticBWidth,htype]
  · intro s hs
    rw [butterflyRunTwiddle_sample p q o (butterflyStageTwoTwSem p) ins T 0 s (by omega)]
    have h := twiddleStageTwoRunStreams_a_value (butterflyTwiddleParams p)
      (butterflyTwiddleInputs ins T) T tyA a HI.aPresent s hs
    simpa [butterflyStageTwoTwSem,butterflyStageTwoA,butterflyStageTwoLatency] using h
  · intro s hs
    rw [butterflyRunTwiddle_sample p q o (butterflyStageTwoTwSem p) ins T 1 s (by omega)]
    have h := twiddleStageTwo_sem_data_syncTV (butterflyTwiddleParams p) ha hn hw hbp hfft rfl hm hl'
      (butterflyTwiddleInputs ins T) T tyB b H.bWidth HI.bPresent rst HI.resetPresent 64 s hs
    rw [twiddleStageTwo_sem (butterflyTwiddleParams p) (by change p.nInputs≠0; omega) rfl hm hl'] at h
    have hv : twiddleStageTwoData (butterflyTwiddleParams p) b rst (fun _ => false) s=
        ⟨{w:=2*p.nInputs*p.inputBitWidth},butterflyStageTwoB p b rst s⟩ := by
      rw [←butterflyStageTwoData_ty p b rst s]
      rfl
    rw [hv] at h
    exact h

/-- Source sync remains Boolean and follows ordinary stage-two latency. -/
theorem butterflyStageTwo_syncTV_sync_prefix (p : ButterflyP)
    (ins : Array (Array (Option TV))) (T : ℕ) (tyA tyB : Ty) (a b : ℕ → ℕ) (rst : ℕ → Bool)
    (H : ButterflyStageTwoSyncPrefix p ins T tyA tyB a b rst) (q o : ℤ) :
    ∀ s ≤ T, ((butterflyRunTwiddle p q o (butterflyStageTwoTwSem p) ins T)[2]?.bind (·[s]?)).getD none=
      some ⟨{w:=1,bool:=true},butterflyStageTwoSync p rst s⟩ := by
  intro s hs
  rw [butterflyRunTwiddle_sample p q o (butterflyStageTwoTwSem p) ins T 2 s (by omega)]
  have HI := butterflyStageTwo_syncTV_normalized_prefix p ins T tyA tyB a b rst H
  have h := twiddleStageTwoRunStreams_sync_value (butterflyTwiddleParams p)
    (butterflyTwiddleInputs ins T) T {w:=1,bool:=true} (fun u => if rst u then 1 else 0) HI.resetPresent s hs
  simpa [butterflyStageTwoTwSem,butterflyStageTwoSync,butterflyStageTwoLatency] using h

end Casper.Blocks
