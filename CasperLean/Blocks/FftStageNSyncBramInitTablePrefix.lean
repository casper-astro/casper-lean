/- Actual table butterfly prefix, allowing unrestricted initialized RAM startup. -/
import CasperLean.Blocks.FftStageNSyncBramInitTableSync
import CasperLean.Blocks.FftStageNSyncBramInitTwo
import CasperLean.Blocks.FftStageNSyncBramTableUnified

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The original twiddle input routing preserves the unbounded data words. -/
theorem fsbTableRaw_butterfly_inputs (p : ButterflyP) (ins : Array TGStream) (T : ℕ)
    (a b : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FsbTableRawSyncPrefix (butterflyTwiddleParams p) ins T a b rst) :
    FsbTableRawSyncPrefix (butterflyTwiddleParams p) (butterflyTwiddleInputs ins T) T a b rst where
  aPresent := by intro s hs; rw [butterflyTwiddleInputs_sample ins T 0 s (by omega) hs]; exact H.aPresent s hs
  bPresent := by intro s hs; rw [butterflyTwiddleInputs_sample ins T 1 s (by omega) hs]; exact H.bPresent s hs
  resetPresent := by intro s hs; rw [butterflyTwiddleInputs_sample ins T 2 s (by omega) hs]; exact H.resetPresent s hs

/-- Both actual table-twiddle operands, without an initial packed-word fit assumption. -/
theorem fsbTableRaw_twiddle_prefix (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams (butterflyTwiddleParams p)) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf) (ofl : ℤ)
    (ins : Array TGStream) (T : ℕ) (a b : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FsbTableRawSyncPrefix (butterflyTwiddleParams p) ins T a b rst) :
    ButterflyTwiddlePrefix p q.code ofl (butterflyGeneralTableTwSem p stage plan q o) ins T
      {w:=2*p.nInputs*p.inputBitWidth} {w:=2*p.nInputs*(p.inputBitWidth+1)}
      (delayed (butterflyGeneralTableLatency p) 0 (fsbTableRawA (butterflyTwiddleParams p) a b rst))
      (fun s => (fsbTableRawOutput (butterflyTwiddleParams p) stage q o a b rst s).bits) := by
  have HI := fsbTableRaw_butterfly_inputs p ins T a b rst H
  refine ⟨rfl,by simp [butterflyArithmeticBWidth,butterflyGeneralTable_type p stage d],?_,?_⟩
  · intro s hs
    rw [butterflyRunTwiddle_sample p _ _ _ ins T 0 s (by omega)]
    have h := (fsbTableRaw_sync_values (butterflyTwiddleParams p) (by simpa [butterflyTwiddleParams] using d.synchronous)
      stage d.table plan hp storage q o (butterflyTwiddleInputs ins T) T s a b rst HI hs).1
    simpa [butterflyGeneralTableTwSem,butterflyTwiddleParams,tgDataWidth,butterflyGeneralTableLatency] using h
  · intro s hs
    rw [butterflyRunTwiddle_sample p _ _ _ ins T 1 s (by omega)]
    have h := (fsbTableRaw_sync_values (butterflyTwiddleParams p) (by simpa [butterflyTwiddleParams] using d.synchronous)
      stage d.table plan hp storage q o (butterflyTwiddleInputs ins T) T s a b rst HI hs).2
    have hv : fsbTableRawOutput (butterflyTwiddleParams p) stage q o a b rst s =
        ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},(fsbTableRawOutput (butterflyTwiddleParams p) stage q o a b rst s).bits⟩ := by
      have ht := butterflyGeneralTableB_ty p stage q o (fsbTableRawBTV (butterflyTwiddleParams p) a b rst) rst s
      change (fsbTableRawOutput (butterflyTwiddleParams p) stage q o a b rst s).ty=_ at ht
      cases hv : fsbTableRawOutput (butterflyTwiddleParams p) stage q o a b rst s with
      | mk ty bits => simp only [hv] at ht; cases ht; rfl
    rw [hv] at h
    exact h

/-- Arbitrary RAM initialization still supplies present, correctly tagged inputs. -/
theorem fsbInitTable_child_prefix (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTableDomain p word) (init : ℕ → Ty → List ℕ)
    (ins : Array FSBStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramPrefix p ins T x y rst) :
    FsbTableRawSyncPrefix (butterflyTwiddleParams (fftStageNButterfly p))
      (fsbInitButterflyInputs p word init ins T) T (fsbInitSecond p word init ins T)
      (fsbInitBypass p word init ins T x rst) (fsbSync p rst) where
  aPresent := by
    intro s hs
    simpa [butterflyTwiddleParams,fftStageNButterfly,tgDataWidth,fsdPackedWidth] using
      (fsbInitButterflyInputs_all p word d.data init ins T x y rst H.aPresent H.bPresent H.resetPresent s hs).1
  bPresent := by
    intro s hs
    simpa [butterflyTwiddleParams,fftStageNButterfly,tgDataWidth,fsdPackedWidth] using
      (fsbInitButterflyInputs_all p word d.data init ins T x y rst H.aPresent H.bPresent H.resetPresent s hs).2
  resetPresent := by intro s hs; exact fsbInitButterflyInputs_sync p word init ins T rst H.resetPresent s hs

end Casper.Blocks
