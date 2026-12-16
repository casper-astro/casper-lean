/- Actual twiddle operands with only first-frame upstream agreement. -/
import CasperLean.Blocks.FftStageNSyncDistHistoryData

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

/-- Stage-two twiddle operands are identical after the complete twiddle delay,
including its real delayed selector and saturating negation. -/
theorem fsdInit_two_operands_history (p : FftStageNP)
    (d : FftStageNSyncDistTwoDomain p)
    (x y xr yr : ℕ → ℕ) (rst : ℕ → Bool) (Cdata Creset T t0 t : ℕ)
    (hx : ∀ u, Cdata ≤ u → u≤T → x u=xr u)
    (hy : ∀ u, Cdata ≤ u → u≤T → y u=yr u)
    (hr : ∀ u, Creset ≤ u → u≤T → rst u=syncImpulse t0 u)
    (hreset : Creset≤t0) (hdata : Cdata≤t0+1)
    (ht : t≤T) (hc : fsdFrameStart p t0+butterflyStageTwoLatency (fftStageNButterfly p)≤t) :
    fsdTwoOperandA p x y rst t=fsdTwoOperandA p xr yr (syncImpulse t0) t ∧
    fsdTwoOperandB p x y rst t=fsdTwoOperandB p xr yr (syncImpulse t0) t := by
  let S := fsdFrameStart p t0
  let R := fsdInitMarker p t0
  let L := butterflyStageTwoLatency (fftStageNButterfly p)
  have hSR : S=R+1 := by simp [S,R,fsdFrameStart,fsdInitMarker]
  have hrt : R≤T := by dsimp [R,S,fsdFrameStart,fsdInitMarker] at *; omega
  have hs := fsdInit_sync_history p rst Creset T t0 hr hreset
  have hp : fsdSync p rst R=true := hs.2 hrt
  have hb : ∀ u, S ≤ u → u≤T → fsdDataB p x y rst u=fsdDataB p xr yr (syncImpulse t0) u := by
    intro u hu hut
    exact (fsdInit_pair_history p x y xr yr rst Cdata Creset T t0 u hx hy hr hreset hdata hut hu).2
  have hca : L≤t := by dsimp [S,L] at *; omega
  have he := fsdInit_pair_history p x y xr yr rst Cdata Creset T t0 (t-L)
    hx hy hr hreset hdata (by omega) (by dsimp [S,L] at *; omega)
  constructor
  · simpa [fsdTwoOperandA,butterflyStageTwoA,delayed,hca,L] using he.1
  · unfold fsdTwoOperandB
    apply fsbInit_stageTwoB_history (fftStageNButterfly p) d.synchronous d.mca_pos d.latency_legal
      (fsdDataB p x y rst) (fsdDataB p xr yr (syncImpulse t0))
      (fsdSync p rst) (fsdSync p (syncImpulse t0)) S R T t hb hs.1 hp ht
    rw [←hSR,max_self]
    exact hc

/-- Table twiddle operands use the exact source ROM values after their
physical address/counter and conversion latencies, with no ideal coefficient. -/
theorem fsdInit_table_operands_history (p : FftStageNP)
    (d : FftStageNSyncDistTableDomain p) (q : BusConvertQuant) (o : Ovf)
    (x y xr yr : ℕ → ℕ) (rst : ℕ → Bool) (Cdata Creset T t0 t : ℕ)
    (hx : ∀ u, Cdata ≤ u → u≤T → x u=xr u)
    (hy : ∀ u, Cdata ≤ u → u≤T → y u=yr u)
    (hr : ∀ u, Creset ≤ u → u≤T → rst u=syncImpulse t0 u)
    (hreset : Creset≤t0) (hdata : Cdata≤t0+1)
    (ht : t≤T) (hc : fsdFrameStart p t0+butterflyGeneralTableLatency (fftStageNButterfly p)≤t) :
    fsdTableOperandA p x y rst t=fsdTableOperandA p xr yr (syncImpulse t0) t ∧
    fsdTableOperandB p q o x y rst t=fsdTableOperandB p q o xr yr (syncImpulse t0) t := by
  let S := fsdFrameStart p t0
  let R := fsdInitMarker p t0
  let L := butterflyGeneralTableLatency (fftStageNButterfly p)
  let tp := butterflyTwiddleParams (fftStageNButterfly p)
  have hSR : S=R+1 := by simp [S,R,fsdFrameStart,fsdInitMarker]
  have hrt : R≤T := by dsimp [R,S,fsdFrameStart,fsdInitMarker] at *; omega
  have hs := fsdInit_sync_history p rst Creset T t0 hr hreset
  have hp : fsdSync p rst R=true := hs.2 hrt
  have hb : ∀ u, S ≤ u → u≤T → (fsdPackedB p x y rst u).bits=(fsdPackedB p xr yr (syncImpulse t0) u).bits := by
    intro u hu hut
    exact (fsdInit_pair_history p x y xr yr rst Cdata Creset T t0 u hx hy hr hreset hdata hut hu).2
  have hca : L≤t := by dsimp [S,L] at *; omega
  have he := fsdInit_pair_history p x y xr yr rst Cdata Creset T t0 (t-L)
    hx hy hr hreset hdata (by omega) (by dsimp [S,L] at *; omega)
  constructor
  · simpa [fsdTableOperandA,butterflyGeneralTableA,fsdPackedA,delayed,hca,L] using he.1
  · have hv := fsbInit_table_output_history tp (by simpa [tp,butterflyTwiddleParams,fftStageNButterfly] using d.synchronous)
      p.FFTStage d.stage_lower (by simpa [tp,butterflyTwiddleParams,fftStageNButterfly] using d.stage_upper) q o
      (fsdPackedB p x y rst) (fsdPackedB p xr yr (syncImpulse t0))
      (fsdSync p rst) (fsdSync p (syncImpulse t0)) S R T t hb hs.1 hp ht (by
        rw [←hSR,max_self]; exact hc)
    simpa [fsdTableOperandB,butterflyGeneralTableB,tp] using congrArg TV.bits hv

end Casper.Blocks
