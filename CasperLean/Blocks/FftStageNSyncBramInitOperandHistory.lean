/- Source butterfly operands after a common marker, despite earlier histories. -/
import CasperLean.Blocks.FftStageNSyncBramInitTwiddleHistory

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- After the marker, the cyclic sync output has the isolated source pulse;
prior false or spurious pulses are forgotten by the actual countdown. -/
theorem fsbInit_bram_sync_history (p : FftStageNP) (rst : ℕ → Bool) (C T t0 : ℕ)
    (hr : ∀ s, C ≤ s → s≤T → rst s=syncImpulse t0 s) (hC : C≤t0) (_ht0 : t0≤T) :
    (∀ s, fsbInitMarker p t0 ≤ s → s≤T →
      fsbSync p rst s=fsbSync p (syncImpulse t0) s) ∧
    (fsbInitMarker p t0≤T → fsbSync p rst (fsbInitMarker p t0)=true) := by
  constructor
  · intro s hs hst
    rw [fsbInit_bram_sync_post_marker p rst C T t0 s hr hC hst hs,fsbSync_impulse]
    rfl
  · intro hm
    rw [fsbInit_bram_sync_post_marker p rst C T t0 _ hr hC hm (by omega)]
    simp [syncImpulse]

/-- Both commutated data streams match the reference throughout the complete
post-marker frame despite earlier independent data and reset histories. -/
theorem fsbInit_bram_pair_history (p : FftStageNP)
    (x y xr yr : ℕ → ℕ) (rst : ℕ → Bool) (Cdata Creset T t0 s : ℕ)
    (hx : ∀ u, Cdata ≤ u → u≤T → x u=xr u)
    (hy : ∀ u, Cdata ≤ u → u≤T → y u=yr u)
    (hr : ∀ u, Creset ≤ u → u≤T → rst u=syncImpulse t0 u)
    (hreset : Creset≤t0) (hdata : Cdata+fftStageNDepth p≤t0+1)
    (hs : s≤T) (hf : fsbFrameStart p t0 ≤ s) :
    fsbDataA p x y rst s=fsbDataA p xr yr (syncImpulse t0) s ∧
    fsbDataB p x y rst s=fsbDataB p xr yr (syncImpulse t0) s := by
  have hp : rst t0=true := by
    rw [hr t0 hreset (by unfold fsbFrameStart at hf; omega)]
    simp [syncImpulse]
  exact fsbInit_bram_data_history p x y xr yr rst (syncImpulse t0) Cdata Creset T t0 s
    hx hy hr hp hreset hdata hs hf

/-- Stage-two twiddle operands are identical after the complete twiddle delay,
including its real delayed selector and saturating negation. -/
theorem fsbInit_bram_two_operands_history (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTwoDomain p word)
    (x y xr yr : ℕ → ℕ) (rst : ℕ → Bool) (Cdata Creset T t0 t : ℕ)
    (hx : ∀ u, Cdata ≤ u → u≤T → x u=xr u)
    (hy : ∀ u, Cdata ≤ u → u≤T → y u=yr u)
    (hr : ∀ u, Creset ≤ u → u≤T → rst u=syncImpulse t0 u)
    (hreset : Creset≤t0) (hdata : Cdata+fftStageNDepth p≤t0+1)
    (ht : t≤T) (hc : fsbFrameStart p t0+butterflyStageTwoLatency (fftStageNButterfly p)≤t) :
    fsbTwoOperandA p x y rst t=fsbTwoOperandA p xr yr (syncImpulse t0) t ∧
    fsbTwoOperandB p x y rst t=fsbTwoOperandB p xr yr (syncImpulse t0) t := by
  let S := fsbFrameStart p t0
  let R := fsbInitMarker p t0
  let L := butterflyStageTwoLatency (fftStageNButterfly p)
  have hSR : S=R+1 := by simp [S,R,fsbFrameStart,fsbInitMarker]
  have hrt : R≤T := by dsimp [R,S,fsbFrameStart,fsbInitMarker] at *; omega
  have hs := fsbInit_bram_sync_history p rst Creset T t0 hr hreset (by dsimp [R,fsbInitMarker] at hrt; omega)
  have hp : fsbSync p rst R=true := hs.2 hrt
  have hb : ∀ u, S ≤ u → u≤T → fsbDataB p x y rst u=fsbDataB p xr yr (syncImpulse t0) u := by
    intro u hu hut
    exact (fsbInit_bram_pair_history p x y xr yr rst Cdata Creset T t0 u hx hy hr hreset hdata hut hu).2
  have hca : L≤t := by dsimp [S,L] at *; omega
  have he := fsbInit_bram_pair_history p x y xr yr rst Cdata Creset T t0 (t-L)
    hx hy hr hreset hdata (by omega) (by dsimp [S,L] at *; omega)
  constructor
  · simpa [fsbTwoOperandA,butterflyStageTwoA,delayed,hca,L] using he.1
  · unfold fsbTwoOperandB
    apply fsbInit_stageTwoB_history (fftStageNButterfly p) d.data.sync d.mca d.alignment
      (fsbDataB p x y rst) (fsbDataB p xr yr (syncImpulse t0))
      (fsbSync p rst) (fsbSync p (syncImpulse t0)) S R T t hb hs.1 hp ht
    rw [←hSR,max_self]
    exact hc

/-- Table twiddle operands use the exact source ROM values after their
physical address/counter and conversion latencies, with no ideal coefficient. -/
theorem fsbInit_bram_table_operands_history (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTableDomain p word) (q : BusConvertQuant) (o : Ovf)
    (x y xr yr : ℕ → ℕ) (rst : ℕ → Bool) (Cdata Creset T t0 t : ℕ)
    (hx : ∀ u, Cdata ≤ u → u≤T → x u=xr u)
    (hy : ∀ u, Cdata ≤ u → u≤T → y u=yr u)
    (hr : ∀ u, Creset ≤ u → u≤T → rst u=syncImpulse t0 u)
    (hreset : Creset≤t0) (hdata : Cdata+fftStageNDepth p≤t0+1)
    (ht : t≤T) (hc : fsbFrameStart p t0+butterflyGeneralTableLatency (fftStageNButterfly p)≤t) :
    fsbTableA p x y rst t=fsbTableA p xr yr (syncImpulse t0) t ∧
    fsbTableB p q o x y rst t=fsbTableB p q o xr yr (syncImpulse t0) t := by
  let S := fsbFrameStart p t0
  let R := fsbInitMarker p t0
  let L := butterflyGeneralTableLatency (fftStageNButterfly p)
  let tp := butterflyTwiddleParams (fftStageNButterfly p)
  have hSR : S=R+1 := by simp [S,R,fsbFrameStart,fsbInitMarker]
  have hrt : R≤T := by dsimp [R,S,fsbFrameStart,fsbInitMarker] at *; omega
  have hs := fsbInit_bram_sync_history p rst Creset T t0 hr hreset (by dsimp [R,fsbInitMarker] at hrt; omega)
  have hp : fsbSync p rst R=true := hs.2 hrt
  have hb : ∀ u, S ≤ u → u≤T → (fsbPackedB p x y rst u).bits=(fsbPackedB p xr yr (syncImpulse t0) u).bits := by
    intro u hu hut
    exact (fsbInit_bram_pair_history p x y xr yr rst Cdata Creset T t0 u hx hy hr hreset hdata hut hu).2
  have hca : L≤t := by dsimp [S,L] at *; omega
  have he := fsbInit_bram_pair_history p x y xr yr rst Cdata Creset T t0 (t-L)
    hx hy hr hreset hdata (by omega) (by dsimp [S,L] at *; omega)
  constructor
  · simpa [fsbTableA,butterflyGeneralTableA,fsbPackedA,delayed,hca,L] using he.1
  · have hv := fsbInit_table_output_history tp (by simpa [tp,butterflyTwiddleParams,fftStageNButterfly] using d.data.sync)
      p.FFTStage d.stage_lower (by simpa [tp,butterflyTwiddleParams,fftStageNButterfly] using d.stage_upper) q o
      (fsbPackedB p x y rst) (fsbPackedB p xr yr (syncImpulse t0))
      (fsbSync p rst) (fsbSync p (syncImpulse t0)) S R T t hb hs.1 hp ht (by
        rw [←hSR,max_self]; exact hc)
    simpa [fsbTableB,butterflyGeneralTableB,tp] using congrArg TV.bits hv

end Casper.Blocks
