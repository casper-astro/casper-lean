/- Selected-source frame comparison with the minimal upstream suffix cutoff. -/
import CasperLean.Blocks.FftStageNSyncDistHistoryControl

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- A common isolated marker makes the real selectors equal; no data-history
condition is needed because both sides use exactly the same data streams. -/
theorem fsdInit_reset_history (p : FftStageNP) (x y : ℕ → ℕ)
    (rst : ℕ → Bool) (Creset T t0 t : ℕ)
    (hr : ∀ u, Creset ≤ u → u≤T → rst u=syncImpulse t0 u)
    (hreset : Creset≤t0) (ht : t≤T) (hf : fsdFrameStart p t0≤t) :
    fsdDataA p x y rst t=fsdDataA p x y (syncImpulse t0) t ∧
    fsdDataB p x y rst t=fsdDataB p x y (syncImpulse t0) t := by
  let K := fftStageNMuxLatency p+fftStageNFanLatency p+fftStageNDepth p
  let Kb := fftStageNMuxLatency p+fftStageNFanLatency p
  let sa := t-K
  let sb := t-Kb
  have hsa : t0+fftStageNFanLatency p+1 ≤ sa := by
    dsimp [sa,K,fsdFrameStart] at *; omega
  have hsb : t0+fftStageNFanLatency p+1 ≤ sb := by
    dsimp [sb,Kb,fsdFrameStart] at *; omega
  have hp : rst t0=true := by
    rw [hr t0 hreset (by dsimp [fsdFrameStart] at hf; omega)]
    simp [syncImpulse]
  have hsaT : sa ≤ T := by dsimp [sa]; omega
  have hsbT : sb ≤ T := by dsimp [sb]; omega
  have hselA := fsdInit_select_after_reset p rst (syncImpulse t0) Creset T t0 sa hr hp hreset hsaT hsa
  have hselB := fsdInit_select_after_reset p rst (syncImpulse t0) Creset T t0 sb hr hp hreset hsbT hsb
  constructor
  · rw [show t=sa+fftStageNMuxLatency p+fftStageNFanLatency p+fftStageNDepth p by
      dsimp [sa,K,fsdFrameStart] at *; omega,fsdDataA_retime,fsdDataA_retime]
    simp [hselA]
  · rw [show t=sb+fftStageNMuxLatency p+fftStageNFanLatency p by
      dsimp [sb,Kb,fsdFrameStart] at *; omega,fsdDataB_retime,fsdDataB_retime]
    simp [hselB]

/-- Under an isolated marker only the source-selected samples matter. Thus an
upstream stream need agree from the first frame sample, not one RAM depth earlier. -/
theorem fsdInit_pair_history (p : FftStageNP)
    (x y xr yr : ℕ → ℕ) (rst : ℕ → Bool) (Cdata Creset T t0 t : ℕ)
    (hx : ∀ u, Cdata ≤ u → u≤T → x u=xr u)
    (hy : ∀ u, Cdata ≤ u → u≤T → y u=yr u)
    (hr : ∀ u, Creset ≤ u → u≤T → rst u=syncImpulse t0 u)
    (hreset : Creset≤t0) (hdata : Cdata≤t0+1)
    (ht : t≤T) (hf : fsdFrameStart p t0≤t) :
    fsdDataA p x y rst t=fsdDataA p xr yr (syncImpulse t0) t ∧
    fsdDataB p x y rst t=fsdDataB p xr yr (syncImpulse t0) t := by
  have hrst := fsdInit_reset_history p x y rst Creset T t0 t hr hreset ht hf
  rw [hrst.1,hrst.2]
  let i := t-fsdFrameStart p t0
  have hi : fsdFrameStart p t0+i=t := by dsimp [i]; omega
  obtain ⟨b,j,hj,hfirst | hsecond⟩ := fsbFrame_offset_cases p i
  · rw [←hi,hfirst]
    simp only [←Nat.add_assoc]
    have h₁ := fsdFrame_pair_A p t0 b j hj x y
    have h₂ := fsdFrame_pair_A p t0 b j hj xr yr
    rw [h₁.1,h₁.2,h₂.1,h₂.2]
    have htime : fsdFrameStart p t0+(2*fftStageNDepth p*b+j) ≤ T := by
      rw [←hfirst,hi]; exact ht
    have hxt : t0+1+2*fftStageNDepth p*b+j≤T := by
      unfold fsdFrameStart at htime
      omega
    have hxu : t0+1+2*fftStageNDepth p*b+fftStageNDepth p+j≤T := by
      unfold fsdFrameStart at htime
      omega
    rw [hx _ (by omega) hxt,hx _ (by omega) hxu]
    exact ⟨rfl,rfl⟩
  · rw [←hi,hsecond]
    simp only [←Nat.add_assoc]
    have h₁ := fsdFrame_pair_B p t0 b j hj x y
    have h₂ := fsdFrame_pair_B p t0 b j hj xr yr
    rw [h₁.1,h₁.2,h₂.1,h₂.2]
    have htime : fsdFrameStart p t0+(2*fftStageNDepth p*b+fftStageNDepth p+j) ≤ T := by
      rw [←hsecond,hi]; exact ht
    have hyt : t0+1+2*fftStageNDepth p*b+j≤T := by
      unfold fsdFrameStart at htime
      omega
    have hyu : t0+1+2*fftStageNDepth p*b+fftStageNDepth p+j≤T := by
      unfold fsdFrameStart at htime
      omega
    rw [hy _ (by omega) hyt,hy _ (by omega) hyu]
    exact ⟨rfl,rfl⟩

end Casper.Blocks
