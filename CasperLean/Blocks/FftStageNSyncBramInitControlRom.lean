/- Late actual twiddle/ROM control after arbitrary earlier reset history. -/
import CasperLean.Blocks.FftStageNSyncBramInitControlFrame

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The real BRAM sync marker is one cycle before the source paired frame. -/
def fsbInitMarker (p : FftStageNP) (t0 : ℕ) : ℕ :=
  t0+fftStageNMuxLatency p+2*fftStageNFanLatency p+2*p.bramLatency+fftStageNDepth p

/-- All earlier reset pulses are forgotten by the actual cyclic sync child
before the later marker, provided the finite input suffix has settled. -/
theorem fsbInit_bram_sync_post_marker (p : FftStageNP) (rst : ℕ → Bool) (C T t0 t : ℕ)
    (h : ∀ s, C ≤ s → s≤T → rst s=syncImpulse t0 s) (h0 : C≤t0)
    (ht : t≤T) (hm : fsbInitMarker p t0≤t) :
    fsbSync p rst t=syncImpulse (fsbInitMarker p t0) t := by
  rw [fsbInit_bram_sync_isolated p rst C T t0 t h ht (by dsimp [fsbInitMarker] at hm; omega)]
  rfl

/-- A shared post-history reset makes the actual stage-two twiddle selector
forget its previous counter history after the real BRAM reset register. -/
theorem fsbInit_stageTwo_select_after_reset (p : TwiddleP) (ha : p.async=false)
    (x y : ℕ → Bool) (R T t : ℕ)
    (he : ∀ s, R ≤ s → s≤T → x s=y s) (hr : x R=true)
    (ht : t≤T) (hc : R+p.bramLatency+1≤t) :
    twiddleStageTwoSelect p x (fun _ => false) t=
      twiddleStageTwoSelect p y (fun _ => false) t := by
  let rx := delayed p.bramLatency false x
  let ry := delayed p.bramLatency false y
  let R' := R+p.bramLatency
  have hs : ∀ s, R' ≤ s → s≤T → rx s=ry s := by
    intro s hs hst
    exact fsbInit_delayed_suffix p.bramLatency R T s false x y he hst hs
  have hx : rx R'=true := by simp [rx,R',hr]
  have h := fsbInit_phase_common_reset (p.FFTSize-1) rx ry R' T t hs hx ht (by dsimp [R']; omega)
  have hfalse : delayed p.bramLatency false (fun _ => false)=(fun _ => false) := by
    funext s; simp [delayed]
  simpa [twiddleStageTwoSelect,twiddleStageTwoRunPhase,ha,rx,ry,hfalse] using congrArg (fun n : ℕ => n / 2^(p.FFTSize-2)%2) h

/-- The bit-reversed physical ROM address is independent of earlier reset
history after a shared source reset. -/
theorem fsbInit_coeff_address_after_reset (p : CoeffGenP) (ha : p.async=false) (stage : ℕ)
    (x y : ℕ → Bool) (R T t : ℕ)
    (he : ∀ s, R ≤ s → s≤T → x s=y s) (hr : x R=true)
    (ht : t≤T) (hc : R+1≤t) :
    coeffGenStageAddress p stage x (fun _ => false) t=
      coeffGenStageAddress p stage y (fun _ => false) t := by
  have h := fsbInit_phase_common_reset (stage-1+(p.FFTSize-stage)) x y R T t he hr ht hc
  simp only [coeffGenStageAddress,ha]
  rw [h]

/-- Every source-selected stock coefficient ROM branch has identical settled
machine values once that common reset has crossed the real ROM latency. No
ideal trigonometric equality or earlier control-history match is used. -/
theorem fsbInit_coeff_value_after_reset (p : CoeffGenP) (ha : p.async=false) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage≤p.FFTSize) (x y : ℕ → Bool) (R T t : ℕ)
    (he : ∀ s, R ≤ s → s≤T → x s=y s) (hr : x R=true)
    (ht : t≤T) (hc : R+1+coeffGenStageLatency p stage≤t) :
    coeffGenStageDefaultValue p stage x (fun _ => false) t=
      coeffGenStageDefaultValue p stage y (fun _ => false) t := by
  have hl : coeffGenStageLatency p stage≤t := by omega
  rw [coeffGenStageDefaultValue_after p stage hs hf x (fun _ => false) t hl,
    coeffGenStageDefaultValue_after p stage hs hf y (fun _ => false) t hl,
    fsbInit_coeff_address_after_reset p ha stage x y R T (t-coeffGenStageLatency p stage)
      he hr (by omega) (by omega)]

end Casper.Blocks
