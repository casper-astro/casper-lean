/- Actual output sync of the resolved eight-point source wrapper. -/
import CasperLean.FFT.FftBiplexEightResolvedOut

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- The real unscrambler preserves a single core marker with its source
latency. The physical sync is high exactly one cycle before the first output
frame and low at every other observed cycle, including startup. -/
theorem fftBiplexEightResolvedOuter_sem_sync
    (core : Except String (Netlist BiplexNode))
    (d : FftBiplexCoreSourceRunDomain fftBiplexEightP core)
    (fuel : ℕ) (ins : Array FbrStream) (T t0 : ℕ) (x y : ℕ → ℕ)
    (H : FftBiplexEightResolvedCorePrefix core ins T t0 x y)
    (t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (fftBiplexCoreSource fftBiplexEightP core) ins T)[0]?.bind
      (·[t]?)).getD none =
      some (syncTV (syncImpulse (fbrOutputFrameStart fftBiplexEightP t0-1) t)) := by
  let u := fftBiplexUnscramblerParams fftBiplexEightP
  let marker := fftBiplexEightCoreMarker t0
  have hs (s : ℕ) (hst : s≤T) :
      ((fbsUnscrInputs fftBiplexEightP core ins T)[2]?.bind (·[s]?)).getD none =
        some (syncTV (decide (s=marker))) := by
    rw [fbsUnscrInputs_sample fftBiplexEightP core ins T 2 s (by omega)]
    exact H.syncPresent s hst
  have h := biplexCplxUnscrambler_sem_sync_impulse u (by decide) rfl rfl
    64 (fbsUnscrInputs fftBiplexEightP core ins T) T marker hs t ht
  have htime : marker+2^u.FFTSize+bcuReorderValidDelay u false+2 =
      fbrOutputFrameStart fftBiplexEightP t0-1 := by
    change marker+2^u.FFTSize+bcuReorderValidDelay u false+2 =
      (marker+1+2^u.FFTSize+bcuReorderValidDelay u false+2)-1
    have haux (a b L : ℕ) : a+b+L+2=(a+1+b+L+2)-1 := by omega
    exact haux _ _ _
  rw [htime] at h
  rw [fftBiplexCoreSource_sem_sync fftBiplexEightP core d]
  change ((fbrAt (fbsUnscrambler fftBiplexEightP core ins T) T 2)[t]?).getD none=_
  rw [fbsUnscrambler_child_sample fftBiplexEightP core ins T 2 t (by omega)]
  exact h

/-- The same exact marker on one-based physical sync port one. -/
theorem fftBiplexEightResolvedOuter_out_sync
    (core : Except String (Netlist BiplexNode))
    (d : FftBiplexCoreSourceRunDomain fftBiplexEightP core)
    (x : Bool → ℕ → ℕ) (fuel t0 t : ℕ)
    (H : FftBiplexEightResolvedCorePrefix core
      (fftBiplexEightInputs x t t0) t t0 (x false) (x true)) :
    (fftBiplexCoreSourceRaw fftBiplexEightP core).out
      (fftBiplexEightPortInput x t0) fuel 1 t =
      some (syncTV (syncImpulse (fbrOutputFrameStart fftBiplexEightP t0-1) t)) := by
  rw [fftBiplexEightResolvedOuter_out_eq_sem core d]
  exact fftBiplexEightResolvedOuter_sem_sync core d fuel _ t t0
    (x false) (x true) H t (by rfl)

end Casper.FFT
