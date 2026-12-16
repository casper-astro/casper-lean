/- Mixed-memory stage suffix after a common real isolated marker. -/
import CasperLean.Blocks.FftStageNSyncInitStage
import CasperLean.Blocks.BiplexCoreSyncLatency

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

/-- Either actual source memory choice has its first paired sample one cycle
after the corresponding commutator sync pulse. -/
theorem fsnInit_frame_start (p : FftStageNP) (t0 : ℕ) :
    biplexMixedFrameStart p t0=t0+fsnCommutatorLatency p+1 := by
  cases hb : fftStageNUsesBram p <;>
    simp [biplexMixedFrameStart,fsnCommutatorLatency,fsbFrameStart,fsdFrameStart,hb,Nat.add_assoc]

/-- Pure stage output after earlier input data and reset histories converge.
The physical source-selected memory path and twiddle/shift clocks remain. -/
theorem fsnInit_output_history (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncInitDomain p word) (q : BusConvertQuant) (o : Ovf)
    (x y xr yr shift : ℕ → ℕ) (rst : ℕ → Bool) (Cdata Creset T t0 t port : ℕ)
    (hx : ∀ u, Cdata ≤ u → u≤T → x u=xr u) (hy : ∀ u, Cdata ≤ u → u≤T → y u=yr u)
    (hr : ∀ u, Creset ≤ u → u≤T → rst u=syncImpulse t0 u)
    (hreset : Creset≤t0) (hdata : Cdata≤t0+1)
    (ht : t≤T) (hc : biplexMixedFrameStart p t0+fsnSyncLatency p≤t) :
    fsnOutput p q o x y shift rst t port=fsnOutput p q o xr yr shift (syncImpulse t0) t port := by
  cases hb : fftStageNUsesBram p
  · apply fsdInit_output_history p (fsnInitDomain_dist p word d hb) q o x y xr yr shift rst
      Cdata Creset T t0 t port hx hy hr hreset hdata ht
    simpa [biplexMixedFrameStart,hb] using hc
  · apply fsbInit_bram_output_history_sharp p word (fsnInitDomain_bram p word d hb) q o x y xr yr shift rst
      Cdata Creset T t0 t port hx hy hr hreset hdata ht
    simpa [biplexMixedFrameStart,hb] using hc

/-- Once the real source countdown and butterfly sync pipeline have passed a
shared later marker, output sync has the exact isolated-marker sequence. -/
theorem fsnInit_sync_history (p : FftStageNP) (rst : ℕ → Bool) (Creset T t0 t : ℕ)
    (hr : ∀ u, Creset ≤ u → u≤T → rst u=syncImpulse t0 u)
    (hreset : Creset≤t0) (ht : t≤T) (hc : t0+fsnStageLatency p≤t) :
    fsnSync p rst t=syncImpulse (t0+fsnStageLatency p) t := by
  let L := fsnSyncLatency p
  let s := t-L
  have hl : L≤t := by dsimp [L,fsnStageLatency,fsnCommutatorLatency] at *; omega
  have hs : s≤T := by dsimp [s]; omega
  have he : fsnSyncSource p rst s=fsnSyncSource p (syncImpulse t0) s := by
    cases hb : fftStageNUsesBram p
    · have hmark : fsdInitMarker p t0 ≤ s := by
        dsimp [s,L,fsnStageLatency,fsnCommutatorLatency,fsdInitMarker] at *
        simp only [hb,Bool.false_eq_true,↓reduceIte] at *
        omega
      have h := fsdInit_sync_history p rst Creset T t0 hr hreset
      simpa [fsnSyncSource,hb] using h.1 s hmark hs
    · have hmark : fsbInitMarker p t0 ≤ s := by
        dsimp [s,L,fsnStageLatency,fsnCommutatorLatency,fsbInitMarker] at *
        simp only [hb,↓reduceIte] at *
        omega
      have h := fsbInit_bram_sync_history p rst Creset T t0 hr hreset (by omega)
      simpa [fsnSyncSource,hb] using h.1 s hmark hs
  have hs' : fsnSync p rst t=fsnSync p (syncImpulse t0) t := by
    simp [fsnSync,delayed,hl,L,s,he]
  rw [hs',fsnSync_impulse]

/-- All late physical data samples match the reference stage, even if both
upstream histories were arbitrary before the marker. -/
theorem fsnInit_sem_data_history (p : FftStageNP) (word : ℕ) (d : FftStageNSyncInitDomain p word)
    (init : ℕ → Ty → List ℕ) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSBStream) (x y xr yr shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (Cdata Creset t0 : ℕ)
    (hx : ∀ u, Cdata ≤ u → u≤T → x u=xr u) (hy : ∀ u, Cdata ≤ u → u≤T → y u=yr u)
    (hr : ∀ u, Creset ≤ u → u≤T → rst u=syncImpulse t0 u)
    (hreset : Creset≤t0) (hdata : Cdata≤t0+1)
    (ht : t≤T) (hp : port<2) (hc : fsnInitCutoff p≤t) (hm : t0+fsnStageLatency p+1≤t) :
    ((Netlist.sem fuel (fsnInitStage p word init) ins T)[port]?.bind (·[t]?)).getD none=
      some (fsnOutput p q o xr yr shift (syncImpulse t0) t port) := by
  rw [fsnInit_sem_data_after p word d init q o hq ho fuel T t port ins x y shift rst H tyShift hsw hshift hv ht hp hc,
    fsnInit_output_history p word d q o x y xr yr shift rst Cdata Creset T t0 t port hx hy hr hreset hdata ht (by
      rw [fsnInit_frame_start]; dsimp [fsnStageLatency] at *; omega)]

/-- Sync likewise agrees only after the physical marker and initialized-memory
cutoff; arbitrary earlier spurious pulses are not suppressed or assumed away. -/
theorem fsnInit_sem_sync_history (p : FftStageNP) (word : ℕ) (d : FftStageNSyncInitDomain p word)
    (init : ℕ → Ty → List ℕ) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSBStream) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncPrefix p ins T x y rst) (Creset t0 : ℕ)
    (hr : ∀ u, Creset ≤ u → u≤T → rst u=syncImpulse t0 u)
    (hreset : Creset≤t0) (ht : t≤T) (hc : fsnInitCutoff p≤t) (hm : t0+fsnStageLatency p≤t) :
    ((Netlist.sem fuel (fsnInitStage p word init) ins T)[3]?.bind (·[t]?)).getD none=
      some (syncTV (syncImpulse (t0+fsnStageLatency p) t)) := by
  rw [fsnInit_sem_sync_after p word d init q o hq ho fuel T t ins x y rst H ht hc,
    fsnInit_sync_history p rst Creset T t0 t hr hreset ht hm]

end Casper.Blocks
