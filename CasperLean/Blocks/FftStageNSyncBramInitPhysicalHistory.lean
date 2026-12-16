/- The actual initialized BRAM stage at a later marker, with prior histories free. -/
import CasperLean.Blocks.FftStageNSyncBramInitOutputHistory

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

/-- All three initialized branches are the real source BRAM selection. -/
theorem fsbInitDomain_usesBram (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramInitDomain p word) :
    fftStageNUsesBram p=true := by
  cases d with
  | pass h => exact h.use_bram
  | two h => exact h.use_bram
  | table h => exact h.use_bram

/-- At the real output-frame clock, the actual initialized stage computes the
source local recurrence of a reference stream. Its data and reset histories
need agree only after separate explicit cutoffs. The true source RAM warmup,
table/phase latency and dynamic shift clock are retained. -/
theorem fftStageNSyncBramInit_sem_frame_history (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramInitDomain p word) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t0 index port : ℕ) (ins : Array FSBStream) (x y xr yr shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (Cdata Creset : ℕ)
    (hx : ∀ u, Cdata ≤ u → u≤T → x u=xr u) (hy : ∀ u, Cdata ≤ u → u≤T → y u=yr u)
    (hr : ∀ u, Creset ≤ u → u≤T → rst u=syncImpulse t0 u)
    (hreset : Creset≤t0) (hdata : Cdata+fftStageNDepth p≤t0+1)
    (ht : fsbFrameStart p t0+index+fsnSyncLatency p≤T) (hp : port<2)
    (hcut : fsbInitSourceCutoff p≤fsbFrameStart p t0+index+fsnSyncLatency p) :
    ((Netlist.sem fuel (.ok (fftStageNSyncBramInitGraph p word init).clean) ins T)[port]?.bind
      (·[fsbFrameStart p t0+index+fsnSyncLatency p]?)).getD none=
    some (biplexLocalNow p q o index (biplexLocalShift p shift (fsbFrameStart p t0+index))
      (biplexLocalPairA p (fun i r => if r=0 then xr (t0+1+i) else yr (t0+1+i)) index)
      (biplexLocalPairB p (fun i r => if r=0 then xr (t0+1+i) else yr (t0+1+i)) index) port) := by
  let t := fsbFrameStart p t0+index+fsnSyncLatency p
  have huse := fsbInitDomain_usesBram p word d
  have he := fsbInit_bram_output_history p word d q o x y xr yr shift rst Cdata Creset T t0 t port
    hx hy hr hreset hdata ht (by dsimp [t]; omega)
  have hlocal := biplexMixed_stage_frame p (fsbInitDomain_sync p word d) q o xr yr shift t0 index port
  rw [fftStageNSyncBramInit_sem_data_after p word d init q o hq ho fuel T t port ins x y shift rst
      H tyShift hsw hshift hv ht hp hcut,
    fftStageN_sync_sem_data p (fsbInitDomain_sync p word d) q o hq ho fuel T t port ins x y shift rst
      H tyShift hsw hshift hv ht hp,he]
  simpa [t,biplexMixedFrameStart,huse] using congrArg some hlocal

/-- The same late frame for the actual source-suffix graph bound to resolved
matrix columns. Numeric translation remains an explicit external boundary. -/
theorem fftStageNSyncBramSourceBound_sem_frame_history (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramInitDomain p word) (out : BusSpramTranslationOutput)
    (hcols : out.columns=busSpramZeroCount (fftStageNBramParams p) word)
    (hrows : out.rows=fftStageNDepth p) (hn : 0<out.columns)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t0 index port : ℕ) (ins : Array FSBStream) (x y xr yr shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (Cdata Creset : ℕ)
    (hx : ∀ u, Cdata ≤ u → u≤T → x u=xr u) (hy : ∀ u, Cdata ≤ u → u≤T → y u=yr u)
    (hr : ∀ u, Creset ≤ u → u≤T → rst u=syncImpulse t0 u)
    (hreset : Creset≤t0) (hdata : Cdata+fftStageNDepth p≤t0+1)
    (ht : fsbFrameStart p t0+index+fsnSyncLatency p≤T) (hp : port<2)
    (hcut : fsbInitSourceCutoff p≤fsbFrameStart p t0+index+fsnSyncLatency p) :
    ((Netlist.sem fuel (.ok (fsbRaw (fftStageNSyncBramSourceBound p word out hcols)).clean) ins T)[port]?.bind
      (·[fsbFrameStart p t0+index+fsnSyncLatency p]?)).getD none=
    some (biplexLocalNow p q o index (biplexLocalShift p shift (fsbFrameStart p t0+index))
      (biplexLocalPairA p (fun i r => if r=0 then xr (t0+1+i) else yr (t0+1+i)) index)
      (biplexLocalPairB p (fun i r => if r=0 then xr (t0+1+i) else yr (t0+1+i)) index) port) := by
  rw [fftStageNSyncBramSourceBound_eq p word out hcols hrows hn]
  exact fftStageNSyncBramInit_sem_frame_history p word d (fsbSourceInit p word out hcols)
    q o hq ho fuel T t0 index port ins x y xr yr shift rst H tyShift hsw hshift hv
    Cdata Creset hx hy hr hreset hdata ht hp hcut

end Casper.Blocks
