/- Physical natural-bin FFT outputs after an actual source-initialized core.
Arbitrary initial RAM words and earlier sync histories are retained. -/
import CasperLean.Blocks.FftBiplexInitUnscramblerValues
import CasperLean.Blocks.FftBiplexCoreSourceFields
import CasperLean.Blocks.FftBiplexCoreSourceRun

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- A physical FFT data port decodes to the natural-bin mixed-memory source
frame, after the actual bus splitter. The source's packed metadata and all
initialization/domain premises are preserved. -/
theorem fftBiplexInitSource_sem_natural_frame_history (p : FftBiplexP) (dr : FftBiplexRunDomain p)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p)) (hn : 3 ≤ p.FFTSize)
    (he : p.syncEnableDefault=true) (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (rst : ℕ → Bool) (t0 frame : ℕ) (j : Fin (2^p.FFTSize)) (stream port : ℕ)
    (hs : stream<p.nStreams) (hp : port<2*p.nInputs)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst)
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (warm : biplexCoreInitWarmup (fftBiplexCoreParams p) ≤ t0)
    (hr : ∀ t, t0 ≤ t → t ≤ T → rst t=syncImpulse t0 t)
    (ht : fbrOutputFrameStart p t0+frame*2^p.FFTSize+j.val ≤ T) :
    let c := fftBiplexCoreParams p
    let lane := (stream*(2*p.nInputs)+port)/2
    let out := decide ((stream*(2*p.nInputs)+port)%2≠0)
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplexInitSource p plan) ins T)[1+stream*(2*p.nInputs)+port]?.bind
        (·[fbrOutputFrameStart p t0+frame*2^p.FFTSize+j.val]?)).getD none=some output ∧
      output.ty={w:=2*fftBiplexOutputBits p} ∧
      fbrOutputDecode p output.bits=
        biplexUnscrambleFrame (p.FFTSize-1)
          (biplexMixedObservedComplex c q o (fbrPacked p v false) (fbrPacked p v true)
            shift t0 lane) frame j.val out := by
  let c := fftBiplexCoreParams p
  let lane := (stream*(2*p.nInputs)+port)/2
  let out := decide ((stream*(2*p.nInputs)+port)%2≠0)
  let source := biplexMixedLocalTrace c q o (fbrPacked p v false) (fbrPacked p v true) shift t0
  let word : TV := ⟨{w:=fsdPackedWidth (biplexCoreStageParams c (c.FFTSize+1))},
    biplexUnscrambleFrame (p.FFTSize-1) source frame j.val out⟩
  have hx := fbsUnscrambler_init_mixed_frame p d plan hn he hc q o hq ho
    ins T tyShift v shift rst t0 frame j H G warm hr out ht
  have hv : word.ty.w=fftBiplexBusNum p*(2*fftBiplexOutputBits p) := fbrCore_output_packed_width p
  let output : TV := ⟨{w:=2*fftBiplexOutputBits p},
    Casper.field (List.replicate (fftBiplexBusNum p) (2*fftBiplexOutputBits p)) word.bits lane⟩
  refine ⟨output,?_,rfl,?_⟩
  · rw [fftBiplexInitSource_sem_data p dr d plan q o hq ho fuel ins T stream port hs hp]
    change ((fbrAt (fbsSplit p (biplexCoreInitSource c plan) ins T out) T lane)[
      fbrOutputFrameStart p t0+frame*2^p.FFTSize+j.val]?).getD none=some output
    exact fbsSplit_physical_value p _ ins T _ stream port hs hp ht
      (fbrOutputBits_pos p d) word hv (by simpa only [out,decide_eq_true_eq] using hx)
  · change fbrOutputDecode p (Casper.field _ word.bits lane)=_
    rw [fbrOutputDecode_field p word.bits lane (fbrOutputLane_lt p stream port hs hp)]
    have hm := biplexUnscrambleFrame_decode c lane (p.FFTSize-1) frame j.val source out
    have hsize : p.FFTSize-1+1=c.FFTSize := by change p.FFTSize-1+1=p.FFTSize; omega
    rw [hsize] at hm
    exact hm.symm

/-- The physical sync output marks the first natural-bin frame one cycle
before its first data sample, after the genuine late input marker. -/
theorem fftBiplexInitSource_sem_sync_history (p : FftBiplexP) (dr : FftBiplexRunDomain p)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p))
    (hn : 3 ≤ p.FFTSize) (he : p.syncEnableDefault=true)
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (rst : ℕ → Bool) (marker : ℕ)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst)
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (warm : biplexCoreInitWarmup (fftBiplexCoreParams p) ≤ marker)
    (hr : ∀ t, marker ≤ t → t ≤ T → rst t=syncImpulse marker t)
    (t : ℕ) (hm : fbrOutputFrameStart p marker≤t+1) (ht : t≤T) :
    ((Netlist.sem fuel (fftBiplexInitSource p plan) ins T)[0]?.bind (·[t]?)).getD none=
      some (syncTV (syncImpulse (fbrOutputFrameStart p marker-1) t)) := by
  rw [fftBiplexInitSource_sem_sync p dr d plan q o hq ho fuel ins T]
  exact fbsUnscrambler_init_sync p d plan hn he hc q o hq ho ins T tyShift v shift rst marker
    H G warm hr t hm ht

end Casper.FFT
