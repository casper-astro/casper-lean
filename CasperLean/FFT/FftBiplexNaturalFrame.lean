/- Natural-frame retiming of the actual mixed-memory core at the unscrambler. -/
import CasperLean.Blocks.BiplexCplxUnscramblerNatural
import CasperLean.FFT.BiplexMixedNatural
import CasperLean.FFT.FftBiplexOutputDecode
import CasperLean.Blocks.FftBiplexUnscramblerValues

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- First natural-bin output after the original physical input marker. -/
def fbrOutputFrameStart (p : FftBiplexP) (t0 : ℕ) : ℕ :=
  let c := fftBiplexCoreParams p
  bcuOutputFrameStart (fftBiplexUnscramblerParams p) (t0+biplexCoreSyncLatency c c.FFTSize)

/-- Source index recovery at the actual core marker selects the exact final
mixed-memory local sample, in natural frequency/polarization order. -/
theorem fbrCore_unscr_source_index (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p)) (hn : 0<p.FFTSize)
    (q : BusConvertQuant) (o : Ovf) (v : Bool → ℕ → ℕ → TV) (shift : ℕ → ℕ)
    (t0 frame : ℕ) (j : Fin (2^p.FFTSize)) (out : Bool) :
    let c := fftBiplexCoreParams p
    let u := fftBiplexUnscramblerParams p
    let marker := t0+biplexCoreSyncLatency c c.FFTSize
    let trace := biplexCoreSyncTrace c q o (fbrPacked p v false) (fbrPacked p v true)
      shift (syncImpulse t0) c.FFTSize
    bcuInputFrame u marker frame trace.a trace.b
      (2^(p.FFTSize-1)*(if out then 1 else 0)+reverseBits (p.FFTSize-1) (j.val%2^(p.FFTSize-1)))
      (j.val/2^(p.FFTSize-1))=
      biplexUnscrambleFrame (p.FFTSize-1)
        (biplexMixedLocalTrace c q o (fbrPacked p v false) (fbrPacked p v true) shift t0) frame j.val out := by
  let c := fftBiplexCoreParams p
  have hsize : p.FFTSize-1+1=p.FFTSize := by omega
  have hb : j.val<2^((p.FFTSize-1)+1) := by simpa only [hsize] using j.isLt
  have hp : j.val/2^(p.FFTSize-1)<2 := Nat.div_lt_of_lt_mul (by simpa [pow_succ] using hb)
  dsimp only
  rw [biplexUnscrambleFrame_index (p.FFTSize-1) _ frame j.val hb out,hsize]
  have h := biplexMixedCoreRetimed_eq_local c d q o (fbrPacked p v false) (fbrPacked p v true)
    shift t0 c.FFTSize
    (2^p.FFTSize*frame+2^(p.FFTSize-1)*(if out then 1 else 0)+
      reverseBits (p.FFTSize-1) (j.val%2^(p.FFTSize-1)))
    (j.val/2^(p.FFTSize-1)) (by omega) hp
  simpa [bcuInputFrame,biplexMixedCoreRetimed,biplexMachineFrameStart,
    fftBiplexUnscramblerParams,c,fftBiplexCoreParams,Nat.mul_comm,Nat.add_assoc] using h

/-- The actual nested unscrambler emits the natural-bin mixed-memory frame.
All data, sync, RAM and permutation dependencies come from physical inputs. -/
theorem fbrUnscrambler_mixed_frame (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p)) (hn : 3 ≤ p.FFTSize)
    (he : p.syncEnableDefault=true) (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (t0 frame : ℕ) (j : Fin (2^p.FFTSize))
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift) (out : Bool)
    (ht : fbrOutputFrameStart p t0+frame*2^p.FFTSize+j.val ≤ T) :
    let c := fftBiplexCoreParams p
    ((fbrAt (fbrUnscrambler p ins T) T (if out then 1 else 0))[
      fbrOutputFrameStart p t0+frame*2^p.FFTSize+j.val]?).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams c (c.FFTSize+1))},
        biplexUnscrambleFrame (p.FFTSize-1)
          (biplexMixedLocalTrace c q o (fbrPacked p v false) (fbrPacked p v true) shift t0) frame j.val out⟩ := by
  have h := fbrUnscrambler_index p d hn he hc q o hq ho ins T tyShift v shift t0 frame j H G out ht
  dsimp only at h ⊢
  rw [fbrCore_unscr_source_index p d (by omega) q o v shift t0 frame j out] at h
  exact h

/-- A physical FFT data port decodes to the natural-bin mixed-memory source
frame, after the actual bus splitter. The source's packed metadata and all
initialization/domain premises are preserved. -/
theorem fftBiplex_sem_natural_frame (p : FftBiplexP) (dr : FftBiplexRunDomain p)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p)) (hn : 3 ≤ p.FFTSize)
    (he : p.syncEnableDefault=true) (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (t0 frame : ℕ) (j : Fin (2^p.FFTSize)) (stream port : ℕ)
    (hs : stream<p.nStreams) (hp : port<2*p.nInputs)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (ht : fbrOutputFrameStart p t0+frame*2^p.FFTSize+j.val ≤ T) :
    let c := fftBiplexCoreParams p
    let lane := (stream*(2*p.nInputs)+port)/2
    let out := decide ((stream*(2*p.nInputs)+port)%2≠0)
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplex p) ins T)[1+stream*(2*p.nInputs)+port]?.bind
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
  have hx := fbrUnscrambler_mixed_frame p d hn he hc q o hq ho ins T tyShift v shift t0 frame j H G out ht
  have hv : word.ty.w=fftBiplexBusNum p*(2*fftBiplexOutputBits p) := fbrCore_output_packed_width p
  obtain ⟨output,houtput,hty,hdecode⟩ := fftBiplex_sem_output_decoded p dr fuel ins T _ stream port hs hp ht
    (fbrOutputBits_pos p d) word hv (by simpa only [out,decide_eq_true_eq] using hx)
  refine ⟨output,houtput,hty,?_⟩
  rw [hdecode]
  have hm := biplexUnscrambleFrame_decode c lane (p.FFTSize-1) frame j.val source out
  have hsize : p.FFTSize-1+1=c.FFTSize := by change p.FFTSize-1+1=p.FFTSize; omega
  rw [hsize] at hm
  exact hm.symm

end Casper.FFT
