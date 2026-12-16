/- Numerical decoding of the actual wrapper's packed complex output ports.
The wrapper exposes unsigned packed words; its component binary point comes
from the source core format, not the packed bus metadata. -/
import CasperLean.Blocks.FftBiplexOutputFields
import CasperLean.FFT.BiplexComplexLocal

namespace Casper.FFT
open Casper Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Decode one physical packed complex output using the source's final width
and retained component binary point. This does not insert a downstream block. -/
def fbrOutputDecode (p : FftBiplexP) (word : ℕ) : ℂ :=
  biplexPackedComplex 1 (fftBiplexOutputBits p) (biplexCoreBinPt (fftBiplexCoreParams p)) word 0

/-- Splitting a packed complex lane preserves both decoded components, even
when the source packed word has unused high bits. -/
theorem biplexPackedComplex_field (n w word lane : ℕ) (bp : ℤ) (hl : lane<n) :
    biplexPackedComplex 1 w bp (field (List.replicate n (2*w)) word lane) 0=
      biplexPackedComplex n w bp word lane := by
  have hr := biplexField_pair n w word lane 0 hl (by omega)
  have hi := biplexField_pair n w word lane 1 hl (by omega)
  unfold biplexPackedComplex biplexComponent
  simpa using congrArg₂ (fun a b => biplexRatComplex (biplexDyadic bp (ofBits true w a))
    (biplexDyadic bp (ofBits true w b))) hr hi

/-- The actual final-stage decoder and physical wrapper field decoder agree
on the source's final format. -/
theorem fbrOutputDecode_field (p : FftBiplexP) (word lane : ℕ)
    (hl : lane<fftBiplexBusNum p) :
    fbrOutputDecode p (field (List.replicate (fftBiplexBusNum p) (2*fftBiplexOutputBits p)) word lane)=
      biplexDecodeComplex (fftBiplexCoreParams p) lane (fftBiplexCoreParams p).FFTSize word := by
  rw [fbrOutputDecode,biplexPackedComplex_field _ _ _ _ _ hl]
  unfold biplexDecodeComplex
  rw [fbrCore_output_width]
  rfl

/-- Physical stream/lane flattening selects exactly this packed bus lane. -/
theorem fbrOutputLane_lt (p : FftBiplexP) (s n : ℕ)
    (hs : s<p.nStreams) (hn : n<2*p.nInputs) :
    (s*(2*p.nInputs)+n)/2<fftBiplexBusNum p := by
  have hm := Nat.mul_le_mul_right (2*p.nInputs) (show s+1≤p.nStreams by omega)
  have hh : s*(2*p.nInputs)+n<2*fftBiplexBusNum p := by
    simp only [fftBiplexBusNum]
    nlinarith
  omega

/-- Exact actual wrapper result, its packed metadata, and its decoded complex
value, all at the same clock. The premise is only the current actual
unscrambler word, with the required width; no permutation claim is assumed. -/
theorem fftBiplex_sem_output_decoded (p : FftBiplexP) (d : FftBiplexRunDomain p)
    (fuel : ℕ) (ins : Array FbrStream) (T t s n : ℕ)
    (hs : s<p.nStreams) (hn : n<2*p.nInputs) (ht : t≤T) (hw : 0<fftBiplexOutputBits p)
    (v : TV) (hv : v.ty.w=fftBiplexBusNum p*(2*fftBiplexOutputBits p))
    (hx : ((fbrAt (fbrUnscrambler p ins T) T
      (if (s*(2*p.nInputs)+n)%2≠0 then 1 else 0))[t]?).getD none=some v) :
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplex p) ins T)[1+s*(2*p.nInputs)+n]?.bind (·[t]?)).getD none=some output ∧
      output.ty={w:=2*fftBiplexOutputBits p} ∧
      fbrOutputDecode p output.bits=biplexDecodeComplex (fftBiplexCoreParams p)
        ((s*(2*p.nInputs)+n)/2) (fftBiplexCoreParams p).FFTSize v.bits := by
  refine ⟨⟨{w:=2*fftBiplexOutputBits p},field (List.replicate (fftBiplexBusNum p)
    (2*fftBiplexOutputBits p)) v.bits ((s*(2*p.nInputs)+n)/2)⟩,?_,rfl,?_⟩
  · exact fftBiplex_sem_data_field p d fuel ins T t s n hs hn ht hw v hv hx
  · exact fbrOutputDecode_field p v.bits _ (fbrOutputLane_lt p s n hs hn)

/-- Option-valued decoded physical sample, suitable for composing with an
actual unscrambler output theorem. Missing samples have not been defaulted. -/
theorem fftBiplex_sem_output_complex (p : FftBiplexP) (d : FftBiplexRunDomain p)
    (fuel : ℕ) (ins : Array FbrStream) (T t s n : ℕ)
    (hs : s<p.nStreams) (hn : n<2*p.nInputs) (ht : t≤T) (hw : 0<fftBiplexOutputBits p)
    (v : TV) (hv : v.ty.w=fftBiplexBusNum p*(2*fftBiplexOutputBits p))
    (hx : ((fbrAt (fbrUnscrambler p ins T) T
      (if (s*(2*p.nInputs)+n)%2≠0 then 1 else 0))[t]?).getD none=some v) :
    (((Netlist.sem fuel (fftBiplex p) ins T)[1+s*(2*p.nInputs)+n]?.bind (·[t]?)).getD none).map
      (fun output => fbrOutputDecode p output.bits)=
        some (biplexDecodeComplex (fftBiplexCoreParams p) ((s*(2*p.nInputs)+n)/2)
          (fftBiplexCoreParams p).FFTSize v.bits) := by
  obtain ⟨output,hout,_,hdecode⟩ := fftBiplex_sem_output_decoded p d fuel ins T t s n hs hn ht hw v hv hx
  simp [hout,hdecode]

end Casper.FFT
