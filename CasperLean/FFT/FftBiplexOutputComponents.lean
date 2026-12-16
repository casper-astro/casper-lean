/- An explicitly attached downstream c_to_ri block on a physical FFT output.
The actual fft_biplex graph itself continues to expose packed complex words. -/
import CasperLean.FFT.BiplexCToRiDecode

namespace Casper.FFT
open Casper Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Execute a separate c_to_ri on one actual FFT wrapper output stream.
`q=0` is real and `q=1` imaginary; this downstream block has zero latency. -/
def fbrOutputComponents (p : FftBiplexP) (fuel : ℕ) (ins : Array FbrStream)
    (T s n : ℕ) : Array FbrStream :=
  (cToRi (fftBiplexOutputBits p) (biplexCoreBinPt (fftBiplexCoreParams p)).toNat).run
    #[fbrAt (Netlist.sem fuel (fftBiplex p) ins T) T (1+s*(2*p.nInputs)+n)] T

/-- The separately attached real/imaginary outputs have the source signed
width/BP and decode to the same current packed unscrambler lane. -/
theorem fbrOutputComponents_decoded (p : FftBiplexP) (d : FftBiplexRunDomain p)
    (fuel : ℕ) (ins : Array FbrStream) (T t s n q : ℕ)
    (hs : s<p.nStreams) (hn : n<2*p.nInputs) (hq : q<2) (ht : t≤T)
    (hw : 0<fftBiplexOutputBits p) (hb : 0≤biplexCoreBinPt (fftBiplexCoreParams p))
    (v : TV) (hv : v.ty.w=fftBiplexBusNum p*(2*fftBiplexOutputBits p))
    (hx : ((fbrAt (fbrUnscrambler p ins T) T
      (if (s*(2*p.nInputs)+n)%2≠0 then 1 else 0))[t]?).getD none=some v) :
    ∃ output : TV,
      ((fbrOutputComponents p fuel ins T s n)[q]?.bind (·[t]?)).getD none=some output ∧
      output.ty={w:=fftBiplexOutputBits p,arith:=.signed,bp:=biplexCoreBinPt (fftBiplexCoreParams p)} ∧
      (biplexDyadic output.ty.bp output.val:ℝ)=
        let z := biplexDecodeComplex (fftBiplexCoreParams p) ((s*(2*p.nInputs)+n)/2)
          (fftBiplexCoreParams p).FFTSize v.bits
        if q=0 then z.re else z.im := by
  obtain ⟨packed,hpacked,hty,hdecode⟩ := fftBiplex_sem_output_decoded p d fuel ins T t s n hs hn ht hw v hv hx
  let input := #[fbrAt (Netlist.sem fuel (fftBiplex p) ins T) T (1+s*(2*p.nInputs)+n)]
  have hi : (input[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=2*fftBiplexOutputBits p},packed.bits⟩ := by
    have he : packed=⟨{w:=2*fftBiplexOutputBits p},packed.bits⟩ := by cases packed; simp_all
    change ((fbrAt (Netlist.sem fuel (fftBiplex p) ins T) T
      (1+s*(2*p.nInputs)+n))[t]?).getD none=_
    rw [fbrAt,run_sample_default,←he]
    exact hpacked
  obtain ⟨output,hout,hot,hd⟩ := biplexCToRi_run_decoded (fftBiplexOutputBits p)
    (biplexCoreBinPt (fftBiplexCoreParams p)).toNat T t q packed.bits input ht hq hi
  have hbp : ((biplexCoreBinPt (fftBiplexCoreParams p)).toNat:ℤ)=
      biplexCoreBinPt (fftBiplexCoreParams p) := Int.toNat_of_nonneg hb
  refine ⟨output,hout,?_,?_⟩
  · simpa only [hbp] using hot
  · rw [hbp] at hd
    change (biplexDyadic output.ty.bp output.val:ℝ)=
      if q=0 then (fbrOutputDecode p packed.bits).re else (fbrOutputDecode p packed.bits).im at hd
    rw [hdecode] at hd
    exact hd

end Casper.FFT
