/- Finite-cone bound for the actual physical core sample. -/
import CasperLean.FFT.BiplexCoreError
import CasperLean.FFT.BiplexErrorCone

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The physical core sample needs bounds only at the finite stage/time/port
sites that can influence this output. All arithmetic, scaling, ROM, and
overflow effects remain in the actual decoded residual at each site. -/
theorem fbrUnscrInputs_dft_error_cone_norm (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (hd : ∀ j<(fftBiplexCoreParams p).FFTSize,
      fftStageNUsesBram (biplexCoreStageParams (fftBiplexCoreParams p) (j+1))=false)
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (t0 lane s frame pol time port : ℕ)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (hsize : p.FFTSize=s+1) (ω : ℂ) (hω : HalfNeg (s+1) ω)
    (hl : pol<2) (htime : time<2^s) (hp : port<2)
    (hT : biplexMachineFrameStart (fftBiplexCoreParams p) t0 (fftBiplexCoreParams p).FFTSize+
      (2^(s+1)*frame+2^s*pol+time)≤T) (ε : ℕ → ℝ)
    (hres : let c := fftBiplexCoreParams p
      let M := biplexLocalObservedComplex c q o (fbrPacked p v false) (fbrPacked p v true) shift t0 lane
      ∀ k t r, (k,t,r)∈biplexResidualCone (s+1) 1 (2^(s+1)*frame+2^s*pol+time) port →
        ‖biplexObservedResidual (s+1) ω M k t r‖≤ε k) :
    let c := fftBiplexCoreParams p
    let i := 2^(s+1)*frame+2^s*pol+time
    let t := biplexMachineFrameStart c t0 c.FFTSize+i
    ∃ word : TV, ((fbrUnscrInputs p ins T)[port]?.bind (·[t]?)).getD none=some word ∧
      ‖biplexDecodeComplex c lane (s+1) word.bits -
        dft (2^(s+1)) ω (fun n => fbrPhysicalComplex p v lane t0 pol (2^(s+1)*frame+n))
          (biplexOutputBin s time port)‖≤biplexResidualBudget ε (s+1) := by
  have h := fbrUnscrInputs_dft_error p d hd hc q o hq ho ins T tyShift v shift t0 lane
    s frame pol time port H G hsize ω hω hl htime hp hT
  dsimp only at h hres ⊢
  obtain ⟨word,hword,herr⟩ := h
  refine ⟨word,hword,?_⟩
  rw [herr]
  have hωnorm : ‖ω‖≤1 := le_of_eq (biplexComplex_halfNeg_norm s ω hω)
  simpa using biplexResidualTrace_norm_cone (s+1) ω
    (biplexObservedResidual (s+1) ω
      (biplexLocalObservedComplex (fftBiplexCoreParams p) q o (fbrPacked p v false)
        (fbrPacked p v true) shift t0 lane)) ε hωnorm 1
    (2^(s+1)*frame+2^s*pol+time) port hres

end Casper.FFT
