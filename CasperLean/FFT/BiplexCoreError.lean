/- Exact DFT-plus-residual identity for the real decoded wrapper core. -/
import CasperLean.FFT.BiplexErrorBounds
import CasperLean.FFT.BiplexNumericalDyadic
import CasperLean.Blocks.FftBiplexCoreFrame

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Decode one interleaved complex lane using the actual source stage width
and binary point. The result is an exact real/imaginary rational embedding. -/
def biplexDecodeComplex (c : BiplexCoreP) (lane stage word : ℕ) : ℂ :=
  let w := biplexCoreStageWidth c (stage+1)
  let bp := biplexCoreBinPt c
  let ws := List.replicate (2*c.nInputs) w
  let re := biplexDyadic bp (ofBits true w (Casper.field ws word (2*lane)))
  let im := biplexDyadic bp (ofBits true w (Casper.field ws word (2*lane+1)))
  Complex.mk (re : ℝ) (im : ℝ)

/-- The actual finite-width local trace, decoded at each stage's source format. -/
def biplexLocalObservedComplex (c : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k time port : ℕ) : ℂ :=
  biplexDecodeComplex c lane k (biplexLocalTrace c q o x y shift t0 k time port)

/-- The zeroth decoded stage is exactly the selected original input stream at
the real one-cycle-after-marker sample. -/
theorem biplexLocalObservedComplex_zero (c : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane time port : ℕ) :
    biplexLocalObservedComplex c q o x y shift t0 lane 0 time port=
      biplexDecodeComplex c lane 0 (if port=0 then x (t0+1+time) else y (t0+1+time)) := by
  rfl

/-- A complex reference root satisfying the DFT hypothesis has unit norm. -/
theorem biplexComplex_halfNeg_norm (s : ℕ) (ω : ℂ) (hω : HalfNeg (s+1) ω) : ‖ω‖=1 := by
  have hp : ω^(2^s)=(-1 : ℂ) := by
    rcases hω with hzero | h
    · omega
    · simpa using h
  have hn : ‖ω‖^(2^s)=1 := by
    have h := congrArg (fun z : ℂ => ‖z‖) hp
    simpa [norm_pow] using h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg ω) (by positivity)).mp hn

/-- Exact decoded physical input lane, with the source marker convention. -/
def fbrPhysicalComplex (p : FftBiplexP) (v : Bool → ℕ → ℕ → TV)
    (lane t0 pol sample : ℕ) : ℂ :=
  biplexDecodeComplex (fftBiplexCoreParams p) lane 0
    (if pol=0 then fbrPacked p v false (t0+1+sample) else fbrPacked p v true (t0+1+sample))

theorem fbrObserved_zero (p : FftBiplexP) (q : BusConvertQuant) (o : Ovf)
    (v : Bool → ℕ → ℕ → TV) (shift : ℕ → ℕ) (t0 lane sample pol : ℕ) :
    biplexLocalObservedComplex (fftBiplexCoreParams p) q o (fbrPacked p v false)
      (fbrPacked p v true) shift t0 lane 0 sample pol=fbrPhysicalComplex p v lane t0 pol sample := by
  rfl

/-- Source-order actual core data at the unscrambler input are the ideal DFT
plus the exactly propagated residual computed from the decoded machine stages.
This makes no claim that stored twiddles, conversions, or overflow are exact. -/
theorem fbrUnscrInputs_dft_error (p : FftBiplexP)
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
      (2^(s+1)*frame+2^s*pol+time)≤T) :
    let c := fftBiplexCoreParams p
    let i := 2^(s+1)*frame+2^s*pol+time
    let t := biplexMachineFrameStart c t0 c.FFTSize+i
    let M := biplexLocalObservedComplex c q o (fbrPacked p v false) (fbrPacked p v true) shift t0 lane
    ∃ word : TV, ((fbrUnscrInputs p ins T)[port]?.bind (·[t]?)).getD none=some word ∧
      biplexDecodeComplex c lane (s+1) word.bits =
        dft (2^(s+1)) ω (fun n => fbrPhysicalComplex p v lane t0 pol (2^(s+1)*frame+n))
          (biplexOutputBin s time port)+
        biplexResidualTrace (s+1) 1 ω (biplexObservedResidual (s+1) ω M) i port := by
  have hs : (fftBiplexCoreParams p).FFTSize=s+1 := by simpa [fftBiplexCoreParams] using hsize
  have h := fbrUnscrInputs_local_frame p d hd hc q o hq ho ins T tyShift v shift t0
    (2^(s+1)*frame+2^s*pol+time) H G hT
  dsimp only at h ⊢
  rw [hs] at h
  let word : TV := ⟨{w:=fsdPackedWidth (biplexCoreStageParams (fftBiplexCoreParams p) (s+1+1))},
    biplexLocalTrace (fftBiplexCoreParams p) q o (fbrPacked p v false) (fbrPacked p v true)
      shift t0 (s+1) (2^(s+1)*frame+2^s*pol+time) port⟩
  refine ⟨word,?_,?_⟩
  · have hport : port=0 ∨ port=1 := by omega
    rcases hport with h0 | h1
    · subst port
      simpa [word,hs] using h.1
    · subst port
      simpa [word,hs] using h.2.1
  · change biplexLocalObservedComplex (fftBiplexCoreParams p) q o (fbrPacked p v false)
      (fbrPacked p v true) shift t0 lane (s+1) (2^(s+1)*frame+2^s*pol+time) port = _
    simpa only [fbrObserved_zero] using biplexObserved_dft_error s ω
      (biplexLocalObservedComplex (fftBiplexCoreParams p) q o (fbrPacked p v false)
        (fbrPacked p v true) shift t0 lane) frame pol time port hω hl htime hp

/-- The same physical core sample has a rigorous DFT error bound once the
actual per-stage decoded residuals are bounded. The hypotheses do not assert
that coefficient, quantization, or overflow errors vanish. -/
theorem fbrUnscrInputs_dft_error_norm (p : FftBiplexP)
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
      ∀ k, 1 ≤ k → k ≤ s+1 → ∀ t r, r < 2 →
        ‖biplexObservedResidual (s+1) ω M k t r‖≤ε k) :
    let c := fftBiplexCoreParams p
    let i := 2^(s+1)*frame+2^s*pol+time
    let t := biplexMachineFrameStart c t0 c.FFTSize+i
    ∃ word : TV, ((fbrUnscrInputs p ins T)[port]?.bind (·[t]?)).getD none=some word ∧
      ‖biplexDecodeComplex c lane (s+1) word.bits -
        dft (2^(s+1)) ω (fun n => fbrPhysicalComplex p v lane t0 pol (2^(s+1)*frame+n))
          (biplexOutputBin s time port)‖≤
          biplexResidualBudget ε (s+1) := by
  have h := fbrUnscrInputs_dft_error p d hd hc q o hq ho ins T tyShift v shift t0 lane
    s frame pol time port H G hsize ω hω hl htime hp hT
  dsimp only at h hres ⊢
  obtain ⟨word,hword,herr⟩ := h
  refine ⟨word,hword,?_⟩
  rw [herr]
  have hωnorm : ‖ω‖≤1 := le_of_eq (biplexComplex_halfNeg_norm s ω hω)
  simpa using biplexResidualTrace_norm (s+1) ω
    (biplexObservedResidual (s+1) ω
      (biplexLocalObservedComplex (fftBiplexCoreParams p) q o (fbrPacked p v false)
        (fbrPacked p v true) shift t0 lane)) ε hωnorm 1
    (2^(s+1)*frame+2^s*pol+time) port hp hres

end Casper.FFT
