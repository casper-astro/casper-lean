/- Scaled DFT identities for the actual mixed-memory core frame. -/
import CasperLean.FFT.BiplexMixedPhysical
import CasperLean.FFT.BiplexForwardRoot

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Each mixed-memory stage decoded in its actual source format. Its trace
retains the selected physical dynamic-shift sample clock. -/
def biplexMixedObservedComplex (c : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k time port : ℕ) : ℂ :=
  biplexDecodeComplex c lane k (biplexMixedLocalTrace c q o x y shift t0 k time port)

/-- The initial mixed trace decodes the original source frame, regardless of
later source memory choices. -/
theorem fbrMixedObserved_zero (p : FftBiplexP) (q : BusConvertQuant) (o : Ovf)
    (v : Bool → ℕ → ℕ → TV) (shift : ℕ → ℕ) (t0 lane sample pol : ℕ) :
    biplexMixedObservedComplex (fftBiplexCoreParams p) q o (fbrPacked p v false)
      (fbrPacked p v true) shift t0 lane 0 sample pol=fbrPhysicalComplex p v lane t0 pol sample := by
  rfl

/-- Actual core-to-unscrambler data in source order equal the reference scaled
DFT plus the exact propagated mixed-memory source residual. No ideal ROM,
no rounding exactness, and no distributed-only memory premise is assumed. -/
theorem fbrUnscrInputs_mixed_scaled_dft_error (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (t0 lane s frame pol time port : ℕ)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (hsize : p.FFTSize=s+1) (ω : ℂ) (hω : HalfNeg (s+1) ω) (gain : ℕ → ℂ)
    (hl : pol<2) (htime : time<2^s) (hp : port<2)
    (hT : biplexMachineFrameStart (fftBiplexCoreParams p) t0 (fftBiplexCoreParams p).FFTSize+
      (2^(s+1)*frame+2^s*pol+time)≤T) :
    let c := fftBiplexCoreParams p
    let i := 2^(s+1)*frame+2^s*pol+time
    let t := biplexMachineFrameStart c t0 c.FFTSize+i
    let M := biplexMixedObservedComplex c q o (fbrPacked p v false) (fbrPacked p v true) shift t0 lane
    ∃ word : TV, ((fbrUnscrInputs p ins T)[port]?.bind (·[t]?)).getD none=some word ∧
      biplexDecodeComplex c lane (s+1) word.bits =
        biplexGainProduct gain (s+1)*
          dft (2^(s+1)) ω (fun n => fbrPhysicalComplex p v lane t0 pol (2^(s+1)*frame+n))
            (biplexOutputBin s time port)+
        biplexScaledResidualTrace (s+1) 1 ω gain (biplexScaledObservedResidual (s+1) ω gain M) i port := by
  have hs : (fftBiplexCoreParams p).FFTSize=s+1 := by simpa [fftBiplexCoreParams] using hsize
  have h := fbrUnscrInputs_mixed_frame p d hc q o hq ho ins T tyShift v shift t0
    (2^(s+1)*frame+2^s*pol+time) H G hT
  dsimp only at h ⊢
  rw [hs] at h
  let word : TV := ⟨{w:=fsdPackedWidth (biplexCoreStageParams (fftBiplexCoreParams p) (s+1+1))},
    biplexMixedLocalTrace (fftBiplexCoreParams p) q o (fbrPacked p v false) (fbrPacked p v true)
      shift t0 (s+1) (2^(s+1)*frame+2^s*pol+time) port⟩
  refine ⟨word,?_,?_⟩
  · have hport : port=0 ∨ port=1 := by omega
    rcases hport with h0 | h1
    · subst port
      simpa [word,hs] using h.1
    · subst port
      simpa [word,hs] using h.2.1
  · change biplexMixedObservedComplex (fftBiplexCoreParams p) q o (fbrPacked p v false)
      (fbrPacked p v true) shift t0 lane (s+1) (2^(s+1)*frame+2^s*pol+time) port = _
    simpa only [fbrMixedObserved_zero] using biplexScaledObserved_dft_error s ω gain
      (biplexMixedObservedComplex (fftBiplexCoreParams p) q o (fbrPacked p v false)
        (fbrPacked p v true) shift t0 lane) frame pol time port hω hl htime hp

/-- A gain-weighted error bound at the actual mixed-memory physical core
requires local residual estimates only at the selected finite source cone. -/
theorem fbrUnscrInputs_mixed_scaled_dft_cone_norm (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (t0 lane s frame pol time port : ℕ)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (hsize : p.FFTSize=s+1) (ω : ℂ) (hω : HalfNeg (s+1) ω) (gain : ℕ → ℂ)
    (hl : pol<2) (htime : time<2^s) (hp : port<2)
    (hT : biplexMachineFrameStart (fftBiplexCoreParams p) t0 (fftBiplexCoreParams p).FFTSize+
      (2^(s+1)*frame+2^s*pol+time)≤T) (γ ε : ℕ → ℝ)
    (hgain : ∀ k, 1 ≤ k → k ≤ s+1 → ‖gain k‖≤γ k)
    (hres : let c := fftBiplexCoreParams p
      let M := biplexMixedObservedComplex c q o (fbrPacked p v false) (fbrPacked p v true) shift t0 lane
      ∀ k t r, (k,t,r)∈biplexResidualCone (s+1) 1 (2^(s+1)*frame+2^s*pol+time) port →
        ‖biplexScaledObservedResidual (s+1) ω gain M k t r‖≤ε k) :
    let c := fftBiplexCoreParams p
    let i := 2^(s+1)*frame+2^s*pol+time
    let t := biplexMachineFrameStart c t0 c.FFTSize+i
    ∃ word : TV, ((fbrUnscrInputs p ins T)[port]?.bind (·[t]?)).getD none=some word ∧
      ‖biplexDecodeComplex c lane (s+1) word.bits - biplexGainProduct gain (s+1)*
        dft (2^(s+1)) ω (fun n => fbrPhysicalComplex p v lane t0 pol (2^(s+1)*frame+n))
          (biplexOutputBin s time port)‖≤biplexScaledBudget γ ε (s+1) := by
  have h := fbrUnscrInputs_mixed_scaled_dft_error p d hc q o hq ho ins T tyShift v shift t0 lane
    s frame pol time port H G hsize ω hω gain hl htime hp hT
  dsimp only at h hres ⊢
  obtain ⟨word,hword,herr⟩ := h
  refine ⟨word,hword,?_⟩
  rw [herr]
  have hωnorm : ‖ω‖≤1 := le_of_eq (biplexComplex_halfNeg_norm s ω hω)
  simpa using biplexScaledResidualTrace_norm_cone (s+1) ω gain
    (biplexScaledObservedResidual (s+1) ω gain
      (biplexMixedObservedComplex (fftBiplexCoreParams p) q o (fbrPacked p v false)
        (fbrPacked p v true) shift t0 lane)) γ ε hωnorm 1
    (2^(s+1)*frame+2^s*pol+time) port hgain hres

/-- Concrete standard forward DFT and source stage gains, with estimates only
on the one finite frame of the real mixed-memory trace. Numerical ROM,
quantization, saturation and dynamic-shift discrepancies remain in `hres`. -/
theorem fbrUnscrInputs_mixed_forward_dft_frame_norm (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (t0 lane s frame pol time port : ℕ)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (hsize : p.FFTSize=s+1) (dynamic : ℕ → Bool)
    (hl : pol<2) (htime : time<2^s) (hp : port<2)
    (hT : biplexMachineFrameStart (fftBiplexCoreParams p) t0 (fftBiplexCoreParams p).FFTSize+
      (2^(s+1)*frame+2^s*pol+time)≤T) (ε : ℕ → ℝ)
    (hres : let c := fftBiplexCoreParams p
      let M := biplexMixedObservedComplex c q o (fbrPacked p v false) (fbrPacked p v true) shift t0 lane
      ∀ k t r, 1 ≤ k → k ≤ s+1 → 2^(s+1)*frame ≤ t →
        t < 2^(s+1)*(frame+1) → r<2 →
        ‖biplexScaledObservedResidual (s+1) (biplexForwardRoot (s+1))
          (biplexSourceGain c dynamic) M k t r‖≤ε k) :
    let c := fftBiplexCoreParams p
    let i := 2^(s+1)*frame+2^s*pol+time
    let t := biplexMachineFrameStart c t0 c.FFTSize+i
    ∃ word : TV, ((fbrUnscrInputs p ins T)[port]?.bind (·[t]?)).getD none=some word ∧
      ‖biplexDecodeComplex c lane (s+1) word.bits -
        (1/2 : ℂ)^(biplexSourceShiftCount c dynamic (s+1))*
          dft (2^(s+1)) (biplexForwardRoot (s+1))
            (fun n => fbrPhysicalComplex p v lane t0 pol (2^(s+1)*frame+n))
              (biplexOutputBin s time port)‖≤
                biplexScaledBudget (biplexSourceGainBound c dynamic) ε (s+1) := by
  have h := fbrUnscrInputs_mixed_scaled_dft_cone_norm p d hc q o hq ho ins T tyShift v shift t0 lane
    s frame pol time port H G hsize (biplexForwardRoot (s+1)) (biplexForwardRoot_halfNeg (s+1))
    (biplexSourceGain (fftBiplexCoreParams p) dynamic) hl htime hp hT
    (biplexSourceGainBound (fftBiplexCoreParams p) dynamic) ε
    (by intro k _ _; rw [biplexSourceGain_norm]) (by
      dsimp only at hres ⊢
      intro k t r hm
      obtain ⟨hk,hk',ht',ht'',hr⟩ :=
        biplexResidualCone_frame_bounds s frame pol time port k t r hl htime hp hm
      exact hres k t r hk hk' ht' ht'' hr)
  simpa only [biplexSourceGain_product] using h

end Casper.FFT
