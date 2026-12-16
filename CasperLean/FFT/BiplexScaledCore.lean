/- Stage-gain DFT identities at the actual physical core output. -/
import CasperLean.FFT.BiplexSourceGain
import CasperLean.FFT.BiplexCoreError

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The actual core sample is the chosen stage-gain product times the ideal
DFT, plus an exact observed residual. A changing dynamic shift is retained in
that residual unless it agrees with the chosen stage-constant reference. -/
theorem fbrUnscrInputs_scaled_dft_error (p : FftBiplexP)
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
    (hsize : p.FFTSize=s+1) (ω : ℂ) (hω : HalfNeg (s+1) ω) (gain : ℕ → ℂ)
    (hl : pol<2) (htime : time<2^s) (hp : port<2)
    (hT : biplexMachineFrameStart (fftBiplexCoreParams p) t0 (fftBiplexCoreParams p).FFTSize+
      (2^(s+1)*frame+2^s*pol+time)≤T) :
    let c := fftBiplexCoreParams p
    let i := 2^(s+1)*frame+2^s*pol+time
    let t := biplexMachineFrameStart c t0 c.FFTSize+i
    let M := biplexLocalObservedComplex c q o (fbrPacked p v false) (fbrPacked p v true) shift t0 lane
    ∃ word : TV, ((fbrUnscrInputs p ins T)[port]?.bind (·[t]?)).getD none=some word ∧
      biplexDecodeComplex c lane (s+1) word.bits =
        biplexGainProduct gain (s+1)*
          dft (2^(s+1)) ω (fun n => fbrPhysicalComplex p v lane t0 pol (2^(s+1)*frame+n))
            (biplexOutputBin s time port)+
        biplexScaledResidualTrace (s+1) 1 ω gain (biplexScaledObservedResidual (s+1) ω gain M) i port := by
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
    simpa only [fbrObserved_zero] using biplexScaledObserved_dft_error s ω gain
      (biplexLocalObservedComplex (fftBiplexCoreParams p) q o (fbrPacked p v false)
        (fbrPacked p v true) shift t0 lane) frame pol time port hω hl htime hp

/-- The actual decoded core sample has a gain-weighted bound requiring local
residual estimates only at the selected output's finite source cone. -/
theorem fbrUnscrInputs_scaled_dft_cone_norm (p : FftBiplexP)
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
    (hsize : p.FFTSize=s+1) (ω : ℂ) (hω : HalfNeg (s+1) ω) (gain : ℕ → ℂ)
    (hl : pol<2) (htime : time<2^s) (hp : port<2)
    (hT : biplexMachineFrameStart (fftBiplexCoreParams p) t0 (fftBiplexCoreParams p).FFTSize+
      (2^(s+1)*frame+2^s*pol+time)≤T) (γ ε : ℕ → ℝ)
    (hgain : ∀ k, 1 ≤ k → k ≤ s+1 → ‖gain k‖≤γ k)
    (hres : let c := fftBiplexCoreParams p
      let M := biplexLocalObservedComplex c q o (fbrPacked p v false) (fbrPacked p v true) shift t0 lane
      ∀ k t r, (k,t,r)∈biplexResidualCone (s+1) 1 (2^(s+1)*frame+2^s*pol+time) port →
        ‖biplexScaledObservedResidual (s+1) ω gain M k t r‖≤ε k) :
    let c := fftBiplexCoreParams p
    let i := 2^(s+1)*frame+2^s*pol+time
    let t := biplexMachineFrameStart c t0 c.FFTSize+i
    ∃ word : TV, ((fbrUnscrInputs p ins T)[port]?.bind (·[t]?)).getD none=some word ∧
      ‖biplexDecodeComplex c lane (s+1) word.bits - biplexGainProduct gain (s+1)*
        dft (2^(s+1)) ω (fun n => fbrPhysicalComplex p v lane t0 pol (2^(s+1)*frame+n))
          (biplexOutputBin s time port)‖≤biplexScaledBudget γ ε (s+1) := by
  have h := fbrUnscrInputs_scaled_dft_error p d hd hc q o hq ho ins T tyShift v shift t0 lane
    s frame pol time port H G hsize ω hω gain hl htime hp hT
  dsimp only at h hres ⊢
  obtain ⟨word,hword,herr⟩ := h
  refine ⟨word,hword,?_⟩
  rw [herr]
  have hωnorm : ‖ω‖≤1 := le_of_eq (biplexComplex_halfNeg_norm s ω hω)
  simpa using biplexScaledResidualTrace_norm_cone (s+1) ω gain
    (biplexScaledObservedResidual (s+1) ω gain
      (biplexLocalObservedComplex (fftBiplexCoreParams p) q o (fbrPacked p v false)
        (fbrPacked p v true) shift t0 lane)) γ ε hωnorm 1
    (2^(s+1)*frame+2^s*pol+time) port hgain hres

/-- Using the source growth/hardcoded schedule and an explicit dynamic
reference, the reference DFT gain is 2^(-number of selected half shifts).
Any dynamic sample that differs from that reference remains in the residual. -/
theorem fbrUnscrInputs_source_dft_cone_norm (p : FftBiplexP)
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
    (hsize : p.FFTSize=s+1) (ω : ℂ) (hω : HalfNeg (s+1) ω) (dynamic : ℕ → Bool)
    (hl : pol<2) (htime : time<2^s) (hp : port<2)
    (hT : biplexMachineFrameStart (fftBiplexCoreParams p) t0 (fftBiplexCoreParams p).FFTSize+
      (2^(s+1)*frame+2^s*pol+time)≤T) (ε : ℕ → ℝ)
    (hres : let c := fftBiplexCoreParams p
      let M := biplexLocalObservedComplex c q o (fbrPacked p v false) (fbrPacked p v true) shift t0 lane
      ∀ k t r, (k,t,r)∈biplexResidualCone (s+1) 1 (2^(s+1)*frame+2^s*pol+time) port →
        ‖biplexScaledObservedResidual (s+1) ω (biplexSourceGain c dynamic) M k t r‖≤ε k) :
    let c := fftBiplexCoreParams p
    let i := 2^(s+1)*frame+2^s*pol+time
    let t := biplexMachineFrameStart c t0 c.FFTSize+i
    ∃ word : TV, ((fbrUnscrInputs p ins T)[port]?.bind (·[t]?)).getD none=some word ∧
      ‖biplexDecodeComplex c lane (s+1) word.bits -
        (1/2 : ℂ)^(biplexSourceShiftCount c dynamic (s+1))*
          dft (2^(s+1)) ω (fun n => fbrPhysicalComplex p v lane t0 pol (2^(s+1)*frame+n))
            (biplexOutputBin s time port)‖≤
              biplexScaledBudget (biplexSourceGainBound c dynamic) ε (s+1) := by
  have h := fbrUnscrInputs_scaled_dft_cone_norm p d hd hc q o hq ho ins T tyShift v shift t0 lane
    s frame pol time port H G hsize ω hω (biplexSourceGain (fftBiplexCoreParams p) dynamic)
    hl htime hp hT (biplexSourceGainBound (fftBiplexCoreParams p) dynamic) ε
    (by intro k hk hk'; rw [biplexSourceGain_norm]) hres
  simpa only [biplexSourceGain_product] using h

end Casper.FFT
