/- Explicit finite-frame budgets from the actual source arithmetic. -/
import CasperLean.FFT.BiplexForwardRoot
import CasperLean.FFT.BiplexComplexPass

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
open Finset

/-- A transparent envelope for one source stage's sampled gain mismatch,
twiddle discrepancy and final conversion. No range or ideal-ROM premise is
built into these terms. -/
noncomputable def biplexStageErrorEnvelope (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ) (ω : ℂ) (gain : ℕ → ℂ) : ℝ :=
  let M := biplexLocalObservedComplex p q o x y shift t0 lane
  let a := biplexSwap (2^(p.FFTSize-(k+1))) index 0
  let b := biplexSwap (2^(p.FFTSize-(k+1))) index 1
  let A := M k a.1 a.2
  let B := M k b.1 b.2
  let W := biplexStageRoot p ω k index
  let S := biplexStageScale p shift t0 k index
  let E := biplexStageTwiddleError p q o x y shift t0 lane k index ω
  ‖(S-gain (k+1))*(if port=0 then A+W*B else A-W*B)‖+
    ‖S*(if port=0 then E else -E)‖+
      ‖biplexStageOutputError p q o x y shift t0 lane k index port‖

theorem biplexStageErrorEnvelope_nonneg (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ) (ω : ℂ) (gain : ℕ → ℂ) :
    0≤biplexStageErrorEnvelope p q o x y shift t0 lane k index port ω gain := by
  unfold biplexStageErrorEnvelope
  positivity

/-- The source residual is bounded by its three explicit physical terms. -/
theorem biplexStageErrorEnvelope_bound (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ) (ω : ℂ) (gain : ℕ → ℂ)
    (hw : 0<(biplexCoreStageParams p (k+1)).inputBitWidth)
    (hb : 0≤biplexCoreBinPt p) (hp : port<2) (hl : lane<p.nInputs) :
    ‖biplexScaledObservedResidual p.FFTSize ω gain
      (biplexLocalObservedComplex p q o x y shift t0 lane) (k+1) index port‖≤
        biplexStageErrorEnvelope p q o x y shift t0 lane k index port ω gain := by
  rw [biplexScaledResidual_source p q o x y shift t0 lane k index port ω gain hw hb hp hl]
  dsimp only [biplexStageErrorEnvelope]
  refine le_trans (norm_add_le _ _) ?_
  gcongr
  exact norm_add_le _ _

/-- At a real table stage, the twiddle envelope contains the generated ROM
coefficient discrepancy and the actual table-converter residual separately. -/
theorem biplexStageErrorEnvelope_table (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ) (ω : ℂ) (gain : ℕ → ℂ)
    (d : FftStageNSyncDistTableDomain (biplexCoreStageParams p (k+1)))
    (hb : 0≤biplexCoreBinPt p) (hl : lane<p.nInputs) :
    let M := biplexLocalObservedComplex p q o x y shift t0 lane
    let a := biplexSwap (2^(p.FFTSize-(k+1))) index 0
    let b := biplexSwap (2^(p.FFTSize-(k+1))) index 1
    let A := M k a.1 a.2
    let B := M k b.1 b.2
    let W := biplexStageRoot p ω k index
    let C := biplexStageStoredCoefficient p k index
    let S := biplexStageScale p shift t0 k index
    let E := (C-W)*B+biplexStageTableError p q o x y shift t0 lane k index
    biplexStageErrorEnvelope p q o x y shift t0 lane k index port ω gain=
      ‖(S-gain (k+1))*(if port=0 then A+W*B else A-W*B)‖+
        ‖S*(if port=0 then E else -E)‖+
          ‖biplexStageOutputError p q o x y shift t0 lane k index port‖ := by
  dsimp only [biplexStageErrorEnvelope]
  rw [biplexStageTwiddleError_table p q o x y shift t0 lane k index ω d hb hl]

/-- The source pass-through twiddle contributes no discrepancy at stage one. -/
theorem biplexStageErrorEnvelope_pass (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index port : ℕ) (ω : ℂ) (gain : ℕ → ℂ)
    (hb : 0≤biplexCoreBinPt p) (hl : lane<p.nInputs) :
    let M := biplexLocalObservedComplex p q o x y shift t0 lane
    let a := biplexSwap (2^(p.FFTSize-1)) index 0
    let b := biplexSwap (2^(p.FFTSize-1)) index 1
    let A := M 0 a.1 a.2
    let B := M 0 b.1 b.2
    let W := biplexStageRoot p ω 0 index
    let S := biplexStageScale p shift t0 0 index
    biplexStageErrorEnvelope p q o x y shift t0 lane 0 index port ω gain=
      ‖(S-gain 1)*(if port=0 then A+W*B else A-W*B)‖+
        ‖biplexStageOutputError p q o x y shift t0 lane 0 index port‖ := by
  dsimp only [biplexStageErrorEnvelope]
  rw [biplexStageTwiddleError_pass p q o x y shift t0 lane index ω hb hl]
  split_ifs <;> simp

/-- Finite sum of local envelopes at a given source stage, over both ports
and every index in one original input frame. -/
noncomputable def biplexFrameSourceBudget (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane frame stage : ℕ) (ω : ℂ) (gain : ℕ → ℂ) : ℝ :=
  ∑ j ∈ range (2^p.FFTSize), ∑ port ∈ range 2,
    biplexStageErrorEnvelope p q o x y shift t0 lane (stage-1)
      (2^p.FFTSize*frame+j) port ω gain

theorem biplexFrameSourceBudget_nonneg (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane frame stage : ℕ) (ω : ℂ) (gain : ℕ → ℂ) :
    0≤biplexFrameSourceBudget p q o x y shift t0 lane frame stage ω gain := by
  unfold biplexFrameSourceBudget
  exact sum_nonneg fun j _ => sum_nonneg fun port _ =>
    biplexStageErrorEnvelope_nonneg p q o x y shift t0 lane (stage-1) _ port ω gain

private theorem frame_sum_contains (f : ℕ → ℕ → ℝ) (hpos : ∀ i r, 0≤f i r)
    (size frame index port : ℕ) (hi : size*frame ≤ index)
    (hi' : index < size*(frame+1)) (hp : port<2) :
    f index port ≤ ∑ j ∈ range size, ∑ r ∈ range 2, f (size*frame+j) r := by
  let j := index-size*frame
  have hi'' : index < size*frame+size := by simpa [Nat.mul_add] using hi'
  have hj : j<size := by dsimp [j]; omega
  have hindex : size*frame+j=index := by dsimp [j]; omega
  have hp' : f (size*frame+j) port ≤ ∑ r ∈ range 2, f (size*frame+j) r :=
    single_le_sum (fun r _ => hpos _ r) (mem_range.mpr hp)
  have hj' : (∑ r ∈ range 2, f (size*frame+j) r) ≤
      ∑ i ∈ range size, ∑ r ∈ range 2, f (size*frame+i) r :=
    single_le_sum (f := fun i => ∑ r ∈ range 2, f (size*frame+i) r)
      (fun i _ => sum_nonneg fun r _ => hpos _ r) (mem_range.mpr hj)
  simpa only [hindex] using le_trans hp' hj'

/-- Each physical local envelope is bounded by the sum for its own frame. -/
theorem biplexFrameSourceBudget_member (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane frame stage index port : ℕ) (ω : ℂ) (gain : ℕ → ℂ)
    (hi : 2^p.FFTSize*frame ≤ index) (hi' : index < 2^p.FFTSize*(frame+1)) (hp : port<2) :
    biplexStageErrorEnvelope p q o x y shift t0 lane (stage-1) index port ω gain ≤
      biplexFrameSourceBudget p q o x y shift t0 lane frame stage ω gain := by
  exact frame_sum_contains (fun i r => biplexStageErrorEnvelope p q o x y shift t0 lane
      (stage-1) i r ω gain)
    (fun i r => biplexStageErrorEnvelope_nonneg p q o x y shift t0 lane (stage-1) i r ω gain)
    (2^p.FFTSize) frame index port hi hi' hp

/-- Every observed source residual within the finite frame is bounded by the
explicit source-arithmetic budget, with no numerical range hypothesis. -/
theorem biplexFrameSourceBudget_residual (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ)
    (t0 lane frame stage index port : ℕ) (ω : ℂ) (gain : ℕ → ℂ)
    (hl : lane<p.nInputs) (hk : 1 ≤ stage)
    (hi : 2^p.FFTSize*frame ≤ index) (hi' : index < 2^p.FFTSize*(frame+1)) (hp : port<2) :
    ‖biplexScaledObservedResidual p.FFTSize ω gain
      (biplexLocalObservedComplex p q o x y shift t0 lane) stage index port‖ ≤
        biplexFrameSourceBudget p q o x y shift t0 lane frame stage ω gain := by
  have he : stage-1+1=stage := Nat.sub_add_cancel hk
  have hw : 0<(biplexCoreStageParams p (stage-1+1)).inputBitWidth := by
    rw [he]
    exact biplexCore_stage_width_pos p stage hk d.input_width_pos d.cap_pos
  have h := biplexStageErrorEnvelope_bound p q o x y shift t0 lane (stage-1) index port ω gain
    hw d.binpt_nonneg hp hl
  rw [he] at h
  exact le_trans h (biplexFrameSourceBudget_member p q o x y shift t0 lane frame stage index port
    ω gain hi hi' hp)

/-- The actual physical core output has an unconditional finite source-error
budget relative to the standard forward DFT. The bound explicitly sums gain
mismatch, actual twiddle discrepancy and final converter residuals over the
frame; it does not assert those terms are numerically small. The budget uses
the supplied total input/control functions across the whole frame, even if the
selected output is observed before the physical prefix reaches its end. -/
theorem fbrUnscrInputs_forward_dft_source_budget (p : FftBiplexP)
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
    (hsize : p.FFTSize=s+1) (dynamic : ℕ → Bool)
    (hlane : lane<(fftBiplexCoreParams p).nInputs)
    (hl : pol<2) (htime : time<2^s) (hp : port<2)
    (hT : biplexMachineFrameStart (fftBiplexCoreParams p) t0 (fftBiplexCoreParams p).FFTSize+
      (2^(s+1)*frame+2^s*pol+time)≤T) :
    let c := fftBiplexCoreParams p
    let i := 2^(s+1)*frame+2^s*pol+time
    let t := biplexMachineFrameStart c t0 c.FFTSize+i
    let ω := biplexForwardRoot (s+1)
    let gain := biplexSourceGain c dynamic
    let ε := fun k => biplexFrameSourceBudget c q o (fbrPacked p v false) (fbrPacked p v true)
      shift t0 lane frame k ω gain
    ∃ word : TV, ((fbrUnscrInputs p ins T)[port]?.bind (·[t]?)).getD none=some word ∧
      ‖biplexDecodeComplex c lane (s+1) word.bits -
        (1/2 : ℂ)^(biplexSourceShiftCount c dynamic (s+1))*
          dft (2^(s+1)) ω (fun n => fbrPhysicalComplex p v lane t0 pol (2^(s+1)*frame+n))
            (biplexOutputBin s time port)‖≤
              biplexScaledBudget (biplexSourceGainBound c dynamic) ε (s+1) := by
  let c := fftBiplexCoreParams p
  let ω := biplexForwardRoot (s+1)
  let gain := biplexSourceGain c dynamic
  let ε := fun k => biplexFrameSourceBudget c q o (fbrPacked p v false) (fbrPacked p v true)
    shift t0 lane frame k ω gain
  have hs : c.FFTSize=s+1 := by simpa [c,fftBiplexCoreParams] using hsize
  apply fbrUnscrInputs_forward_dft_frame_norm p d hd hc q o hq ho ins T tyShift v shift t0 lane
    s frame pol time port H G hsize dynamic hl htime hp hT ε
  dsimp only
  intro k index r hk _ hi hi' hr
  have hi0 : 2^c.FFTSize*frame ≤ index := by simpa [hs] using hi
  have hi1 : index < 2^c.FFTSize*(frame+1) := by simpa [hs] using hi'
  have h := biplexFrameSourceBudget_residual c d q o (fbrPacked p v false) (fbrPacked p v true)
    shift t0 lane frame k index r ω gain hlane hk hi0 hi1 hr
  simpa only [hs] using h

end Casper.FFT
