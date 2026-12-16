/- Frame-independent coefficient discrepancy bounds for fixed-width shifted FFTs. -/
import CasperLean.FFT.BiplexShiftedGain
import CasperLean.FFT.BiplexCoefficientPeriod
import CasperLean.FFT.BiplexMixedHeadroomMax

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
open Finset

/-- Maximum actual generated coefficient/root discrepancy over a half-frame.
At table stages this covers every ROM address using its proved source period.
No approximation or small-error premise is imposed on the generated values. -/
noncomputable def biplexShiftedCoefficientMax (p : BiplexCoreP) (stage : ℕ) : ℝ :=
  (range (2^(p.FFTSize-1))).sup' (by simp) (fun j =>
    ‖biplexStageStoredCoefficient p (stage-1) j -
      biplexStageRoot p (biplexForwardRoot p.FFTSize) (stage-1) j‖)

private theorem bsc_period_mod (p : BiplexCoreP) (stage index : ℕ)
    (hs : 1 ≤ stage) (hN : stage ≤ p.FFTSize) :
    biplexStageStoredCoefficient p (stage-1) index-
      biplexStageRoot p (biplexForwardRoot p.FFTSize) (stage-1) index =
    biplexStageStoredCoefficient p (stage-1) (index%2^(p.FFTSize-1))-
      biplexStageRoot p (biplexForwardRoot p.FFTSize) (stage-1) (index%2^(p.FFTSize-1)) := by
  let H := 2^(p.FFTSize-1)
  let f := fun i => biplexStageStoredCoefficient p (stage-1) i-
    biplexStageRoot p (biplexForwardRoot p.FFTSize) (stage-1) i
  have hp : ∀ i, f (i+H)=f i := by
    intro i
    exact biplexStageCoefficientDiscrepancy_halfFrame p (biplexForwardRoot p.FFTSize)
      (stage-1) i (by omega)
  have hmul : ∀ k i, f (i+H*k)=f i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [show i+H*(k+1)=(i+H*k)+H by rw [Nat.mul_succ,←Nat.add_assoc],hp,ih]
  have hn := hmul (index/H) (index%H)
  have hid : index%H+H*(index/H)=index := Nat.mod_add_div index H
  rw [hid] at hn
  exact hn

/-- The static maximum bounds the actual generated discrepancy at any clock,
including any frame number. The half-frame period is proved for every valid
source stage. -/
theorem biplexShiftedCoefficientMax_bound (p : BiplexCoreP) (stage index : ℕ)
    (hs : 1 ≤ stage) (hN : stage ≤ p.FFTSize) :
    ‖biplexStageStoredCoefficient p (stage-1) index-
      biplexStageRoot p (biplexForwardRoot p.FFTSize) (stage-1) index‖ ≤
      biplexShiftedCoefficientMax p stage := by
  rw [bsc_period_mod p stage index hs hN]
  exact Finset.le_sup' (s := range (2^(p.FFTSize-1)))
    (fun j => ‖biplexStageStoredCoefficient p (stage-1) j-
      biplexStageRoot p (biplexForwardRoot p.FFTSize) (stage-1) j‖)
    (mem_range.mpr (Nat.mod_lt _ (by positivity)))

theorem biplexShiftedCoefficientMax_nonneg (p : BiplexCoreP) (stage : ℕ) :
    0≤biplexShiftedCoefficientMax p stage := by
  unfold biplexShiftedCoefficientMax
  have h := Finset.le_sup' (s := range (2^(p.FFTSize-1)))
    (fun j => ‖biplexStageStoredCoefficient p (stage-1) j-
      biplexStageRoot p (biplexForwardRoot p.FFTSize) (stage-1) j‖)
    (show 0∈range (2^(p.FFTSize-1)) from mem_range.mpr (by positivity))
  exact le_trans (norm_nonneg _) h

/-- Stagewise input-dependent error allowance in physical units. Stage one is
the final converter LSB, stage two includes its endpoint-negation half LSB,
and later stages retain the actual coefficient maximum and table/output LSBs. -/
noncomputable def biplexShiftedStageBudget (p : BiplexCoreP) (r : ℝ) (stage : ℕ) : ℝ :=
  let L : ℝ := ((2:ℚ)^(-biplexCoreBinPt p):ℝ)
  if stage=1 then L
  else if stage=2 then (3/2:ℝ)*L
  else (1/2:ℝ)*biplexShiftedCoefficientMax p stage*biplexShiftedRange p r (stage-1)+(3/2:ℝ)*L

private theorem bsc_range_nonneg (p : BiplexCoreP) (r : ℝ) (hr : 0≤r) (k : ℕ) :
    0≤biplexShiftedRange p r k := by
  induction k with
  | zero => simpa [biplexShiftedRange] using hr
  | succ k ih => simp only [biplexShiftedRange]; positivity

/-- The static stage budget is nonnegative whenever the input allowance is. -/
theorem biplexShiftedStageBudget_nonneg (p : BiplexCoreP) (r : ℝ) (hr : 0≤r) (stage : ℕ) :
    0≤biplexShiftedStageBudget p r stage := by
  have hδ := biplexShiftedCoefficientMax_nonneg p stage
  have hR := bsc_range_nonneg p r hr (stage-1)
  unfold biplexShiftedStageBudget
  split_ifs <;> positivity


/-- The real numeric frame maximum is bounded by the static source-coefficient
maximum and the external input allowance; no internal operand bound or ideal
ROM approximation is assumed. -/
theorem biplexMixedNumericFrameMax_le_shiftedStageBudget (p : BiplexCoreP)
    (d : BiplexCoreSyncDomain p) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane frame stage : ℕ) (dynamic : ℕ → Bool)
    (hn : 3 ≤ p.FFTSize) (hfixed : p.bitgrowth=false) (hh : p.hardcodeShifts=true)
    (hall : ∀ s, 1 ≤ s → s ≤ p.FFTSize → p.shiftSchedule.getD (s-1) 0=1)
    (r : ℝ) (safe : BiplexShiftedRangeSafe p r) (hq : q.mode ≠ .truncate)
    (hl : lane<p.nInputs)
    (hinput : ∀ j<2^p.FFTSize, ∀ port<2,
      ‖biplexMixedObservedComplex p q o x y shift t0 lane 0
        (2^p.FFTSize*frame+j) port‖ ≤ r)
    (hs : 1 ≤ stage) (hN : stage ≤ p.FFTSize) :
    biplexMixedNumericFrameMax p q o x y shift t0 lane frame stage dynamic ≤
      biplexShiftedStageBudget p r stage := by
  let R := biplexShiftedRange p r
  let M := biplexMixedObservedComplex p q o x y shift t0 lane
  let L : ℝ := ((2:ℚ)^(-biplexCoreBinPt p):ℝ)
  let Δ := biplexShiftedCoefficientMax p stage
  have C := biplexShiftedRange_conditions p hn
    hfixed hh hall shift t0 frame r safe
  have hinput' : ∀ j<2^p.FFTSize, ∀ port<2, ‖M 0 (2^p.FFTSize*frame+j) port‖≤R 0 := by
    simpa [M,R,biplexShiftedRange] using hinput
  have hrange := biplexMixedRangeConditions_frame p d q o x y shift t0 lane frame
    (fun _=>(1/2:ℝ)) R hq hl C hinput'
  have hgain : ‖biplexSourceGain p dynamic stage‖=(1/2:ℝ) := by
    rw [biplexSourceGain_norm,(biplexShiftedGain_half p hfixed hh hall dynamic stage hs hN).2]
  unfold biplexMixedNumericFrameMax
  apply Finset.sup'_le
  intro j hj
  have hj' : j<2^p.FFTSize := mem_range.mp hj
  rw [hgain]
  by_cases h1 : stage=1
  · subst stage
    simp [biplexMixedTwiddleNumericEnvelope,biplexShiftedStageBudget]
  · by_cases h2 : stage=2
    · subst stage
      simp [biplexMixedTwiddleNumericEnvelope,biplexShiftedStageBudget]
      ring_nf
      exact le_rfl
    · have hne0 : stage-1≠0 := by omega
      have hne1 : stage-1≠1 := by omega
      let k := stage-1
      let index := 2^p.FFTSize*frame+j
      let ij := biplexSwap (2^(p.FFTSize-(k+1))) index 1
      have hs' : k+1≤p.FFTSize := by dsimp [k]; omega
      obtain ⟨hlo,hhi,hport⟩ := biplexSwap_frame_predecessor p.FFTSize k frame j 1 hs' hj' (by decide)
      let j' := ij.1-2^p.FFTSize*frame
      have hjp : j'<2^p.FFTSize := by
        dsimp [j',ij,index] at *
        rw [Nat.mul_add] at hhi
        omega
      have hidx : 2^p.FFTSize*frame+j'=ij.1 := by
        dsimp [j',ij,index] at *
        omega
      have hB := hrange k (by dsimp [k]; omega) j' hjp ij.2 hport
      rw [hidx] at hB
      have hδ := biplexShiftedCoefficientMax_bound p stage index hs hN
      have hδ0 : 0≤Δ := biplexShiftedCoefficientMax_nonneg p stage
      have hp := mul_le_mul hδ hB (norm_nonneg _) hδ0
      change ‖biplexStageStoredCoefficient p k index-
          biplexStageRoot p (biplexForwardRoot p.FFTSize) k index‖ *
          ‖M k ij.1 ij.2‖ ≤ Δ*R k at hp
      simp only [biplexMixedTwiddleNumericEnvelope,hne0,hne1,↓reduceIte]
      simp only [biplexShiftedStageBudget,h1,h2,↓reduceIte]
      change (1/2:ℝ)*(‖biplexStageStoredCoefficient p k index-
          biplexStageRoot p (biplexForwardRoot p.FFTSize) k index‖ *
          ‖M k ij.1 ij.2‖+L)+L ≤ (1/2:ℝ)*Δ*R k+(3/2:ℝ)*L
      linarith
/-- The same source-coefficient stage budget follows from only the selected
fitted physical input frame and its external complex magnitude allowance. -/
theorem fbrMixedNumericFrameMax_le_shiftedStageBudget (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p)) (hn : 3 ≤ p.FFTSize)
    (hfixed : p.bitgrowth=false) (hh : p.hardcodeShifts=true)
    (hall : ∀ s, 1 ≤ s → s ≤ p.FFTSize → p.shiftSchedule.getD (s-1) 0=1)
    (q : BusConvertQuant) (o : Ovf) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (t0 lane frame stage : ℕ) (dynamic : ℕ → Bool)
    (r : ℝ) (safe : BiplexShiftedRangeSafe (fftBiplexCoreParams p) r)
    (hq : q.mode ≠ .truncate) (hl : lane<fftBiplexBusNum p)
    (hfit : FbrInputFrameFit p v t0 frame)
    (hinput : ∀ j<2^p.FFTSize, ∀ port<2,
      ‖fbrInputWordComplex p v lane t0 port (2^p.FFTSize*frame+j)‖≤r)
    (hs : 1 ≤ stage) (hN : stage ≤ p.FFTSize) :
    biplexMixedNumericFrameMax (fftBiplexCoreParams p) q o (fbrPacked p v false)
      (fbrPacked p v true) shift t0 lane frame stage dynamic ≤
        biplexShiftedStageBudget (fftBiplexCoreParams p) r stage := by
  have hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits := by simp [hfixed]
  have hzero : ∀ j<2^p.FFTSize, ∀ port<2,
      ‖biplexMixedObservedComplex (fftBiplexCoreParams p) q o
        (fbrPacked p v false) (fbrPacked p v true) shift t0 lane 0
        (2^p.FFTSize*frame+j) port‖≤r := by
    intro j hj port hp
    rw [fbrMixedObserved_zero]
    rw [fbrPhysicalComplex_eq_inputWord p hc v lane t0 port (2^p.FFTSize*frame+j) hl (by
      intro odd k hk
      simpa only [Nat.add_assoc] using hfit odd k j hk hj)]
    exact hinput j hj port hp
  have hh' : (fftBiplexCoreParams p).hardcodeShifts=true := by simpa [fftBiplexCoreParams] using hh
  have hf' : (fftBiplexCoreParams p).bitgrowth=false := by simpa [fftBiplexCoreParams] using hfixed
  have hall' : ∀ s, 1 ≤ s → s ≤ (fftBiplexCoreParams p).FFTSize →
      (fftBiplexCoreParams p).shiftSchedule.getD (s-1) 0=1 := by
    simpa [fftBiplexCoreParams] using hall
  exact biplexMixedNumericFrameMax_le_shiftedStageBudget (fftBiplexCoreParams p) d q o
    (fbrPacked p v false) (fbrPacked p v true) shift t0 lane frame stage dynamic
    (by simpa [fftBiplexCoreParams] using hn) hf' hh' hall' r safe hq
    (by simpa [fftBiplexCoreParams] using hl)
    (by simpa [fftBiplexCoreParams] using hzero) hs (by simpa [fftBiplexCoreParams] using hN)


end Casper.FFT
