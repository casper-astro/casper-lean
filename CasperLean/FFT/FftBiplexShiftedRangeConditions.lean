/- Scalar headroom conditions for a fixed-width, fully shifted FFT source. -/
import CasperLean.FFT.FftBiplexInputRange

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- A conservative magnitude allowance based only on the actual source
coefficient format bound `‖coefficient‖ ≤ 2`, one output LSB per stage, and
the hardcoded factor `1/2`. It makes no ROM accuracy claim. -/
noncomputable def biplexShiftedRange (p : BiplexCoreP) (r : ℝ) : ℕ → ℝ
  | 0 => r
  | k + 1 => (3 / 2 : ℝ) *
      (biplexShiftedRange p r k + ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ))

private theorem biplexShiftedRange_nonneg (p : BiplexCoreP) (r : ℝ)
    (hr : 0 ≤ r) (k : ℕ) : 0 ≤ biplexShiftedRange p r k := by
  induction k with
  | zero => simpa [biplexShiftedRange] using hr
  | succ k ih =>
    simp only [biplexShiftedRange]
    positivity

private theorem biplexShiftedRange_mono (p : BiplexCoreP) (r : ℝ)
    (hr : 0 ≤ r) : Monotone (biplexShiftedRange p r) := by
  apply monotone_nat_of_le_succ
  intro k
  have hk := biplexShiftedRange_nonneg p r hr k
  have hlsb : 0 ≤ ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ) := by positivity
  change biplexShiftedRange p r k ≤
    (3 / 2 : ℝ) * (biplexShiftedRange p r k +
      ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ))
  calc
    biplexShiftedRange p r k ≤
        (3 / 2 : ℝ) * biplexShiftedRange p r k := by nlinarith only [hk]
    _ ≤ (3 / 2 : ℝ) * (biplexShiftedRange p r k +
        ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hlsb) (by norm_num)

private theorem biplexShiftedRange_envelope (p : BiplexCoreP) (r : ℝ)
    (hr : 0 ≤ r) (k : ℕ) :
    biplexShiftedRange p r k +
      biplexTwiddleNormEnvelope (biplexCoreBinPt p) k (biplexShiftedRange p r k) ≤
      3 * biplexShiftedRange p r k +
        ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ) := by
  have hR := biplexShiftedRange_nonneg p r hr k
  have hL : 0 ≤ ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ) := by positivity
  unfold biplexTwiddleNormEnvelope
  split_ifs <;> nlinarith

/-- The source downshifts every stage of a fixed-width hardcoded schedule
whose selected entries are all one. This holds independently of the input
dynamic shift word, including during its fanout startup. -/
theorem biplexShiftedRange_down (p : BiplexCoreP)
    (hfixed : p.bitgrowth = false) (hh : p.hardcodeShifts = true)
    (hall : ∀ stage, 1 ≤ stage → stage ≤ p.FFTSize →
      p.shiftSchedule.getD (stage - 1) 0 = 1)
    (k shift : ℕ) (hk : k + 1 ≤ p.FFTSize) :
    biplexOutputDown (fftStageNButterfly (biplexCoreStageParams p (k + 1))) shift = true := by
  have hs := hall (k + 1) (by omega) hk
  simpa [biplexOutputDown, fftStageNButterfly, biplexCoreStageParams,
    biplexCoreStageGrowth, biplexCoreStageDownshift, hfixed, hh] using hs

/-- With source growth disabled, the table predecessor guard is the same at
every stage, although the actual coefficient addresses remain stage-specific. -/
theorem biplexShiftedRange_table_limit (p : BiplexCoreP)
    (hfixed : p.bitgrowth = false) (k : ℕ) :
    biplexMixedTableInputLimit p k = biplexMixedTableInputLimit p 2 := by
  simp [biplexMixedTableInputLimit, butterflyTwiddleParams,
    fftStageNButterfly, fftStageNBinPt, biplexCoreStageParams, biplexCoreStageWidth, hfixed]

/-- One terminal scalar guard controls every actual output converter in this
fixed-width, all-shifted source, since its guarded integer interval is constant. -/
theorem biplexShiftedRange_output_headroom (p : BiplexCoreP)
    (hfixed : p.bitgrowth = false) (hh : p.hardcodeShifts = true)
    (hall : ∀ stage, 1 ≤ stage → stage ≤ p.FFTSize →
      p.shiftSchedule.getD (stage - 1) 0 = 1)
    (k shift : ℕ) (hk : k + 1 ≤ p.FFTSize) :
    biplexOutputOperandHeadroom
      (fftStageNButterfly (biplexCoreStageParams p (k + 1))) shift =
      2 * ((2 : ℤ) ^ (p.inputBitWidth - 1) - 2) := by
  have hd := biplexShiftedRange_down p hfixed hh hall k shift hk
  rw [biplexOutputOperandHeadroom]
  have hg : (fftStageNButterfly (biplexCoreStageParams p (k + 1))).bitgrowth = false := by
    simp [fftStageNButterfly, biplexCoreStageParams, biplexCoreStageGrowth, hfixed]
  rw [hg, hd]
  simp [fftStageNButterfly, biplexCoreStageParams, biplexCoreStageWidth, hfixed]

/-- Two checkable scalar inequalities at the last predecessor depth suffice
for all converter headroom conditions. The table threshold is the actual
stored-coefficient width threshold; the second is the true downshifted output
converter guard. No observed internal word or Float-ROM accuracy is assumed. -/
structure BiplexShiftedRangeSafe (p : BiplexCoreP) (r : ℝ) : Prop where
  input_nonneg : 0 ≤ r
  width : 1 < p.inputBitWidth
  table :
    biplexShiftedRange p r (p.FFTSize - 1) ≤ biplexMixedTableInputLimit p 2
  output :
    3 * biplexShiftedRange p r (p.FFTSize - 1) +
      ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ) ≤
      (2 * ((2 : ℤ) ^ (p.inputBitWidth - 1) - 2) : ℝ) *
        ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ)

/-- The terminal scalar format checks generate the complete finite-frame
range induction contract, including actual source gain and all stage widths. -/
theorem biplexShiftedRange_conditions (p : BiplexCoreP)
    (hn : 3 ≤ p.FFTSize)
    (hfixed : p.bitgrowth = false) (hh : p.hardcodeShifts = true)
    (hall : ∀ stage, 1 ≤ stage → stage ≤ p.FFTSize →
      p.shiftSchedule.getD (stage - 1) 0 = 1)
    (shift : ℕ → ℕ) (t0 frame : ℕ) (r : ℝ)
    (safe : BiplexShiftedRangeSafe p r) :
    BiplexMixedRangeConditions p shift t0 frame (fun _ => (1 / 2 : ℝ))
      (biplexShiftedRange p r) := by
  let R := biplexShiftedRange p r
  let L : ℝ := ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ)
  have hmono := biplexShiftedRange_mono p r safe.input_nonneg
  have hlast (k : ℕ) (hk : k + 1 ≤ p.FFTSize) : R k ≤ R (p.FFTSize - 1) :=
    hmono (by omega)
  refine { widths := ?_, table := ?_, output := ?_, gain := ?_, step := ?_ }
  · intro k hk
    simpa [biplexCoreStageParams, biplexCoreStageWidth, hfixed] using safe.width
  · intro k _ hk
    exact (hlast k hk).trans (by
      rw [biplexShiftedRange_table_limit p hfixed k]
      exact safe.table)
  · intro k hk j hj
    have he := biplexShiftedRange_envelope p r safe.input_nonneg k
    have hm := hlast k hk
    have hs := safe.output
    have hd := biplexShiftedRange_output_headroom p hfixed hh hall k
      (biplexMixedStageControl p shift t0 k (2 ^ p.FFTSize * frame + j)) hk
    rw [hd]
    have h3 : 3 * R k + L ≤ 3 * R (p.FFTSize - 1) + L := by linarith
    have hcast : (2 * ((2 : ℤ) ^ (p.inputBitWidth - 1) - 2) : ℝ) * L =
        (↑(2 * ((2 : ℤ) ^ (p.inputBitWidth - 1) - 2)) : ℝ) * L := by
      push_cast
      rfl
    exact he.trans (h3.trans (by simpa only [R, L, ←hcast] using hs))
  · intro k hk j hj
    have hd := biplexShiftedRange_down p hfixed hh hall k
      (biplexMixedStageControl p shift t0 k (2 ^ p.FFTSize * frame + j)) hk
    simp [biplexMixedStageScale, hd, biplexShiftScale]
  · intro k hk
    have he := biplexShiftedRange_envelope p r safe.input_nonneg k
    change (1 / 2 : ℝ) *
      (biplexShiftedRange p r k +
        biplexTwiddleNormEnvelope (biplexCoreBinPt p) k (biplexShiftedRange p r k)) +
          ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ) ≤
      (3 / 2 : ℝ) * (biplexShiftedRange p r k +
        ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ))
    have hmul : (1 / 2 : ℝ) *
        (biplexShiftedRange p r k +
          biplexTwiddleNormEnvelope (biplexCoreBinPt p) k (biplexShiftedRange p r k)) ≤
        (1 / 2 : ℝ) *
          (3 * biplexShiftedRange p r k +
            ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ)) :=
      mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc
      (1 / 2 : ℝ) *
          (biplexShiftedRange p r k +
            biplexTwiddleNormEnvelope (biplexCoreBinPt p) k (biplexShiftedRange p r k)) +
          ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ) ≤
        (1 / 2 : ℝ) *
          (3 * biplexShiftedRange p r k +
            ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ)) +
          ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ) :=
        add_le_add_left hmul (((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ))
      _ = (3 / 2 : ℝ) * (biplexShiftedRange p r k +
          ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ)) := by ring

/-- A bound on only the selected fitted physical input frame gives all
actual intermediate converter headroom in a fixed-width, all-shifted FFT.
The two scalar safety inequalities are independent of observed stage words. -/
theorem fbrMixedFrameHeadroom_of_shifted_range (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (hn : 3 ≤ p.FFTSize)
    (hfixed : p.bitgrowth = false) (hh : p.hardcodeShifts = true)
    (hall : ∀ stage, 1 ≤ stage → stage ≤ p.FFTSize →
      p.shiftSchedule.getD (stage - 1) 0 = 1)
    (hc : p.bitgrowth = true → p.inputBitWidth ≤ p.maxBits)
    (q : BusConvertQuant) (o : Ovf) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (t0 lane frame : ℕ) (r : ℝ)
    (hq : q.mode ≠ .truncate) (hl : lane < fftBiplexBusNum p)
    (hfit : FbrInputFrameFit p v t0 frame)
    (safe : BiplexShiftedRangeSafe (fftBiplexCoreParams p) r)
    (hinput : ∀ j < 2 ^ p.FFTSize, ∀ pol < 2,
      ‖fbrInputWordComplex p v lane t0 pol (2 ^ p.FFTSize * frame + j)‖ ≤ r) :
    BiplexMixedNumericFrameHeadroom (fftBiplexCoreParams p) q o
      (fbrPacked p v false) (fbrPacked p v true) shift t0 lane frame := by
  have hall' : ∀ stage, 1 ≤ stage → stage ≤ (fftBiplexCoreParams p).FFTSize →
      (fftBiplexCoreParams p).shiftSchedule.getD (stage - 1) 0 = 1 := by
    simpa [fftBiplexCoreParams] using hall
  have C := biplexShiftedRange_conditions (fftBiplexCoreParams p)
    (by simpa [fftBiplexCoreParams] using hn)
    (by simpa [fftBiplexCoreParams] using hfixed)
    (by simpa [fftBiplexCoreParams] using hh)
    hall' shift t0 frame r safe
  apply fbrMixedFrameHeadroom_of_range p d hc q o v shift t0 lane frame
    (fun _ => (1 / 2 : ℝ)) (biplexShiftedRange (fftBiplexCoreParams p) r)
    hq hl hfit C
  intro j hj pol hp
  simpa [biplexShiftedRange] using hinput j hj pol hp

end Casper.FFT
