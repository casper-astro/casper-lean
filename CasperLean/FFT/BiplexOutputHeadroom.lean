/- Input-side headroom for the final source butterfly converter. -/
import CasperLean.FFT.BiplexTableHeadroom
import CasperLean.FFT.BiplexComplexErrorBounds
import CasperLean.FFT.BiplexGrowthExact

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- A sufficient integer bound on each actual predecessor A and twiddled B
component. B retains the extra bit produced by a general-table twiddle. -/
def biplexOutputOperandHeadroom (p : ButterflyP) (shift : ℕ) : ℤ :=
  if p.bitgrowth then (2 : ℤ) ^ p.inputBitWidth - 1
  else if biplexOutputDown p shift then
    2 * ((2 : ℤ) ^ (p.inputBitWidth - 1) - 2)
  else (2 : ℤ) ^ (p.inputBitWidth - 1) - 1

/-- A source stage still growing under the actual maxBits cap uses its full
extra output bit; its headroom does not depend on the shift sample. -/
theorem biplexOutputOperandHeadroom_core_growth (p : BiplexCoreP)
    (stage shift : ℕ) (hs : 1 ≤ stage) (hg : p.bitgrowth = true)
    (hc : p.inputBitWidth + stage ≤ p.maxBits) :
    biplexOutputOperandHeadroom
      (fftStageNButterfly (biplexCoreStageParams p stage)) shift =
      (2 : ℤ) ^ (biplexCoreStageParams p stage).inputBitWidth - 1 := by
  have hstage := biplexCore_growth_uncapped p stage hs hg hc
  simp [biplexOutputOperandHeadroom, fftStageNButterfly, hstage]

/-- Once maxBits stops growth, the actual selected downshift controls the
safe operand interval. This includes both hardcoded and dynamic controls. -/
theorem biplexOutputOperandHeadroom_core_capped (p : BiplexCoreP)
    (stage shift : ℕ) (hs : 1 ≤ stage) (hg : p.bitgrowth = true)
    (hc : p.maxBits < p.inputBitWidth + stage) :
    biplexOutputOperandHeadroom
      (fftStageNButterfly (biplexCoreStageParams p stage)) shift =
      if biplexOutputDown (fftStageNButterfly (biplexCoreStageParams p stage)) shift then
        2 * ((2 : ℤ) ^ ((biplexCoreStageParams p stage).inputBitWidth - 1) - 2)
      else (2 : ℤ) ^ ((biplexCoreStageParams p stage).inputBitWidth - 1) - 1 := by
  have hfalse : (biplexCoreStageParams p stage).bitgrowth = false := by
    have hiff := biplexCore_growth_iff p stage hs hg
    cases h : (biplexCoreStageParams p stage).bitgrowth
    · rfl
    · have := hiff.mp h
      omega
  simp [biplexOutputOperandHeadroom, fftStageNButterfly, hfalse]

/-- The static source downshift bit chooses the widened input interval. -/
theorem biplexOutputOperandHeadroom_static (p : ButterflyP) (shift : ℕ)
    (hg : p.bitgrowth = false) (hh : p.hardcodeShifts = true) :
    biplexOutputOperandHeadroom p shift =
      if p.downshift then 2 * ((2 : ℤ) ^ (p.inputBitWidth - 1) - 2)
      else (2 : ℤ) ^ (p.inputBitWidth - 1) - 1 := by
  simp [biplexOutputOperandHeadroom, biplexOutputDown, hg, hh]

/-- The dynamic source uses the sampled shift word to choose its interval. -/
theorem biplexOutputOperandHeadroom_dynamic (p : ButterflyP) (shift : ℕ)
    (hg : p.bitgrowth = false) (hh : p.hardcodeShifts = false) :
    biplexOutputOperandHeadroom p shift =
      if shift = 1 then 2 * ((2 : ℤ) ^ (p.inputBitWidth - 1) - 2)
      else (2 : ℤ) ^ (p.inputBitWidth - 1) - 1 := by
  simp [biplexOutputOperandHeadroom, biplexOutputDown, hg, hh]

/-- An integer within the symmetric, one-unit guarded target interval fits
the actual signed output even at the positive endpoint. -/
theorem biplexOutput_signed_of_abs (w : ℕ) (_hw : 0 < w) (z : ℤ)
    (hz : |z| ≤ (2 : ℤ) ^ (w - 1) - 1) :
    BiplexSignedRange w z := by
  have hp : (0 : ℤ) < 2 ^ (w - 1) := by positivity
  obtain ⟨hl, hu⟩ := abs_le.mp hz
  unfold BiplexSignedRange
  constructor <;> omega

/-- The rounder drops one binary-place bit in both static and dynamic
downshift paths. Two source units of guard absorb every source quantizer. -/
theorem biplexOutput_round_one_guard (q : Quant) (w : ℕ) (hw : 1 < w)
    (z : ℤ) (hz : |z| ≤ 2 * ((2 : ℤ) ^ (w - 1) - 2)) :
    BiplexSignedRange w (round q z 1) := by
  have h : |z| ≤ ((2 : ℤ) ^ (w - 1) - 2) * (2 : ℤ) ^ 1 := by
    norm_num at *
    simpa [mul_comm] using hz
  have hr := biplexRound_guard q (w - 1) 1 (by omega) z h
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ w)] using hr

/-- Actual source output conversion is safe from a bound on the full-precision
sum or difference, without assuming anything about converter output. -/
theorem biplexOutput_representable_of_integer_headroom (p : ButterflyP)
    (q : BusConvertQuant) (shift : ℕ) (z : ℤ)
    (hw : 1 < p.inputBitWidth)
    (hzFull : BiplexSignedRange (butterflyArithmeticBWidth p + 1) z)
    (hz : |z| ≤ biplexOutputOperandHeadroom p shift) :
    BiplexOutputRepresentable p q shift z := by
  by_cases hg : p.bitgrowth = true
  · have hbound : |z| ≤ (2 : ℤ) ^ p.inputBitWidth - 1 := by
      simpa [biplexOutputOperandHeadroom, hg] using hz
    simpa [BiplexOutputRepresentable, biplexOutputWidth, biplexOutputInput,
      biplexOutputInputBp, hg, requant_same, Nat.add_sub_cancel] using
      biplexOutput_signed_of_abs (p.inputBitWidth + 1) (by omega) z hbound
  · by_cases hh : p.hardcodeShifts = true
    · by_cases hd : p.downshift = true
      · have hbound : |z| ≤ 2 * ((2 : ℤ) ^ (p.inputBitWidth - 1) - 2) := by
          simpa [biplexOutputOperandHeadroom, biplexOutputDown, hg, hh, hd] using hz
        have hr := biplexOutput_round_one_guard q.mode p.inputBitWidth hw z hbound
        simpa [BiplexOutputRepresentable, biplexOutputWidth, biplexOutputInput,
          biplexOutputInputBp, butterflyStaticShiftBp, hg, hh, hd, requant,
          show ¬p.binPtIn ≥ p.binPtIn + 1 by omega] using hr
      · have hbound : |z| ≤ (2 : ℤ) ^ (p.inputBitWidth - 1) - 1 := by
          simpa [biplexOutputOperandHeadroom, biplexOutputDown, hg, hh, hd] using hz
        simpa [BiplexOutputRepresentable, biplexOutputWidth, biplexOutputInput,
          biplexOutputInputBp, butterflyStaticShiftBp, hg, hh, hd, requant_same]
          using biplexOutput_signed_of_abs p.inputBitWidth (by omega) z hbound
    · by_cases hd : shift = 1
      · have hbound : |z| ≤ 2 * ((2 : ℤ) ^ (p.inputBitWidth - 1) - 2) := by
          simpa [biplexOutputOperandHeadroom, biplexOutputDown, hg, hh, hd] using hz
        have hnorm := biplexNormInteger_exact p true z hzFull
        have hr := biplexOutput_round_one_guard q.mode p.inputBitWidth hw z hbound
        simpa [BiplexOutputRepresentable, biplexOutputWidth, biplexOutputInput,
          biplexOutputInputBp, hg, hh, hd, hnorm, requant,
          show ¬p.binPtIn ≥ p.binPtIn + 1 by omega] using hr
      · have hbound : |z| ≤ (2 : ℤ) ^ (p.inputBitWidth - 1) - 1 := by
          simpa [biplexOutputOperandHeadroom, biplexOutputDown, hg, hh, hd] using hz
        have hnorm := biplexNormInteger_exact p false z hzFull
        have hrew : requant q.mode (2 * z) (p.binPtIn + 1) p.binPtIn = z := by
          simp [requant, show ¬p.binPtIn ≥ p.binPtIn + 1 by omega]
          simpa using (biplexRound_exact q.mode (2 * z) 1 (by simp))
        simpa [BiplexOutputRepresentable, biplexOutputWidth, biplexOutputInput,
          biplexOutputInputBp, hg, hh, hd, hnorm, hrew] using
          biplexOutput_signed_of_abs p.inputBitWidth (by omega) z hbound

/-- The actual source sum/difference is bounded by the two decoded operand
magnitudes for either output port. -/
theorem biplexArithmeticInteger_abs_le_operands (p : ButterflyP)
    (a b port i : ℕ) :
    |biplexArithmeticInteger p a b port i| ≤
      |ofBits true p.inputBitWidth
        (field (List.replicate (2 * p.nInputs) p.inputBitWidth) a i)| +
      |ofBits true (butterflyArithmeticBWidth p)
        (field (List.replicate (2 * p.nInputs) (butterflyArithmeticBWidth p)) b i)| := by
  unfold biplexArithmeticInteger
  split_ifs
  · exact abs_add_le _ _
  · simpa [sub_eq_add_neg] using
      (abs_add_le
        (ofBits true p.inputBitWidth
          (field (List.replicate (2 * p.nInputs) p.inputBitWidth) a i))
        (-ofBits true (butterflyArithmeticBWidth p)
          (field (List.replicate (2 * p.nInputs) (butterflyArithmeticBWidth p)) b i)))

/-- Per-component headroom on the actual source A and twiddled B words makes
the final converter representable, including general-table B's extra bit. -/
theorem biplexOutput_representable_of_operand_headroom (p : ButterflyP)
    (q : BusConvertQuant) (shift a b port i : ℕ)
    (hw : 1 < p.inputBitWidth) (hi : i < 2 * p.nInputs)
    (hhead :
      |ofBits true p.inputBitWidth
        (field (List.replicate (2 * p.nInputs) p.inputBitWidth) a i)| +
      |ofBits true (butterflyArithmeticBWidth p)
        (field (List.replicate (2 * p.nInputs) (butterflyArithmeticBWidth p)) b i)| ≤
        biplexOutputOperandHeadroom p shift) :
    BiplexOutputRepresentable p q shift (biplexArithmeticInteger p a b port i) := by
  apply biplexOutput_representable_of_integer_headroom p q shift _ hw
    (biplexArithmeticInteger_range p a b port i (by omega) hi)
  exact le_trans (biplexArithmeticInteger_abs_le_operands p a b port i) hhead

/-- Per-lane headroom uses the actual predecessor A word and the actual
stage-specific twiddled B word, decoded at their different source widths. -/
def BiplexLocalOutputOperandHeadroom (p : FftStageNP) (q : BusConvertQuant)
    (o : Ovf) (index shift a b lane : ℕ) : Prop :=
  ∀ c < 2,
    |ofBits true p.inputBitWidth
      (field (List.replicate (2 * p.nInputs) p.inputBitWidth) a (2 * lane + c))| +
    |ofBits true (butterflyArithmeticBWidth (fftStageNButterfly p))
      (field (List.replicate (2 * p.nInputs)
        (butterflyArithmeticBWidth (fftStageNButterfly p)))
        (biplexLocalB p q o index b) (2 * lane + c))| ≤
      biplexOutputOperandHeadroom (fftStageNButterfly p) shift

/-- Both actual output components' converter inputs fit from input-side
headroom, for either butterfly output port. -/
theorem biplexLocalOutput_representable_of_operand_headroom (p : FftStageNP)
    (q : BusConvertQuant) (o : Ovf) (index shift a b port lane : ℕ)
    (hw : 1 < p.inputBitWidth) (hl : lane < p.nInputs)
    (hhead : BiplexLocalOutputOperandHeadroom p q o index shift a b lane) :
    ∀ c < 2, BiplexOutputRepresentable (fftStageNButterfly p) q shift
      (biplexArithmeticInteger (fftStageNButterfly p) a
        (biplexLocalB p q o index b) port (2 * lane + c)) := by
  intro c hc
  exact biplexOutput_representable_of_operand_headroom (fftStageNButterfly p)
    q shift a (biplexLocalB p q o index b) port (2 * lane + c)
    (by simpa [fftStageNButterfly] using hw)
    (by change 2 * lane + c < 2 * p.nInputs; omega)
    (hhead c hc)

/-- With sufficient actual operand headroom, either source overflow policy
leaves the final converter's quantized integer unchanged. -/
theorem biplexOutput_decoded_eq_requant_of_operand_headroom (p : ButterflyP)
    (q : BusConvertQuant) (o : Ovf) (shift a b port i : ℕ)
    (hw : 1 < p.inputBitWidth) (hi : i < 2 * p.nInputs)
    (hhead :
      |ofBits true p.inputBitWidth
        (field (List.replicate (2 * p.nInputs) p.inputBitWidth) a i)| +
      |ofBits true (butterflyArithmeticBWidth p)
        (field (List.replicate (2 * p.nInputs) (butterflyArithmeticBWidth p)) b i)| ≤
        biplexOutputOperandHeadroom p shift) :
    biplexDecoded o q.mode (biplexOutputWidth p) (biplexOutputInputBp p)
        p.binPtIn (biplexOutputInput p shift (biplexArithmeticInteger p a b port i)) =
      requant q.mode (biplexOutputInput p shift (biplexArithmeticInteger p a b port i))
        (biplexOutputInputBp p) p.binPtIn := by
  rw [biplexDecoded_eq o q.mode (biplexOutputWidth p) (biplexOutputInputBp p)
    p.binPtIn _ (by unfold biplexOutputWidth; omega)]
  exact biplexFit_exact o (biplexOutputWidth p) _
    (by unfold biplexOutputWidth; omega)
    (biplexOutput_representable_of_operand_headroom p q shift a b port i hw hi hhead)

/-- The actual final converter contributes at most one output LSB of complex
error under source A and twiddled B component headroom. -/
theorem biplexLocalOutputError_nearest_of_operand_headroom (p : FftStageNP)
    (q : BusConvertQuant) (o : Ovf) (index shift a b port lane : ℕ)
    (hw : 1 < p.inputBitWidth) (hl : lane < p.nInputs)
    (hq : q.mode ≠ .truncate)
    (hhead : BiplexLocalOutputOperandHeadroom p q o index shift a b lane) :
    ‖biplexLocalOutputError p q o index shift a b port lane‖ ≤
      ((2 : ℚ) ^ (-fftStageNBinPt p) : ℝ) := by
  exact biplexLocalOutputError_nearest p q o index shift a b port lane
    (by omega) hq
    (biplexLocalOutput_representable_of_operand_headroom p q o
      index shift a b port lane hw hl hhead)

/-- Source truncation contributes at most two output LSBs of complex error
under the same per-component headroom. -/
theorem biplexLocalOutputError_truncate_of_operand_headroom (p : FftStageNP)
    (o : Ovf) (index shift a b port lane : ℕ)
    (hw : 1 < p.inputBitWidth) (hl : lane < p.nInputs)
    (hhead : BiplexLocalOutputOperandHeadroom p .truncate o index shift a b lane) :
    ‖biplexLocalOutputError p .truncate o index shift a b port lane‖ ≤
      (2 * ((2 : ℚ) ^ (-fftStageNBinPt p)) : ℝ) := by
  exact biplexLocalOutputError_truncate p o index shift a b port lane
    (by omega)
    (biplexLocalOutput_representable_of_operand_headroom p .truncate o
      index shift a b port lane hw hl hhead)

end Casper.FFT
