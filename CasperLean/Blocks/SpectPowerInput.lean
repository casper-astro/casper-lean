import CasperLean.Blocks.SpectPowerArithmetic

/-!
# Physical input slices for spect_power

The source selects the upper `w` bits of the actual input word and the lower
`w` bits.  Its input word need not have width `2*w`: wider words have ignored
middle bits, and widths between `w` and `2*w` have overlapping slices.

`normalizeInput` rewires those two selected bit fields into the canonical
`2*w` input of the arithmetic model.  The two physical specifications below
state the direct upper/lower-slice formulas and do not call the normalizer.
The width predicate concerns slice compatibility only; the configuration
adapter separately checks positive component widths in all modes.
-/

namespace Casper.SpectPower

def InputWidthLegal (w inputWidth : Nat) : Prop := w ≤ inputWidth

instance (w inputWidth : Nat) : Decidable (InputWidthLegal w inputWidth) :=
  inferInstanceAs (Decidable (w ≤ inputWidth))

def normalizeInput (w inputWidth : Nat) (raw : Int) : Int :=
  pack w (raw / pow2 (inputWidth - w)) raw

/-- This diagnostic belongs to the Lean adapter, not to MATLAB or Xilinx. -/
def checkedNormalizeInput (w inputWidth : Nat) (raw : Int) : Except String Int :=
  if InputWidthLegal w inputWidth then .ok (normalizeInput w inputWidth raw)
  else .error "input word is narrower than component slice"

theorem checkedNormalizeInput_success (w inputWidth : Nat) (raw : Int) :
    checkedNormalizeInput w inputWidth raw = .ok (normalizeInput w inputWidth raw) ↔
      InputWidthLegal w inputWidth := by
  simp [checkedNormalizeInput]

theorem checkedNormalizeInput_rejection (w inputWidth : Nat) (raw : Int) :
    checkedNormalizeInput w inputWidth raw =
      .error "input word is narrower than component slice" ↔ inputWidth < w := by
  by_cases h : w ≤ inputWidth
  · simp [checkedNormalizeInput, InputWidthLegal, h] <;> omega
  · simp [checkedNormalizeInput, InputWidthLegal, h] <;> omega

theorem inputWidth_partition (w inputWidth : Nat) :
    InputWidthLegal w inputWidth ∨ inputWidth < w := by
  unfold InputWidthLegal
  omega

theorem normalizeInput_range (w inputWidth : Nat) (raw : Int) :
    0 ≤ normalizeInput w inputWidth raw ∧
      normalizeInput w inputWidth raw < pow2 (2 * w) :=
  pack_range w _ _

theorem unpack_normalizeInput (w inputWidth : Nat) (raw : Int) :
    unpack w (normalizeInput w inputWidth raw) =
      ⟨signed w (raw / pow2 (inputWidth - w)), signed w raw⟩ :=
  unpack_pack w _ _

theorem normalizeInput_real (w inputWidth : Nat) (raw : Int) :
    signed w (normalizeInput w inputWidth raw / pow2 w) =
      signed w (raw / pow2 (inputWidth - w)) := by
  have h := congrArg ComponentPair.real (unpack_normalizeInput w inputWidth raw)
  simpa only [unpack, sliceUpper, signed_wrap] using h

theorem normalizeInput_imag (w inputWidth : Nat) (raw : Int) :
    signed w (normalizeInput w inputWidth raw) = signed w raw := by
  have h := congrArg ComponentPair.imag (unpack_normalizeInput w inputWidth raw)
  simpa only [unpack, sliceLower, signed_wrap] using h

def physicalBehavioralSpec (w inputWidth : Nat) (raw : Int) : OutputWord :=
  let real := signed w (raw / pow2 (inputWidth - w))
  let imag := signed w raw
  ⟨2 * w, 2 * ((w : Int) - 1), false, wrap (2 * w) (real * real + imag * imag)⟩

def physicalDspSpec (w inputWidth : Nat) (isSigned : Bool) (raw : Int) : OutputWord :=
  let real := signed w (raw / pow2 (inputWidth - w))
  let imag := signed w raw
  ⟨2 * w, 2 * ((w : Int) - 1), isSigned,
    wrap (2 * w) (wrap 48
      (signed 25 real * signed 18 real + signed 25 imag * signed 18 imag))⟩

theorem behavioralSpec_normalizeInput (w inputWidth : Nat) (raw : Int) :
    behavioralSpec w (normalizeInput w inputWidth raw) =
      physicalBehavioralSpec w inputWidth raw := by
  simp only [behavioralSpec, physicalBehavioralSpec, normalizeInput_real, normalizeInput_imag]

theorem dspSpec_normalizeInput (w inputWidth : Nat) (s : Bool) (raw : Int) :
    dspSpec w s (normalizeInput w inputWidth raw) =
      physicalDspSpec w inputWidth s raw := by
  simp only [dspSpec, physicalDspSpec, normalizeInput_real, normalizeInput_imag]

theorem physicalBehavioralSpec_metadata (w inputWidth : Nat) (raw : Int) :
    (physicalBehavioralSpec w inputWidth raw).width = 2 * w ∧
    (physicalBehavioralSpec w inputWidth raw).binPt = 2 * ((w : Int) - 1) ∧
    (physicalBehavioralSpec w inputWidth raw).isSigned = false ∧
    0 ≤ (physicalBehavioralSpec w inputWidth raw).bits ∧
    (physicalBehavioralSpec w inputWidth raw).bits < pow2 (2 * w) := by
  exact ⟨rfl, rfl, rfl, wrap_nonneg _ _, wrap_lt _ _⟩

theorem physicalDspSpec_metadata (w inputWidth : Nat) (s : Bool) (raw : Int) :
    (physicalDspSpec w inputWidth s raw).width = 2 * w ∧
    (physicalDspSpec w inputWidth s raw).binPt = 2 * ((w : Int) - 1) ∧
    (physicalDspSpec w inputWidth s raw).isSigned = s ∧
    0 ≤ (physicalDspSpec w inputWidth s raw).bits ∧
    (physicalDspSpec w inputWidth s raw).bits < pow2 (2 * w) := by
  exact ⟨rfl, rfl, rfl, wrap_nonneg _ _, wrap_lt _ _⟩

theorem normalizeInput_canonical (w : Nat) (raw : Int)
    (h0 : 0 ≤ raw) (h1 : raw < pow2 (2 * w)) :
    normalizeInput w (2 * w) raw = raw := by
  have h := pack_unpack_canonical w raw h0 h1
  simpa only [normalizeInput, show 2 * w - w = w by omega,
    pack, unpack, sliceUpper, sliceLower, wrap_signed (Nat.le_refl w), wrap_idem] using h

/-- The actual selected bit fields are sufficient; middle bits do not enter. -/
theorem normalizeInput_eq_of_slices (w inputWidth : Nat) (a b : Int)
    (upper : wrap w (a / pow2 (inputWidth - w)) = wrap w (b / pow2 (inputWidth - w)))
    (lower : wrap w a = wrap w b) :
    normalizeInput w inputWidth a = normalizeInput w inputWidth b := by
  simp only [normalizeInput, pack, upper, lower]

theorem coincident_slices (w : Nat) (raw : Int) :
    unpack w (normalizeInput w w raw) = ⟨signed w raw, signed w raw⟩ := by
  simpa [pow2] using unpack_normalizeInput w w raw

/-- Input signedness and binary point are metadata of the packed carrier.
The Slice/Reinterpret children replace them with their explicit component type. -/
structure PhysicalInputWord where
  width : Nat
  binPt : Int
  isSigned : Bool
  bits : Int
  deriving DecidableEq, Repr

def normalizeTypedInput (w : Nat) (word : PhysicalInputWord) : Int :=
  normalizeInput w word.width word.bits

theorem normalizeTypedInput_metadata_ignored (w inputWidth : Nat) (raw bp1 bp2 : Int)
    (s1 s2 : Bool) :
    normalizeTypedInput w ⟨inputWidth, bp1, s1, raw⟩ =
      normalizeTypedInput w ⟨inputWidth, bp2, s2, raw⟩ := rfl

theorem physical_input_metadata_ignored (w inputWidth : Nat) (raw bp1 bp2 : Int)
    (s1 s2 outSigned : Bool) :
    behavioralPrimitive w (normalizeTypedInput w ⟨inputWidth, bp1, s1, raw⟩) =
      behavioralPrimitive w (normalizeTypedInput w ⟨inputWidth, bp2, s2, raw⟩) ∧
    dspPrimitive w outSigned (normalizeTypedInput w ⟨inputWidth, bp1, s1, raw⟩) =
      dspPrimitive w outSigned (normalizeTypedInput w ⟨inputWidth, bp2, s2, raw⟩) := ⟨rfl, rfl⟩

theorem middle_bits_discarded :
    InputWidthLegal 2 6 ∧ (17 : Int) ≠ 29 ∧
    normalizeInput 2 6 17 = 5 ∧ normalizeInput 2 6 29 = 5 ∧
    physicalBehavioralSpec 2 6 17 = physicalBehavioralSpec 2 6 29 ∧
    physicalDspSpec 2 6 false 17 = physicalDspSpec 2 6 false 29 := by decide

theorem overlapping_slices_share_a_bit :
    InputWidthLegal 3 4 ∧
    unpack 3 (normalizeInput 3 4 1) = ⟨0, 1⟩ ∧
    unpack 3 (normalizeInput 3 4 3) = ⟨1, 3⟩ := by decide

theorem actual_input_width_changes_real_slice :
    unpack 3 (normalizeInput 3 4 9) = ⟨-4, 1⟩ ∧ unpack 3 9 = ⟨1, 1⟩ := by decide

theorem narrower_input_rejected :
    checkedNormalizeInput 3 2 1 = .error "input word is narrower than component slice" := rfl

theorem physicalBehavioralSpec_zero (w inputWidth : Nat) :
    physicalBehavioralSpec w inputWidth 0 =
      zeroWord (2 * w) (2 * ((w : Int) - 1)) false := by
  simp [physicalBehavioralSpec, zeroWord]

theorem physicalDspSpec_zero (w inputWidth : Nat) (s : Bool) :
    physicalDspSpec w inputWidth s 0 =
      zeroWord (2 * w) (2 * ((w : Int) - 1)) s := by
  simp [physicalDspSpec, zeroWord]

theorem physical_zero_input_witness (w inputWidth : Nat)
    (legal : InputWidthLegal w inputWidth) (dspSigned : Bool) :
    ∃ raw : Int, InputWidthLegal w inputWidth ∧ 0 ≤ raw ∧ raw < pow2 inputWidth ∧
      physicalBehavioralSpec w inputWidth raw =
        zeroWord (2 * w) (2 * ((w : Int) - 1)) false ∧
      physicalDspSpec w inputWidth dspSigned raw =
        zeroWord (2 * w) (2 * ((w : Int) - 1)) dspSigned := by
  exact ⟨0, legal, by decide, pow2_pos _, physicalBehavioralSpec_zero ..,
    physicalDspSpec_zero ..⟩

theorem pow2_gt_one {w : Nat} (hw : 0 < w) : 1 < pow2 w := by
  have h := pow2_mono (show 1 ≤ w by omega)
  change (2 : Int) ≤ pow2 w at h
  omega

theorem signed_one_of_two_le {w : Nat} (hw : 2 ≤ w) : signed w 1 = 1 := by
  cases w with
  | zero => omega
  | succ k =>
    have hp := pow2_gt_one (show 0 < k by omega)
    exact signed_succ_eq k 1 (by omega) hp

theorem signed_one_square {w : Nat} (hw : 0 < w) : signed w 1 * signed w 1 = 1 := by
  by_cases h1 : w = 1
  · subst w
    decide
  · rw [signed_one_of_two_le (show 2 ≤ w by omega)]
    decide

theorem signed_one_stable {w n : Nat} (hw : 0 < w) (hn : 2 ≤ n) :
    signed n (signed w 1) = signed w 1 := by
  by_cases h1 : w = 1
  · subst w
    change signed n (-1) = -1
    exact signed_minus_one (by omega)
  · rw [signed_one_of_two_le (show 2 ≤ w by omega), signed_one_of_two_le hn]

theorem physical_raw_one_canonical {w inputWidth : Nat}
    (hw : 0 < w) (legal : InputWidthLegal w inputWidth) :
    (0 : Int) ≤ 1 ∧ (1 : Int) < pow2 inputWidth := by
  exact ⟨by decide, pow2_gt_one (by unfold InputWidthLegal at legal; omega)⟩

theorem physicalBehavioralSpec_one_strict {w inputWidth : Nat}
    (hw : 0 < w) (hwidth : w < inputWidth) :
    (physicalBehavioralSpec w inputWidth 1).bits = 1 := by
  have hd : (1 : Int) / pow2 (inputWidth - w) = 0 :=
    Int.ediv_eq_zero_of_lt (by decide) (pow2_gt_one (by omega))
  dsimp only [physicalBehavioralSpec]
  rw [hd, signed_zero, Int.zero_mul, Int.zero_add, signed_one_square hw]
  exact wrap_eq _ _ (by decide) (pow2_gt_one (by omega))

theorem physicalBehavioralSpec_one_coincident {w : Nat} (hw : 0 < w) :
    (physicalBehavioralSpec w w 1).bits = 2 := by
  have hm : (4 : Int) ≤ pow2 (2 * w) := pow2_mono (show 2 ≤ 2 * w by omega)
  have hwrap : wrap (2 * w) 2 = 2 := wrap_eq _ _ (by decide) (by omega)
  simp [physicalBehavioralSpec, pow2, signed_one_square hw, hwrap]

theorem physicalDspSpec_one_strict {w inputWidth : Nat}
    (hw : 0 < w) (hwidth : w < inputWidth) (s : Bool) :
    (physicalDspSpec w inputWidth s 1).bits = 1 := by
  have hd : (1 : Int) / pow2 (inputWidth - w) = 0 :=
    Int.ediv_eq_zero_of_lt (by decide) (pow2_gt_one (by omega))
  have hp := pow2_gt_one (show 0 < 2 * w by omega)
  have hwrap : wrap (2 * w) 1 = 1 := wrap_eq _ _ (by decide) hp
  have h48 : wrap 48 1 = 1 := by decide
  dsimp only [physicalDspSpec]
  rw [hd, signed_zero, signed_zero, signed_zero, Int.zero_mul, Int.zero_add,
    signed_one_stable hw (show 2 ≤ 25 by decide),
    signed_one_stable hw (show 2 ≤ 18 by decide), signed_one_square hw, h48, hwrap]

theorem physicalDspSpec_one_coincident {w : Nat} (hw : 0 < w) (s : Bool) :
    (physicalDspSpec w w s 1).bits = 2 := by
  have hm := pow2_mono (show 2 ≤ 2 * w by omega)
  have hm' : (4 : Int) ≤ pow2 (2 * w) := hm
  have hwrap : wrap (2 * w) 2 = 2 := wrap_eq _ _ (by decide) (by omega)
  have h48 : wrap 48 2 = 2 := by decide
  simp [physicalDspSpec, pow2, signed_one_stable hw (show 2 ≤ 25 by decide),
    signed_one_stable hw (show 2 ≤ 18 by decide), signed_one_square hw, h48, hwrap]

theorem physical_one_bit_behavioral_full_scale :
    physicalBehavioralSpec 1 1 1 = ⟨2, 0, false, 2⟩ := by decide

/-- Raw one is productive at every legal physical width including coincident slices. -/
theorem physical_productive_partition {w inputWidth : Nat}
    (hw : 0 < w) (legal : InputWidthLegal w inputWidth) (ds : Bool) :
    ∃ raw : Int, 0 ≤ raw ∧ raw < pow2 inputWidth ∧
      (physicalBehavioralSpec w inputWidth raw).bits ≠ 0 ∧
      (physicalDspSpec w inputWidth ds raw).bits ≠ 0 := by
  have hc := physical_raw_one_canonical hw legal
  refine ⟨1, hc.1, hc.2, ?_⟩
  rcases Nat.eq_or_lt_of_le legal with h | h
  · subst inputWidth
    rw [physicalBehavioralSpec_one_coincident hw, physicalDspSpec_one_coincident hw]
    decide
  · rw [physicalBehavioralSpec_one_strict hw h, physicalDspSpec_one_strict hw h]
    decide

end Casper.SpectPower
