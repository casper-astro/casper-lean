import CasperLean.Blocks.SincosCoefficients

/-!
# Explicit reference conversion policies for `sincos`

These are mathematical reference policies, not inferred vendor defaults.
`sincos_init.m` does not select a ROM rounding or overflow policy.  A resolved
ROM may use one of these tables, in which case the formulas below determine
every word; correspondence with a vendor-generated image is a separate check.
-/

namespace Casper.Blocks.SincosFamily

/-- The nearest policy resolves exact half-way ties toward positive infinity. -/
inductive Rounding where
  | floor
  | nearest
  deriving DecidableEq, Repr

inductive Overflow where
  | wrap
  | saturate
  deriving DecidableEq, Repr

noncomputable def scaledCoefficient (e : Expression) (binaryPoint : Int)
    (address : Nat) : ℝ :=
  referenceCoefficient e address * (2 : ℝ) ^ binaryPoint

noncomputable def roundedCode : Rounding → ℝ → Int
  | .floor, x => Int.floor x
  | .nearest, x => Int.floor (x + 1 / 2)

/-- The signed integer interval for a positive width. Width zero is totalized
with the same expression; its final one-element word type still contains zero. -/
def clampSigned (width : Nat) (code : Int) : Int :=
  max (-((2 : Int) ^ (width - 1))) (min ((2 : Int) ^ (width - 1) - 1) code)

/-- Canonical encoding of an arbitrary integer in exactly `width` bits. -/
def canonicalWord (width : Nat) (code : Int) : Fin (2 ^ width) :=
  ⟨(code % ((2 ^ width : Nat) : Int)).toNat, by
    have hp : 0 < (2 ^ width : Nat) := Nat.pow_pos (by decide)
    have hpz : (0 : Int) < ((2 ^ width : Nat) : Int) := by exact_mod_cast hp
    have hm := Int.emod_lt_of_pos code hpz
    have hn := Int.emod_nonneg code (ne_of_gt hpz)
    omega⟩

/-- Exact mathematical word obtained under the explicitly chosen policies. -/
noncomputable def referenceWord (e : Expression) (width : Nat) (binaryPoint : Int)
    (rounding : Rounding) (overflow : Overflow) (address : Nat) : Fin (2 ^ width) :=
  let code := roundedCode rounding (scaledCoefficient e binaryPoint address)
  canonicalWord width (match overflow with
    | .wrap => code
    | .saturate => clampSigned width code)

/-- Materialized finite ROM image in increasing source address order. -/
noncomputable def referenceTable (e : Expression) (width : Nat) (binaryPoint : Int)
    (rounding : Rounding) (overflow : Overflow) : List (Fin (2 ^ width)) :=
  List.ofFn (fun k : Fin (2 ^ e.depthBits) =>
    referenceWord e width binaryPoint rounding overflow k.val)

/-- Two's-complement decoding. The unique width-zero word decodes as zero. -/
def signedDecode (width : Nat) (word : Fin (2 ^ width)) : Int :=
  if word.val < 2 ^ (width - 1) then (word.val : Int)
  else (word.val : Int) - ((2 ^ width : Nat) : Int)

noncomputable def decodeReferenceWord (e : Expression) (width : Nat) (binaryPoint : Int)
    (rounding : Rounding) (overflow : Overflow) (address : Nat) : ℝ :=
  (signedDecode width (referenceWord e width binaryPoint rounding overflow address) : ℝ) *
    coefficientQuantum binaryPoint

theorem canonicalWord_value (width : Nat) (code : Int) :
    (canonicalWord width code).val = (code % ((2 ^ width : Nat) : Int)).toNat := rfl

theorem roundedCode_floor_bounds (x : ℝ) :
    (roundedCode .floor x : ℝ) ≤ x ∧ x < (roundedCode .floor x : ℝ) + 1 := by
  exact ⟨Int.floor_le x, Int.lt_floor_add_one x⟩

/-- Exact error interval, including the direction of the half-way tie. -/
theorem roundedCode_nearest_bounds (x : ℝ) :
    -(1 / 2 : ℝ) ≤ x - (roundedCode .nearest x : ℝ) ∧
      x - (roundedCode .nearest x : ℝ) < 1 / 2 := by
  have hl := Int.floor_le (x + (1 / 2 : ℝ))
  have hu := Int.lt_floor_add_one (x + (1 / 2 : ℝ))
  change -(1 / 2 : ℝ) ≤ x - (Int.floor (x + 1 / 2) : ℝ) ∧
    x - (Int.floor (x + 1 / 2) : ℝ) < 1 / 2
  constructor <;> linarith

theorem referenceWord_wrap_formula (e : Expression) (w : Nat) (b : Int)
    (r : Rounding) (k : Nat) :
    (referenceWord e w b r .wrap k).val =
      (roundedCode r (referenceCoefficient e k * (2 : ℝ) ^ b) %
        ((2 ^ w : Nat) : Int)).toNat := rfl

theorem referenceWord_saturate_formula (e : Expression) (w : Nat) (b : Int)
    (r : Rounding) (k : Nat) :
    (referenceWord e w b r .saturate k).val =
      (clampSigned w (roundedCode r (referenceCoefficient e k * (2 : ℝ) ^ b)) %
        ((2 ^ w : Nat) : Int)).toNat := rfl

@[simp] theorem referenceTable_length (e : Expression) (w : Nat) (b : Int)
    (r : Rounding) (o : Overflow) :
    (referenceTable e w b r o).length = 2 ^ e.depthBits := by
  simp [referenceTable]

theorem referenceTable_get (e : Expression) (w : Nat) (b : Int)
    (r : Rounding) (o : Overflow) (k : Fin (2 ^ e.depthBits)) :
    (referenceTable e w b r o).get
      ⟨k.val, by simp⟩ = referenceWord e w b r o k.val := by
  simp [referenceTable]

theorem referenceWord_fits (e : Expression) (w : Nat) (b : Int)
    (r : Rounding) (o : Overflow) (k : Nat) :
    (referenceWord e w b r o k).val < 2 ^ w :=
  (referenceWord e w b r o k).isLt

theorem referenceWord_zero_width (e : Expression) (b : Int)
    (r : Rounding) (o : Overflow) (k : Nat) :
    (referenceWord e 0 b r o k).val = 0 := by
  have h := referenceWord_fits e 0 b r o k
  norm_num at h
  omega

/-- At the asymmetric positive endpoint, wrap changes +1 to -1. -/
theorem cosine_asymmetric_wrap_witness (d : Nat) :
    (referenceWord ⟨.cosine, false, d⟩ 3 2 .floor .wrap 0).val = 4 ∧
      decodeReferenceWord ⟨.cosine, false, d⟩ 3 2 .floor .wrap 0 = -1 := by
  norm_num [referenceWord, scaledCoefficient, roundedCode, canonicalWord,
    decodeReferenceWord, signedDecode, coefficientQuantum]

/-- At the same endpoint, saturation produces the largest signed word. -/
theorem cosine_asymmetric_saturate_witness (d : Nat) :
    (referenceWord ⟨.cosine, false, d⟩ 3 2 .floor .saturate 0).val = 3 ∧
      decodeReferenceWord ⟨.cosine, false, d⟩ 3 2 .floor .saturate 0 = 3 / 4 := by
  norm_num [referenceWord, scaledCoefficient, roundedCode, canonicalWord,
    clampSigned, decodeReferenceWord, signedDecode, coefficientQuantum]

theorem cosine_symmetric_exact_witness (d : Nat) :
    decodeReferenceWord ⟨.cosine, false, d⟩ 3 1 .floor .wrap 0 = 1 := by
  norm_num [referenceWord, scaledCoefficient, roundedCode, canonicalWord,
    decodeReferenceWord, signedDecode, coefficientQuantum]

/-- With one symmetric bit, the half-way tie breaks the naive assumption that
negating the real input is equivalent to negating its rounded integer code. -/
theorem width_one_nearest_sign_witness (d : Nat) :
    (referenceWord ⟨.cosine, false, d⟩ 1 (-1) .nearest .wrap 0).val = 1 ∧
      (referenceWord ⟨.cosine, true, d⟩ 1 (-1) .nearest .wrap 0).val = 0 := by
  norm_num [referenceWord, scaledCoefficient, roundedCode, canonicalWord]

theorem overflow_policies_distinct (d : Nat) :
    referenceWord ⟨.cosine, false, d⟩ 3 2 .floor .wrap 0 ≠
      referenceWord ⟨.cosine, false, d⟩ 3 2 .floor .saturate 0 := by
  intro h
  have hv := congrArg Fin.val h
  rw [(cosine_asymmetric_wrap_witness d).1,
    (cosine_asymmetric_saturate_witness d).1] at hv
  omega

end Casper.Blocks.SincosFamily
