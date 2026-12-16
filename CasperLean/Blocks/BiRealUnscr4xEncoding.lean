import CasperLean.Blocks.BiRealUnscr4xArithmetic
import CasperLean.Blocks.BiRealUnscr4xContract
import CasperLean.Blocks.HilbertFamilyResolved

/-! Exact classification of the new finite-word adapter. The accepted Hilbert
primitive has a total numerical value domain; this module does not assert that
every such value has a lossless encoding. Custom dimensions E=1 or P=1 are rejected by the repaired parent; their
total-adapter effects are still stated below outside the live-parent domain. These are facts about this Lean adapter, not attributed
defects of a vendor implementation. -/
namespace Casper.BiRealUnscr4x

open Casper.Blocks.HilbertFamily

/-- The special single-format normalization changes downstream metadata while
preserving the source parent's effective packed component width. -/
theorem hilbertRaw_resolvedWidth (r : RawConfig) :
    resolvedWidth (hilbertRaw r) = effectiveWidth r := by
  -- Keep the normalized width equation local to avoid exporting a conflicting shared helper.
  have width : effectiveWidth r =
      (if r.floatingPoint = 1 then normalizedExp r + normalizedFrac r else r.nBits) := rfl
  by_cases hf : r.floatingPoint = 1
  · by_cases ht : r.floatType = 2 <;>
      simp [hilbertRaw, resolvedWidth, hf, ht, width, normalizedExp, normalizedFrac]
  · simp [hilbertRaw, resolvedWidth, hf, width]

/-- Every live parent uses exactly the accepted child's positive lane count and
component width. No later modulo operation is needed to repair a mismatch. -/
theorem parent_hilbert_metadata (c : Config) :
    0 < c.hilbert.lanes ∧ 0 < c.hilbert.width ∧
    (c.hilbert.lanes : Int) = c.raw.nInputs ∧
    (c.hilbert.width : Int) = effectiveWidth c.raw ∧
    c.hilbert.lanes = c.raw.nInputs.toNat ∧
    c.hilbert.width = (effectiveWidth c.raw).toNat ∧
    (packedWidth c.raw).toNat = 2 * c.hilbert.lanes * c.hilbert.width := by
  have hp := Resolved.positive_dimensions _ _ c.hilbertResolved
  have hf := Resolved.exact_integer_fields _ _ c.hilbertResolved
  have hn : (c.hilbert.lanes : Int) = c.raw.nInputs := by
    simpa only [hilbertRaw] using hf.1
  have hw : (c.hilbert.width : Int) = effectiveWidth c.raw := by
    simpa only [hilbertRaw_resolvedWidth] using hf.2.1
  have hpack : packedWidth c.raw = ((2 * c.hilbert.lanes * c.hilbert.width : Nat) : Int) := by
    unfold packedWidth
    rw [← hn, ← hw]
    simp
  refine ⟨hp.2.2.1, hp.2.2.2, hn, hw, ?_, ?_, ?_⟩
  · omega
  · omega
  · rw [hpack]
    exact Int.toNat_natCast _

/-- Floating child dimensions agree with the public component width. Their
positivity is derived from the resolver without an extra Format.Valid premise. -/
theorem parent_float_metadata (c : Config) (hmode : c.hilbert.mode ≠ .fixed) :
    c.hilbert.width = c.hilbert.expWidth + c.hilbert.precision ∧
    0 < c.hilbert.expWidth ∧ 0 < c.hilbert.precision := by
  cases hm : c.hilbert.mode with
  | fixed => exact False.elim (hmode hm)
  | single =>
    have h := Resolved.single_metadata _ _ c.hilbertResolved hm
    exact ⟨h.2.2.2.1, by rw [h.2.1]; decide, by rw [h.2.2.1]; decide⟩
  | custom =>
    have h := Resolved.custom_metadata _ _ c.hilbertResolved hm
    exact ⟨h.2.2.2.2.1, by have := h.2.2.1; omega, by have := h.2.2.2.1; omega⟩

/-- An MSB-first mathematical digit polynomial, separate from the executable
left fold used by packBus. -/
def msbDigits (base : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x * base ^ xs.length + msbDigits base xs

theorem packing_fold_polynomial (base : Nat) (xs : List Nat) (acc : Nat) :
    xs.foldl (fun a x => a * base + x) acc =
      acc * base ^ xs.length + msbDigits base xs := by
  induction xs generalizing acc with
  | nil => simp [msbDigits]
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons, msbDigits, ih, Nat.pow_succ,
      Nat.add_mul]
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc]

theorem msbDigits_bound (base : Nat) (hb : 0 < base) (xs : List Nat)
    (hfit : ∀ x ∈ xs, x < base) : msbDigits base xs < base ^ xs.length := by
  induction xs with
  | nil => simp [msbDigits]
  | cons x xs ih =>
    have hx := hfit x (by simp)
    have ht := ih (fun y hy => hfit y (by simp [hy]))
    have hm := Nat.mul_le_mul_right (base ^ xs.length) (Nat.succ_le_of_lt hx)
    simp only [Nat.succ_mul] at hm
    change x * base ^ xs.length + msbDigits base xs < base ^ (xs.length + 1)
    rw [Nat.pow_succ, Nat.mul_comm (base ^ xs.length) base]
    omega

theorem msbDigits_field (base : Nat) (hb : 0 < base) (xs : List Nat)
    (hfit : ∀ x ∈ xs, x < base) (i : Nat) (hi : i < xs.length) :
    msbDigits base xs / base ^ (xs.length - 1 - i) % base = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx := hfit x (by simp)
    have ht : ∀ y ∈ xs, y < base := fun y hy => hfit y (by simp [hy])
    cases i with
    | zero =>
      simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero,
        List.getElem_cons_zero, msbDigits]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos hb),
        Nat.div_eq_of_lt (msbDigits_bound base hb xs ht), Nat.zero_add,
        Nat.mod_eq_of_lt hx]
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have hindex : (xs.length + 1) - 1 - (i + 1) = xs.length - 1 - i := by omega
      have hsplit : x * base ^ xs.length =
          (x * base ^ i * base) * base ^ (xs.length - 1 - i) := by
        have hlen : xs.length = (i + 1) + (xs.length - 1 - i) := by omega
        conv => lhs; rw [hlen, Nat.pow_add, Nat.pow_succ]
        simp [Nat.mul_assoc]
      simp only [List.length_cons, List.getElem_cons_succ, msbDigits, hindex]
      rw [hsplit, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos hb),
        Nat.add_mul_mod_self_right]
      exact ih ht i hi'

theorem encoded_pair_bound (width re im : Nat) :
    (re % 2 ^ width) * 2 ^ width + im % 2 ^ width < 2 ^ (2 * width) := by
  have hr := Nat.mod_lt re (Nat.two_pow_pos width)
  have hi := Nat.mod_lt im (Nat.two_pow_pos width)
  have hm := Nat.mul_le_mul_right (2 ^ width) (Nat.succ_le_of_lt hr)
  simp only [Nat.succ_mul] at hm
  rw [Nat.two_mul, Nat.pow_add]
  omega

/-- Every complete complex lane occupies exactly its declared pair of fields.
The lane index is counted from the MSB and does not depend on its payload. -/
theorem packBus_complex_field (n width : Nat) (encode : α → Nat)
    (x : Fin n → Complex α) (i : Fin n) :
    packBus n width encode x / 2 ^ ((2 * width) * (n - 1 - i.val)) % 2 ^ (2 * width) =
      (encode (x i).re % 2 ^ width) * 2 ^ width + encode (x i).im % 2 ^ width := by
  let xs := (List.finRange n).map fun j =>
    (encode (x j).re % 2 ^ width) * 2 ^ width + encode (x j).im % 2 ^ width
  have hfit : ∀ y ∈ xs, y < 2 ^ (2 * width) := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact encoded_pair_bound _ _ _
  have hi : i.val < xs.length := by simpa [xs] using i.isLt
  have hf := msbDigits_field (2 ^ (2 * width)) (Nat.two_pow_pos _) xs hfit i.val hi
  simpa [packBus, packing_fold_polynomial, xs, Nat.pow_mul] using hf

private theorem split_pair_fields (q base re im : Nat) (hb : 0 < base)
    (hr : re < base) (hi : im < base) (h : q % (base * base) = re * base + im) :
    q / base % base = re ∧ q % base = im := by
  have hq : q = q / (base * base) * (base * base) + (re * base + im) := by
    rw [← h]
    exact (Nat.div_add_mod' q (base * base)).symm
  have hfactor : q / (base * base) * (base * base) + (re * base + im) =
      im + (q / (base * base) * base + re) * base := by
    simp [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  constructor
  · rw [hq, hfactor, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hi, Nat.zero_add]
    simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
  · rw [hq]
    simp [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hi]

/-- Extraction from the actual left-fold packer recovers real then imaginary
for every lane, including noncanonical inputs and zero component width. -/
theorem packBus_component_fields (n width : Nat) (encode : α → Nat)
    (x : Fin n → Complex α) (i : Fin n) :
    field width (2 * (n - 1 - i.val) + 1) (packBus n width encode x) =
      encode (x i).re % 2 ^ width ∧
    field width (2 * (n - 1 - i.val)) (packBus n width encode x) =
      encode (x i).im % 2 ^ width := by
  have h := packBus_complex_field n width encode x i
  have hbase : 2 ^ (2 * width) = 2 ^ width * 2 ^ width := by
    rw [Nat.two_mul, Nat.pow_add]
  rw [hbase] at h
  have hs := split_pair_fields _ _ _ _ (Nat.two_pow_pos width)
    (Nat.mod_lt _ (Nat.two_pow_pos width)) (Nat.mod_lt _ (Nat.two_pow_pos width)) h
  have he : width * (2 * (n - 1 - i.val)) = (2 * width) * (n - 1 - i.val) := by
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  constructor
  · simpa only [field, Nat.mul_add, Nat.mul_one, he, Nat.pow_add,
      ← Nat.div_div_eq_div_mul] using hs.1
  · simpa only [field, he] using hs.2

theorem encodeSignedWord_bound (width : Nat) (v : Int) :
    encodeSignedWord width v < 2 ^ width := by
  have hp : 0 < (2 : Int) ^ width := halfRange_positive width
  have h0 := Int.emod_nonneg v (show (2 : Int) ^ width ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos v hp
  have hc : ((2 ^ width : Nat) : Int) = (2 : Int) ^ width := by simp
  unfold encodeSignedWord
  omega

/-- The finite signed codec is lossless on the actual W-bit signed range.
The positive-width premise is essential because width-1 uses Nat subtraction. -/
theorem signedComponent_encodeSignedWord (width : Nat) (hw : 0 < width) (v : Int)
    (hv : SignedRange (halfRange (width - 1)) v) :
    signedComponent width (encodeSignedWord width v) = v := by
  let h := halfRange (width - 1)
  have hp : 0 < h := halfRange_positive _
  have hlo : -h ≤ v := hv.1
  have hhi : v < h := hv.2
  have hpow : (2 : Int) ^ width = 2 * h := by
    have hw' : width = (width - 1) + 1 := by omega
    calc
      (2 : Int) ^ width = (2 : Int) ^ ((width - 1) + 1) := congrArg _ hw'
      _ = 2 * h := by simp [h, halfRange, Int.pow_succ, Int.mul_comm]
  have hm : v % (2 * h) = encodeSigned h v := by
    by_cases hn : v < 0
    · have he : (v + 2 * h) % (2 * h) = v + 2 * h :=
        Int.emod_eq_of_lt (by omega) (by omega)
      simpa only [Int.add_emod_right, encodeSigned, if_pos hn] using he
    · simp only [encodeSigned, if_neg hn]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  have h0 : 0 ≤ v % (2 * h) := Int.emod_nonneg _ (by omega)
  unfold signedComponent encodeSignedWord
  rw [hpow]
  change decodeSigned h (((v % (2 * h)).toNat : Int) % (2 * h)) = v
  rw [Int.toNat_of_nonneg h0, Int.emod_emod, hm]
  exact (signed_encoding h v hp hv).2

theorem fixed_packed_components (n width : Nat) (x : Fin n → Complex Int)
    (i : Fin n) (hw : 0 < width)
    (hr : SignedRange (halfRange (width - 1)) (x i).re)
    (hi : SignedRange (halfRange (width - 1)) (x i).im) :
    (fixedBus n width (packBus n width (encodeSignedWord width) x) i).re = (x i).re ∧
    (fixedBus n width (packBus n width (encodeSignedWord width) x) i).im = (x i).im := by
  have h := packBus_component_fields n width (encodeSignedWord width) x i
  simp only [fixedBus, h.1, h.2,
    Nat.mod_eq_of_lt (encodeSignedWord_bound width (x i).re),
    Nat.mod_eq_of_lt (encodeSignedWord_bound width (x i).im)]
  exact ⟨signedComponent_encodeSignedWord width hw _ hr,
    signedComponent_encodeSignedWord width hw _ hi⟩

/-- An independent classification by the observable sign, exponent and fraction
fields. This relation does not invoke the executable decoder. -/
def FloatWordClass (f : Casper.Blocks.HilbertFamily.Float.Format) (bits : Nat) : Casper.Blocks.HilbertFamily.Float.Value → Prop
  | .finite v =>
      floatExponent f bits ≠ 2 ^ f.expWidth - 1 ∧
      v = if floatSign f bits then -(floatMagnitude f bits : Int)
        else (floatMagnitude f bits : Int)
  | .posInf =>
      floatExponent f bits = 2 ^ f.expWidth - 1 ∧
      floatFraction f bits = 0 ∧ floatSign f bits = false
  | .negInf =>
      floatExponent f bits = 2 ^ f.expWidth - 1 ∧
      floatFraction f bits = 0 ∧ floatSign f bits = true
  | .nan =>
      floatExponent f bits = 2 ^ f.expWidth - 1 ∧ floatFraction f bits ≠ 0

/-- The complete decoder relation, including all positive custom dimensions
and even malformed metadata, without a hidden Format.Valid hypothesis. -/
theorem float_word_classification_iff (f : Casper.Blocks.HilbertFamily.Float.Format) (bits : Nat)
    (v : Casper.Blocks.HilbertFamily.Float.Value) : FloatWordClass f bits v ↔ v = decodeFloatWord f bits := by
  by_cases he : floatExponent f bits = 2 ^ f.expWidth - 1
  · by_cases hf : floatFraction f bits = 0
    · cases hs : floatSign f bits <;> cases v <;>
        simp [FloatWordClass, decodeFloatWord, he, hf, hs]
    · cases v <;> simp [FloatWordClass, decodeFloatWord, he, hf]
  · cases v <;> simp [FloatWordClass, decodeFloatWord, he]

theorem float_word_classification (f : Casper.Blocks.HilbertFamily.Float.Format) (bits : Nat) :
    FloatWordClass f bits (decodeFloatWord f bits) :=
  (float_word_classification_iff f bits _).mpr rfl

/-- Exact encoding relation, stated directly in integer/bit-field arithmetic.
For finite values it exposes both the subnormal case and the logarithmic
right-shift case, including any truncation of a noncanonical coefficient.
No numerical preservation property is included in this definition. -/
def FloatEncodingSpec (f : Casper.Blocks.HilbertFamily.Float.Format) : Casper.Blocks.HilbertFamily.Float.Value → Nat → Prop
  | .nan, bits => bits = (2 ^ f.expWidth - 1) * 2 ^ (f.precision - 1) + 1
  | .posInf, bits => bits = (2 ^ f.expWidth - 1) * 2 ^ (f.precision - 1)
  | .negInf, bits => bits = 2 ^ (f.bitWidth - 1) +
      (2 ^ f.expWidth - 1) * 2 ^ (f.precision - 1)
  | .finite v, bits =>
      let sign := if v < 0 then 2 ^ (f.bitWidth - 1) else 0
      let m := v.natAbs
      (m < 2 ^ (f.precision - 1) ∧ bits = sign + m) ∨
      (2 ^ (f.precision - 1) ≤ m ∧
        bits = sign + ((m.log2 + 1 - f.precision + 1) * 2 ^ (f.precision - 1) +
          (m / 2 ^ (m.log2 + 1 - f.precision) - 2 ^ (f.precision - 1))))

theorem float_encoding_spec_iff (f : Casper.Blocks.HilbertFamily.Float.Format) (v : Casper.Blocks.HilbertFamily.Float.Value) (bits : Nat) :
    FloatEncodingSpec f v bits ↔ bits = encodeFloatWord f v := by
  cases v with
  | nan => simp [FloatEncodingSpec, encodeFloatWord, infinityCode]
  | posInf => simp [FloatEncodingSpec, encodeFloatWord, infinityCode]
  | negInf => simp [FloatEncodingSpec, encodeFloatWord, infinityCode]
  | finite v =>
    by_cases hm : v.natAbs < 2 ^ (f.precision - 1)
    · simp [FloatEncodingSpec, encodeFloatWord, finiteMagnitudeCode, hm, Nat.not_le.mpr hm]
    · have hle : 2 ^ (f.precision - 1) ≤ v.natAbs := Nat.le_of_not_gt hm
      simp [FloatEncodingSpec, encodeFloatWord, finiteMagnitudeCode, hm, hle]

theorem float_encoding_spec (f : Casper.Blocks.HilbertFamily.Float.Format) (v : Casper.Blocks.HilbertFamily.Float.Value) :
    FloatEncodingSpec f v (encodeFloatWord f v) :=
  (float_encoding_spec_iff f v _).mpr rfl

/-- An output component after its public W-bit truncation has the exact
encoding relation and complete field classification. This theorem intentionally
does not identify the decoded output with the pre-encoding numerical value. -/
theorem encoded_component_contract (f : Casper.Blocks.HilbertFamily.Float.Format) (width : Nat) (v : Casper.Blocks.HilbertFamily.Float.Value) :
    ∃ encoded : Nat, FloatEncodingSpec f v encoded ∧
      encodeFloatWord f v % 2 ^ width = encoded % 2 ^ width ∧
      FloatWordClass f (encoded % 2 ^ width)
        (decodeFloatWord f (encodeFloatWord f v % 2 ^ width)) := by
  exact ⟨encodeFloatWord f v, float_encoding_spec f v, rfl,
    float_word_classification f _⟩

/-- The repaired half-sum retains a one-quantum subnormal even with E=1.
The old unhalved finite-to-infinity witness no longer describes this circuit. -/
theorem exponent_one_half_sum_preserves_subnormal :
    let f : Casper.Blocks.HilbertFamily.Float.Format := ⟨1, 2⟩
    decodeFloatWord f 1 = .finite 1 ∧
    Casper.Blocks.HilbertFamily.Float.add f (decodeFloatWord f 1) (decodeFloatWord f 1) = .finite 1 ∧
    encodeFloatWord f (.finite 1) = 1 ∧
    decodeFloatWord f (encodeFloatWord f
      (Casper.Blocks.HilbertFamily.Float.add f (decodeFloatWord f 1) (decodeFloatWord f 1))) = .finite 1 := by
  decide

/-- With P=1 the packed format has no fraction bit for a NaN payload. The
adapter's canonical NaN code is the negative-zero word and decodes as zero. -/
theorem precision_one_nan_to_zero :
    let f : Casper.Blocks.HilbertFamily.Float.Format := ⟨2, 1⟩
    decodeFloatWord f 3 = .posInf ∧ decodeFloatWord f 7 = .negInf ∧
    Casper.Blocks.HilbertFamily.Float.add f (decodeFloatWord f 3) (decodeFloatWord f 7) = .nan ∧
    encodeFloatWord f .nan = 4 ∧
    decodeFloatWord f (encodeFloatWord f
      (Casper.Blocks.HilbertFamily.Float.add f (decodeFloatWord f 3) (decodeFloatWord f 7))) = .finite 0 := by
  decide

theorem single_encoding_normal_subnormal_witness :
    decodeFloatWord Casper.Blocks.HilbertFamily.Float.Format.single 1 = .finite 1 ∧
    encodeFloatWord Casper.Blocks.HilbertFamily.Float.Format.single (.finite 1) = 1 ∧
    decodeFloatWord Casper.Blocks.HilbertFamily.Float.Format.single 8388608 = .finite 8388608 ∧
    encodeFloatWord Casper.Blocks.HilbertFamily.Float.Format.single (.finite 8388608) = 8388608 ∧
    decodeFloatWord Casper.Blocks.HilbertFamily.Float.Format.single 1065353216 = Casper.Blocks.HilbertFamily.Float.one Casper.Blocks.HilbertFamily.Float.Format.single ∧
    encodeFloatWord Casper.Blocks.HilbertFamily.Float.Format.single (Casper.Blocks.HilbertFamily.Float.one Casper.Blocks.HilbertFamily.Float.Format.single) = 1065353216 := by
  decide

theorem single_encoding_special_witness :
    encodeFloatWord Casper.Blocks.HilbertFamily.Float.Format.single .posInf = 2139095040 ∧
    decodeFloatWord Casper.Blocks.HilbertFamily.Float.Format.single 2139095040 = .posInf ∧
    encodeFloatWord Casper.Blocks.HilbertFamily.Float.Format.single .negInf = 4286578688 ∧
    decodeFloatWord Casper.Blocks.HilbertFamily.Float.Format.single 4286578688 = .negInf ∧
    encodeFloatWord Casper.Blocks.HilbertFamily.Float.Format.single .nan = 2139095041 ∧
    decodeFloatWord Casper.Blocks.HilbertFamily.Float.Format.single 2139095041 = .nan ∧
    decodeFloatWord Casper.Blocks.HilbertFamily.Float.Format.single 2147483648 = .finite 0 ∧
    encodeFloatWord Casper.Blocks.HilbertFamily.Float.Format.single (.finite 0) = 0 := by
  decide

theorem custom_encoding_witness :
    let f : Casper.Blocks.HilbertFamily.Float.Format := ⟨2, 3⟩
    decodeFloatWord f 1 = .finite 1 ∧ encodeFloatWord f (.finite 1) = 1 ∧
    decodeFloatWord f 4 = .finite 4 ∧ encodeFloatWord f (.finite 4) = 4 ∧
    decodeFloatWord f 11 = .finite 14 ∧ encodeFloatWord f (.finite 14) = 11 ∧
    decodeFloatWord f 27 = .finite (-14) ∧ encodeFloatWord f (.finite (-14)) = 27 ∧
    decodeFloatWord f (encodeFloatWord f .posInf) = .posInf ∧
    decodeFloatWord f (encodeFloatWord f .negInf) = .negInf ∧
    decodeFloatWord f (encodeFloatWord f .nan) = .nan := by
  decide

theorem packBus_bound (n width : Nat) (encode : α → Nat)
    (x : Fin n → Complex α) : packBus n width encode x < 2 ^ (2 * n * width) := by
  let xs := (List.finRange n).map fun j =>
    (encode (x j).re % 2 ^ width) * 2 ^ width + encode (x j).im % 2 ^ width
  have hfit : ∀ y ∈ xs, y < 2 ^ (2 * width) := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact encoded_pair_bound _ _ _
  have h := msbDigits_bound (2 ^ (2 * width)) (Nat.two_pow_pos _) xs hfit
  have hlength : xs.length = n := by simp [xs]
  have hexp : (2 * width) * n = 2 * n * width := by
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  change xs.foldl (fun a word => a * 2 ^ (2 * width) + word) 0 < _
  rw [packing_fold_polynomial]
  simpa only [Nat.zero_mul, Nat.zero_add, hlength, ← Nat.pow_mul, hexp] using h

/-- The independent signed nearest-even/saturation contract applies to components
decoded from the actual packed output, not just an intermediate value record. -/
theorem fixedPair_decoded_contract (c : Casper.Blocks.HilbertFamily.Config)
    (a b : Nat) (hw : 0 < c.width) :
    FixedContract (halfRange (c.width - 1)) (fixedFrame c.lanes c.width a b)
      ⟨fixedBus c.lanes c.width (fixedPair c a b).1,
       fixedBus c.lanes c.width (fixedPair c a b).2⟩ := by
  let y := executeFixed (halfRange (c.width - 1)) (fixedFrame c.lanes c.width a b)
  have hc : FixedContract (halfRange (c.width - 1)) (fixedFrame c.lanes c.width a b) y :=
    (hilbert_fixed_contract c a b).2
  change FixedContract (halfRange (c.width - 1)) (fixedFrame c.lanes c.width a b)
    ⟨fixedBus c.lanes c.width (packBus c.lanes c.width (encodeSignedWord c.width) y.even),
     fixedBus c.lanes c.width (packBus c.lanes c.width (encodeSignedWord c.width) y.odd)⟩
  intro i
  have h := hc i
  have her : SignedRange (halfRange (c.width - 1)) (y.even i).re := by
    obtain ⟨_, _, hr⟩ := h.1
    exact hr.1
  have hei : SignedRange (halfRange (c.width - 1)) (y.even i).im := by
    obtain ⟨_, _, hr⟩ := h.2.1
    exact hr.1
  have hor : SignedRange (halfRange (c.width - 1)) (y.odd i).re := by
    obtain ⟨_, _, hr⟩ := h.2.2.1
    exact hr.1
  have hoi : SignedRange (halfRange (c.width - 1)) (y.odd i).im := by
    obtain ⟨_, _, hr⟩ := h.2.2.2
    exact hr.1
  have he := fixed_packed_components c.lanes c.width y.even i hw her hei
  have ho := fixed_packed_components c.lanes c.width y.odd i hw hor hoi
  simpa only [he.1, he.2, ho.1, ho.2] using h

/-- The actual parent-selected fixed arithmetic needs no additional dimension
or range premise: those obligations follow from its successful child resolver. -/
theorem parent_fixed_packed_contract (c : Config) (a b : Nat)
    (hm : c.hilbert.mode = .fixed) :
    FixedContract (halfRange (c.hilbert.width - 1))
      (fixedFrame c.hilbert.lanes c.hilbert.width a b)
      ⟨fixedBus c.hilbert.lanes c.hilbert.width (hilbertPair c.hilbert a b).1,
       fixedBus c.hilbert.lanes c.hilbert.width (hilbertPair c.hilbert a b).2⟩ := by
  simpa only [hilbertPair, hm] using
    fixedPair_decoded_contract c.hilbert a b (parent_hilbert_metadata c).2.1

/-- Independent public bus relation: exact total width, lane identity,
real/imaginary field order, component code, and the decoded classification.
It calls neither packBus nor encodeFloatWord and imposes no lossless codec
premise on the pre-encoding numerical values. -/
def FloatBusEncodingSpec (f : Casper.Blocks.HilbertFamily.Float.Format)
    (n width : Nat) (x : Fin n → Complex Casper.Blocks.HilbertFamily.Float.Value)
    (bits : Nat) : Prop :=
  bits < 2 ^ (2 * n * width) ∧ ∀ i : Fin n,
    ∃ re im : Nat,
      FloatEncodingSpec f (x i).re re ∧ FloatEncodingSpec f (x i).im im ∧
      field width (2 * (n - 1 - i.val) + 1) bits = re % 2 ^ width ∧
      field width (2 * (n - 1 - i.val)) bits = im % 2 ^ width ∧
      FloatWordClass f (re % 2 ^ width) (floatingBus n width f bits i).re ∧
      FloatWordClass f (im % 2 ^ width) (floatingBus n width f bits i).im

theorem floatBusEncoding_spec (f : Casper.Blocks.HilbertFamily.Float.Format)
    (n width : Nat) (x : Fin n → Complex Casper.Blocks.HilbertFamily.Float.Value) :
    FloatBusEncodingSpec f n width x (packBus n width (encodeFloatWord f) x) := by
  refine ⟨packBus_bound n width (encodeFloatWord f) x, ?_⟩
  intro i
  have h := packBus_component_fields n width (encodeFloatWord f) x i
  refine ⟨encodeFloatWord f (x i).re, encodeFloatWord f (x i).im,
    float_encoding_spec f _, float_encoding_spec f _, h.1, h.2, ?_, ?_⟩
  · change FloatWordClass f (encodeFloatWord f (x i).re % 2 ^ width)
      (decodeFloatWord f (field width (2 * (n - 1 - i.val) + 1)
        (packBus n width (encodeFloatWord f) x)))
    rw [h.1]
    exact float_word_classification f _
  · change FloatWordClass f (encodeFloatWord f (x i).im % 2 ^ width)
      (decodeFloatWord f (field width (2 * (n - 1 - i.val))
        (packBus n width (encodeFloatWord f) x)))
    rw [h.2]
    exact float_word_classification f _

/-- The independent public floating contract combines the accepted numerical
AddSpec/SubSpec relations with exact finite-word encoding and decoding effects.
The existential value is a conclusion witnessed by the execution proof, never
an assumed child behavior. All custom dimensions remain represented. -/
def FloatingPackedContract (c : Casper.Blocks.HilbertFamily.Config)
    (a b : Nat) (out : Nat × Nat) : Prop :=
  ∃ y : Outputs Casper.Blocks.HilbertFamily.Float.Value c.lanes,
    FloatingContract (floatFormat c) (floatingFrame c a b) y ∧
    FloatBusEncodingSpec (floatFormat c) c.lanes c.width y.even out.1 ∧
    FloatBusEncodingSpec (floatFormat c) c.lanes c.width y.odd out.2

theorem floatingPair_packed_contract (c : Casper.Blocks.HilbertFamily.Config) (a b : Nat) :
    FloatingPackedContract c a b (floatingPair c a b) := by
  refine ⟨executeFloat (floatFormat c) (floatingFrame c a b),
    (hilbert_float_contract c a b).2, ?_, ?_⟩
  · exact floatBusEncoding_spec _ _ _ _
  · exact floatBusEncoding_spec _ _ _ _

theorem parent_floating_packed_contract (c : Config) (a b : Nat)
    (hm : c.hilbert.mode ≠ .fixed) :
    FloatingPackedContract c.hilbert a b (hilbertPair c.hilbert a b) := by
  cases h : c.hilbert.mode with
  | fixed => exact False.elim (hm h)
  | single => simpa only [hilbertPair, h] using floatingPair_packed_contract c.hilbert a b
  | custom => simpa only [hilbertPair, h] using floatingPair_packed_contract c.hilbert a b

/-- Both generated Hilbert instances consume the resolved configuration whose
actual packed outputs satisfy nearest-even saturation for every input word. -/
theorem generated_fixed_packed_contract (c : Config) (a b : Nat)
    (hm : c.hilbert.mode = .fixed) :
    GraphNode.hilbert0 ∈ (generatedGraph c).nodes ∧
    GraphNode.hilbert1 ∈ (generatedGraph c).nodes ∧
    generatedHilbert c.raw .hilbert0 = some (hilbertRaw c.raw) ∧
    generatedHilbert c.raw .hilbert1 = some (hilbertRaw c.raw) ∧
    FixedContract (halfRange (c.hilbert.width - 1))
      (fixedFrame c.hilbert.lanes c.hilbert.width a b)
      ⟨fixedBus c.hilbert.lanes c.hilbert.width (hilbertPair c.hilbert a b).1,
       fixedBus c.hilbert.lanes c.hilbert.width (hilbertPair c.hilbert a b).2⟩ :=
  ⟨(generated_nodes_exact c.raw .hilbert0).mpr trivial,
   (generated_nodes_exact c.raw .hilbert1).mpr trivial, rfl, rfl,
   parent_fixed_packed_contract c a b hm⟩

/-- The generated floating instances obey the half-sum/half-difference
numerical relation and the exact public packed-field relation at every word. -/
theorem generated_floating_packed_contract (c : Config) (a b : Nat)
    (hm : c.hilbert.mode ≠ .fixed) :
    GraphNode.hilbert0 ∈ (generatedGraph c).nodes ∧
    GraphNode.hilbert1 ∈ (generatedGraph c).nodes ∧
    generatedHilbert c.raw .hilbert0 = some (hilbertRaw c.raw) ∧
    generatedHilbert c.raw .hilbert1 = some (hilbertRaw c.raw) ∧
    FloatingPackedContract c.hilbert a b (hilbertPair c.hilbert a b) :=
  ⟨(generated_nodes_exact c.raw .hilbert0).mpr trivial,
   (generated_nodes_exact c.raw .hilbert1).mpr trivial, rfl, rfl,
   parent_floating_packed_contract c a b hm⟩

/-- CASPER-048 at the present generated fixed Hilbert instance: the maximal
legal positive half-difference produces the positive full-scale code. -/
theorem generated_fixed_full_scale_half_difference (c : Config)
    (_hm : c.hilbert.mode = .fixed) (i : Fin c.hilbert.lanes) :
    GraphNode.hilbert0 ∈ (generatedGraph c).nodes ∧
    generatedHilbert c.raw .hilbert0 = some (hilbertRaw c.raw) ∧
    ((executeFixed (halfRange (c.hilbert.width-1))
      (⟨fun _ => ⟨-(halfRange (c.hilbert.width-1)), 0⟩,
        fun _ => ⟨halfRange (c.hilbert.width-1)-1, 0⟩⟩ : Frame Int c.hilbert.lanes)).odd i).im =
      halfRange (c.hilbert.width-1)-1 :=
  ⟨(generated_nodes_exact c.raw .hilbert0).mpr trivial, rfl,
   fixed_full_scale_half_difference c.hilbert.width c.hilbert.lanes i⟩

/-- CASPER-057 at the actual d2 node: its sync pipeline equals the resolved
arithmetic latency plus the mux register and the optional enable fanout. -/
theorem generated_sync_data_alignment (c : Config) :
    GraphNode.d2 ∈ (generatedGraph c).nodes ∧
    generatedLatency c.raw .d2 = some
      ((childLatency c : Int) + 1 + if asynchronous c.raw then 1 else 0) := by
  refine ⟨(generated_nodes_exact c.raw .d2).mpr trivial, ?_⟩
  change some (syncPipelineLatency c.raw) = _
  rw [sync_arithmetic_alignment, ← resolved_hilbert_latency c]
  rfl

end Casper.BiRealUnscr4x
