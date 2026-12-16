/-
Independent closed formulas for the two combinational children of shifter_unit.
The formulas retain every typed-value case of the resolved Lean primitives;
physical type legality and MATLAB expression evaluation are separate boundaries.
-/
import CasperLean.Core.Netlist
import CasperLean.Core.FixedProofs
import CasperLean.Blocks.ShifterUnit

namespace Casper.Blocks.ShifterUnit

open Casper.HW Casper.Fixed

/-- Unsigned, binary-point-zero extraction of a consecutive little-endian bit field.
The formula is meaningful even for malformed raw words; legality is checked separately. -/
def slicePayload (width : ℕ) (offset : ℤ) (pin : TV) : TV :=
  ⟨{ w := width }, pin.bits / 2 ^ offset.toNat % 2 ^ width⟩

/-- Resolved bit-range contract, including the model's successful zero-width case. -/
def sliceValue (width : ℕ) (offset : ℤ) (pin : TV) : Option TV :=
  if 0 ≤ offset ∧ offset + width ≤ pin.ty.w then
    some (slicePayload width offset pin)
  else none

/-- Whether a full-precision union of two wire types has a sign bit. -/
def muxSigned (a b : Ty) : Bool := (a.arith = .signed) || (b.arith = .signed)

/-- Integer-bit requirement, adding a sign bit to unsigned data in a signed union. -/
def integerWidth (signed : Bool) (a : Ty) : ℤ :=
  (a.w : ℤ) - a.bp + if signed ∧ a.arith = .unsigned then 1 else 0

/-- Closed two-input full-precision format, for inputs whose metadata differs. -/
def unionTy (a b : Ty) : Ty :=
  let signed := muxSigned a b
  let bp := max a.bp b.bp
  { w := (max (integerWidth signed a) (integerWidth signed b) + bp).toNat,
    arith := if signed then .signed else .unsigned, bp := bp }

/-- Equal input formats are preserved, including their Boolean flag. Otherwise
the sufficient full-precision signed/binary-point union is used. -/
def commonTy (a b : Ty) : Ty := if a = b then a else unionTy a b

/-- Encode one selected value in the two data inputs' common format. The raw
modulo formula is unconditional; later theorems establish absence of overflow
on fitted ordinary fixed-point values. -/
def promote (a b : Ty) (x : TV) : TV :=
  if a = b then x
  else
    let ty := unionTy a b
    ⟨ty, toBits ty.w (x.val * 2 ^ (ty.bp - x.ty.bp).toNat)⟩

/-- Independent binary selection contract: zero chooses `prev`, one chooses
the extracted parallel word; every other index or nonintegral selector fails. -/
def selectValue (sel prev sliced : TV) : Option TV :=
  if sel.ty.bp = 0 ∧ sel.bits < 2 then
    some (if sel.bits = 0 then promote prev.ty sliced.ty prev
      else promote prev.ty sliced.ty sliced)
  else none

/-- Every resolved Slice execution is exactly the public bit-range formula. -/
theorem slice_evalComb (width : ℕ) (offset : ℤ) (pin : TV) :
    Prim.evalComb (.sliceL width offset false false) [pin] =
      sliceValue width offset pin := by
  simp [Prim.evalComb, sliceValue, slicePayload, Prim.sliceTy]

/-- No supplied slice case is omitted: this is the complete success partition. -/
theorem sliceValue_some_iff (width : ℕ) (offset : ℤ) (pin out : TV) :
    sliceValue width offset pin = some out ↔
      0 ≤ offset ∧ offset + width ≤ pin.ty.w ∧
        out = slicePayload width offset pin := by
  by_cases h : 0 ≤ offset ∧ offset + width ≤ pin.ty.w
  · simp [sliceValue, h, h.1, h.2, eq_comm]
  · simp [sliceValue, h] <;> tauto

/-- Negative lower bounds and ranges beyond the input word are exactly failures. -/
theorem sliceValue_none_iff (width : ℕ) (offset : ℤ) (pin : TV) :
    sliceValue width offset pin = none ↔
      offset < 0 ∨ (pin.ty.w : ℤ) < offset + width := by
  simp [sliceValue] <;> omega

/-- Exact metadata and raw numerical result for every successful slice. -/
theorem sliceValue_formula (width : ℕ) (offset : ℤ) (pin out : TV)
    (h : sliceValue width offset pin = some out) :
    out.ty = { w := width } ∧
      out.bits = pin.bits / 2 ^ offset.toNat % 2 ^ width ∧
      out.val = (pin.bits / 2 ^ offset.toNat % 2 ^ width : ℕ) := by
  obtain ⟨_, _, rfl⟩ := (sliceValue_some_iff width offset pin out).1 h
  simp [slicePayload, TV.val, ofBits]

theorem slicePayload_fits (width : ℕ) (offset : ℤ) (pin : TV) :
    (slicePayload width offset pin).bits < 2 ^ width := by
  exact Nat.mod_lt _ (by positivity)

theorem sliceValue_fits (width : ℕ) (offset : ℤ) (pin out : TV)
    (h : sliceValue width offset pin = some out) : out.bits < 2 ^ out.ty.w := by
  obtain ⟨_, _, rfl⟩ := (sliceValue_some_iff width offset pin out).1 h
  exact slicePayload_fits width offset pin

/-- Width zero is represented, with precisely the zero-width zero word. This
is a Lean-model case, not an assertion of vendor parameter legality. -/
theorem sliceValue_zero (offset : ℤ) (pin : TV) :
    sliceValue 0 offset pin =
      if 0 ≤ offset ∧ offset ≤ pin.ty.w then some ⟨{ w := 0 }, 0⟩ else none := by
  simp [sliceValue, slicePayload, Nat.mod_one]

/-- Extracting the whole fitted word retains its raw bits and decodes them unsigned. -/
theorem sliceValue_whole (pin : TV) (h : pin.bits < 2 ^ pin.ty.w) :
    sliceValue pin.ty.w 0 pin = some ⟨{ w := pin.ty.w }, pin.bits⟩ := by
  simp [sliceValue, slicePayload, Nat.mod_eq_of_lt h]

/-- The primitive's list-based general Mux evaluator agrees with the independent
binary closed formula for all selector and data metadata, including error cases. -/
theorem mux_evalComb (sel prev sliced : TV) :
    Prim.evalComb (.mux 2 0) [sel, prev, sliced] =
      selectValue sel prev sliced := by
  have heq : sliced.ty = prev.ty ↔ prev.ty = sliced.ty := eq_comm
  by_cases h : sel.ty.bp = 0 ∧ sel.bits < 2
  · have hs : sel.bits = 0 ∨ sel.bits = 1 := by omega
    rcases hs with hs | hs <;>
      by_cases he : prev.ty = sliced.ty <;>
      simp [Prim.evalComb, selectValue, h, h.1, hs, heq, he,
        promote, unionTy, muxSigned, integerWidth]
  · have h' : ¬(sel.ty.bp = 0 ∧ sel.bits ≤ 1) := by omega
    simp [Prim.evalComb, selectValue, h, h']

theorem selectValue_none_iff (sel prev sliced : TV) :
    selectValue sel prev sliced = none ↔ sel.ty.bp ≠ 0 ∨ 2 ≤ sel.bits := by
  simp [selectValue] <;> omega

theorem selectValue_some_iff (sel prev sliced out : TV) :
    selectValue sel prev sliced = some out ↔
      sel.ty.bp = 0 ∧ sel.bits < 2 ∧
        out = (if sel.bits = 0 then promote prev.ty sliced.ty prev
          else promote prev.ty sliced.ty sliced) := by
  by_cases h : sel.ty.bp = 0 ∧ sel.bits < 2
  · simp [selectValue, h, h.1, h.2, eq_comm]
  · simp [selectValue, h] <;> tauto

theorem selectValue_prev (sel prev sliced : TV)
    (hb : sel.ty.bp = 0) (hs : sel.bits = 0) :
    selectValue sel prev sliced = some (promote prev.ty sliced.ty prev) := by
  simp [selectValue, hb, hs]

theorem selectValue_pin (sel prev sliced : TV)
    (hb : sel.ty.bp = 0) (hs : sel.bits = 1) :
    selectValue sel prev sliced = some (promote prev.ty sliced.ty sliced) := by
  simp [selectValue, hb, hs]

theorem promote_type (a b : Ty) (x : TV) (hx : x.ty = a ∨ x.ty = b) :
    (promote a b x).ty = commonTy a b := by
  by_cases h : a = b
  · rcases hx with hx | hx <;> simp [promote, commonTy, h, hx]
  · simp [promote, commonTy, h]

/-- Raw selected bits, including malformed words. Equal formats bypass
normalization; unequal formats use the exact integer shift and modulo encoding. -/
theorem promote_bits (a b : Ty) (x : TV) :
    (promote a b x).bits =
      if a = b then x.bits else
        toBits (unionTy a b).w (x.val * 2 ^ ((unionTy a b).bp - x.ty.bp).toNat) := by
  split_ifs with h <;> simp [promote, h]

theorem promote_fits (a b : Ty) (x : TV) (hx : x.bits < 2 ^ x.ty.w) :
    (promote a b x).bits < 2 ^ (promote a b x).ty.w := by
  by_cases h : a = b
  · simpa [promote, h] using hx
  · simpa [promote, h] using toBits_lt (unionTy a b).w
      (x.val * 2 ^ ((unionTy a b).bp - x.ty.bp).toNat)

/-- Full output metadata is independent of which data input is selected. -/
theorem selectValue_type (sel prev sliced out : TV)
    (h : selectValue sel prev sliced = some out) :
    out.ty = commonTy prev.ty sliced.ty := by
  obtain ⟨_, _, rfl⟩ := (selectValue_some_iff sel prev sliced out).1 h
  split_ifs
  · exact promote_type _ _ _ (Or.inl rfl)
  · exact promote_type _ _ _ (Or.inr rfl)

/-- Exact raw output bits for every accepted selector and every data format.
Equal formats bypass encoding, including malformed over-width raw words.
Unequal formats expose the precise binary-point alignment and modulo encoding;
no fitted-word or numerical-preservation assumption is needed. -/
theorem selectValue_bits (sel prev sliced out : TV)
    (h : selectValue sel prev sliced = some out) :
    out.bits = if prev.ty = sliced.ty then
      (if sel.bits = 0 then prev.bits else sliced.bits)
    else toBits (unionTy prev.ty sliced.ty).w
      ((if sel.bits = 0 then prev.val else sliced.val) *
        2 ^ ((unionTy prev.ty sliced.ty).bp -
          (if sel.bits = 0 then prev.ty.bp else sliced.ty.bp)).toNat) := by
  obtain ⟨_, _, rfl⟩ := (selectValue_some_iff sel prev sliced out).1 h
  by_cases hs : sel.bits = 0
  · simpa only [hs, ↓reduceIte] using promote_bits prev.ty sliced.ty prev
  · simpa only [hs, ↓reduceIte] using promote_bits prev.ty sliced.ty sliced

theorem selectValue_fits (sel prev sliced out : TV)
    (hp : prev.bits < 2 ^ prev.ty.w) (hq : sliced.bits < 2 ^ sliced.ty.w)
    (h : selectValue sel prev sliced = some out) : out.bits < 2 ^ out.ty.w := by
  obtain ⟨_, _, rfl⟩ := (selectValue_some_iff sel prev sliced out).1 h
  split_ifs
  · exact promote_fits _ _ _ hp
  · exact promote_fits _ _ _ hq

/-- A fitted numerical wire value. Signed words are not Boolean; both signed
and unsigned formats include fitted zero-width words (necessarily zero).
There is no restriction on the (possibly negative) binary point. -/
structure NumericValue (v : TV) : Prop where
  bits_lt : v.bits < 2 ^ v.ty.w
  signed_not_bool : v.ty.arith = .signed → v.ty.bool = false

theorem slicePayload_numeric (width : ℕ) (offset : ℤ) (pin : TV) :
    NumericValue (slicePayload width offset pin) := by
  refine ⟨slicePayload_fits width offset pin, ?_⟩
  simp [slicePayload]

/-- Every fitted zero-width word denotes zero, regardless of signedness. -/
theorem NumericValue.zero_width {x : TV} (h : NumericValue x) (hw : x.ty.w = 0) :
    x.val = 0 := by
  have hb : x.bits = 0 := by
    have hl := h.bits_lt
    simp [hw] at hl
    exact hl
  simp [TV.val, hw, hb, ofBits]

theorem NumericValue.unsigned_bounds {x : TV} (h : NumericValue x)
    (ha : x.ty.arith = .unsigned) :
    0 ≤ x.val ∧ x.val < (2 : ℤ) ^ x.ty.w := by
  have he : x.val = (x.bits : ℤ) := by simp [TV.val, ha, ofBits]
  rw [he]
  exact ⟨by positivity, by exact_mod_cast h.bits_lt⟩

theorem NumericValue.signed_bounds {x : TV} (h : NumericValue x)
    (ha : x.ty.arith = .signed) :
    -(2 : ℤ) ^ (x.ty.w - 1) ≤ x.val ∧ x.val < (2 : ℤ) ^ (x.ty.w - 1) := by
  by_cases hw : 0 < x.ty.w
  · simpa [TV.val, ha, h.signed_not_bool ha] using
      ofBits_signed_bounds x.ty.w x.bits hw h.bits_lt
  · have hw0 : x.ty.w = 0 := by omega
    rw [h.zero_width hw0]
    simp [hw0]

theorem unionTy_bp_left (a b : Ty) : a.bp ≤ (unionTy a b).bp := le_max_left _ _

theorem unionTy_bp_right (a b : Ty) : b.bp ≤ (unionTy a b).bp := le_max_right _ _

theorem commonTy_bp_left (a b : Ty) : a.bp ≤ (commonTy a b).bp := by
  by_cases h : a = b
  · simp [commonTy, h]
  · simpa [commonTy, h] using unionTy_bp_left a b

theorem commonTy_bp_right (a b : Ty) : b.bp ≤ (commonTy a b).bp := by
  by_cases h : a = b
  · simp [commonTy, h]
  · simpa [commonTy, h] using unionTy_bp_right a b

/-- The full-precision width contains the aligned first word, plus an extra
sign position if the union is signed and that word is unsigned. -/
theorem unionTy_width_left (a b : Ty) :
    a.w + ((unionTy a b).bp - a.bp).toNat +
      (if muxSigned a b ∧ a.arith = .unsigned then 1 else 0) ≤
        (unionTy a b).w := by
  dsimp [unionTy, integerWidth]
  split_ifs <;> omega

theorem unionTy_width_right (a b : Ty) :
    b.w + ((unionTy a b).bp - b.bp).toNat +
      (if muxSigned a b ∧ b.arith = .unsigned then 1 else 0) ≤
        (unionTy a b).w := by
  dsimp [unionTy, integerWidth]
  split_ifs <;> omega

theorem unionTy_width_member (a b : Ty) (x : TV) (hx : x.ty = a ∨ x.ty = b) :
    x.ty.w + ((unionTy a b).bp - x.ty.bp).toNat +
      (if muxSigned a b ∧ x.ty.arith = .unsigned then 1 else 0) ≤
        (unionTy a b).w := by
  rcases hx with hx | hx
  · simpa [hx] using unionTy_width_left a b
  · simpa [hx] using unionTy_width_right a b

private theorem unsigned_scaled_range (w k W : ℕ) (x : ℤ)
    (hx : 0 ≤ x ∧ x < (2 : ℤ) ^ w) (hW : w + k ≤ W) :
    0 ≤ x * 2 ^ k ∧ x * 2 ^ k < (2 : ℤ) ^ W := by
  constructor
  · exact mul_nonneg hx.1 (by positivity)
  · have h := mul_lt_mul_of_pos_right hx.2 (show (0 : ℤ) < 2 ^ k by positivity)
    rw [← pow_add] at h
    exact h.trans_le (pow_le_pow_right₀ (by norm_num) hW)

private theorem signed_scaled_range (w k W : ℕ) (x : ℤ) (hw : 0 < w)
    (hx : -(2 : ℤ) ^ (w - 1) ≤ x ∧ x < (2 : ℤ) ^ (w - 1))
    (hW : w + k ≤ W) :
    -(2 : ℤ) ^ (W - 1) ≤ x * 2 ^ k ∧
      x * 2 ^ k < (2 : ℤ) ^ (W - 1) := by
  have hp : (2 : ℤ) ^ (w - 1 + k) ≤ (2 : ℤ) ^ (W - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hlo := mul_le_mul_of_nonneg_right hx.1 (show (0 : ℤ) ≤ 2 ^ k by positivity)
  have hhi := mul_lt_mul_of_pos_right hx.2 (show (0 : ℤ) < 2 ^ k by positivity)
  rw [neg_mul, ← pow_add] at hlo
  rw [← pow_add] at hhi
  exact ⟨(neg_le_neg hp).trans hlo, hhi.trans_le hp⟩

private theorem union_unsigned_member (a b : Ty) (x : TV)
    (hx : x.ty = a ∨ x.ty = b) (h : muxSigned a b = false) :
    x.ty.arith = .unsigned := by
  rcases hx with hx | hx <;> rw [hx] <;>
    cases ha : a.arith <;> cases hb : b.arith <;> simp_all [muxSigned]

/-- The union format has sufficient headroom: decoding its modulo encoding
recovers the exact aligned input integer. No overflow premise is assumed. -/
theorem union_encoding_exact (a b : Ty) (x : TV)
    (hx : x.ty = a ∨ x.ty = b) (hv : NumericValue x) :
    (⟨unionTy a b,
      toBits (unionTy a b).w
        (x.val * 2 ^ ((unionTy a b).bp - x.ty.bp).toNat)⟩ : TV).val =
      x.val * 2 ^ ((unionTy a b).bp - x.ty.bp).toNat := by
  by_cases hz : x.val = 0
  · rw [hz]
    have hp : 0 < (2 : ℕ) ^ ((unionTy a b).w - 1) := by positivity
    simp [TV.val, toBits, ofBits, not_le.mpr hp]
  have hsize : 0 < x.ty.w := by
    by_contra hn
    exact hz (hv.zero_width (by omega))
  have hW := unionTy_width_member a b x hx
  cases hs : muxSigned a b with
  | false =>
    have ha := union_unsigned_member a b x hx hs
    have hr := unsigned_scaled_range x.ty.w ((unionTy a b).bp - x.ty.bp).toNat
      (unionTy a b).w x.val (hv.unsigned_bounds ha) (by simpa [hs] using hW)
    have hf := ofBits_toBits_unsigned (unionTy a b).w
      (x.val * 2 ^ ((unionTy a b).bp - x.ty.bp).toNat) hr.1 hr.2
    simpa [TV.val, unionTy, hs] using hf
  | true =>
    have hw : 0 < (unionTy a b).w := by
      cases ha : x.ty.arith
      · simp [hs, ha] at hW
        omega
      · simp [hs, ha] at hW
        omega
    have hr :
        -(2 : ℤ) ^ ((unionTy a b).w - 1) ≤
          x.val * 2 ^ ((unionTy a b).bp - x.ty.bp).toNat ∧
        x.val * 2 ^ ((unionTy a b).bp - x.ty.bp).toNat <
          (2 : ℤ) ^ ((unionTy a b).w - 1) := by
      cases ha : x.ty.arith
      · have hbound : x.ty.w + ((unionTy a b).bp - x.ty.bp).toNat ≤
            (unionTy a b).w - 1 := by
          simp [hs, ha] at hW
          omega
        have h := unsigned_scaled_range x.ty.w
          ((unionTy a b).bp - x.ty.bp).toNat ((unionTy a b).w - 1) x.val
          (hv.unsigned_bounds ha) hbound
        refine ⟨?_, h.2⟩
        have hp : (0 : ℤ) ≤ 2 ^ ((unionTy a b).w - 1) := by positivity
        omega
      · exact signed_scaled_range x.ty.w ((unionTy a b).bp - x.ty.bp).toNat
          (unionTy a b).w x.val hsize (hv.signed_bounds ha)
          (by simpa [hs, ha] using hW)
    have hf := ofBits_toBits_signed (unionTy a b).w
      (x.val * 2 ^ ((unionTy a b).bp - x.ty.bp).toNat) hw hr.1 hr.2
    simpa [TV.val, unionTy, hs] using hf

/-- Full-precision promotion preserves the represented number exactly: only
the known power-of-two integer scaling from binary-point alignment occurs. -/
theorem promote_exact (a b : Ty) (x : TV)
    (hx : x.ty = a ∨ x.ty = b) (hv : NumericValue x) :
    (promote a b x).val =
      x.val * 2 ^ ((commonTy a b).bp - x.ty.bp).toNat := by
  by_cases h : a = b
  · rcases hx with hx | hx <;> simp [promote, commonTy, h, hx]
  · simpa [promote, commonTy, h] using union_encoding_exact a b x hx hv

/-- Exact numerical selection for every fitted signed/unsigned pair, every
binary point (including negative ones), and either legal selection value. -/
theorem selectValue_exact (sel prev sliced out : TV)
    (hp : NumericValue prev) (hq : NumericValue sliced)
    (h : selectValue sel prev sliced = some out) :
    out.ty = commonTy prev.ty sliced.ty ∧
      out.val = if sel.bits = 0 then
        prev.val * 2 ^ ((commonTy prev.ty sliced.ty).bp - prev.ty.bp).toNat
      else
        sliced.val * 2 ^ ((commonTy prev.ty sliced.ty).bp - sliced.ty.bp).toNat := by
  refine ⟨selectValue_type sel prev sliced out h, ?_⟩
  obtain ⟨_, _, rfl⟩ := (selectValue_some_iff sel prev sliced out).1 h
  split_ifs
  · exact promote_exact _ _ _ (Or.inl rfl) hp
  · exact promote_exact _ _ _ (Or.inr rfl) hq

/-- Exact rational denotation; integer binary points may be negative. -/
def denotation (x : TV) : ℚ := (x.val : ℚ) * (2 : ℚ) ^ (-x.ty.bp)

/-- Slice denotes exactly the extracted unsigned integer, regardless of the
original pin format or raw-word fit. It does not preserve the pin's sign or scale. -/
theorem slicePayload_denotation (width : ℕ) (offset : ℤ) (pin : TV) :
    denotation (slicePayload width offset pin) =
      (pin.bits / 2 ^ offset.toNat % 2 ^ width : ℕ) := by
  change (((pin.bits / 2 ^ offset.toNat % 2 ^ width : ℕ) : ℤ) : ℚ) *
    (2 : ℚ) ^ (-(0 : ℤ)) = _
  simp only [neg_zero, zpow_zero, mul_one, Int.cast_natCast]

theorem sliceValue_denotation (width : ℕ) (offset : ℤ) (pin out : TV)
    (h : sliceValue width offset pin = some out) :
    denotation out = (pin.bits / 2 ^ offset.toNat % 2 ^ width : ℕ) := by
  obtain ⟨_, _, rfl⟩ := (sliceValue_some_iff width offset pin out).1 h
  exact slicePayload_denotation width offset pin

/-- The full-precision union changes representation, never the exact number,
for any ordinary fitted input format and any integer binary point. -/
theorem promote_denotation (a b : Ty) (x : TV)
    (hx : x.ty = a ∨ x.ty = b) (hv : NumericValue x) :
    denotation (promote a b x) = denotation x := by
  have ht := promote_type a b x hx
  have he := promote_exact a b x hx hv
  have hb : x.ty.bp ≤ (commonTy a b).bp := by
    rcases hx with hx | hx
    · simpa [hx] using commonTy_bp_left a b
    · simpa [hx] using commonTy_bp_right a b
  have hn : (((commonTy a b).bp - x.ty.bp).toNat : ℤ) =
      (commonTy a b).bp - x.ty.bp := Int.toNat_of_nonneg (by omega)
  unfold denotation
  rw [he, ht]
  push_cast
  rw [← zpow_natCast, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), hn]
  congr 2
  omega

theorem selectValue_denotation (sel prev sliced out : TV)
    (hp : NumericValue prev) (hq : NumericValue sliced)
    (h : selectValue sel prev sliced = some out) :
    denotation out = if sel.bits = 0 then denotation prev else denotation sliced := by
  obtain ⟨_, _, rfl⟩ := (selectValue_some_iff sel prev sliced out).1 h
  split_ifs
  · exact promote_denotation _ _ _ (Or.inl rfl) hp
  · exact promote_denotation _ _ _ (Or.inr rfl) hq

/-- A nonzero source word for every positive field width and every nonnegative
offset. Its sole set bit is the bottom bit of the requested field. -/
def productivePin (width offset : ℕ) : TV :=
  ⟨{ w := offset + width }, 2 ^ offset⟩

theorem productivePin_numeric (width offset : ℕ) (hw : 0 < width) :
    NumericValue (productivePin width offset) := by
  refine ⟨?_, ?_⟩
  · change (2 : ℕ) ^ offset < 2 ^ (offset + width)
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  · simp [productivePin]

/-- Parameterized, legal, nonzero slice witness, including width one. -/
theorem productive_slice (width offset : ℕ) (hw : 0 < width) :
    sliceValue width (offset : ℤ) (productivePin width offset) =
      some ⟨{ w := width }, 1⟩ := by
  have hp : 1 < 2 ^ width := Nat.one_lt_pow (by omega) (by decide)
  simp [sliceValue, slicePayload, productivePin, Nat.mod_eq_of_lt hp]

/-- The nonzero witness survives the actual binary selection formula. -/
theorem productive_selection (width : ℕ) :
    selectValue ⟨{ w := 1, bool := true }, 1⟩
      ⟨{ w := width }, 0⟩ ⟨{ w := width }, 1⟩ =
        some ⟨{ w := width }, 1⟩ := by
  simp [selectValue, promote]

/-- Signed input and unsigned slice require an extra sign bit and aligned
binary point. Both selection branches retain the exact represented numbers. -/
theorem signed_fraction_witness :
    selectValue ⟨{ w := 1 }, 0⟩
      ⟨{ w := 4, arith := .signed, bp := 1 }, 13⟩ ⟨{ w := 3 }, 5⟩ =
        some ⟨{ w := 5, arith := .signed, bp := 1 }, 29⟩ ∧
    selectValue ⟨{ w := 1 }, 1⟩
      ⟨{ w := 4, arith := .signed, bp := 1 }, 13⟩ ⟨{ w := 3 }, 5⟩ =
        some ⟨{ w := 5, arith := .signed, bp := 1 }, 10⟩ := by decide

theorem negative_binary_point_witness :
    selectValue ⟨{ w := 1 }, 0⟩
      ⟨{ w := 4, bp := -2 }, 3⟩ ⟨{ w := 3 }, 5⟩ =
        some ⟨{ w := 6 }, 12⟩ := by decide

/-- Boolean metadata is preserved only when both data formats match; here
the non-Boolean slice determines an ordinary one-bit union type. -/
theorem boolean_metadata_witness :
    selectValue ⟨{ w := 1 }, 0⟩
      ⟨{ w := 1, bool := true }, 1⟩ ⟨{ w := 1 }, 0⟩ =
        some ⟨{ w := 1 }, 1⟩ := by decide

/-- Equal-type passthrough does not repair malformed words. This preserves
the known primitive behavior instead of strengthening the specification silently. -/
theorem malformed_equal_type_witness :
    selectValue ⟨{ w := 1 }, 0⟩ ⟨{ w := 1 }, 7⟩ ⟨{ w := 1 }, 0⟩ =
      some ⟨{ w := 1 }, 7⟩ := by decide

/-- Selector acceptance uses raw bits and binary point, not its signedness tag. -/
theorem signed_selector_witness :
    selectValue ⟨{ w := 1, arith := .signed }, 1⟩
      ⟨{ w := 2 }, 1⟩ ⟨{ w := 2 }, 3⟩ = some ⟨{ w := 2 }, 3⟩ := by decide

end Casper.Blocks.ShifterUnit
