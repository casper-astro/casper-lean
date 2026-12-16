/-
  Independent full-precision arithmetic for the pinned conjugating circuit
  `casper_library_multipliers/cmult_4bit_hdl*` (SLX root SID 145).

  The accepted nonconjugating family supplies primitive product, alignment,
  headroom, encoding and decoding lemmas. The public complex specification below
  has the source-exact conjugating signs: real = ac + bd; imaginary = bc - ad.
  No circuit interpreter or correctness assumption occurs in this specification.
  Equivalence to proprietary System Generator Full type inference remains an
  external correspondence boundary, as for the accepted primitive arithmetic.
-/
import CasperLean.Blocks.Cmult4BitHdlArithmetic

namespace Casper.Blocks.Cmult4BitHdlConj

open Casper.Fixed Casper.HW Casper.Blocks.Cmult4BitHdl

/-- Independent full-word real component: the source adds `ac` and `bd`. -/
def realWord (a b c d : TV) : TV := sumWord false (productWord a c) (productWord b d)

/-- Independent full-word imaginary component: the source subtracts `ad` from `bc`. -/
def imagWord (a b c d : TV) : TV := sumWord true (productWord b c) (productWord a d)

/-- Every positive width, every integer binary point and either signedness has
a concrete legal represented word. The fitting hypotheses are satisfiable
throughout the quantified format family. -/
theorem legal_format_witness (w : ℕ) (bp : ℤ) (sgn : Arith) (hw : 0 < w) :
    ∃ x : TV, x.ty = { w := w, arith := sgn, bp := bp } ∧ Fitted x ∧ x.val = 0 := by
  refine ⟨⟨{ w := w, arith := sgn, bp := bp }, 0⟩, rfl,
    ⟨hw, rfl, by positivity⟩, ?_⟩
  cases sgn <;> simp [TV.val, ofBits]

/-- Signed canonical encodings satisfy the numerical contract's input conditions. -/
theorem signed_word_fitted (w : ℕ) (bp z : ℤ) (hw : 0 < w) :
    SignedFitted (signedWord w bp z) := ⟨hw, rfl, rfl, toBits_lt w z⟩

/-- Unsigned canonical payloads satisfy the numerical contract's input conditions. -/
theorem unsigned_word_fitted (w : ℕ) (bp : ℤ) (z : ℕ)
    (hw : 0 < w) (hz : z < 2^w) :
    Fitted (unsignedWord w bp z) := ⟨hw, rfl, hz⟩

/-- The nonzero signed and unsigned end-to-end samples are legal inputs, not
merely arbitrary total histories of malformed words. -/
theorem concrete_input_legality :
    SignedFitted (signedWord 4 0 1) ∧ SignedFitted (signedWord 4 0 2) ∧
    SignedFitted (signedWord 4 0 3) ∧ SignedFitted (signedWord 4 0 4) ∧
    Fitted (unsignedWord 4 0 2) ∧ Fitted (unsignedWord 4 0 1) ∧
    Fitted (unsignedWord 4 0 3) ∧ Fitted (unsignedWord 4 0 4) :=
  ⟨signed_word_fitted 4 0 1 (by decide), signed_word_fitted 4 0 2 (by decide),
   signed_word_fitted 4 0 3 (by decide), signed_word_fitted 4 0 4 (by decide),
   unsigned_word_fitted 4 0 2 (by decide) (by decide),
   unsigned_word_fitted 4 0 1 (by decide) (by decide),
   unsigned_word_fitted 4 0 3 (by decide) (by decide),
   unsigned_word_fitted 4 0 4 (by decide) (by decide)⟩

/-- Exact conjugating multiplication for positive-width signed complex operands with paired metadata. -/
theorem signed_complex_exact (a b c d : TV)
    (ha : SignedFitted a) (hb : SignedFitted b) (hc : SignedFitted c) (hd : SignedFitted d)
    (hab : a.ty = b.ty) (hcd : c.ty = d.ty) :
    (realWord a b c d).ty.w = a.ty.w+c.ty.w+1 ∧
    (imagWord a b c d).ty.w = a.ty.w+c.ty.w+1 ∧
    (realWord a b c d).ty.bp = a.ty.bp+c.ty.bp ∧
    (imagWord a b c d).ty.bp = a.ty.bp+c.ty.bp ∧
    SignedFitted (realWord a b c d) ∧ SignedFitted (imagWord a b c d) ∧
    (realWord a b c d).val = a.val*c.val+b.val*d.val ∧
    (imagWord a b c d).val = b.val*c.val-a.val*d.val := by
  have hac := product_signed a c ha hc
  have hbd := product_signed b d hb hd
  have hbc := product_signed b c hb hc
  have had := product_signed a d ha hd
  have hr := sum_signed false (productWord a c) (productWord b d) hac.1 hbd.1
    (by simp [productWord, productTy, hab, hcd])
  have hi := sum_signed true (productWord b c) (productWord a d) hbc.1 had.1
    (by simp [productWord, productTy, hab, hcd])
  dsimp [realWord, imagWord]
  refine ⟨?_, ?_, ?_, ?_, hr.2.2.1, hi.2.2.1, ?_, ?_⟩
  · simpa [productWord, productTy, hab, hcd] using hr.1
  · simpa [productWord, productTy, hab, hcd] using hi.1
  · simpa [productWord, productTy] using hr.2.1
  · simpa [productWord, productTy, hab, hcd] using hi.2.1
  · simpa [hac.2, hbd.2] using hr.2.2.2
  · simpa [hbc.2, had.2] using hi.2.2.2

/-- For positive-width unsigned complex operands with paired metadata, the real
sum is unsigned, and the imaginary difference is signed without modular wrap. -/
theorem unsigned_complex_exact (a b c d : TV)
    (ha : Fitted a) (hb : Fitted b) (hc : Fitted c) (hd : Fitted d)
    (hua : a.ty.arith = .unsigned) (huc : c.ty.arith = .unsigned)
    (hab : a.ty = b.ty) (hcd : c.ty = d.ty) :
    (realWord a b c d).ty = { w := a.ty.w + c.ty.w + 1, arith := .unsigned, bp := a.ty.bp + c.ty.bp } ∧
    (imagWord a b c d).ty = { w := a.ty.w + c.ty.w + 1, arith := .signed, bp := a.ty.bp + c.ty.bp } ∧
    Fitted (realWord a b c d) ∧ SignedFitted (imagWord a b c d) ∧
    (realWord a b c d).val = a.val * c.val + b.val * d.val ∧
    (imagWord a b c d).val = b.val * c.val - a.val * d.val := by
  have hub : b.ty.arith = .unsigned := by rw [← hab]; exact hua
  have hud : d.ty.arith = .unsigned := by rw [← hcd]; exact huc
  have hac := product_unsigned a c ha hc hua huc
  have hbd := product_unsigned b d hb hd hub hud
  have hbc := product_unsigned b c hb hc hub huc
  have had := product_unsigned a d ha hd hua hud
  have hpac_u : (productWord a c).ty.arith = .unsigned := by simp [productWord, productTy, hua, huc]
  have hpbd_u : (productWord b d).ty.arith = .unsigned := by simp [productWord, productTy, hub, hud]
  have hpbc_u : (productWord b c).ty.arith = .unsigned := by simp [productWord, productTy, hub, huc]
  have hpad_u : (productWord a d).ty.arith = .unsigned := by simp [productWord, productTy, hua, hud]
  have hrules_re := (sum_xsg_width_rules (productWord a c) (productWord b d)
    (by simp [productWord, productTy, hab, hcd])
    (by simp [productWord, productTy, hab, hcd])).1 hpac_u hpbd_u
  have hrules_im := (sum_xsg_width_rules (productWord b c) (productWord a d)
    (by simp [productWord, productTy, hab, hcd])
    (by simp [productWord, productTy, hab, hcd])).1 hpbc_u hpad_u
  have hadd := sum_exact_unsigned_add (productWord a c) (productWord b d)
    (product_fitted a c ha hc) (product_fitted b d hb hd) hpac_u hpbd_u
  have hsub := sum_exact_unsigned_sub (productWord b c) (productWord a d)
    (product_fitted b c hb hc) (product_fitted a d ha hd) hpbc_u hpad_u
  dsimp [realWord, imagWord]
  refine ⟨?_, ?_, sum_fitted false _ _, hsub.2.2.2.1, ?_, ?_⟩
  · simpa [sumWord, productWord, productTy] using hrules_re.1
  · simpa [sumWord, productWord, productTy, hab, hcd] using hrules_im.2
  · have hcode : sumCode false (productWord a c) (productWord b d) = a.val * c.val + b.val * d.val := by
      simp only [sumCode, hac, hbd]
      simp [productWord, productTy, hab, hcd]
    rw [hadd, hcode]
  · have hcode : sumCode true (productWord b c) (productWord a d) = b.val * c.val - a.val * d.val := by
      simp only [sumCode, hbc, had]
      simp [productWord, productTy, hab, hcd]
    rw [hsub.2.2.2.2, hcode]

/-- Exact real code at the finer of the two product binary points. -/
def realCode (a b c d : TV) : ℤ :=
  let bp := max (a.ty.bp+c.ty.bp) (b.ty.bp+d.ty.bp)
  (a.val*c.val) * 2^(bp-(a.ty.bp+c.ty.bp)).toNat +
    (b.val*d.val) * 2^(bp-(b.ty.bp+d.ty.bp)).toNat

/-- Exact imaginary code at the finer of the two product binary points. -/
def imagCode (a b c d : TV) : ℤ :=
  let bp := max (b.ty.bp+c.ty.bp) (a.ty.bp+d.ty.bp)
  (b.val*c.val) * 2^(bp-(b.ty.bp+c.ty.bp)).toNat -
    (a.val*d.val) * 2^(bp-(a.ty.bp+d.ty.bp)).toNat

/-- Complete canonical arithmetic across all four positive widths, all integer
binary points and all sixteen signedness combinations. The independent aligned
integer codes are exact: no rounding, truncation, wrap or saturation occurs. -/
theorem arithmetic_complete (a b c d : TV)
    (ha : Fitted a) (hb : Fitted b) (hc : Fitted c) (hd : Fitted d) :
    (realWord a b c d).val = realCode a b c d ∧
    (imagWord a b c d).val = imagCode a b c d ∧
    (realWord a b c d).ty.arith =
      (if (productTy a c).arith = .signed ∨ (productTy b d).arith = .signed
       then .signed else .unsigned) ∧
    (imagWord a b c d).ty.arith = .signed ∧
    (realWord a b c d).bits < 2^(realWord a b c d).ty.w ∧
    (imagWord a b c d).bits < 2^(imagWord a b c d).ty.w := by
  have hac := product_exact a c ha hc
  have hbd := product_exact b d hb hd
  have hbc := product_exact b c hb hc
  have had := product_exact a d ha hd
  have hr : sumCode false (productWord a c) (productWord b d) = realCode a b c d := by
    simp only [sumCode, hac, hbd]; rfl
  have hi : sumCode true (productWord b c) (productWord a d) = imagCode a b c d := by
    simp only [sumCode, hbc, had]; rfl
  refine ⟨?_, ?_, ?_, rfl, sum_bits_fit _ _ _, sum_bits_fit _ _ _⟩
  · rw [realWord, sum_exact false _ _ (product_fitted a c ha hc) (product_fitted b d hb hd), hr]
  · rw [imagWord, sum_exact true _ _ (product_fitted b c hb hc) (product_fitted a d ha hd), hi]
  · simp [realWord, sumWord, sumTy, productWord]

/-- Raw-word residue decoding for every represented input, including zero-width
and noncanonical words. Exact mathematical multiplication is claimed separately
under the satisfiable `Fitted` conditions in `arithmetic_complete`. -/
theorem arithmetic_raw_decoded (a b c d : TV) :
    (realWord a b c d).val = decodeCode
      ((productTy a c).arith = .signed ∨ (productTy b d).arith = .signed)
      (sumTy false (productWord a c) (productWord b d)).w
      (sumCode false (productWord a c) (productWord b d)) ∧
    (imagWord a b c d).val = decodeCode true
      (sumTy true (productWord b c) (productWord a d)).w
      (sumCode true (productWord b c) (productWord a d)) := by
  constructor
  · simpa [realWord, productWord] using sum_decoded false (productWord a c) (productWord b d)
  · simpa [imagWord] using sum_decoded true (productWord b c) (productWord a d)

/-- Complete output format and packing formula, without any input-domain restriction. -/
theorem output_metadata (a b c d : TV) :
    (realWord a b c d).ty = sumTy false (productWord a c) (productWord b d) ∧
    (imagWord a b c d).ty = sumTy true (productWord b c) (productWord a d) ∧
    (realWord a b c d).bits = toBits (realWord a b c d).ty.w
      (sumCode false (productWord a c) (productWord b d)) ∧
    (imagWord a b c d).bits = toBits (imagWord a b c d).ty.w
      (sumCode true (productWord b c) (productWord a d)) := ⟨rfl, rfl, rfl, rfl⟩

/-- Exact formats reserve one headroom bit after binary-point alignment and any
mixed-signedness extension, even for represented zero-width input words. -/
theorem output_widths (a b c d : TV) :
    (realWord a b c d).ty.w =
      max ((productWord a c).ty.w +
        (max (productWord a c).ty.bp (productWord b d).ty.bp - (productWord a c).ty.bp).toNat +
        (signPad (productWord a c) (productWord b d) (productWord a c).ty).toNat)
      ((productWord b d).ty.w +
        (max (productWord a c).ty.bp (productWord b d).ty.bp - (productWord b d).ty.bp).toNat +
        (signPad (productWord a c) (productWord b d) (productWord b d).ty).toNat) + 1 ∧
    (imagWord a b c d).ty.w =
      max ((productWord b c).ty.w +
        (max (productWord b c).ty.bp (productWord a d).ty.bp - (productWord b c).ty.bp).toNat +
        (signPad (productWord b c) (productWord a d) (productWord b c).ty).toNat)
      ((productWord a d).ty.w +
        (max (productWord b c).ty.bp (productWord a d).ty.bp - (productWord a d).ty.bp).toNat +
        (signPad (productWord b c) (productWord a d) (productWord a d).ty).toNat) + 1 :=
  ⟨sum_width_aligned false _ _, sum_width_aligned true _ _⟩

/-- All possible signed four-bit integer products lie in the sharp interval. -/
theorem fourbit_product_bounds (x y : ℤ)
    (hx : -8 ≤ x ∧ x ≤ 7) (hy : -8 ≤ y ∧ y ≤ 7) :
    -56 ≤ x*y ∧ x*y ≤ 64 := by
  by_cases hx0 : 0 ≤ x
  · by_cases hy0 : 0 ≤ y
    · have hxy := mul_nonneg hx0 hy0
      have hupper := mul_nonneg (show 0 ≤ 7-x by omega) hy0
      constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
    · have hxy := mul_nonpos_of_nonneg_of_nonpos hx0 (show y ≤ 0 by omega)
      have hlower := mul_nonneg (show 0 ≤ 7-x by omega) (show 0 ≤ -y by omega)
      constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  · by_cases hy0 : 0 ≤ y
    · have hxy := mul_nonpos_of_nonpos_of_nonneg (show x ≤ 0 by omega) hy0
      have hlower := mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ 7-y by omega)
      constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
    · have hxy := mul_nonneg_of_nonpos_of_nonpos (show x ≤ 0 by omega) (show y ≤ 0 by omega)
      have hupper := mul_nonneg (show 0 ≤ x+8 by omega) (show 0 ≤ -y by omega)
      constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

/-- Sharp signed-four-bit code bounds and exact nine-bit output widths, for arbitrary
binary points within each complex input. This specialization does not restrict the
general inherited-format family. -/
theorem signed_fourbit_bounds (a b c d : TV)
    (ha : SignedFitted a) (hb : SignedFitted b) (hc : SignedFitted c) (hd : SignedFitted d)
    (hab : a.ty = b.ty) (hcd : c.ty = d.ty) (hwa : a.ty.w = 4) (hwc : c.ty.w = 4) :
    -112 ≤ (realWord a b c d).val ∧ (realWord a b c d).val ≤ 128 ∧
    -120 ≤ (imagWord a b c d).val ∧ (imagWord a b c d).val ≤ 120 ∧
    (realWord a b c d).ty.w = 9 ∧ (imagWord a b c d).ty.w = 9 := by
  have hwb : b.ty.w = 4 := by rw [← hab]; exact hwa
  have hwd : d.ty.w = 4 := by rw [← hcd]; exact hwc
  have av : -8 ≤ a.val ∧ a.val ≤ 7 := by have h := ha.val_bounds; norm_num [hwa] at h; omega
  have bv : -8 ≤ b.val ∧ b.val ≤ 7 := by have h := hb.val_bounds; norm_num [hwb] at h; omega
  have cv : -8 ≤ c.val ∧ c.val ≤ 7 := by have h := hc.val_bounds; norm_num [hwc] at h; omega
  have dv : -8 ≤ d.val ∧ d.val ≤ 7 := by have h := hd.val_bounds; norm_num [hwd] at h; omega
  have hac := fourbit_product_bounds a.val c.val av cv
  have hbd := fourbit_product_bounds b.val d.val bv dv
  have hbc := fourbit_product_bounds b.val c.val bv cv
  have had := fourbit_product_bounds a.val d.val av dv
  rcases signed_complex_exact a b c d ha hb hc hd hab hcd with
    ⟨hrw, hiw, _, _, _, _, hrv, hiv⟩
  rw [hrv, hiv, hrw, hiw, hwa, hwc]
  omega

/-- Nonzero signed witness distinguishing the conjugating signs from its sibling. -/
theorem conjugating_witness :
    (realWord (signedWord 4 0 1) (signedWord 4 0 2)
      (signedWord 4 0 3) (signedWord 4 0 4)).val = 11 ∧
    (imagWord (signedWord 4 0 1) (signedWord 4 0 2)
      (signedWord 4 0 3) (signedWord 4 0 4)).val = 2 := by decide

/-- Each conjugating sign has an independent distinguishing witness. -/
theorem sign_witnesses :
    (realWord (signedWord 4 0 0) (signedWord 4 0 1)
      (signedWord 4 0 0) (signedWord 4 0 1)).val = 1 ∧
    (imagWord (signedWord 4 0 1) (signedWord 4 0 0)
      (signedWord 4 0 0) (signedWord 4 0 1)).val = -1 := by decide

/-- Four signed four-bit minima produce a real result requiring nine signed bits. -/
theorem headroom_witness :
    let v := signedWord 4 3 (-8)
    (realWord v v v v).val = 128 ∧ (imagWord v v v v).val = 0 ∧
    (realWord v v v v).ty.w = 9 ∧ (realWord v v v v).ty.bp = 6 := by decide

/-- All stated signed-four-bit arithmetic endpoints are attained. -/
theorem signed_fourbit_extremes_witness :
    let lo := signedWord 4 0 (-8)
    let hi := signedWord 4 0 7
    (realWord hi hi lo lo).val = -112 ∧
    (realWord lo lo lo lo).val = 128 ∧
    (imagWord lo lo lo hi).val = 120 ∧
    (imagWord lo lo hi lo).val = -120 := by decide

/-- The full-precision unsigned imaginary difference is signed and preserves negatives. -/
theorem unsigned_subtraction_witness :
    let r := realWord (unsignedWord 4 0 2) (unsignedWord 4 0 1)
               (unsignedWord 4 0 3) (unsignedWord 4 0 4)
    let i := imagWord (unsignedWord 4 0 2) (unsignedWord 4 0 1)
               (unsignedWord 4 0 3) (unsignedWord 4 0 4)
    r.ty = { w := 9, arith := .unsigned, bp := 0 } ∧ r.val = 10 ∧
    i.ty = { w := 9, arith := .signed, bp := 0 } ∧ i.val = -5 := by decide

/-- The shared legacy primitive wraps unsigned subtraction. The local source model
uses the accepted full-precision signed-difference arithmetic, and never claims an
unconditional bridge to that legacy primitive or to `Netlist.run`. -/
theorem legacy_unsigned_subtraction_counterexample :
    let x := unsignedWord 8 0 3
    let y := unsignedWord 8 0 8
    (sumWord true x y).val = -5 ∧ (Prim.addFullEval true x y).val = 507 := by decide

/-- Unsigned four-bit extrema exercise carry, positive subtraction and negative subtraction. -/
theorem unsigned_extremes_witness :
    let u0 := unsignedWord 4 0 0
    let u15 := unsignedWord 4 0 15
    (realWord u15 u15 u15 u15).ty = { w := 9, arith := .unsigned, bp := 0 } ∧
    (realWord u15 u15 u15 u15).val = 450 ∧
    (imagWord u15 u0 u0 u15).ty = { w := 9, arith := .signed, bp := 0 } ∧
    (imagWord u15 u0 u0 u15).val = -225 ∧
    (imagWord u0 u15 u15 u0).val = 225 := by decide

/-- Mixed signedness needs a sign extension before the real headroom bit. -/
theorem mixed_signedness_witness :
    let a := signedWord 4 0 (-8)
    let b := unsignedWord 4 0 15
    let c := signedWord 4 0 7
    let d := unsignedWord 4 0 15
    (realWord a b c d).ty = { w := 10, arith := .signed, bp := 0 } ∧
    (realWord a b c d).val = 169 ∧
    (imagWord a b c d).ty = { w := 9, arith := .signed, bp := 0 } ∧
    (imagWord a b c d).val = 225 := by decide

/-- Unequal binary points exercise exact alignment on both public components. -/
theorem unequal_binary_points_witness :
    let a := signedWord 4 1 1
    let b := signedWord 4 0 2
    let c := signedWord 4 2 3
    let d := signedWord 4 0 4
    (realWord a b c d).val = 67 ∧ (realWord a b c d).ty.bp = 3 ∧
    (imagWord a b c d).val = -2 ∧ (imagWord a b c d).ty.bp = 2 := by decide

/-- Zero-width representations are covered by raw semantics, without a false
positive-width exactness claim. -/
theorem zero_width_witness :
    let v := signedWord 0 0 0
    (realWord v v v v).ty.w = 1 ∧ (imagWord v v v v).ty.w = 1 ∧
    (realWord v v v v).val = 0 ∧ (imagWord v v v v).val = 0 := by decide

/-- The physical values implement the starred mask formula even on four different
fixed-point grids. Each input may independently be signed or unsigned. -/
theorem conjugating_value (a b c d : TV)
    (ha : Fitted a) (hb : Fitted b) (hc : Fitted c) (hd : Fitted d) :
    fixedValue (realWord a b c d) = fixedValue a * fixedValue c + fixedValue b * fixedValue d ∧
    fixedValue (imagWord a b c d) = fixedValue b * fixedValue c - fixedValue a * fixedValue d := by
  rw [realWord, imagWord, sum_value false _ _ (product_fitted a c ha hc) (product_fitted b d hb hd),
      sum_value true _ _ (product_fitted b c hb hc) (product_fitted a d ha hd),
      product_value a c ha hc, product_value b d hb hd, product_value b c hb hc,
      product_value a d ha hd]
  exact ⟨rfl, rfl⟩

end Casper.Blocks.Cmult4BitHdlConj
