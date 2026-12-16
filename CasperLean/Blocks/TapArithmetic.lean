import Std
import CasperLean.Blocks.LastTapRealArithmetic

/-!
# Arithmetic of the pinned PFB `tap`

The source is CASPER m2025a, commit
`6989d899ee09873333fdad1b6c182869bcfa027f`,
`casper_library/casper_library_pfbs.slx`, subsystem SID 13.

`c_to_ri` selects the most significant `d` bits and the least significant `d`
bits of the *physical* input. No equation `W = 2*d` is imposed: a wider input
has ignored middle bits, and a narrower legal input has overlapping slices.
The low coefficient word is signed; the remaining coefficient bus is unsigned.
Both multipliers are full precision. `ri_to_c` places real above imaginary;
the parent Concat places that product pair above the current taps input.

These helpers are total even at zero widths. Public resolved-domain checks live
in the family module and retain the raw signed parameters before conversion.
-/

namespace CasperLean.Tap.Arithmetic

def realPart (d : Nat) (din : BitVec W) : BitVec d :=
  din.extractLsb' (W - d) d

def imagPart (d : Nat) (din : BitVec W) : BitVec d :=
  din.extractLsb' 0 d

def coeffPart (k : Nat) (coeff : BitVec C) : BitVec k :=
  coeff.extractLsb' 0 k

def coeffRest (k : Nat) (coeff : BitVec C) : BitVec (C - k) :=
  coeff.extractLsb' k (C - k)

def products (d k : Nat) (din : BitVec W) (coeff : BitVec C) :
    BitVec (d + k) × BitVec (d + k) :=
  (LastTapReal.fullProduct (realPart d din) (coeffPart k coeff),
   LastTapReal.fullProduct (imagPart d din) (coeffPart k coeff))

def packProducts (d k : Nat) (p : BitVec (d + k) × BitVec (d + k)) :
    BitVec ((d + k) + (d + k)) := p.1 ++ p.2

def packedProduct (d k : Nat) (din : BitVec W) (coeff : BitVec C) :
    BitVec ((d + k) + (d + k)) := packProducts d k (products d k din coeff)

def appendTaps (d k : Nat) (packed : BitVec ((d + k) + (d + k)))
    (taps : BitVec T) : BitVec (((d + k) + (d + k)) + T) := packed ++ taps

def productBinPt (d f : Nat) : Nat := d - 1 + f

def taggedProducts (d k f : Nat) (din : BitVec W) (coeff : BitVec C) :
    LastTapReal.TaggedWord (d + k) × LastTapReal.TaggedWord (d + k) :=
  (⟨(products d k din coeff).1, true, productBinPt d f⟩,
   ⟨(products d k din coeff).2, true, productBinPt d f⟩)

def packedOutput (d k : Nat) (packed : BitVec ((d + k) + (d + k)))
    (taps : BitVec T) : LastTapReal.TaggedWord (((d + k) + (d + k)) + T) :=
  ⟨appendTaps d k packed taps, false, 0⟩

def remainingCoefficients (k : Nat) (coeff : BitVec C) :
    LastTapReal.TaggedWord (C - k) := ⟨coeffRest k coeff, false, 0⟩

theorem realPart_toNat (d : Nat) (din : BitVec W) :
    (realPart d din).toNat = (din.toNat >>> (W - d)) % 2 ^ d := rfl

theorem imagPart_toNat (d : Nat) (din : BitVec W) :
    (imagPart d din).toNat = din.toNat % 2 ^ d := by
  simp [imagPart]

theorem coeffPart_toNat (k : Nat) (coeff : BitVec C) :
    (coeffPart k coeff).toNat = coeff.toNat % 2 ^ k := by
  simp [coeffPart]

theorem coeffRest_toNat (k : Nat) (coeff : BitVec C) :
    (coeffRest k coeff).toNat = (coeff.toNat >>> k) % 2 ^ (C - k) := rfl

theorem products_toInt (d k : Nat) (din : BitVec W) (coeff : BitVec C) :
    (products d k din coeff).1.toInt =
        (realPart d din).toInt * (coeffPart k coeff).toInt ∧
    (products d k din coeff).2.toInt =
        (imagPart d din).toInt * (coeffPart k coeff).toInt := by
  constructor <;> exact LastTapReal.fullProduct_toInt _ _

/-- Direct signed numerical specification of both physical slices. -/
theorem products_source_formula (d k : Nat) (din : BitVec W) (coeff : BitVec C) :
    (products d k din coeff).1.toInt =
        ((din.toNat >>> (W - d) : Nat) : Int).bmod (2 ^ d) *
          (coeff.toNat : Int).bmod (2 ^ k) ∧
    (products d k din coeff).2.toInt =
        (din.toNat : Int).bmod (2 ^ d) * (coeff.toNat : Int).bmod (2 ^ k) := by
  simpa [realPart, imagPart, coeffPart] using products_toInt d k din coeff

/-- Exact fractions: data binary point `d-1`, coefficient binary point `f`. -/
theorem products_dyadic (d k f : Nat) (din : BitVec W) (coeff : BitVec C) :
    LastTapReal.asDyadic (productBinPt d f) (products d k din coeff).1 =
      (LastTapReal.asDyadic (d - 1) (realPart d din)).mul
        (LastTapReal.asDyadic f (coeffPart k coeff)) ∧
    LastTapReal.asDyadic (productBinPt d f) (products d k din coeff).2 =
      (LastTapReal.asDyadic (d - 1) (imagPart d din)).mul
        (LastTapReal.asDyadic f (coeffPart k coeff)) := by
  have h := products_toInt d k din coeff
  constructor
  · simp only [LastTapReal.asDyadic, LastTapReal.Dyadic.mul, productBinPt, h.1]
  · simp only [LastTapReal.asDyadic, LastTapReal.Dyadic.mul, productBinPt, h.2]

theorem taggedProducts_metadata (d k f : Nat) (din : BitVec W) (coeff : BitVec C) :
    (taggedProducts d k f din coeff).1.signed = true ∧
    (taggedProducts d k f din coeff).2.signed = true ∧
    (taggedProducts d k f din coeff).1.binaryPoint = ((d - 1 + f : Nat) : Int) ∧
    (taggedProducts d k f din coeff).2.binaryPoint = ((d - 1 + f : Nat) : Int) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem packedOutput_metadata (d k : Nat) (packed : BitVec ((d + k) + (d + k)))
    (taps : BitVec T) :
    (packedOutput d k packed taps).signed = false ∧
    (packedOutput d k packed taps).binaryPoint = 0 := ⟨rfl, rfl⟩

theorem remainingCoefficients_metadata (k : Nat) (coeff : BitVec C) :
    (remainingCoefficients k coeff).bits = coeffRest k coeff ∧
    (remainingCoefficients k coeff).signed = false ∧
    (remainingCoefficients k coeff).binaryPoint = 0 := ⟨rfl, rfl, rfl⟩

theorem product_binary_point_bounded (d k f : Nat) (hf : f ≤ k) :
    productBinPt d f ≤ d + k := by unfold productBinPt; omega

/-- Positive widths provide signed product bounds, discharging overflow internally. -/
theorem product_bounds (d k : Nat) (hd : 0 < d) (hk : 0 < k)
    (din : BitVec W) (coeff : BitVec C) :
    (-(2 : Int) ^ (d + k - 1) ≤ (realPart d din).toInt * (coeffPart k coeff).toInt ∧
      (realPart d din).toInt * (coeffPart k coeff).toInt < (2 : Int) ^ (d + k - 1)) ∧
    (-(2 : Int) ^ (d + k - 1) ≤ (imagPart d din).toInt * (coeffPart k coeff).toInt ∧
      (imagPart d din).toInt * (coeffPart k coeff).toInt < (2 : Int) ^ (d + k - 1)) :=
  ⟨LastTapReal.signed_product_bounds hd hk _ _, LastTapReal.signed_product_bounds hd hk _ _⟩

theorem packProducts_real (d k : Nat) (p : BitVec (d + k) × BitVec (d + k)) :
    (packProducts d k p).extractLsb' (d + k) (d + k) = p.1 :=
  BitVec.extractLsb'_append_eq_left

theorem packProducts_imag (d k : Nat) (p : BitVec (d + k) × BitVec (d + k)) :
    (packProducts d k p).extractLsb' 0 (d + k) = p.2 :=
  BitVec.extractLsb'_append_eq_right

theorem appendTaps_packed (d k : Nat) (packed : BitVec ((d + k) + (d + k)))
    (taps : BitVec T) :
    (appendTaps d k packed taps).extractLsb' T ((d + k) + (d + k)) = packed :=
  BitVec.extractLsb'_append_eq_left

theorem appendTaps_taps (d k : Nat) (packed : BitVec ((d + k) + (d + k)))
    (taps : BitVec T) :
    (appendTaps d k packed taps).extractLsb' 0 T = taps :=
  BitVec.extractLsb'_append_eq_right

theorem appendTaps_real (d k : Nat) (p : BitVec (d + k) × BitVec (d + k))
    (taps : BitVec T) :
    (appendTaps d k (packProducts d k p) taps).extractLsb' (T + (d + k)) (d + k) = p.1 := by
  unfold appendTaps
  rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
  simpa using packProducts_real d k p

theorem appendTaps_imag (d k : Nat) (p : BitVec (d + k) × BitVec (d + k))
    (taps : BitVec T) :
    (appendTaps d k (packProducts d k p) taps).extractLsb' T (d + k) = p.2 := by
  unfold appendTaps
  rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
  simpa using packProducts_imag d k p

theorem concat_toNat (hi : BitVec H) (lo : BitVec L) :
    (hi ++ lo).toNat = hi.toNat * 2 ^ L + lo.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq]

theorem packedOutput_toNat (d k : Nat) (p : BitVec (d + k) × BitVec (d + k))
    (taps : BitVec T) :
    (appendTaps d k (packProducts d k p) taps).toNat =
      (p.1.toNat * 2 ^ (d + k) + p.2.toNat) * 2 ^ T + taps.toNat := by
  simp only [appendTaps, packProducts, concat_toNat]

/-- A three-field decode is a left inverse, so concatenation loses no word bits. -/
theorem packing_injective (d k : Nat)
    (p q : BitVec (d + k) × BitVec (d + k)) (t u : BitVec T)
    (h : appendTaps d k (packProducts d k p) t = appendTaps d k (packProducts d k q) u) :
    p = q ∧ t = u := by
  have hr := congrArg (fun x => x.extractLsb' (T + (d + k)) (d + k)) h
  have hi := congrArg (fun x => x.extractLsb' T (d + k)) h
  have ht := congrArg (fun x => x.extractLsb' 0 T) h
  rw [appendTaps_real, appendTaps_real] at hr
  rw [appendTaps_imag, appendTaps_imag] at hi
  rw [appendTaps_taps, appendTaps_taps] at ht
  exact ⟨Prod.ext hr hi, ht⟩

theorem coeff_split_reassemble (k : Nat) (coeff : BitVec C) (hk : k ≤ C) :
    ((coeffRest k coeff) ++ (coeffPart k coeff)).cast (by omega) = coeff := by
  ext i hi
  simp only [BitVec.getElem_cast, BitVec.getElem_append, coeffRest, coeffPart,
    BitVec.getElem_extractLsb', Nat.zero_add]
  split
  · rw [← BitVec.getLsbD_eq_getElem]
  · simp [show k + (i - k) = i by omega, ← BitVec.getLsbD_eq_getElem]

theorem coeff_split_numeric (k : Nat) (coeff : BitVec C) (hk : k ≤ C) :
    (coeffRest k coeff).toNat * 2 ^ k + (coeffPart k coeff).toNat = coeff.toNat := by
  have h := congrArg BitVec.toNat (coeff_split_reassemble k coeff hk)
  simpa only [BitVec.toNat_cast, concat_toNat] using h

/-- All physical slice positions are explicit, including overlapping inputs. -/
theorem data_bit_positions (d : Nat) (din : BitVec W) (i : Nat) (hi : i < d) :
    (realPart d din).getLsbD i = din.getLsbD (W - d + i) ∧
    (imagPart d din).getLsbD i = din.getLsbD i := by
  simp [realPart, imagPart, hi]

theorem overlapping_slices_agree (d : Nat) (din : BitVec W)
    (i : Nat) (hi : i < d) (hlo : W - d ≤ i) :
    (realPart d din).getLsbD (i - (W - d)) = (imagPart d din).getLsbD i := by
  have h₁ : i - (W - d) < d := by omega
  have h₂ : W - d + (i - (W - d)) = i := by omega
  simp [realPart, imagPart, h₁, h₂, hi]

theorem wide_realPart (d : Nat) (re im : BitVec d) (gap : BitVec G) :
    realPart d ((re ++ gap) ++ im) = re := by
  unfold realPart
  rw [show (d + G + d) - d = d + G by omega]
  rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
  rw [show d + G - d = G by omega]
  exact BitVec.extractLsb'_append_eq_left

theorem wide_imagPart (d : Nat) (re im : BitVec d) (gap : BitVec G) :
    imagPart d ((re ++ gap) ++ im) = im := BitVec.extractLsb'_append_eq_right

theorem middle_bits_ignored (d k : Nat) (re im : BitVec d)
    (gap₁ gap₂ : BitVec G) (coeff : BitVec C) :
    products d k ((re ++ gap₁) ++ im) coeff =
      products d k ((re ++ gap₂) ++ im) coeff := by
  simp [products, wide_realPart, wide_imagPart]

theorem extract_allOnes (W start len : Nat) (h : start + len ≤ W) :
    (BitVec.allOnes W).extractLsb' start len = BitVec.allOnes len := by
  ext i hi
  simp [show start + i < W by omega]

/-- Both product lanes have a useful nonzero witness for every legal physical size. -/
theorem productive_products (W C d k : Nat) (hd : 0 < d) (hk : 0 < k)
    (hwd : d ≤ W) (hkc : k ≤ C) :
    ∃ din : BitVec W, ∃ coeff : BitVec C,
      (products d k din coeff).1.toInt = 1 ∧
      (products d k din coeff).2.toInt = 1 := by
  refine ⟨BitVec.allOnes W, BitVec.allOnes C, ?_⟩
  have hr : realPart d (BitVec.allOnes W) = BitVec.allOnes d :=
    extract_allOnes W (W - d) d (by omega)
  have hi : imagPart d (BitVec.allOnes W) = BitVec.allOnes d :=
    extract_allOnes W 0 d (by omega)
  have hc : coeffPart k (BitVec.allOnes C) = BitVec.allOnes k :=
    extract_allOnes C 0 k (by omega)
  have h := products_toInt d k (BitVec.allOnes W) (BitVec.allOnes C)
  simpa [hr, hi, hc, BitVec.toInt_allOnes, hd, hk] using h

theorem signed_and_packing_witness :
    (products 4 4 (BitVec.ofNat 8 0xE3) (BitVec.ofNat 8 0xA2)).1.toInt = -4 ∧
    (products 4 4 (BitVec.ofNat 8 0xE3) (BitVec.ofNat 8 0xA2)).2.toInt = 6 ∧
    (coeffRest 4 (BitVec.ofNat 8 0xA2)).toNat = 10 ∧
    (appendTaps 4 4 (packedProduct 4 4 (BitVec.ofNat 8 0xE3) (BitVec.ofNat 8 0xA2)) (BitVec.ofNat 4 0x5)).toNat = 1032293 := by
  decide

theorem overlapping_width_witness :
    (realPart 4 (BitVec.ofNat 6 0x3D)).toInt = -1 ∧ (imagPart 4 (BitVec.ofNat 6 0x3D)).toInt = -3 := by decide

theorem equal_width_witness :
    realPart 4 (BitVec.ofNat 4 0xB) = imagPart 4 (BitVec.ofNat 4 0xB) ∧ (realPart 4 (BitVec.ofNat 4 0xB)).toInt = -5 := by decide

theorem wider_width_witness :
    (realPart 4 (BitVec.ofNat 12 0xA7C)).toInt = -6 ∧ (imagPart 4 (BitVec.ofNat 12 0xA7C)).toInt = -4 ∧
    products 4 4 (BitVec.ofNat 12 0xA7C) (BitVec.ofNat 8 0x12) = products 4 4 (BitVec.ofNat 12 0xA0C) (BitVec.ofNat 8 0x12) := by decide

end CasperLean.Tap.Arithmetic
