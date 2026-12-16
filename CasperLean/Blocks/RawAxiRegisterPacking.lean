import CasperLean.Blocks.RawAxiRegisterModel

/-!
All-width packing and decoding laws. The prefix lemma proves that unrelated
more-significant fields cannot affect any occupied suffix field; it does not
assume a packing/decoding correspondence. No vendor conversion is inferred.
-/
namespace Casper.Blocks.RawAxiRegister.Packing

theorem format_width_map (lanes : List Lane) :
    formatWidth (lanes.map Lane.format) = widthSum lanes := by
  simp only [formatWidth, widthSum, List.map_map, Function.comp_def]

theorem quotient_shift (top rest shift : Nat) (hrest : rest < modulus shift) :
    (top * modulus shift + rest) / modulus shift = top := by
  calc
    (top * modulus shift + rest) / modulus shift =
        (rest + top * modulus shift) / modulus shift := by rw [Nat.add_comm]
    _ = rest / modulus shift + top :=
      Nat.add_mul_div_right rest top (modulus_pos shift)
    _ = top := by rw [Nat.div_eq_of_lt hrest, Nat.zero_add]

/-- Every occupied field is recovered even with an arbitrary unsigned prefix
    above the entire packed frame. Width-zero bounded fields contain only zero;
    positive widths, any field count, and any total width share this theorem. -/
theorem sliced_packed_prefix (lanes : List Lane) (upper : Nat)
    (hbits : ∀ lane ∈ lanes, lane.bits < modulus lane.format.width) :
    slicedSpec (upper * modulus (widthSum lanes) + packedSpec lanes)
      (lanes.map Lane.format) = lanes.map Lane.bits := by
  induction lanes generalizing upper with
  | nil => rfl
  | cons lane rest ih =>
      have hhead := hbits lane (by simp)
      have htail : ∀ other ∈ rest, other.bits < modulus other.format.width := by
        intro other hm
        exact hbits other (by simp [hm])
      have hbound := packed_bound rest htail
      have hword :
          upper * modulus (widthSum (lane :: rest)) + packedSpec (lane :: rest) =
            (upper * modulus lane.format.width + lane.bits) *
                modulus (widthSum rest) + packedSpec rest := by
        simp [widthSum_cons, packedSpec, modulus, Nat.pow_add, Nat.add_mul,
          Nat.mul_assoc, Nat.add_assoc]
      rw [hword]
      simp only [List.map_cons, slicedSpec, format_width_map]
      refine congr (congrArg List.cons ?_) ?_
      · rw [quotient_shift _ _ _ hbound, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt hhead]
      · exact ih (upper * modulus lane.format.width + lane.bits) htail

theorem sliced_packed (lanes : List Lane)
    (hbits : ∀ lane ∈ lanes, lane.bits < modulus lane.format.width) :
    slicedSpec (packedSpec lanes) (lanes.map Lane.format) = lanes.map Lane.bits := by
  simpa only [Nat.zero_mul, Nat.zero_add] using sliced_packed_prefix lanes 0 hbits

/-- Source-shaped Concat and running-total Slice recover the complete field
    list, in the original input-pin order, with no width-specific instances. -/
theorem slice_concat (lanes : List Lane)
    (hbits : ∀ lane ∈ lanes, lane.bits < modulus lane.format.width) :
    sliceEval (concatEval lanes) (widthSum lanes) (lanes.map Lane.format) =
      lanes.map Lane.bits := by
  calc
    sliceEval (concatEval lanes) (widthSum lanes) (lanes.map Lane.format) =
        slicedSpec (concatEval lanes) (lanes.map Lane.format) := by
      simpa only [format_width_map] using
        slices_correct (concatEval lanes) (lanes.map Lane.format)
    _ = lanes.map Lane.bits := by rw [concat_correct, sliced_packed lanes hbits]

theorem zip_format_bits (lanes : List Lane) :
    List.zipWith interpret (lanes.map Lane.format) (lanes.map Lane.bits) =
      lanes.map (fun lane => interpret lane.format lane.bits) := by
  induction lanes with
  | nil => rfl
  | cons lane rest ih => simp [ih]

/-- Reinterpret preserves the chosen signedness and binary point after exact
    bit recovery; Boolean fields use the model's explicit Boolean interpretation. -/
theorem decode_concat (lanes : List Lane)
    (hbits : ∀ lane ∈ lanes, lane.bits < modulus lane.format.width) :
    decodeEval (concatEval lanes) (lanes.map Lane.format) =
      lanes.map (fun lane => interpret lane.format lane.bits) := by
  unfold decodeEval
  rw [format_width_map, slice_concat lanes hbits, zip_format_bits]

/-- At the public 32-bit boundary, every legal frame round-trips exactly. The
    upper unused bits are zero by packed_bound; neither truncation nor sign
    conversion can change the recovered occupied bits. -/
theorem register_roundtrip (lanes : List Lane) (hlegal : legalFrame lanes) :
    decodeEval (cast32 (concatEval lanes)) (lanes.map Lane.format) =
      lanes.map (fun lane => interpret lane.format lane.bits) := by
  rw [cast32_exact lanes hlegal]
  have hbits : ∀ lane ∈ lanes, lane.bits < modulus lane.format.width := by
    intro lane hm
    exact (hlegal.2.2 lane hm).2.1
  simpa only [concat_correct] using decode_concat lanes hbits

theorem lanes_eq_of_formats_bits (left right : List Lane)
    (hformats : left.map Lane.format = right.map Lane.format)
    (hbits : left.map Lane.bits = right.map Lane.bits) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons a left ih =>
      cases right with
      | nil => simp at hformats
      | cons b right =>
          simp only [List.map_cons, List.cons.injEq] at hformats hbits
          have hhead : a = b := by
            cases a
            cases b
            simp_all
          exact congr (congrArg List.cons hhead) (ih right hformats.2 hbits.2)

/-- Equal packed words cannot hide loss or permutation of differently valued
    fields when the complete ordered format list is fixed. -/
theorem packed_injective_on_formats (left right : List Lane)
    (hl : ∀ lane ∈ left, lane.bits < modulus lane.format.width)
    (hr : ∀ lane ∈ right, lane.bits < modulus lane.format.width)
    (hformats : left.map Lane.format = right.map Lane.format)
    (hpacked : packedSpec left = packedSpec right) : left = right := by
  apply lanes_eq_of_formats_bits left right hformats
  calc
    left.map Lane.bits = slicedSpec (packedSpec left) (left.map Lane.format) :=
      (sliced_packed left hl).symm
    _ = slicedSpec (packedSpec right) (right.map Lane.format) := by
      rw [hpacked, hformats]
    _ = right.map Lane.bits := sliced_packed right hr

/-- Signed interpretation is in the exact two's-complement half-open interval
    for every positive width and every input word, including out-of-range words
    that are first reduced modulo the declared width. -/
theorem signed_integer_range (width bits : Nat) (hwidth : 0 < width) :
    -Int.ofNat (modulus (width - 1)) ≤ signedInteger width bits ∧
      signedInteger width bits < Int.ofNat (modulus (width - 1)) := by
  have hresidue := Nat.mod_lt bits (modulus_pos width)
  have hhalf := modulus_pos (width - 1)
  have htwice : modulus width = modulus (width - 1) + modulus (width - 1) := by
    exact (Nat.two_pow_pred_add_two_pow_pred hwidth).symm
  have hne : width ≠ 0 := Nat.ne_of_gt hwidth
  unfold signedInteger
  simp only [hne, ↓reduceIte, Int.ofNat_eq_natCast]
  split <;> omega

/-- Signed interpretation is congruent to the raw input word modulo the declared
    width, independently of the shared `interpret` definition. Together with
    `signed_integer_range`, this pins the two's-complement value: a constant or
    otherwise wrong in-range function would violate this congruence. -/
theorem signed_integer_congr (width bits : Nat) (hwidth : 0 < width) :
    signedInteger width bits % Int.ofNat (modulus width) =
      Int.ofNat bits % Int.ofNat (modulus width) := by
  have hne : width ≠ 0 := Nat.ne_of_gt hwidth
  unfold signedInteger
  simp only [hne, ↓reduceIte, Int.ofNat_eq_natCast]
  split
  · rw [Int.natCast_emod, Int.emod_emod]
  · rw [Int.sub_emod_right, Int.natCast_emod, Int.emod_emod]

end Casper.Blocks.RawAxiRegister.Packing
