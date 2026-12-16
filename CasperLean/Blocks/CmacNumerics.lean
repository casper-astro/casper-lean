import CasperLean.Blocks.CmacModel
import CasperLean.Blocks.CmacHistory

/-!
Numerical preservation for the resolved CMAC fixed-point interfaces. These
results justify real/imaginary packing and full-precision mux alignment for
arbitrary widths and binary points; the implementation uses the separately
declared System Generator primitive interpretation from the family contract.
-/
namespace Casper.Cmac.Numerics

/-- Unsigned packed representation: upper component is real, lower is imaginary. -/
def splitWord (w : Nat) (x : BitVec (w + w)) : BitVec w × BitVec w :=
  (BitVec.ofNat w (x.toNat / 2 ^ w), BitVec.ofNat w x.toNat)

theorem splitWord_extract (w : Nat) (x : BitVec (w + w)) :
    splitWord w x = (x.extractLsb' w w, x.extractLsb' 0 w) := by
  apply Prod.ext
  · apply BitVec.eq_of_toNat_eq
    simp [splitWord, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  · apply BitVec.eq_of_toNat_eq
    simp [splitWord, BitVec.extractLsb'_toNat]

/-- Both components survive encoding, including zero-width boundary words. -/
theorem split_pack {w : Nat} (re im : BitVec w) :
    splitWord w (pack re im) = (re, im) := by
  rw [splitWord_extract]
  simp [pack, BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]

/-- Every packed word is reconstructed exactly; upper/lower routing loses no bits. -/
theorem pack_split {w : Nat} (x : BitVec (w + w)) :
    pack (splitWord w x).1 (splitWord w x).2 = x := by
  rw [splitWord_extract]
  exact BitVec.extractLsb'_append_extractLsb'

theorem packing_injective {w : Nat} (re im re' im' : BitVec w) :
    pack re im = pack re' im' ↔ re = re' ∧ im = im' := by
  constructor
  · intro h
    have hs := congrArg (splitWord w) h
    rw [split_pack, split_pack] at hs
    exact Prod.mk.inj hs
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Shift into a sufficiently wide signed format. Both zero-width and negative
values are covered by core BitVec extension lemmas; no range assumption is hidden. -/
theorem signed_scale_preserved {w : Nat} (x : BitVec w) (shift resultWidth : Nat)
    (capacity : w + shift ≤ resultWidth) :
    (BitVec.ofInt resultWidth (x.toInt * (2 : Int) ^ shift)).toInt =
      x.toInt * (2 : Int) ^ shift := by
  have hx : ((x.shiftLeftZeroExtend shift).signExtend resultWidth).toInt =
      x.toInt * (2 : Int) ^ shift := by
    rw [BitVec.toInt_signExtend_of_le capacity, BitVec.toInt_shiftLeftZeroExtend]
  rw [← hx, BitVec.ofInt_toInt]

/-- Full signed mux precision has enough bits for either binary-point shift. -/
theorem alignment_capacity (c : Config) :
    accumulatorWidth c + localShift c ≤ outputWidth c ∧
    accumulatorWidth c + chainShift c ≤ outputWidth c := by
  have hpos : productPoint c - chainPoint c ≤
      ((productPoint c - chainPoint c).natAbs : Int) := Int.le_natAbs
  have hneg : -(productPoint c - chainPoint c) ≤
      ((productPoint c - chainPoint c).natAbs : Int) := by
    simpa only [Int.natAbs_neg] using
      (Int.le_natAbs (a := -(productPoint c - chainPoint c)))
  simp only [localShift, chainShift, outputWidth, outputPoint]
  omega

/-- Decode after local alignment is exact integer scaling, without modular loss. -/
theorem local_alignment_no_loss (c : Config) (x : BitVec (accumulatorWidth c)) :
    (alignLocal c x).toInt = x.toInt * (2 : Int) ^ localShift c := by
  exact signed_scale_preserved x (localShift c) (outputWidth c) (alignment_capacity c).1

/-- Decode after external-chain alignment is exact, even when its scale differs. -/
theorem chain_alignment_no_loss (c : Config) (x : BitVec (accumulatorWidth c)) :
    (alignChain c x).toInt = x.toInt * (2 : Int) ^ chainShift c := by
  exact signed_scale_preserved x (chainShift c) (outputWidth c) (alignment_capacity c).2

/-- The public packed local result identifies both aligned signed components. -/
theorem local_packed_decode (c : Config)
    (x : BitVec (accumulatorWidth c) × BitVec (accumulatorWidth c)) :
    decodeComplex (splitWord (outputWidth c) (packedLocal c x)) =
      (x.1.toInt * (2 : Int) ^ localShift c, x.2.toInt * (2 : Int) ^ localShift c) := by
  simp [packedLocal, split_pack, decodeComplex, local_alignment_no_loss]

theorem chain_packed_decode (c : Config)
    (x : BitVec (accumulatorWidth c) × BitVec (accumulatorWidth c)) :
    decodeComplex (splitWord (outputWidth c) (packedChain c x)) =
      (x.1.toInt * (2 : Int) ^ chainShift c, x.2.toInt * (2 : Int) ^ chainShift c) := by
  simp [packedChain, split_pack, decodeComplex, chain_alignment_no_loss]

/-- A concrete two-sided integer bound implies the corresponding magnitude bound. -/
theorem magnitude_of_bounds (x : Int) (bound : Nat)
    (lower : -(bound : Int) ≤ x) (upper : x ≤ (bound : Int)) : x.natAbs ≤ bound := by
  by_cases h : 0 ≤ x
  · have hx := Int.natAbs_of_nonneg h
    omega
  · have hx := Int.ofNat_natAbs_of_nonpos (show x ≤ 0 by omega)
    omega

theorem signed_word_magnitude {w : Nat} (x : BitVec w) :
    x.toInt.natAbs ≤ 2 ^ (w - 1) := by
  apply magnitude_of_bounds
  · simpa using BitVec.le_toInt x
  · have hx := BitVec.toInt_lt (x := x)
    have hle := Int.le_of_lt hx
    simpa using hle

theorem real_product_magnitude {a b : Nat} (x : BitVec a) (y : BitVec b) :
    (x.toInt * y.toInt).natAbs ≤ 2 ^ (a - 1) * 2 ^ (b - 1) := by
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (signed_word_magnitude x) (signed_word_magnitude y)

theorem two_products_bound (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    2 * (2 ^ (a - 1) * 2 ^ (b - 1)) = 2 ^ (a + b - 1) := by
  have he : a - 1 + (b - 1) + 1 = a + b - 1 := by omega
  calc
    2 * (2 ^ (a - 1) * 2 ^ (b - 1)) =
        (2 ^ (a - 1) * 2 ^ (b - 1)) * 2 := Nat.mul_comm _ _
    _ = 2 ^ (a - 1 + (b - 1) + 1) := by simp [Nat.pow_add]
    _ = 2 ^ (a + b - 1) := by rw [he]

/-- Every decoded signed complex product has a uniform component bound, for
all possible two's-complement input words, including negative extremes. -/
theorem visibility_magnitude (c : Config) (ha : 0 < c.aWidth) (hb : 0 < c.bWidth)
    (a : BitVec c.aWidth × BitVec c.aWidth)
    (b : BitVec c.bWidth × BitVec c.bWidth) :
    (visibility (decodeComplex a) (decodeComplex b)).1.natAbs ≤
        2 ^ (c.aWidth + c.bWidth - 1) ∧
    (visibility (decodeComplex a) (decodeComplex b)).2.natAbs ≤
        2 ^ (c.aWidth + c.bWidth - 1) := by
  simp only [← multiply_refines_visibility, multiplyNetwork, fourProducts, addSubtract,
    decodeComplex]
  change (a.1.toInt * b.1.toInt + a.2.toInt * b.2.toInt).natAbs ≤ _ ∧
    (a.2.toInt * b.1.toInt - a.1.toInt * b.2.toInt).natAbs ≤ _
  have hr := real_product_magnitude a.1 b.1
  have hi := real_product_magnitude a.2 b.2
  have hri := real_product_magnitude a.1 b.2
  have hir := real_product_magnitude a.2 b.1
  have ht : 2 ^ (c.aWidth - 1) * 2 ^ (c.bWidth - 1) +
        2 ^ (c.aWidth - 1) * 2 ^ (c.bWidth - 1) =
      2 ^ (c.aWidth + c.bWidth - 1) := by
    rw [← Nat.two_mul, two_products_bound c.aWidth c.bWidth ha hb]
  constructor
  · calc
      _ ≤ (a.1.toInt * b.1.toInt).natAbs + (a.2.toInt * b.2.toInt).natAbs :=
        Int.natAbs_add_le _ _
      _ ≤ _ := Nat.add_le_add hr hi
      _ = _ := ht
  · calc
      _ ≤ (a.2.toInt * b.1.toInt).natAbs + (a.1.toInt * b.2.toInt).natAbs :=
        Int.natAbs_sub_le _ _
      _ ≤ _ := Nat.add_le_add hir hri
      _ = _ := ht

theorem count_fits_growth (n : Nat) (_hn : 0 < n) : n ≤ 2 ^ bitGrowth n := by
  by_cases h : n ≤ 1
  · simp only [bitGrowth, h, ite_true, Nat.pow_zero]
  · have hne : n - 1 ≠ 0 := by omega
    have hp : n - 1 < 2 ^ (Nat.log2 (n - 1) + 1) :=
      (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
    simp only [bitGrowth, h, ite_false]
    omega

/-- Every reachable modulo-counter state fits the generated source width.
For N=1 this is the mathematical value zero in the explicit zero-bit boundary. -/
theorem counter_width_capacity (c : Config) (h : Legal c) (sync : Nat → Bool) (t : Nat) :
    History.counter c.accLen sync t < 2 ^ (generate c).countWidth := by
  exact Nat.lt_of_lt_of_le (History.counter_bound c.accLen h.1 sync t)
    (count_fits_growth c.accLen h.1)

/-- Even a full requested window uses at most half the signed accumulator
range. Arbitrary binary points do not alter this integer-code bound. -/
theorem requested_window_headroom (c : Config) (h : Legal c) :
    c.accLen * 2 ^ (c.aWidth + c.bWidth - 1) ≤
      2 ^ (accumulatorWidth c - 2) := by
  obtain ⟨hn, ha, hb, _, _, _⟩ := h
  have hg := count_fits_growth c.accLen hn
  have he : c.aWidth + c.bWidth - 1 + bitGrowth c.accLen =
      accumulatorWidth c - 2 := by
    simp only [accumulatorWidth]
    omega
  calc
    c.accLen * 2 ^ (c.aWidth + c.bWidth - 1) ≤
        2 ^ bitGrowth c.accLen * 2 ^ (c.aWidth + c.bWidth - 1) :=
      Nat.mul_le_mul_right _ hg
    _ = 2 ^ (c.aWidth + c.bWidth - 1 + bitGrowth c.accLen) := by
      rw [Nat.mul_comm, ← Nat.pow_add]
    _ = 2 ^ (accumulatorWidth c - 2) := by rw [he]

theorem accumulator_headroom_strict (c : Config) (h : Legal c) :
    2 ^ (accumulatorWidth c - 2) < 2 ^ (accumulatorWidth c - 1) := by
  obtain ⟨_, ha, hb, _, _, _⟩ := h
  apply Nat.pow_lt_pow_of_lt (by decide)
  simp only [accumulatorWidth]
  omega

/-- Strict magnitude capacity yields exact signed encoding/decoding. -/
theorem signed_encoding_exact (w : Nat) (hw : 0 < w) (x : Int)
    (capacity : x.natAbs < 2 ^ (w - 1)) : (BitVec.ofInt w x).toInt = x := by
  have hp : x ≤ (x.natAbs : Int) := Int.le_natAbs
  have hn : -x ≤ (x.natAbs : Int) := by
    simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -x))
  apply BitVec.toInt_ofInt_eq_self hw
  · have hh : -((2 ^ (w - 1) : Nat) : Int) ≤ x := by omega
    simpa using hh
  · have hh : x < ((2 ^ (w - 1) : Nat) : Int) := by omega
    simpa using hh

/-- The child multiplier's explicit output Convert is lossless on legal inputs. -/
theorem product_conversion_no_loss (c : Config) (h : Legal c)
    (a : BitVec c.aWidth × BitVec c.aWidth)
    (b : BitVec c.bWidth × BitVec c.bWidth) :
    decodeComplex (productWords c a b) = visibility (decodeComplex a) (decodeComplex b) := by
  obtain ⟨hn, ha, hb, hpa, hpb, hl⟩ := h
  have hv := visibility_magnitude c ha hb a b
  have hpos : 0 < accumulatorWidth c := by simp only [accumulatorWidth]; omega
  have hp : 2 ^ (c.aWidth + c.bWidth - 1) < 2 ^ (accumulatorWidth c - 1) := by
    apply Nat.pow_lt_pow_of_lt (by decide)
    simp only [accumulatorWidth]
    omega
  rw [product_word_contract]
  apply Prod.ext
  · exact signed_encoding_exact _ hpos _ (Nat.lt_of_le_of_lt hv.1 hp)
  · exact signed_encoding_exact _ hpos _ (Nat.lt_of_le_of_lt hv.2 hp)

/-- Magnitude of an ordered finite sum follows only from its input bounds. -/
theorem interval_magnitude (product : Nat → Int) (start n bound : Nat)
    (bounded : ∀ j, j < n → (product (start + j)).natAbs ≤ bound) :
    (History.intervalSum product start n).natAbs ≤ n * bound := by
  induction n with
  | zero => simp [History.intervalSum]
  | succ n ih =>
    have hi := ih (fun j hj => bounded j (by omega))
    have hp := bounded n (Nat.lt_succ_self _)
    calc
      (History.intervalSum product start (n + 1)).natAbs ≤
          (History.intervalSum product start n).natAbs + (product (start + n)).natAbs :=
        Int.natAbs_add_le _ _
      _ ≤ n * bound + bound := Nat.add_le_add hi hp
      _ = (n + 1) * bound := by simp [Nat.add_mul]

/-- Once a complete interval lies beyond startup fill, each pipeline output
belongs to the unique original input clock shifted by the configured latency. -/
theorem interval_pipeline_postfill {α : Type} (project : α → Int)
    (latency : Nat) (fill values : Nat → α) (start n : Nat) (filled : latency ≤ start) :
    History.intervalSum (fun t => project (pipeline latency fill values t)) start n =
      History.intervalSum (fun t => project (values t)) (start - latency) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [History.intervalSum, ih]
    have hn : ¬start + n < latency := by omega
    have ht : start + n - latency = start - latency + n := by omega
    simp only [pipeline, hn, ite_false, ht]

/-- Any at-most-N interval of legal signed complex input products has exact
real and imaginary accumulation, with zero truncation and zero wrap error. -/
theorem input_window_no_loss (c : Config) (h : Legal c)
    (a : Nat → BitVec c.aWidth × BitVec c.aWidth)
    (b : Nat → BitVec c.bWidth × BitVec c.bWidth) (start n : Nat)
    (lengthBound : n ≤ c.accLen) :
    (BitVec.ofInt (accumulatorWidth c)
      (History.intervalSum (fun t => (visibility (decodeComplex (a t)) (decodeComplex (b t))).1)
        start n)).toInt =
      History.intervalSum (fun t => (visibility (decodeComplex (a t)) (decodeComplex (b t))).1)
        start n ∧
    (BitVec.ofInt (accumulatorWidth c)
      (History.intervalSum (fun t => (visibility (decodeComplex (a t)) (decodeComplex (b t))).2)
        start n)).toInt =
      History.intervalSum (fun t => (visibility (decodeComplex (a t)) (decodeComplex (b t))).2)
        start n := by
  have hpos : 0 < accumulatorWidth c := by
    simp only [accumulatorWidth]
    omega
  have hb : n * 2 ^ (c.aWidth + c.bWidth - 1) < 2 ^ (accumulatorWidth c - 1) :=
    Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.mul_le_mul_right _ lengthBound) (requested_window_headroom c h))
      (accumulator_headroom_strict c h)
  constructor
  · apply signed_encoding_exact _ hpos
    exact Nat.lt_of_le_of_lt
      (interval_magnitude _ start n _ (fun j _ =>
        (visibility_magnitude c h.2.1 h.2.2.1 (a (start + j)) (b (start + j))).1)) hb
  · apply signed_encoding_exact _ hpos
    exact Nat.lt_of_le_of_lt
      (interval_magnitude _ start n _ (fun j _ =>
        (visibility_magnitude c h.2.1 h.2.2.1 (a (start + j)) (b (start + j))).2)) hb

end Casper.Cmac.Numerics
