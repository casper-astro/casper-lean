import CasperLean.Blocks.LastTapAsync

/-!
# Sufficient accumulator and intermediate-adder headroom

Every incoming tap lane is an arbitrary physical product-width word. The
leading lane is the actual full multiplier word, or the represented startup
zero. No desired output equation or arithmetic-child contract is assumed.

These bounds establish sufficient mathematical widths for the exact integer
adder semantics. The unset System Generator AddSub precision/type defaults
remain an external source-to-vendor boundary; these theorems do not infer them.
-/

namespace Casper.Blocks.LastTapAsync.Bounds

/-- Half-open integer range represented by an unsigned debug word or a signed
normal-mode word. The public configuration always has positive product width. -/
def CodeFits (debug : Bool) (width : Nat) (code : Int) : Prop :=
  if debug then 0 ≤ code ∧ code < (2 : Int) ^ width
  else -((2 : Int) ^ (width - 1)) ≤ code ∧ code < (2 : Int) ^ (width - 1)

def PairFits (debug : Bool) (width : Nat) (value : Pair) : Prop :=
  CodeFits debug width value.re ∧ CodeFits debug width value.im

/-- Exact integer list bound. The upper endpoint uses `high - 1`, so the
statement also covers the empty list without a false strict inequality. -/
theorem sumPairs_box (xs : List Pair) (low high : Int)
    (h : ∀ x ∈ xs, low ≤ x.re ∧ x.re < high ∧ low ≤ x.im ∧ x.im < high) :
    (xs.length : Int) * low ≤ (sumPairs xs).re ∧
    (sumPairs xs).re ≤ (xs.length : Int) * (high - 1) ∧
    (xs.length : Int) * low ≤ (sumPairs xs).im ∧
    (sumPairs xs).im ≤ (xs.length : Int) * (high - 1) := by
  induction xs with
  | nil => simp [sumPairs, zeroPair]
  | cons x xs ih =>
      have hx := h x (by simp)
      have hs := ih (fun y hy => h y (by simp [hy]))
      simp only [List.length_cons, Int.natCast_add, Int.natCast_one,
        Int.add_mul, Int.one_mul, sumPairs, addPair]
      omega

/-- Any positive list of width-W words fits width W+K whenever its length is
at most 2^K. This is a generic list theorem, independent of the circuit. -/
theorem sumPairs_fits (debug : Bool) (width levels : Nat) (xs : List Pair)
    (hw : 0 < width) (hn : 0 < xs.length) (hs : xs.length ≤ 2 ^ levels)
    (h : ∀ x ∈ xs, PairFits debug width x) :
    PairFits debug (width + levels) (sumPairs xs) := by
  have hn' : (0 : Int) < (xs.length : Int) := by omega
  have hs' : (xs.length : Int) ≤ (2 : Int) ^ levels := by
    have hc : (xs.length : Int) ≤ ((2 ^ levels : Nat) : Int) := by omega
    simpa only [Int.natCast_pow, Int.cast_ofNat_Int] using hc
  cases debug with
  | false =>
      have hp : 0 < (2 : Int) ^ (width - 1) := Int.pow_pos (by decide)
      have hb := sumPairs_box xs (-((2 : Int) ^ (width - 1)))
        ((2 : Int) ^ (width - 1)) (by
          intro x hx
          have hr := h x hx
          change (-((2 : Int) ^ (width - 1)) ≤ x.re ∧
            x.re < (2 : Int) ^ (width - 1)) ∧
            (-((2 : Int) ^ (width - 1)) ≤ x.im ∧
            x.im < (2 : Int) ^ (width - 1)) at hr
          exact ⟨hr.1.1, hr.1.2, hr.2.1, hr.2.2⟩)
      have hm := Int.mul_le_mul_of_nonneg_right hs' (Int.le_of_lt hp)
      have he : (2 : Int) ^ levels * (2 : Int) ^ (width - 1) =
          (2 : Int) ^ (width + levels - 1) := by
        rw [← Int.pow_add]
        congr 1
        omega
      rw [he] at hm
      simp only [Int.mul_neg, Int.mul_sub, Int.mul_one] at hb
      change (-((2 : Int) ^ (width + levels - 1)) ≤ (sumPairs xs).re ∧
        (sumPairs xs).re < (2 : Int) ^ (width + levels - 1)) ∧
        (-((2 : Int) ^ (width + levels - 1)) ≤ (sumPairs xs).im ∧
        (sumPairs xs).im < (2 : Int) ^ (width + levels - 1))
      omega
  | true =>
      have hp : 0 < (2 : Int) ^ width := Int.pow_pos (by decide)
      have hb := sumPairs_box xs 0 ((2 : Int) ^ width) (by
        intro x hx
        have hr := h x hx
        change (0 ≤ x.re ∧ x.re < (2 : Int) ^ width) ∧
          (0 ≤ x.im ∧ x.im < (2 : Int) ^ width) at hr
        exact ⟨hr.1.1, hr.1.2, hr.2.1, hr.2.2⟩)
      have hm := Int.mul_le_mul_of_nonneg_right hs' (Int.le_of_lt hp)
      have he : (2 : Int) ^ levels * (2 : Int) ^ width =
          (2 : Int) ^ (width + levels) := by
        rw [← Int.pow_add, Nat.add_comm levels width]
      rw [he] at hm
      simp only [Int.mul_zero, Int.mul_sub, Int.mul_one] at hb
      change (0 ≤ (sumPairs xs).re ∧
        (sumPairs xs).re < (2 : Int) ^ (width + levels)) ∧
        (0 ≤ (sumPairs xs).im ∧
        (sumPairs xs).im < (2 : Int) ^ (width + levels))
      omega

/-- Physical word decoding supplies the hypotheses of the generic sum bound. -/
theorem decodeWord_fits (debug : Bool) (bits : BitVec width) :
    CodeFits debug width (decodeWord debug bits) := by
  cases debug with
  | false => exact ⟨BitVec.le_toInt bits, BitVec.toInt_lt (x := bits)⟩
  | true =>
      change 0 ≤ (bits.toNat : Int) ∧ (bits.toNat : Int) < (2 : Int) ^ width
      constructor
      · omega
      · have hb := bits.isLt
        have hc : (bits.toNat : Int) < ((2 ^ width : Nat) : Int) := by omega
        simpa only [Int.natCast_pow, Int.cast_ofNat_Int] using hc

theorem zeroPair_fits (debug : Bool) (width : Nat) : PairFits debug width zeroPair := by
  have hu : 0 < (2 : Int) ^ width := Int.pow_pos (by decide)
  have hs : 0 < (2 : Int) ^ (width - 1) := Int.pow_pos (by decide)
  cases debug <;> simp only [PairFits, CodeFits, zeroPair, Bool.false_eq_true,
    ↓reduceIte] <;> omega

/-- Full-product width suffices for the two actual multiplier outputs. -/
theorem product_fits (c : Config) (re im : BitVec c.dataWidth)
    (coeff : BitVec c.coeffWidth) :
    PairFits c.raw.debug c.productWidth (product c re im coeff) :=
  ⟨decodeWord_fits c.raw.debug (productWord c.raw.debug re coeff),
   decodeWord_fits c.raw.debug (productWord c.raw.debug im coeff)⟩

/-- The bound applies to the independent exact integer products as well. -/
theorem productSpec_fits (c : Config) (re im : BitVec c.dataWidth)
    (coeff : BitVec c.coeffWidth) :
    PairFits c.raw.debug c.productWidth (productSpec c re im coeff) := by
  rw [← product_exact]
  exact product_fits c re im coeff

theorem tailPairs_fits (c : Config) (input : Input c) :
    ∀ x ∈ tailPairs c input, PairFits c.raw.debug c.productWidth x := by
  intro x hx
  simp only [tailPairs, List.mem_ofFn] at hx
  rcases hx with ⟨i, rfl⟩
  exact ⟨decodeWord_fits c.raw.debug (input.taps i).1,
    decodeWord_fits c.raw.debug (input.taps i).2⟩

/-- Every clock, including multiplier startup, supplies exactly product-width
bounded lanes to the adder tree. Arbitrary physical taps_in words are covered. -/
theorem treeInput_fits (c : Config) (input : Nat → Input c) (t : Nat) :
    ∀ x ∈ treeInput c input t, PairFits c.raw.debug c.productWidth x := by
  intro x hx
  simp only [treeInput, List.mem_cons] at hx
  rcases hx with rfl | hx
  · simp only [multiplierStream, clockPipe_contract]
    split
    · exact product_fits c _ _ _
    · exact zeroPair_fits c.raw.debug c.productWidth
  · exact tailPairs_fits c (input t) x hx

/-- Source tap-count headroom, derived from the represented physical inputs. -/
theorem treeInput_sum_fits (c : Config) (input : Nat → Input c) (t : Nat) :
    PairFits c.raw.debug (c.productWidth + c.levels) (sumPairs (treeInput c input t)) := by
  apply sumPairs_fits c.raw.debug c.productWidth c.levels (treeInput c input t)
  · have hw := c.productWidth_ge_two
    omega
  · rw [treeInput_shape]
    exact c.taps_pos
  · rw [treeInput_shape]
    exact c.taps_fit_levels
  · exact treeInput_fits c input t

theorem accumulator_fits (c : Config) (input : Nat → Input c) (t : Nat) :
    PairFits c.raw.debug (c.productWidth + c.levels) (accumulatorSpec c input t) := by
  rw [← treeInput_flat_sum]
  exact treeInput_sum_fits c input t

/-- Explicit unsigned half-open headroom at every accumulator input clock. -/
theorem accumulator_unsigned_headroom (c : Config) (debug : c.raw.debug = true)
    (input : Nat → Input c) (t : Nat) :
    (0 ≤ (accumulatorSpec c input t).re ∧
      (accumulatorSpec c input t).re < (2 : Int) ^ (c.productWidth + c.levels)) ∧
    (0 ≤ (accumulatorSpec c input t).im ∧
      (accumulatorSpec c input t).im < (2 : Int) ^ (c.productWidth + c.levels)) := by
  simpa only [PairFits, CodeFits, debug, ↓reduceIte] using accumulator_fits c input t

/-- Explicit normal signed half-open headroom at every accumulator input clock. -/
theorem accumulator_signed_headroom (c : Config) (debug : c.raw.debug = false)
    (input : Nat → Input c) (t : Nat) :
    (-((2 : Int) ^ (c.productWidth + c.levels - 1)) ≤ (accumulatorSpec c input t).re ∧
      (accumulatorSpec c input t).re < (2 : Int) ^ (c.productWidth + c.levels - 1)) ∧
    (-((2 : Int) ^ (c.productWidth + c.levels - 1)) ≤ (accumulatorSpec c input t).im ∧
      (accumulatorSpec c input t).im < (2 : Int) ^ (c.productWidth + c.levels - 1)) := by
  simpa only [PairFits, CodeFits, debug, Bool.false_eq_true, ↓reduceIte]
    using accumulator_fits c input t

/-- Actual pipelined tree output stays within the same sufficient width,
including the represented zero-filled startup convention. -/
theorem treeOutput_fits (c : Config) (input : Nat → Input c) (t : Nat) :
    PairFits c.raw.debug (c.productWidth + c.levels) (treeOutput c input t) := by
  rw [treeOutput_contract]
  split
  · exact accumulator_fits c input _
  · exact zeroPair_fits c.raw.debug _

/-- Each pair addition needs at most one new bit. An odd terminal lane also
fits the new width while being carried unchanged through that level. -/
theorem pairReduce_fits (debug : Bool) (width : Nat) (hw : 0 < width) :
    ∀ (xs : List Pair), (∀ x ∈ xs, PairFits debug width x) →
      ∀ x ∈ pairReduce xs, PairFits debug (width + 1) x := by
  intro xs
  have hboth :
      ((∀ x ∈ xs, PairFits debug width x) →
        ∀ x ∈ pairReduce xs, PairFits debug (width + 1) x) ∧
      (∀ a : Pair, (∀ x ∈ a :: xs, PairFits debug width x) →
        ∀ x ∈ pairReduce (a :: xs), PairFits debug (width + 1) x) := by
    induction xs with
    | nil =>
        constructor
        · intro _ x hx
          simp [pairReduce] at hx
        · intro a h x hx
          have hx' : x = a := by simpa only [pairReduce, List.mem_singleton] using hx
          subst x
          have hs := sumPairs_fits debug width 1 [a] hw (by simp) (by simp) h
          simpa only [sumPairs, addPair_zero] using hs
    | cons b xs ih =>
        refine ⟨ih.2 b, ?_⟩
        intro a h x hx
        simp only [pairReduce, List.mem_cons] at hx
        rcases hx with rfl | hx
        · have hs := sumPairs_fits debug width 1 [a, b] hw (by simp) (by simp) (by
            intro y hy
            simp at hy
            rcases hy with rfl | rfl
            · exact h y (by simp)
            · exact h y (by simp))
          simpa only [sumPairs, addPair_zero] using hs
        · exact ih.1 (fun y hy => h y (by simp [hy])) x hx
  exact hboth.1

theorem reduceLevels_fits (debug : Bool) (width : Nat) (hw : 0 < width)
    (levels : Nat) (xs : List Pair) (h : ∀ x ∈ xs, PairFits debug width x) :
    ∀ x ∈ reduceLevels levels xs, PairFits debug (width + levels) x := by
  induction levels generalizing width xs with
  | zero => simpa only [reduceLevels, Nat.add_zero] using h
  | succ levels ih =>
      have hp := pairReduce_fits debug width hw xs h
      have hs := ih (width + 1) (by omega) (pairReduce xs) hp
      have he : width + 1 + levels = width + (levels + 1) := by omega
      simpa only [reduceLevels, he] using hs

/-- Every represented level k is safe in W+k bits, for arbitrary histories,
all adder delays, odd-lane carry, and startup, without assuming child behavior. -/
theorem each_tree_level_headroom (c : Config) (input : Nat → Input c) (levels t : Nat) :
    ∀ x ∈ treeExecute c.taps levels c.addDelay (treeInput c input) t,
      PairFits c.raw.debug (c.productWidth + levels) x := by
  rw [treeExecute_contract]
  split
  · apply reduceLevels_fits c.raw.debug c.productWidth
    · have hw := c.productWidth_ge_two
      omega
    · exact treeInput_fits c input _
  · intro x hx
    simp only [List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩
    exact zeroPair_fits c.raw.debug _

end Casper.Blocks.LastTapAsync.Bounds
