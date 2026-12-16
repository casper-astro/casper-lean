import CasperLean.Blocks.PfbFirTapsSemantics

/-!
Fixed-point scalar multiplication and balanced componentwise tap reduction.
The interpreter applies simultaneous pair additions at every represented level,
retaining an odd tail through that level. Its independent specification is a
sum indexed by tap number and an MSB-first positional integer encoding. Data and
coefficients are arbitrary packed words; complex mode doubles scalar lanes and
does not introduce complex multiplication or implicit coefficient replication.
-/
namespace Casper.PfbFirTaps

/-- MSB-first equal-width bus expansion. The component index is a port index. -/
def fieldBits (width count index word : Nat) : Nat :=
  word / 2 ^ (width * (count - 1 - index)) % 2 ^ width

/-- Two's-complement interpretation after fitting the supplied word. -/
def signedDecode (width word : Nat) : Int :=
  let bits := word % 2 ^ width
  if bits < 2 ^ (width - 1) then (bits : Int)
  else (bits : Int) - (2 ^ width : Nat)

def signedFits (width : Nat) (value : Int) : Prop :=
  -((2 ^ (width - 1) : Nat) : Int) ≤ value ∧
    value < ((2 ^ (width - 1) : Nat) : Int)

def encodeInt (width : Nat) (value : Int) : Nat :=
  (value % ((2 ^ width : Nat) : Int)).toNat

theorem fieldBits_fit (width count index word : Nat) :
    fieldBits width count index word < 2 ^ width :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem signedDecode_bounds (width word : Nat) (hw : 0 < width) :
    signedFits width (signedDecode width word) := by
  have hb := Nat.mod_lt word (Nat.two_pow_pos width)
  have hp : 2 ^ width = 2 ^ (width - 1) * 2 := by
    calc
      2 ^ width = 2 ^ ((width - 1) + 1) := by congr 1; omega
      _ = _ := Nat.pow_succ _ _
  unfold signedFits signedDecode
  dsimp only
  split <;> omega

theorem signedDecode_natAbs_le (width word : Nat) (hw : 0 < width) :
    (signedDecode width word).natAbs ≤ 2 ^ (width - 1) := by
  have hb := signedDecode_bounds width word hw
  unfold signedFits at hb
  rcases Int.natAbs_eq (signedDecode width word) with h | h <;> omega

theorem signedFits_of_natAbs_lt (width : Nat) (value : Int)
    (h : value.natAbs < 2 ^ (width - 1)) : signedFits width value := by
  unfold signedFits
  rcases Int.natAbs_eq value with he | he <;> omega

theorem encodeInt_fit (width : Nat) (value : Int) : encodeInt width value < 2 ^ width := by
  have hpow := Nat.two_pow_pos width
  have hp : (0 : Int) < (2 ^ width : Nat) := by omega
  have hlo := Int.emod_nonneg value (by omega : ((2 ^ width : Nat) : Int) ≠ 0)
  have hhi := Int.emod_lt_of_pos value hp
  unfold encodeInt
  omega

/-- Every fitted signed word is recovered exactly from its encoded bit pattern. -/
theorem signedDecode_encodeInt (width : Nat) (value : Int) (hw : 0 < width)
    (hf : signedFits width value) : signedDecode width (encodeInt width value) = value := by
  have hp : 2 ^ width = 2 ^ (width - 1) * 2 := by
    calc
      2 ^ width = 2 ^ ((width - 1) + 1) := by congr 1; omega
      _ = _ := Nat.pow_succ _ _
  have hfit := encodeInt_fit width value
  unfold signedFits at hf
  unfold signedDecode
  rw [Nat.mod_eq_of_lt hfit]
  by_cases hv : 0 ≤ value
  · have he : value % ((2 ^ width : Nat) : Int) = value :=
      Int.emod_eq_of_lt hv (by omega)
    simp only [encodeInt, he]
    have hn : value.toNat < 2 ^ (width - 1) := by omega
    simp [hn]
    omega
  · have he : value % ((2 ^ width : Nat) : Int) = value + ((2 ^ width : Nat) : Int) := by
      have h0 : 0 ≤ value + ((2 ^ width : Nat) : Int) := by omega
      have h1 : value + ((2 ^ width : Nat) : Int) < ((2 ^ width : Nat) : Int) := by omega
      have hm := Int.emod_eq_of_lt h0 h1
      simpa using hm
    simp only [encodeInt, he]
    have hn : ¬ (value + ((2 ^ width : Nat) : Int)).toNat < 2 ^ (width - 1) := by omega
    simp only [hn, ↓reduceIte]
    omega

theorem product_abs_bound (dataWidth coeffWidth data coeff : Nat)
    (hd : 0 < dataWidth) (hc : 0 < coeffWidth) :
    (signedDecode dataWidth data * signedDecode coeffWidth coeff).natAbs ≤
      2 ^ (dataWidth + coeffWidth - 2) := by
  rw [Int.natAbs_mul]
  calc
    _ ≤ 2 ^ (dataWidth - 1) * 2 ^ (coeffWidth - 1) :=
      Nat.mul_le_mul (signedDecode_natAbs_le dataWidth data hd)
        (signedDecode_natAbs_le coeffWidth coeff hc)
    _ = 2 ^ (dataWidth + coeffWidth - 2) := by
      rw [← Nat.pow_add]
      congr 1
      omega

theorem widened_capacity (width level : Nat) (hw : 2 ≤ width) :
    2 ^ level * 2 ^ (width - 2) < 2 ^ (width + level - 1) := by
  rw [← Nat.pow_add]
  have he : width + level - 1 = (level + (width - 2)) + 1 := by omega
  rw [he, Nat.pow_succ]
  have hp := Nat.two_pow_pos (level + (width - 2))
  omega

theorem product_full_width (dataWidth coeffWidth data coeff : Nat)
    (hd : 0 < dataWidth) (hc : 0 < coeffWidth) :
    signedFits (dataWidth + coeffWidth)
      (signedDecode dataWidth data * signedDecode coeffWidth coeff) := by
  apply signedFits_of_natAbs_lt
  have hb := product_abs_bound dataWidth coeffWidth data coeff hd hc
  have hp := widened_capacity (dataWidth + coeffWidth) 0 (by omega)
  simp only [Nat.pow_zero, Nat.one_mul, Nat.add_zero] at hp
  omega

/-- Simultaneous pair stage; an odd tail crosses the same clock stage unchanged. -/
def pairSums : List Int → List Int
  | [] => []
  | [a] => [a]
  | a :: b :: rest => (a + b) :: pairSums rest

/-- Two-element list induction derived explicitly from the ordinary list
recursor. Recursive theorem bodies would otherwise create proof-valued defs. -/
theorem pairList_induction (P : List Int → Prop)
    (h0 : P []) (h1 : ∀ a, P [a])
    (h2 : ∀ a b rest, P rest → P (a :: b :: rest)) (xs : List Int) : P xs := by
  have h : P xs ∧ ∀ a, P (a :: xs) := by
    induction xs with
    | nil => exact ⟨h0, h1⟩
    | cons b rest ih => exact ⟨ih.2 b, fun a => h2 a b rest ih.1⟩
  exact h.1

theorem pairSums_sum (xs : List Int) : (pairSums xs).sum = xs.sum := by
  refine pairList_induction (fun ys => (pairSums ys).sum = ys.sum)
    rfl (fun _ => rfl) ?_ xs
  intro a b rest ih
  simp [pairSums, ih, Int.add_assoc]

theorem pairSums_length (xs : List Int) :
    (pairSums xs).length = (xs.length + 1) / 2 := by
  refine pairList_induction (fun ys => (pairSums ys).length = (ys.length + 1) / 2)
    rfl ?_ ?_ xs
  · intro a
    simp [pairSums]
  · intro a b rest ih
    simp only [pairSums, List.length_cons, ih]
    omega

def treeLevels : Nat → List Int → List Int
  | 0, xs => xs
  | n + 1, xs => treeLevels n (pairSums xs)

theorem treeLevels_sum (n : Nat) (xs : List Int) :
    (treeLevels n xs).sum = xs.sum := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => simp [treeLevels, ih, pairSums_sum]

theorem treeLevels_short (n : Nat) (xs : List Int) (h : xs.length ≤ 2 ^ n) :
    (treeLevels n xs).length ≤ 1 := by
  induction n generalizing xs with
  | zero => simpa [treeLevels] using h
  | succ n ih =>
      apply ih
      rw [pairSums_length]
      rw [Nat.pow_succ] at h
      omega

theorem head_eq_sum_of_short (xs : List Int) (h : xs.length ≤ 1) : xs.headD 0 = xs.sum := by
  match xs with
  | [] => rfl
  | [a] => simp
  | a :: b :: rest => simp only [List.length_cons] at h; omega

def treeRoot (n : Nat) (xs : List Int) : Int := (treeLevels n xs).headD 0

theorem treeRoot_correct (n : Nat) (xs : List Int) (h : xs.length ≤ 2 ^ n) :
    treeRoot n xs = xs.sum := by
  rw [treeRoot, head_eq_sum_of_short _ (treeLevels_short n xs h), treeLevels_sum]

/-- A literal left-to-right Concat accumulator. Words here are already fitted. -/
def packAcc (width : Nat) : Nat → List Nat → Nat
  | acc, [] => acc
  | acc, word :: rest => packAcc width (acc * 2 ^ width + word) rest

/-- Independent positional notation; the first lane occupies the most significant field. -/
def packPositional (width : Nat) : List Nat → Nat
  | [] => 0
  | word :: rest => word * 2 ^ (width * rest.length) + packPositional width rest

theorem packAcc_correct (width acc : Nat) (words : List Nat) :
    packAcc width acc words = acc * 2 ^ (width * words.length) + packPositional width words := by
  induction words generalizing acc with
  | nil => simp [packAcc, packPositional]
  | cons word rest ih =>
      simp only [packAcc, ih, packPositional, List.length_cons]
      simp [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.mul_assoc, Nat.add_assoc,
        Nat.mul_comm]

def packWords (width : Nat) (words : List Nat) : Nat := packAcc width 0 words

theorem packing_correct (width : Nat) (words : List Nat) :
    packWords width words = packPositional width words := by
  simp [packWords, packAcc_correct]

theorem packed_word_fit (width : Nat) (words : List Nat)
    (h : ∀ word ∈ words, word < 2 ^ width) :
    packPositional width words < 2 ^ (width * words.length) := by
  induction words with
  | nil => simp [packPositional]
  | cons word rest ih =>
      have hh := h word (by simp)
      have ht := ih (fun x hx => h x (by simp [hx]))
      have hmul := Nat.mul_le_mul_right (2 ^ (width * rest.length))
        (show word + 1 ≤ 2 ^ width by omega)
      have hs : word * 2 ^ (width * rest.length) + packPositional width rest <
          (word + 1) * 2 ^ (width * rest.length) := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      simp only [packPositional, List.length_cons]
      calc
        _ < (word + 1) * 2 ^ (width * rest.length) := hs
        _ ≤ 2 ^ width * 2 ^ (width * rest.length) := hmul
        _ = 2 ^ (width * (rest.length + 1)) := by
          simp [Nat.mul_add, Nat.pow_add, Nat.mul_comm]

/-- Removing the leading packed lane leaves every subsequent bit field unchanged. -/
theorem fieldBits_drop_head (width count index head tail : Nat) (hi : index < count) :
    fieldBits width (count + 1) (index + 1)
      (head * 2 ^ (width * count) + tail) = fieldBits width count index tail := by
  have he : width * count = width * (count - 1 - index) + width * (index + 1) := by
    calc
      width * count = width * ((count - 1 - index) + (index + 1)) := by congr 1; omega
      _ = _ := Nat.mul_add _ _ _
  have hp : head * 2 ^ (width * count) =
      (head * 2 ^ width * 2 ^ (width * index)) * 2 ^ (width * (count - 1 - index)) := by
    rw [he, Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.pow_add]
    simp [Nat.mul_assoc, Nat.mul_comm]
  have hoff : count + 1 - 1 - (index + 1) = count - 1 - index := by omega
  unfold fieldBits
  rw [hoff, hp, Nat.add_comm,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos (width * (count - 1 - index)))]
  simp [Nat.add_mod, Nat.mul_mod]

/-- Reading any public lane of a packed bus recovers that exact lane, including
its order. This theorem uses fit hypotheses only on the supplied lane words. -/
theorem packed_field_roundtrip (width : Nat) (words : List Nat) (index : Nat)
    (h : ∀ word ∈ words, word < 2 ^ width) (hi : index < words.length) :
    fieldBits width words.length index (packPositional width words) = words[index]?.getD 0 := by
  induction words generalizing index with
  | nil => simp at hi
  | cons head rest ih =>
      have hh := h head (by simp)
      have hr : ∀ word ∈ rest, word < 2 ^ width := by
        intro word hw
        exact h word (by simp [hw])
      cases index with
      | zero =>
          have ht := packed_word_fit width rest hr
          simp only [fieldBits, List.length_cons, Nat.add_sub_cancel_right, Nat.sub_zero,
            packPositional, List.getElem?_cons_zero, Option.getD_some]
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos (width * rest.length)),
            Nat.div_eq_of_lt ht, Nat.zero_add, Nat.mod_eq_of_lt hh]
      | succ index =>
          have hj : index < rest.length := by simpa using hi
          change fieldBits width (rest.length + 1) (index + 1)
              (head * 2 ^ (width * rest.length) + packPositional width rest) = rest[index]?.getD 0
          rw [fieldBits_drop_head width rest.length index head _ hj]
          exact ih index hr hj

def dataComponent (c : Resolved) (lane : Nat) (sample : Sample) : Int :=
  signedDecode c.dataWidth (fieldBits c.dataWidth (components c) lane sample.bits)

def coefficientComponent (c : Resolved) (word tap lane : Nat) : Int :=
  signedDecode c.coeffWidth
    (fieldBits c.coeffWidth (components c * c.taps) (tap * components c + lane) word)

def laneProducts (c : Resolved) (x : History) (t : Nat)
    (frame : List Sample) (lane : Nat) : List Int :=
  (List.range c.taps).map fun tap =>
    dataComponent c lane (frame[tap]?.getD zeroSample) *
      coefficientComponent c (x t).coeffs tap lane

/-- Input-history numerical specification, without tree execution or machine state. -/
def laneSumSpec (c : Resolved) (x : History) (t lane : Nat) : Int :=
  ((List.range c.taps).map fun tap =>
    dataComponent c lane ((referenceFrame c x t)[tap]?.getD zeroSample) *
      coefficientComponent c (x t).coeffs tap lane).sum

def laneExec (c : Resolved) (x : History) (t : Nat)
    (frame : List Sample) (lane : Nat) : Int :=
  treeRoot (ceilLog2 c.taps) (laneProducts c x t frame lane)

theorem laneProducts_length (c : Resolved) (x : History) (t : Nat)
    (frame : List Sample) (lane : Nat) :
    (laneProducts c x t frame lane).length = c.taps := by simp [laneProducts]

theorem laneExec_correct (c : Resolved) (x : History) (t : Nat)
    (frame : List Sample) (lane : Nat) (hf : frame = referenceFrame c x t) :
    laneExec c x t frame lane = laneSumSpec c x t lane := by
  unfold laneExec
  rw [treeRoot_correct _ _ (by rw [laneProducts_length]; exact ceilLog2_bound c.taps)]
  simp only [laneProducts, hf, laneSumSpec]

def outputWordWidth (c : Resolved) : Nat := components c * outputWidth c

def arithmeticExec (c : Resolved) (x : History) (t : Nat) (frame : List Sample) : Nat :=
  packWords (outputWidth c) ((List.range (components c)).map fun lane =>
    encodeInt (outputWidth c) (laneExec c x t frame lane))

def arithmeticSpec (c : Resolved) (x : History) (t : Nat) : Nat :=
  packPositional (outputWidth c) ((List.range (components c)).map fun lane =>
    encodeInt (outputWidth c) (laneSumSpec c x t lane))

theorem arithmetic_correct (c : Resolved) (x : History) (t : Nat)
    (frame : List Sample) (hf : frame = referenceFrame c x t) :
    arithmeticExec c x t frame = arithmeticSpec c x t := by
  unfold arithmeticExec arithmeticSpec
  rw [packing_correct]
  apply congrArg (packPositional (outputWidth c))
  apply List.map_congr_left
  intro lane _
  rw [laneExec_correct c x t frame lane hf]

theorem arithmetic_word_fit (c : Resolved) (x : History) (t : Nat) :
    arithmeticSpec c x t < 2 ^ outputWordWidth c := by
  have h := packed_word_fit (outputWidth c)
    ((List.range (components c)).map fun lane => encodeInt (outputWidth c) (laneSumSpec c x t lane))
    (by intro word hw; rcases List.mem_map.mp hw with ⟨lane, _, rfl⟩; exact encodeInt_fit _ _)
  simpa [arithmeticSpec, outputWordWidth, Nat.mul_comm] using h

/-- All multiplier leaves have full precision at the requested product width. -/
theorem lane_product_full_width (c : Resolved) (x : History) (t : Nat)
    (frame : List Sample) (lane : Nat) (hd : 0 < c.dataWidth) (hc : 0 < c.coeffWidth) :
    ∀ value ∈ laneProducts c x t frame lane, signedFits (productWidth c) value := by
  intro value hv
  rcases List.mem_map.mp hv with ⟨tap, _, rfl⟩
  exact product_full_width _ _ _ _ hd hc

theorem sum_abs_bound (xs : List Int) (bound : Nat)
    (h : ∀ value ∈ xs, value.natAbs ≤ bound) : xs.sum.natAbs ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons value rest ih =>
      have hh := h value (by simp)
      have ht := ih (fun x hx => h x (by simp [hx]))
      have hs := Int.natAbs_add_le value rest.sum
      simp only [List.sum_cons, List.length_cons]
      calc
        _ ≤ value.natAbs + rest.sum.natAbs := hs
        _ ≤ bound + rest.length * bound := Nat.add_le_add hh ht
        _ = (rest.length + 1) * bound := by simp [Nat.add_mul, Nat.add_comm]

theorem pairSums_abs_bound (xs : List Int) (bound : Nat)
    (h : ∀ value ∈ xs, value.natAbs ≤ bound) :
    ∀ value ∈ pairSums xs, value.natAbs ≤ 2 * bound := by
  refine pairList_induction
    (fun ys => (∀ value ∈ ys, value.natAbs ≤ bound) →
      ∀ value ∈ pairSums ys, value.natAbs ≤ 2 * bound) ?_ ?_ ?_ xs h
  · intro _
    simp [pairSums]
  · intro a hs value hv
    have he : value = a := by simpa [pairSums] using hv
    subst value
    have ha := hs a (by simp)
    omega
  · intro a b rest ih hs value hv
    have ha := hs a (by simp)
    have hb := hs b (by simp)
    have hr : ∀ y ∈ rest, y.natAbs ≤ bound := by
      intro y hy
      exact hs y (by simp [hy])
    simp only [pairSums, List.mem_cons] at hv
    rcases hv with he | ht
    · subst value
      have hab := Int.natAbs_add_le a b
      omega
    · exact ih hr value ht

theorem treeLevels_abs_bound (level : Nat) (xs : List Int) (bound : Nat)
    (h : ∀ value ∈ xs, value.natAbs ≤ bound) :
    ∀ value ∈ treeLevels level xs, value.natAbs ≤ 2 ^ level * bound := by
  induction level generalizing xs bound with
  | zero => simpa [treeLevels] using h
  | succ level ih =>
      intro value hv
      have hp := ih (pairSums xs) (2 * bound) (pairSums_abs_bound xs bound h)
      have hv' : value ∈ treeLevels level (pairSums xs) := hv
      simpa [Nat.pow_succ, Nat.mul_assoc] using hp value hv'

/-- Each internal fixed-point addition has enough signed headroom at its own
stage, not merely after cancellation in the final sum. -/
theorem arithmetic_stage_full_width (c : Resolved) (x : History) (t lane level : Nat)
    (frame : List Sample) (hd : 0 < c.dataWidth) (hc : 0 < c.coeffWidth) :
    ∀ value ∈ treeLevels level (laneProducts c x t frame lane),
      signedFits (productWidth c + level) value := by
  have hb := treeLevels_abs_bound level (laneProducts c x t frame lane)
    (2 ^ (productWidth c - 2)) (by
      intro value hv
      rcases List.mem_map.mp hv with ⟨tap, _, rfl⟩
      exact product_abs_bound _ _ _ _ hd hc)
  intro value hv
  apply signedFits_of_natAbs_lt
  have hvalue := hb value hv
  have hp := widened_capacity (productWidth c) level (by unfold productWidth; omega)
  omega

/-- Headroom is sufficient for every bit pattern, with no data-dependent premise. -/
theorem lane_sum_full_width (c : Resolved) (x : History) (t lane : Nat)
    (hd : 0 < c.dataWidth) (hc : 0 < c.coeffWidth) :
    signedFits (outputWidth c) (laneSumSpec c x t lane) := by
  have hb := sum_abs_bound (laneProducts c x t (referenceFrame c x t) lane)
    (2 ^ (productWidth c - 2)) (by
      intro value hv
      rcases List.mem_map.mp hv with ⟨tap, _, rfl⟩
      exact product_abs_bound _ _ _ _ hd hc)
  rw [laneProducts_length] at hb
  have hm := Nat.mul_le_mul_right (2 ^ (productWidth c - 2)) (ceilLog2_bound c.taps)
  have hp := widened_capacity (productWidth c) (ceilLog2 c.taps) (by unfold productWidth; omega)
  apply signedFits_of_natAbs_lt
  change (laneSumSpec c x t lane).natAbs < 2 ^ (productWidth c + ceilLog2 c.taps - 1)
  change (laneSumSpec c x t lane).natAbs ≤ c.taps * 2 ^ (productWidth c - 2) at hb
  omega

theorem output_lane_decodes_exactly (c : Resolved) (x : History) (t lane : Nat)
    (hd : 0 < c.dataWidth) (hc : 0 < c.coeffWidth) :
    signedDecode (outputWidth c) (encodeInt (outputWidth c) (laneSumSpec c x t lane)) =
      laneSumSpec c x t lane := by
  apply signedDecode_encodeInt
  · unfold outputWidth productWidth; omega
  · exact lane_sum_full_width c x t lane hd hc

/-- Decoding the actual packed public output recovers the exact signed tap sum
for each lane; no claim is restricted to a separately encoded scalar word. -/
theorem packed_output_lane_decodes_exactly (c : Resolved) (x : History) (t lane : Nat)
    (hd : 0 < c.dataWidth) (hc : 0 < c.coeffWidth) (hl : lane < components c) :
    signedDecode (outputWidth c)
      (fieldBits (outputWidth c) (components c) lane (arithmeticSpec c x t)) =
        laneSumSpec c x t lane := by
  have hfit : ∀ word ∈ ((List.range (components c)).map fun index =>
      encodeInt (outputWidth c) (laneSumSpec c x t index)), word < 2 ^ outputWidth c := by
    intro word hw
    rcases List.mem_map.mp hw with ⟨index, _, rfl⟩
    exact encodeInt_fit _ _
  have hfield := packed_field_roundtrip (outputWidth c)
    ((List.range (components c)).map fun index => encodeInt (outputWidth c) (laneSumSpec c x t index))
    lane hfit (by simpa using hl)
  have he : fieldBits (outputWidth c) (components c) lane (arithmeticSpec c x t) =
      encodeInt (outputWidth c) (laneSumSpec c x t lane) := by
    simpa [arithmeticSpec, List.getElem?_map, List.getElem?_range, hl] using hfield
  rw [he]
  exact output_lane_decodes_exactly c x t lane hd hc

theorem arithmetic_metadata (c : Resolved) :
    productWidth c = c.dataWidth + c.coeffWidth ∧
    outputWidth c = c.dataWidth + c.coeffWidth + ceilLog2 c.taps ∧
    productBp c = (c.dataWidth : Int) - 1 + c.coeffBp ∧
    outputWordWidth c = components c * outputWidth c := by
  simp [productWidth, outputWidth, productBp, outputWordWidth]

/-- Single-tap arithmetic has zero adder stages and equals the single signed product (CASPER-282). -/
theorem one_tap_arithmetic_exact (c : Resolved) (x : History) (t lane : Nat)
    (ht : c.taps = 1) :
    outputWidth c = productWidth c ∧
    laneSumSpec c x t lane =
      dataComponent c lane (inputSample c x t) * coefficientComponent c (x t).coeffs 0 lane := by
  simp [outputWidth, ceilLog2, laneSumSpec, referenceFrame, sampleChain, ht]

end Casper.PfbFirTaps
