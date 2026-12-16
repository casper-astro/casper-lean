import Std

namespace CasperLean.Blocks.XengDescramble.Data

/-- The four cases assigned by the embedded x_cast mask. -/
inductive Demux where
  | one | two | four | eight
  deriving DecidableEq, Repr

def Demux.factor : Demux → Nat
  | .one => 1 | .two => 2 | .four => 4 | .eight => 8

def Demux.lanes : Demux → Nat
  | .one => 8 | .two => 4 | .four => 2 | .eight => 1

theorem factor_pos (d : Demux) : 0 < d.factor := by cases d <;> decide

theorem lanes_pos (d : Demux) : 0 < d.lanes := by cases d <;> decide

theorem factor_mul_lanes (d : Demux) : d.factor * d.lanes = 8 := by cases d <;> decide

theorem lanes_eq_div (d : Demux) : d.lanes = 8 / d.factor := by cases d <;> decide

/-- Components are indexed most-significant first: re0,im0,re1,im1,re2,im2,re3,im3. -/
abbrev Components (w : Nat) := Fin 8 → BitVec w

def lane (i : Nat) : Fin 8 := Fin.ofNat 8 i

/-- A packed word has exactly eight components and no implicit padding. -/
def pack {w : Nat} (x : Components w) : BitVec (8 * w) :=
  (BitVec.flattenList (List.ofFn x)).cast (by simp [Nat.mul_comm])

/-- Public packed input decoding uses upper real / lower imaginary components. -/
def unpack {w : Nat} (x : BitVec (8 * w)) : Components w :=
  fun i => x.extractLsb' ((7 - i.val) * w) w

theorem unpack_pack {w : Nat} (x : Components w) (i : Fin 8) :
    unpack (pack x) i = x i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hw : 0 < w := by omega
  have hi : i.val < 8 := i.isLt
  have hdiv : ((7 - i.val) * w + k) / w = 7 - i.val := by
    apply Nat.div_eq_of_lt_le
    · omega
    · simp only [Nat.add_mul, Nat.one_mul]
      omega
  have hmod : ((7 - i.val) * w + k) % w = k := by
    rw [Nat.mod_eq_sub_mul_div, hdiv, Nat.mul_comm w (7 - i.val)]
    omega
  have hbound : (7 - i.val) * w + k < w * 8 := by
    have hmul := Nat.mul_le_mul_right w (show 7 - i.val + 1 ≤ 8 by omega)
    simp only [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hindex : 8 - 1 - (7 - i.val) = i.val := by omega
  simp only [unpack, pack, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_flattenList, List.length_ofFn, hk, hbound, hdiv, hmod, hindex,
    decide_true, Bool.true_and, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]

theorem pack_unpack {w : Nat} (x : BitVec (8 * w)) : pack (unpack x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hw : 0 < w := by omega
  have hq : k / w < 8 := (Nat.div_lt_iff_lt_mul hw).2 hk
  have hi : 8 - 1 - k / w < 8 :=
    Nat.lt_of_le_of_lt (Nat.sub_le 7 (k / w)) (by decide)
  have hsub : 7 - (8 - 1 - k / w) = k / w := by omega
  have hmod : k % w < w := Nat.mod_lt k hw
  have hbound : k < w * 8 := by omega
  have haddr : (7 - (8 - 1 - k / w)) * w + k % w = k := by
    rw [hsub, Nat.mul_comm]
    exact Nat.div_add_mod k w
  simp only [pack, BitVec.getLsbD_cast, BitVec.getLsbD_flattenList, List.length_ofFn,
    hbound, decide_true, Bool.true_and, List.getElem?_ofFn, hi, ↓reduceDIte,
    Option.getD_some, unpack, BitVec.getLsbD_extractLsb', hmod, haddr]

theorem pack_injective {w : Nat} (x y : Components w) (h : pack x = pack y) : x = y := by
  funext i
  have hx := congrArg (fun z => unpack z i) h
  simpa only [unpack_pack] using hx

/-- The source remux exchanges complex pairs 2 and 3 when conjugating. -/
def conjugateIndex (i : Fin 8) : Fin 8 :=
  match i.val with
  | 4 => 6 | 5 => 7 | 6 => 4 | 7 => 5 | _ => i

def imaginary (i : Fin 8) : Bool := decide (i.val % 2 = 1)

theorem conjugateIndex_involution (i : Fin 8) : conjugateIndex (conjugateIndex i) = i := by
  revert i
  decide

theorem conjugateIndex_parity (i : Fin 8) : imaginary (conjugateIndex i) = imaginary i := by
  revert i
  decide

theorem conjugateIndex_injective (i j : Fin 8)
    (h : conjugateIndex i = conjugateIndex j) : i = j := by
  have he := congrArg conjugateIndex h
  simpa only [conjugateIndex_involution] using he

def conjugateSwap {w : Nat} (x : Components w) : Components w :=
  fun i => if imaginary i then -(x (conjugateIndex i)) else x (conjugateIndex i)

theorem conjugateSwap_involution {w : Nat} (x : Components w) :
    conjugateSwap (conjugateSwap x) = x := by
  funext i
  simp only [conjugateSwap, conjugateIndex_parity, conjugateIndex_involution]
  cases imaginary i <;> simp [BitVec.neg_neg]

theorem conjugateSwap_real {w : Nat} (x : Components w) (i : Fin 8)
    (hi : imaginary i = false) : conjugateSwap x i = x (conjugateIndex i) := by
  simp [conjugateSwap, hi]

theorem conjugateSwap_imag {w : Nat} (x : Components w) (i : Fin 8)
    (hi : imaginary i = true) : conjugateSwap x i = -(x (conjugateIndex i)) := by
  simp [conjugateSwap, hi]

theorem negate_wrapped {w : Nat} (x : BitVec w) :
    (-x).toInt = if x = BitVec.intMin w then x.toInt else -x.toInt :=
  BitVec.toInt_neg_eq_ite

theorem negate_minimum (w : Nat) : -(BitVec.intMin w) = BitVec.intMin w :=
  BitVec.neg_intMin

theorem minimum_signed_value (w : Nat) (hw : 0 < w) :
    (BitVec.intMin w).toInt = -(2 : Int) ^ (w - 1) :=
  BitVec.toInt_intMin_of_pos hw

/-- The x_cast mask stores these offsets from the least-significant input chunk. -/
def offsetMask : Demux → Nat
  | .one => 7 | .two => 3 | .four => 1 | .eight => 0

def bitOffset (d : Demux) (i : Fin 8) : Fin 8 := lane (i.val ^^^ offsetMask d)

/-- Converts the mask's least-significant offsets to the public most-significant indexing. -/
def castLane (d : Demux) (i : Fin 8) : Fin 8 := lane (7 - (bitOffset d i).val)

theorem bitOffset_involution (d : Demux) (i : Fin 8) :
    bitOffset d (bitOffset d i) = i := by
  cases d <;> revert i <;> decide

theorem castLane_involution (d : Demux) (i : Fin 8) : castLane d (castLane d i) = i := by
  cases d <;> revert i <;> decide

theorem castLane_injective (d : Demux) (i j : Fin 8)
    (h : castLane d i = castLane d j) : i = j := by
  have he := congrArg (castLane d) h
  simpa only [castLane_involution] using he

theorem castLane_surjective (d : Demux) (i : Fin 8) :
    ∃ j, castLane d j = i := ⟨castLane d i, castLane_involution d i⟩

/-- Signed conversion at unchanged binary point; no latency is introduced. -/
def cast {w : Nat} (p : Nat) (d : Demux) (x : Components w) : Components p :=
  fun i => (x (castLane d i)).signExtend p

theorem cast_signed_exact {w p : Nat} (hp : w ≤ p) (d : Demux)
    (x : Components w) (i : Fin 8) :
    (cast p d x i).toInt = (x (castLane d i)).toInt :=
  BitVec.toInt_signExtend_of_le hp

theorem cast_word_range {w p : Nat} (d : Demux) (x : Components w) (i : Fin 8) :
    (cast p d x i).toNat < 2 ^ p := (cast p d x i).isLt

/-- Low-address RAM chunks occupy the least-significant portions of the wide word. -/
def chunkLane (d : Demux) (k : Fin d.factor) (r : Fin d.lanes) : Fin 8 :=
  lane (8 - (k.val + 1) * d.lanes + r.val)

/-- Component identity in the original post-conjugation word for output chunk k, sublane r. -/
def readComponent (d : Demux) (k : Fin d.factor) (r : Fin d.lanes) : Fin 8 :=
  lane (k.val * d.lanes + r.val)

theorem readComponent_value (d : Demux) (k : Fin d.factor) (r : Fin d.lanes) :
    (readComponent d k r).val = k.val * d.lanes + r.val := by
  cases d <;> revert k r <;> decide

theorem castLane_chunkLane (d : Demux) (k : Fin d.factor) (r : Fin d.lanes) :
    castLane d (chunkLane d k r) = readComponent d k r := by
  cases d <;> revert k r <;> decide

theorem readComponent_injective (d : Demux)
    (k₁ k₂ : Fin d.factor) (r₁ r₂ : Fin d.lanes)
    (h : readComponent d k₁ r₁ = readComponent d k₂ r₂) : k₁ = k₂ ∧ r₁ = r₂ := by
  cases d <;> revert k₁ k₂ r₁ r₂ <;> decide

theorem readComponent_surjective (d : Demux) (i : Fin 8) :
    ∃ k : Fin d.factor, ∃ r : Fin d.lanes, readComponent d k r = i := by
  cases d <;> revert i <;> decide

/-- The two Mux inputs: bypass or the source's conjugate-and-cross-polarization swap. -/
def selectConjugate {w : Nat} (conj : Bool) (x : Components w) : Components w :=
  if conj then conjugateSwap x else x

/-- Executable wide-word path from decoded acc to the RAM B data word. -/
def processedWord {w : Nat} (p : Nat) (d : Demux) (conj : Bool)
    (x : Components w) : BitVec (8 * p) := pack (cast p d (selectConjugate conj x))

/-- Executable reading of one narrow RAM word, as its ordered component vector. -/
def processedChunk {w : Nat} (p : Nat) (d : Demux) (conj : Bool)
    (x : Components w) (k : Fin d.factor) : Fin d.lanes → BitVec p :=
  fun r => unpack (processedWord p d conj x) (chunkLane d k r)

theorem processedChunk_component {w : Nat} (p : Nat) (d : Demux) (conj : Bool)
    (x : Components w) (k : Fin d.factor) (r : Fin d.lanes) :
    processedChunk p d conj x k r =
      ((selectConjugate conj x) (readComponent d k r)).signExtend p := by
  simp only [processedChunk, processedWord, unpack_pack, cast, castLane_chunkLane]

theorem processedChunk_signed {w p : Nat} (hp : w ≤ p) (d : Demux) (conj : Bool)
    (x : Components w) (k : Fin d.factor) (r : Fin d.lanes) :
    (processedChunk p d conj x k r).toInt =
      ((selectConjugate conj x) (readComponent d k r)).toInt := by
  rw [processedChunk_component]
  exact BitVec.toInt_signExtend_of_le hp

/-- This clause distinguishes arithmetic negation from signed modular overflow. -/
theorem processedChunk_conjugated_signed {w p : Nat} (hp : w ≤ p) (d : Demux)
    (x : Components w) (k : Fin d.factor) (r : Fin d.lanes) :
    (processedChunk p d true x k r).toInt =
      let i := readComponent d k r
      let v := x (conjugateIndex i)
      if imaginary i then
        (if v = BitVec.intMin w then v.toInt else -v.toInt)
      else v.toInt := by
  rw [processedChunk_signed hp]
  change (conjugateSwap x (readComponent d k r)).toInt = _
  unfold conjugateSwap
  split <;> simp_all [BitVec.toInt_neg_eq_ite]

/-- Identity of the contributing original input component, independently of payload equality. -/
def inputComponent (conj : Bool) (d : Demux) (k : Fin d.factor)
    (r : Fin d.lanes) : Fin 8 :=
  if conj then conjugateIndex (readComponent d k r) else readComponent d k r

theorem inputComponent_complete (conj : Bool) (d : Demux) :
    (∀ i : Fin 8, ∃ k : Fin d.factor, ∃ r : Fin d.lanes, inputComponent conj d k r = i) ∧
    (∀ (k₁ k₂ : Fin d.factor) (r₁ r₂ : Fin d.lanes),
      inputComponent conj d k₁ r₁ = inputComponent conj d k₂ r₂ → k₁ = k₂ ∧ r₁ = r₂) := by
  cases conj <;> cases d <;> decide

theorem processedChunk_input_identity {w : Nat} (p : Nat) (d : Demux) (conj : Bool)
    (x : Components w) (k : Fin d.factor) (r : Fin d.lanes) :
    processedChunk p d conj x k r =
      (if conj && imaginary (readComponent d k r) then
        -(x (inputComponent conj d k r)) else x (inputComponent conj d k r)).signExtend p := by
  rw [processedChunk_component]
  cases conj <;> simp [selectConjugate, conjugateSwap, inputComponent]

/-- Lane identities are a bijection even when distinct events happen to have equal payloads. -/
theorem output_identity_complete (d : Demux) :
    (∀ i : Fin 8, ∃ k : Fin d.factor, ∃ r : Fin d.lanes, readComponent d k r = i) ∧
    (∀ (k₁ k₂ : Fin d.factor) (r₁ r₂ : Fin d.lanes),
      readComponent d k₁ r₁ = readComponent d k₂ r₂ → k₁ = k₂ ∧ r₁ = r₂) :=
  ⟨readComponent_surjective d, readComponent_injective d⟩

/-- Physical low-first slicing of an asymmetric RAM read word. -/
def narrowWord (p : Nat) (d : Demux) (wide : BitVec (8 * p))
    (k : Fin d.factor) : BitVec (p * d.lanes) :=
  wide.extractLsb' (k.val * (p * d.lanes)) (p * d.lanes)

theorem chunkLane_offset (d : Demux) (k : Fin d.factor) (r : Fin d.lanes) :
    k.val * d.lanes + (d.lanes - 1 - r.val) = 7 - (chunkLane d k r).val := by
  cases d <;> revert k r <;> decide

/-- Every physical bit of a narrow RAM read has the declared wide-word component identity. -/
theorem narrowWord_component (p : Nat) (d : Demux) (wide : BitVec (8 * p))
    (k : Fin d.factor) (r : Fin d.lanes) :
    (narrowWord p d wide k).extractLsb' ((d.lanes - 1 - r.val) * p) p =
      unpack wide (chunkLane d k r) := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  have hr : r.val < d.lanes := r.isLt
  have hmul := Nat.mul_le_mul_right p
    (show d.lanes - 1 - r.val + 1 ≤ d.lanes by omega)
  simp only [Nat.add_mul, Nat.one_mul] at hmul
  have hbound : (d.lanes - 1 - r.val) * p + bit < p * d.lanes := by
    rw [Nat.mul_comm p d.lanes]
    omega
  have haddr : k.val * (p * d.lanes) + ((d.lanes - 1 - r.val) * p + bit) =
      (7 - (chunkLane d k r).val) * p + bit := by
    calc
      _ = (k.val * d.lanes + (d.lanes - 1 - r.val)) * p + bit := by
        simp [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc]
      _ = _ := by rw [chunkLane_offset]
  simp [narrowWord, unpack, hbit, hbound, haddr]

/-- Executable physical read word after conjugation, casting and RAM lane selection. -/
def physicalChunk {w : Nat} (p : Nat) (d : Demux) (conj : Bool)
    (x : Components w) (k : Fin d.factor) : BitVec (p * d.lanes) :=
  narrowWord p d (processedWord p d conj x) k

theorem physicalChunk_component {w : Nat} (p : Nat) (d : Demux) (conj : Bool)
    (x : Components w) (k : Fin d.factor) (r : Fin d.lanes) :
    (physicalChunk p d conj x k).extractLsb' ((d.lanes - 1 - r.val) * p) p =
      ((selectConjugate conj x) (readComponent d k r)).signExtend p := by
  rw [physicalChunk, narrowWord_component]
  exact processedChunk_component p d conj x k r

end CasperLean.Blocks.XengDescramble.Data
