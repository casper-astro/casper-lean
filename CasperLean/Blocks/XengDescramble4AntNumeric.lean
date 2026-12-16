import CasperLean.Blocks.XengDescramble4AntConfig
import Init.Data.BitVec.Lemmas

/-! Exact signed numerators and lane identities for the write_ctrl conjugation
and x_cast wiring. Payload lanes are listed from most to least significant:
[re1, im1, re2, im2, re3, im3, re4, im4]. A RAM word is represented by its
eight physical concatenation lanes, also MSB first. The LSB-first subword
interpretation is an explicit asymmetric-RAM primitive convention. -/

namespace Casper.Blocks.XengDescramble4Ant

abbrev Payload (q : Nat) := Fin 8 → BitVec q

/-- The literal remux [chunk1, chunk2, chunk4, chunk3] in system_995. -/
def triangleSource (i : Fin 8) : Fin 8 :=
  if h : i.val < 4 then i
  else if h' : i.val < 6 then ⟨i.val + 2, by omega⟩
  else ⟨i.val - 2, by have := i.isLt; omega⟩

def conjugatePairs {q : Nat} (p : Payload q) : Payload q :=
  fun i => if i.val % 2 = 0 then p i else -(p i)

def remuxPairs {q : Nat} (p : Payload q) : Payload q := fun i => p (triangleSource i)

def triangleTransform {q : Nat} (triangle : Bool) (p : Payload q) : Payload q :=
  if triangle then remuxPairs (conjugatePairs p) else p

/-- Independent mathematical chunk-index specification. -/
def triangleSpecPair (pair : Nat) : Nat := if pair < 2 then pair else 5 - pair

def triangleSpecSource (i : Fin 8) : Fin 8 :=
  ⟨2 * triangleSpecPair (i.val / 2) + i.val % 2, by
    have := i.isLt
    simp only [triangleSpecPair]
    split <;> omega⟩

def numericLaneSpec {q : Nat} (triangle : Bool) (p : Payload q) (i : Fin 8) : Int :=
  if triangle then
    if i.val % 2 = 0 then (p (triangleSpecSource i)).toInt
    else (-(p (triangleSpecSource i)).toInt).bmod (2 ^ q)
  else (p i).toInt

theorem triangle_source_spec : ∀ i : Fin 8, triangleSource i = triangleSpecSource i := by decide

theorem triangle_source_involution :
    ∀ i : Fin 8, triangleSource (triangleSource i) = i := by decide

theorem triangle_source_parity :
    ∀ i : Fin 8, (triangleSource i).val % 2 = i.val % 2 := by decide

theorem triangle_numeric_contract {q : Nat} (triangle : Bool) (p : Payload q) (i : Fin 8) :
    (triangleTransform triangle p i).toInt = numericLaneSpec triangle p i := by
  cases triangle
  · rfl
  · simp only [triangleTransform, ↓reduceIte,
      remuxPairs, conjugatePairs, triangle_source_parity, numericLaneSpec]
    split
    · rw [triangle_source_spec]
    · rw [BitVec.toInt_neg, triangle_source_spec]

theorem triangle_transform_involution {q : Nat} (triangle : Bool) (p : Payload q) :
    triangleTransform triangle (triangleTransform triangle p) = p := by
  cases triangle
  · rfl
  · funext i
    simp only [triangleTransform, ↓reduceIte, remuxPairs,
      conjugatePairs, triangle_source_parity, triangle_source_involution]
    split <;> simp [BitVec.neg_neg]

theorem triangle_transform_injective {q : Nat} (triangle : Bool) (p r : Payload q)
    (h : triangleTransform triangle p = triangleTransform triangle r) : p = r := by
  have h' := congrArg (triangleTransform triangle) h
  simpa only [triangle_transform_involution] using h'

/-- Source x_cast offsets: concat position k selects this many Q-bit lanes
above the input LSB. The formula is independent of payload values. -/
def castOffset (d : Demux) (k : Fin 8) : Nat :=
  (k.val / (8 / d.factor)) * (8 / d.factor) +
    ((8 / d.factor) - 1 - k.val % (8 / d.factor))

def castSource (d : Demux) (k : Fin 8) : Fin 8 :=
  ⟨7 - castOffset d k, by omega⟩

theorem cast_offsets_literal :
    (List.ofFn (castOffset .one)) = [7, 6, 5, 4, 3, 2, 1, 0] ∧
    (List.ofFn (castOffset .two)) = [3, 2, 1, 0, 7, 6, 5, 4] ∧
    (List.ofFn (castOffset .four)) = [1, 0, 3, 2, 5, 4, 7, 6] ∧
    (List.ofFn (castOffset .eight)) = [0, 1, 2, 3, 4, 5, 6, 7] := by decide

theorem cast_source_involution (d : Demux) :
    ∀ i : Fin 8, castSource d (castSource d i) = i := by
  cases d <;> decide

def castTransform (c : Config) (p : Payload c.laneBits) : Payload c.paddedBits :=
  fun k => (p (castSource c.demux k)).signExtend c.paddedBits

def numericTransform (c : Config) (triangle : Bool) (p : Payload c.laneBits) :
    Payload c.paddedBits := castTransform c (triangleTransform triangle p)

/-- Exact physical MSB-first lane in the LSB-first RAM subword j. -/
def readSlot (c : Config) (j : Nat) (k : Fin c.groupLanes) : Fin 8 :=
  ⟨8 - ((j % c.demux.factor + 1) * c.groupLanes) + k.val, by
    have hk := k.isLt
    cases hd : c.demux <;>
      simp only [Config.groupLanes, hd, Demux.factor] at hk ⊢ <;> omega⟩

/-- Mathematical lane identity in the original MSB-first input groups. -/
def groupSource (c : Config) (j : Nat) (k : Fin c.groupLanes) : Fin 8 :=
  ⟨(j % c.demux.factor) * c.groupLanes + k.val, by
    have hk := k.isLt
    cases hd : c.demux <;>
      simp only [Config.groupLanes, hd, Demux.factor] at hk ⊢ <;> omega⟩

def readGroup (c : Config) (p : Payload c.paddedBits) (j : Nat) :
    Fin c.groupLanes → BitVec c.paddedBits := fun k => p (readSlot c j k)

theorem read_cast_lane (c : Config) (j : Nat) (k : Fin c.groupLanes) :
    castSource c.demux (readSlot c j k) = groupSource c j k := by
  apply Fin.ext
  have hk := k.isLt
  cases hd : c.demux <;>
    simp only [castSource, castOffset, readSlot, groupSource, Config.groupLanes,
      hd, Demux.factor] at hk ⊢ <;> omega

theorem sign_extension_exact (c : Config) (x : BitVec c.laneBits) :
    (x.signExtend c.paddedBits).toInt = x.toInt :=
  BitVec.toInt_signExtend_of_le (padded_width_covers c)

theorem cast_numeric_contract (c : Config) (p : Payload c.laneBits) (j : Nat)
    (k : Fin c.groupLanes) :
    (readGroup c (castTransform c p) j k).toInt = (p (groupSource c j k)).toInt := by
  simp only [readGroup, castTransform, read_cast_lane, sign_extension_exact]

/-- Main numeric contract, quantified over every payload and supported demux
configuration. No input magnitude restriction is needed: negation wraps exactly
at Q bits, while the subsequent widening is exact. -/
theorem readGroup_numeric_contract (c : Config) (triangle : Bool)
    (p : Payload c.laneBits) (j : Nat) (k : Fin c.groupLanes) :
    (readGroup c (numericTransform c triangle p) j k).toInt =
      numericLaneSpec triangle p (groupSource c j k) := by
  rw [numericTransform, cast_numeric_contract]
  exact triangle_numeric_contract triangle p (groupSource c j k)

theorem cast_transform_injective (c : Config) (p r : Payload c.laneBits)
    (h : castTransform c p = castTransform c r) : p = r := by
  funext i
  have h' := congrArg (fun f => (f (castSource c.demux i)).toInt) h
  simp only [castTransform, cast_source_involution, sign_extension_exact] at h'
  exact BitVec.eq_of_toInt_eq h'

theorem numeric_transform_injective (c : Config) (triangle : Bool)
    (p r : Payload c.laneBits)
    (h : numericTransform c triangle p = numericTransform c triangle r) : p = r := by
  apply triangle_transform_injective triangle
  exact cast_transform_injective c _ _ h

theorem group_source_no_duplication (c : Config) (j l : Nat)
    (hj : j < c.demux.factor) (hl : l < c.demux.factor)
    (k m : Fin c.groupLanes) :
    groupSource c j k = groupSource c l m ↔ j = l ∧ k = m := by
  constructor
  · intro he
    have hv := congrArg Fin.val he
    have hk := k.isLt
    have hm := m.isLt
    simp only [groupSource, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hl] at hv
    have hvals : j = l ∧ k.val = m.val := by
      cases hd : c.demux <;>
        simp only [Config.groupLanes, hd, Demux.factor] at hj hl hk hm hv ⊢ <;> omega
    exact ⟨hvals.1, Fin.ext hvals.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem group_source_coverage (c : Config) (i : Fin 8) :
    ∃ j : Nat, ∃ k : Fin c.groupLanes,
      j < c.demux.factor ∧ groupSource c j k = i := by
  have hg := group_lanes_positive c
  refine ⟨i.val / c.groupLanes, ⟨i.val % c.groupLanes, Nat.mod_lt _ hg⟩, ?_, ?_⟩
  · have hi := i.isLt
    cases hd : c.demux <;>
      simp only [Config.groupLanes, hd, Demux.factor] at hi ⊢ <;> omega
  · apply Fin.ext
    have hi := i.isLt
    cases hd : c.demux <;>
      simp only [groupSource, Config.groupLanes, hd, Demux.factor] at hi ⊢ <;> omega

theorem conjugation_exact_except_signed_minimum {q : Nat} (x : BitVec q) :
    (-x).toInt = if x = BitVec.intMin q then x.toInt else -x.toInt :=
  BitVec.toInt_neg_eq_ite

theorem conjugation_minimum_wrap {q : Nat} : -(BitVec.intMin q) = BitVec.intMin q :=
  BitVec.neg_intMin

theorem conjugation_distinguishing_witness :
    (-BitVec.ofInt 4 3).toInt = -3 ∧
    (-BitVec.ofInt 4 (-8)).toInt = -8 ∧
    triangleSource ⟨4, by decide⟩ = ⟨6, by decide⟩ ∧
    triangleSource ⟨6, by decide⟩ = ⟨4, by decide⟩ := by decide

end Casper.Blocks.XengDescramble4Ant
