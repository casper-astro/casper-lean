import CasperLean.Fixed.BusScale.Execution

namespace Casper.Fixed.BusScale
open Casper.HW Casper.Blocks
open BusExpand (Lane Word Sample total)

def raw (p : Nat × Nat) : TV := ⟨{w := p.2},p.1⟩

theorem field_sequence (v : Word) (a : Nat) (ls : List Lane) (ha0 : a ≤ v.width) :
    (fields (some v) a ls).mapM id =
      if a + total ls ≤ v.width then
        some ((busFields (ls.map Lane.width) (v.bits / 2^(v.width-a-total ls))).map raw)
      else none := by
  induction ls generalizing a with
  | nil => simp [fields,total,ha0]
  | cons l ls ih =>
    have he : v.width - (a+l.width) - total ls = v.width - a - total (l::ls) := by
      rw [BusExpand.total_cons]; omega
    by_cases fit : a + l.width ≤ v.width
    case neg =>
      simp [fields,extract,fit,show ¬a+(l.width+total ls) ≤ v.width by omega]
    rw [fields,List.mapM_cons,ih _ fit,he,List.map_cons,busFields_cons,List.map_cons]
    by_cases h : a + total (l::ls) ≤ v.width
    · have ht := h
      rw [BusExpand.total_cons] at ht
      have ha : v.width - a - total (l::ls) + (ls.map Lane.width).sum =
          v.width - a - l.width := by
        change _ + total ls = _
        rw [BusExpand.total_cons]; omega
      simp only [ite_eq_left h,ite_eq_left (show a+l.width+total ls ≤ v.width by omega),
        extract,bind,Option.bind_some,ite_eq_left (show a+l.width ≤ v.width by omega),
        id_eq,Nat.div_div_eq_div_mul,← Nat.pow_add,ha]
      rfl
    · have ht := h
      rw [BusExpand.total_cons] at ht
      simp [ht,show ¬a+l.width+total ls ≤ v.width by omega]

def top (ls : List Lane) (v : Word) := v.bits / 2^(v.width - total ls)
def output (ls : List Lane) (v : Word) : TV :=
  ⟨{w := total ls},top ls v % 2^total ls⟩

def expected (ls : List Lane) (x : Sample) : Option TV := do
  let v ← x
  if total ls ≤ v.width then some (output ls v) else none

theorem sample_contract (c : Config) (v : BusExpand.Value) (h : Legal c) (x : Sample) :
    data (install c v) x = expected c.lanes x := by
  rw [data_exact c v h, busPackOptional]
  cases x with
  | none =>
    have he := List.ne_nil_of_length_pos h.1
    cases e : c.lanes with
    | nil => contradiction
    | cons => simp [fields,extract,expected]
  | some x =>
    rw [field_sequence _ _ _ (Nat.zero_le _)]
    have hr (ps : List (Nat × Nat)) : (ps.map raw).map (fun y => (y.bits,y.ty.w)) = ps := by
      simp [raw, Function.comp_def]
    by_cases hw : total c.lanes ≤ x.width
    · simp only [Nat.zero_add,Nat.sub_zero,ite_eq_left hw,bind,Option.bind_some,hr,
        concat_busFields,expected]
      simp [raw,output,top,total,Function.comp_def]
    · simp [expected,hw]

theorem all_histories (c : Config) (v : BusExpand.Value) (h : Legal c)
    (xs : Nat → Sample) (side : Nat → Option TV) (t : Nat) :
    run (install c v) xs side t =
      expected c.lanes (xs t) :: (if c.misc then [side t] else []) := by
  rw [run,interface,sample_contract _ _ h]

theorem packed_bits (c : Config) (v : BusExpand.Value) (h : Legal c)
    (x : Word) (hw : x.width = total c.lanes) :
    data (install c v) (some x) = some ⟨{w := x.width},x.bits % 2^x.width⟩ ∧
    ∀ j < x.width, (output c.lanes x).bits.testBit j = x.bits.testBit j := by
  rw [sample_contract _ _ h]
  simp [expected,hw,output,top,Nat.testBit_mod_two_pow]
  grind

/-- Signed interpretation takes place on a field, never on the packed bus.
For Boolean fields the numerator is the single unsigned bit. -/
def decode (l : Lane) (bits : Nat) (bp : Int) : ℚ :=
  let word : Word := ⟨l.width,bits,bp,l.kind⟩
  (word.numerator : ℚ) * (2 : ℚ)^(-bp)

/-- The high bit of an unsigned field contributes its full positive weight. -/
theorem unsigned_decode (width bits : Nat) (inputPoint bp : Int) :
    decode ⟨width,inputPoint,.unsigned⟩ bits bp = (bits : ℚ) * (2 : ℚ)^(-bp) := by
  simp [decode,Word.numerator]

/-- Boolean uses the unsigned numerator at every downstream point. -/
theorem boolean_decode (width bits : Nat) (inputPoint bp : Int) :
    decode ⟨width,inputPoint,.boolean⟩ bits bp = (bits : ℚ) * (2 : ℚ)^(-bp) := by
  simp [decode,Word.numerator]

theorem boolean_one : decode ⟨1,0,.boolean⟩ 1 (-1) = 2 := by
  rw [boolean_decode]
  norm_num

/-- Only signed lanes subtract the modulus when their high bit is set. -/
theorem signed_decode (width bits : Nat) (inputPoint bp : Int) :
    let z : Int := if 2^(width-1) ≤ bits then (bits : Int) - 2^width else bits
    decode ⟨width,inputPoint,.signed⟩ bits bp = (z : ℚ) * (2 : ℚ)^(-bp) := by
  simp [decode,Word.numerator]

theorem power_law (l : Lane) (bits : Nat) (f : Int) :
    decode l bits (l.bp - f) = decode l bits l.bp * (2 : ℚ)^f := by
  unfold decode
  rw [show -(l.bp - f) = -l.bp + f by omega,Rat.zpow_add (by decide),← mul_assoc]
  rfl

/-- CASPER-387. Read any field of the actual packed output at its new
binary point. The equal-width case takes top = x.bits. -/
theorem downstream (c : Config) (v : BusExpand.Value) (h : Legal c)
    (x : Word) (hw : total c.lanes ≤ x.width) (i : Nat) (hi : i < c.lanes.length) :
    let ws := c.lanes.map Lane.width
    let l := c.lanes[i]
    let f := c.factors.getD i 0
    ∃ y, data (install c v) (some x) = some y ∧ y.ty = {w := total c.lanes} ∧
      field ws y.bits i = field ws (top c.lanes x) i ∧
      decode l (field ws y.bits i) (l.bp - f) =
        decode l (field ws (top c.lanes x) i) l.bp * (2 : ℚ)^f := by
  let ws := c.lanes.map Lane.width
  let n := top c.lanes x
  have eq := field_concat (busFields ws n) (busFields_fits ws n) i
    (by simpa [busFields,ws] using hi)
  rw [busFields_widths,concat_busFields] at eq
  have he : field ws (output c.lanes x).bits i = field ws n i := by
    simpa [busFields,ws,output,n,total] using eq
  refine ⟨output c.lanes x,by simp [sample_contract c v h,expected,hw],rfl,he,?_⟩
  rw [he]
  exact power_law _ _ _

theorem example_mask :
    let c : Config := ⟨[⟨8,0,.unsigned⟩],[1],.double,false⟩
    let x : Word := ⟨8,3,0,.unsigned⟩
    data (install c (BusExpand.scalar 2)) (some x) = some ⟨{w := 8},3⟩ ∧
    decode ⟨8,0,.unsigned⟩ 3 (-1) = 6 := by
  dsimp only
  rw [sample_contract _ _ (by simp [Legal,BusExpand.Legal,BusExpand.maxBits,BusExpand.Lane.Valid,BusExpand.Lane.kept,BusExpand.total])]
  exact ⟨rfl,by norm_num [decode,Word.numerator]⟩

end Casper.Fixed.BusScale
