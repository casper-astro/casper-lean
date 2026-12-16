import CasperLean.Core.Netlist
import CasperLean.Core.Bits

/-!
# Bit-exact children for the represented `bus_logical` circuit

These generic lemmas implement the Slice/Reinterpret and Reinterpret/Concat
children in source order. Packed input metadata is ignored; the configured lane
metadata is imposed. Wider inputs are supported and surplus low bits are ignored.
An undersized present input is rejected by the optional public adapter.
-/

namespace Casper.BusLogical
open Casper.HW

def packingDefaultTy : Ty := {w := 0}

def formatWidths (formats : List Ty) : List Nat := formats.map (·.w)

def totalWidth (formats : List Ty) : Nat := (formatWidths formats).sum

def sliceOffset (formats : List Ty) (j : Nat) : Nat :=
  ((formatWidths formats).take j).sum

/-- Executable MSB-relative Slice followed by Reinterpret (or a Boolean Slice).
The external packed input's sign, BP, and Boolean flag do not change its bits. -/
def sliceWord (formats : List Ty) (j : Nat) (input : TV) : TV :=
  let ty := formats.getD j packingDefaultTy
  ⟨ty,Casper.sliceMSB input.ty.w (sliceOffset formats j) ty.w input.bits⟩

/-- Independent per-bit public clause; no call to the implementation's Slice
or division/modulo expression occurs in the bit correspondence itself. -/
def SliceContract (formats : List Ty) (j : Nat) (input output : TV) : Prop :=
  let ty := formats.getD j packingDefaultTy
  output.ty = ty ∧ output.bits < 2 ^ ty.w ∧
    ∀ k < ty.w, output.bits.testBit k =
      input.bits.testBit (input.ty.w - sliceOffset formats j - ty.w + k)

theorem sliceWord_correct (formats : List Ty) (j : Nat) (input : TV) :
    SliceContract formats j input (sliceWord formats j input) := by
  refine ⟨rfl,?_,?_⟩
  · exact Nat.mod_lt _ (by positivity)
  · intro k hk
    change (input.bits / 2 ^ (input.ty.w - sliceOffset formats j -
      (formats.getD j packingDefaultTy).w) % 2 ^ (formats.getD j packingDefaultTy).w).testBit k = _
    rw [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
    simp only [hk,decide_true,Bool.true_and]
    congr 1
    omega

/-- Every required lane is physically contained in any input whose width is at
least the configured packed width. The prefix plus this field never exceeds it. -/
theorem sliceOffset_width_le (formats : List Ty) (j : Nat) (hj : j < formats.length) :
    sliceOffset formats j + (formats.getD j packingDefaultTy).w ≤ totalWidth formats := by
  have hsum : ((formatWidths formats).take j).sum +
      ((formatWidths formats).drop j).sum = (formatWidths formats).sum := by
    rw [← List.sum_append,List.take_append_drop]
  have hdrop : (formatWidths formats).drop j =
      (formats.getD j packingDefaultTy).w :: (formatWidths formats).drop (j+1) := by
    have hwj : j < (formatWidths formats).length := by simpa [formatWidths] using hj
    rw [List.drop_eq_getElem_cons hwj,List.getD_eq_getElem formats packingDefaultTy hj]
    simp only [formatWidths,List.getElem_map]
  dsimp [sliceOffset,totalWidth]
  rw [hdrop,List.sum_cons] at hsum
  omega

/-- The optional-value convention is absence propagation, not a hardware valid
wire. Nonexistent lanes and undersized packed inputs have no represented value. -/
def unpack (formats : List Ty) (j : Nat) (input : Option TV) : Option TV := do
  let v ← input
  if j < formats.length ∧ totalWidth formats ≤ v.ty.w then
    some (sliceWord formats j v)
  else none

@[simp] theorem unpack_none (formats : List Ty) (j : Nat) : unpack formats j none = none := rfl

theorem unpack_short (formats : List Ty) (j : Nat) (input : TV)
    (h : input.ty.w < totalWidth formats) : unpack formats j (some input) = none := by
  simp [unpack,show ¬ totalWidth formats ≤ input.ty.w by omega]

theorem unpack_present (formats : List Ty) (j : Nat) (input : TV)
    (hj : j < formats.length) (hw : totalWidth formats ≤ input.ty.w) :
    unpack formats j (some input) = some (sliceWord formats j input) := by
  simp [unpack,hj,hw]

theorem unpack_some (formats : List Ty) (j : Nat) (input : TV)
    (hw : totalWidth formats ≤ input.ty.w) (hj : j < formats.length) :
    unpack formats j (some input) = some (sliceWord formats j input) :=
  unpack_present formats j input hj hw

theorem unpack_missing (formats : List Ty) (j : Nat) : unpack formats j none = none := rfl

theorem unpack_correct (formats : List Ty) (j : Nat) (input : TV)
    (hj : j < formats.length) (hw : totalWidth formats ≤ input.ty.w) :
    ∃ output, unpack formats j (some input) = some output ∧
      SliceContract formats j input output :=
  ⟨sliceWord formats j input,unpack_present _ _ _ hj hw,sliceWord_correct _ _ _⟩

theorem unpack_some_iff (formats : List Ty) (j : Nat) (input : Option TV) (output : TV) :
    unpack formats j input = some output ↔
      ∃ v, input = some v ∧ j < formats.length ∧ totalWidth formats ≤ v.ty.w ∧
        output = sliceWord formats j v := by
  cases input with
  | none => simp [unpack]
  | some v =>
    by_cases h : j < formats.length ∧ totalWidth formats ≤ v.ty.w
    · simp [unpack,h,eq_comm]
    · simp [unpack,h]
      tauto

/-- The final bus_create's executable representation: raw bits are concatenated
MSB-first and the packed port is unsigned with binary point zero. -/
def packWords (xs : List TV) : TV :=
  ⟨{w := (xs.map (·.ty.w)).sum},Casper.concat (xs.map fun v => (v.bits,v.ty.w))⟩

/-- Independent field-recovery contract. Its quotient/modulo reader is not the
concatenation recursion used by `packWords`. Equal payloads do not hide the field
index: every indexed source field is recovered at its own declared location. -/
def PackedContract (xs : List TV) (output : TV) : Prop :=
  output.ty = {w := (xs.map (·.ty.w)).sum} ∧
  output.bits < 2 ^ (xs.map (·.ty.w)).sum ∧
  ∀ j (hj : j < xs.length),
    output.bits / 2 ^ ((xs.map (·.ty.w)).drop (j+1)).sum % 2 ^ (xs[j]'hj).ty.w =
      (xs[j]'hj).bits

theorem pack_correct (xs : List TV) (h : ∀ v ∈ xs, v.bits < 2 ^ v.ty.w) :
    PackedContract xs (packWords xs) := by
  have hf : Casper.Fits (xs.map fun v => (v.bits,v.ty.w)) := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact h v hv
  refine ⟨rfl,?_,?_⟩
  · simpa [packWords,List.map_map,Function.comp_def] using Casper.concat_lt _ hf
  · intro j hj
    have hm : j < (xs.map fun v => (v.bits,v.ty.w)).length := by simpa
    have hc := Casper.field_concat (xs.map fun v => (v.bits,v.ty.w)) hf j hm
    have hget : (xs.map (fun v => v.ty.w)).getD j 0 = (xs[j]'hj).ty.w := by
      rw [List.getD_eq_getElem _ _ (by simpa using hj)]
      simp only [List.getElem_map]
    simpa only [Casper.field,packWords,List.map_map,Function.comp_def,hget,
      List.getElem_map] using hc

/-- Optional packing requires every physical lane. The empty helper result is a
zero-width zero word; a configured family has a proved positive lane count. -/
def packOptional (xs : List (Option TV)) : Option TV := do
  let vs ← xs.mapM id
  return packWords vs

theorem packOptional_some (xs : List (Option TV)) (vs : List TV)
    (h : xs.mapM id = some vs) : packOptional xs = some (packWords vs) := by
  simp [packOptional,h]

theorem packOptional_map_some (xs : List TV) :
    packOptional (xs.map some) = some (packWords xs) := by
  have h : (xs.map some).mapM id = some xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.mapM_cons,ih]
  simp [packOptional,h]

theorem packOptional_none_iff (xs : List (Option TV)) :
    packOptional xs = none ↔ none ∈ xs := by
  have h : xs.mapM id = none ↔ none ∈ xs := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      cases x with
      | none => simp [List.mapM_cons]
      | some v =>
        cases ht : xs.mapM id <;> simp_all [List.mapM_cons]
  unfold packOptional
  cases ht : xs.mapM id <;> simp_all

private theorem sequence_fits (xs : List (Option TV)) (vs : List TV)
    (hseq : xs.mapM id = some vs)
    (hfits : ∀ x ∈ xs, ∀ v, x = some v → v.bits < 2 ^ v.ty.w) :
    ∀ v ∈ vs, v.bits < 2 ^ v.ty.w := by
  induction xs generalizing vs with
  | nil => simp at hseq; subst vs; simp
  | cons x xs ih =>
    cases x with
    | none => simp [List.mapM_cons] at hseq
    | some x =>
      cases ht : xs.mapM id with
      | none => simp [List.mapM_cons,ht] at hseq
      | some tail =>
        simp [List.mapM_cons,ht] at hseq
        subst vs
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hfits (some v) (by simp) v rfl
        · exact ih tail ht (by
            intro a ha w hw
            exact hfits a (List.mem_cons_of_mem _ ha) w hw) v hv

theorem packOptional_correct (xs : List (Option TV))
    (hfits : ∀ x ∈ xs, ∀ v, x = some v → v.bits < 2 ^ v.ty.w) :
    (none ∈ xs ∧ packOptional xs = none) ∨
    ∃ vs, xs.mapM id = some vs ∧ packOptional xs = some (packWords vs) ∧
      PackedContract vs (packWords vs) := by
  cases h : xs.mapM id with
  | none =>
    have hp : packOptional xs = none := by simp [packOptional,h]
    exact Or.inl ⟨(packOptional_none_iff xs).mp hp,hp⟩
  | some vs =>
    exact Or.inr ⟨vs,rfl,by simp [packOptional,h],pack_correct vs (sequence_fits xs vs h hfits)⟩

/-! Typed MATLAB values for the ordered callback cells. The cons spine stores
cell contents in column-major order. Scalars and vectors use the same array
constructor. Values are represented after evaluation and numeric conversion. -/
namespace Mask

inductive Number where
  | finite (z : Int)
  | complex (re im : Int)
  | nan
  | posInf
  | negInf
  deriving DecidableEq

inductive Value where
  | array (cls : String) (dims : List Nat) (data : List Number)
  | cell (dims : List Nat) (fields : Value)
  | nil
  | cons (head tail : Value)
  deriving DecidableEq

def shape (ds : List Nat) : List Nat :=
  ds.take 2 ++ ((ds.drop 2).reverse.dropWhile (· == 1)).reverse

def className : Value → String
  | .array c _ _ => c
  | .cell .. => "cell"
  | _ => "spine"

def spine (xs : List Value) := xs.foldr Value.cons .nil
def cellRow (xs : List Value) := Value.cell [1,xs.length] (spine xs)
def scalar (z : Int) := Value.array "double" [1,1] [.finite z]
def logical (x : Bool) := Value.array "logical" [1,1] [.finite (if x then 1 else 0)]
def complexScalar (re im : Int) := Value.array "double" [1,1] [.complex re im]

/-- The mask represents integral components. A zero imaginary component does
not distinguish a number from its real value, even for class-strict snapshots. -/
def realIfZero : Number → Number
  | .complex r i => if i = 0 then .finite r else .complex r i
  | x => x

/-- MATLAB char arrays count UTF-16 code units along the row. -/
def encodeChar (ch : Char) : List Nat :=
  let v := ch.toNat
  if v < 0x10000 then [v]
  else [0xd800 + (v - 0x10000) / 1024, 0xdc00 + (v - 0x10000) % 1024]

def utf16 (s : String) : List Nat := s.toList.flatMap encodeChar

def text (s : String) :=
  let units := utf16 s
  Value.array "char" (if units.isEmpty then [0,0] else [1,units.length])
    (units.map fun u => .finite (Int.ofNat u))
def flag (v : Bool) := text (if v then "on" else "off")
def row (xs : List Int) :=
  Value.array "double" [1,xs.length] (xs.map Number.finite)

/-- Strict mode compares classes even inside nested cells. MATLAB isequaln
instead compares numeric, logical and char payloads by value, including NaN.
The version comparison against 3 never matches NaN, also under isequal. -/
def canonical (strict : Bool) : Value → Value
  | .array c ds data => .array (if strict then c else "numeric") (shape ds) (data.map realIfZero)
  | .cell ds fields => .cell (shape ds) (canonical strict fields)
  | .nil => .nil
  | .cons x xs => .cons (canonical strict x) (canonical strict xs)

def equalN (a b : Value) := decide (canonical false a = canonical false b)
def sameValues (a b : Value) := decide (canonical true a = canonical true b)

theorem array_comparison (c d : String) (m n : List Nat) (x y : List Number) :
    (sameValues (.array c m x) (.array d n y) = true ↔
      c = d ∧ shape m = shape n ∧ x.map realIfZero = y.map realIfZero) ∧
    (equalN (.array c m x) (.array d n y) = true ↔ shape m = shape n ∧ x.map realIfZero = y.map realIfZero) := by
  simp [sameValues,equalN,canonical]

theorem cell_comparison (m n : List Nat) (a b x y : Value) :
    (sameValues (.cell m (.cons a x)) (.cell n (.cons b y)) = true ↔
      shape m = shape n ∧ sameValues a b = true ∧ sameValues x y = true) ∧
    (equalN (.cell m (.cons a x)) (.cell n (.cons b y)) = true ↔
      shape m = shape n ∧ equalN a b = true ∧ equalN x y = true) := by
  simp [sameValues,equalN,canonical]

theorem code_units (s : String) :
    let units := s.toList.flatMap fun c =>
      if c.toNat < 65536 then [c.toNat]
      else [55296 + (c.toNat - 65536) / 1024, 56320 + (c.toNat - 65536) % 1024]
    text s = .array "char" (if units.isEmpty then [0,0] else [1,units.length])
      (units.map fun u => .finite (Int.ofNat u)) := by
  have enc : encodeChar = fun c =>
      if c.toNat < 65536 then [c.toNat]
      else [55296 + (c.toNat - 65536) / 1024, 56320 + (c.toNat - 65536) % 1024] := by
    funext c
    by_cases h : c.toNat < 65536 <;> simp [encodeChar,h]
  unfold text utf16
  rw [enc]

theorem character_numeric (c : Char) (z : Int) :
    (equalN (text (String.singleton c)) (scalar z) = true ↔
      c.toNat < 65536 ∧ (c.toNat : Int) = z) ∧
    sameValues (text (String.singleton c)) (scalar z) = false := by
  by_cases h : c.toNat < 65536 <;>
    simp [equalN,sameValues,text,utf16,encodeChar,scalar,canonical,realIfZero,h,shape]

theorem surrogate_pair (c : Char) (h : 65536 ≤ c.toNat) :
    let hi := 55296 + (c.toNat - 65536) / 1024
    let lo := 56320 + (c.toNat - 65536) % 1024
    utf16 (String.singleton c) = [hi,lo] ∧
    55296 ≤ hi ∧ hi < 56320 ∧ 56320 ≤ lo ∧ lo < 57344 ∧
    65536 + (hi - 55296) * 1024 + (lo - 56320) = c.toNat ∧
    equalN (text (String.singleton c)) (row [hi,lo]) = true ∧
    sameValues (text (String.singleton c)) (row [hi,lo]) = false := by
  have hv : c.toNat < 0xd800 ∨ 0xdfff < c.toNat ∧ c.toNat < 0x110000 := c.valid
  simp [equalN,sameValues,text,utf16,encodeChar,row,canonical,not_lt.mpr h]
  omega

theorem supplementary_example :
    text "😀" = .array "char" [1,2] [.finite 55357,.finite 56832] ∧
    equalN (text "😀") (row [55357,56832]) = true ∧
    equalN (text "😀") (scalar 128512) = false ∧
    sameValues (text "😀") (row [55357,56832]) = false := by decide

theorem complex_numeric (r i z : Int) :
    (equalN (complexScalar r i) (scalar z) = true ↔ i = 0 ∧ r = z) ∧
    (sameValues (complexScalar r i) (scalar z) = true ↔ i = 0 ∧ r = z) ∧
    (equalN (complexScalar r i) (scalar 3) = true ↔ i = 0 ∧ r = 3) := by
  by_cases h : i = 0 <;> simp [complexScalar,scalar,equalN,sameValues,canonical,realIfZero,h]

theorem component_identity (r i : Int) :
    realIfZero (.complex r i) = (if i = 0 then .finite r else .complex r i) ∧
    realIfZero (.finite r) = .finite r ∧ realIfZero .nan = .nan ∧
    realIfZero .posInf = .posInf ∧ realIfZero .negInf = .negInf :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem singleton_identity (z : Int) (b : Bool) :
    row [z] = scalar z ∧
    (equalN (logical b) (scalar z) = true ↔ (if b then (1 : Int) else 0) = z) ∧
    sameValues (logical b) (scalar z) = false ∧
    sameValues (.array "double" [1,1,1] [.finite z]) (scalar z) = true := by
  simp [row,scalar,logical,equalN,sameValues,canonical,shape,realIfZero]

theorem case_sensitive : equalN (text "a") (text "A") = false ∧
    equalN (text (String.singleton (Char.ofNat 3))) (scalar 3) = true ∧
    equalN (text "3") (scalar 3) = false := by decide

/-- Only applied to encoded keys. Surrogate pairs cannot alias BMP keys. -/
def readUnits : List Nat → List Char
  | [] => []
  | x::xs =>
    if 55296 ≤ x ∧ x < 56320 then
      match xs with
      | [] => []
      | y::ys => Char.ofNat (65536 + (x - 55296) * 1024 + (y - 56320)) :: readUnits ys
    else Char.ofNat x :: readUnits xs

theorem utf16_inverse (chars : List Char) :
    readUnits (chars.flatMap encodeChar) = chars := by
  induction chars with
  | nil => rfl
  | cons c cs ih =>
    have hv : c.toNat < 0xd800 ∨ 0xdfff < c.toNat ∧ c.toNat < 0x110000 := c.valid
    by_cases h : c.toNat < 65536
    · have h1 : ¬(55296 ≤ c.toNat ∧ c.toNat < 56320) := by omega
      simp only [List.flatMap_cons,encodeChar,ite_eq_left h,List.cons_append,List.nil_append]
      rw [readUnits.eq_def]
      simp only [ite_eq_right h1,Char.ofNat_toNat,ih]
    · have h1 : 55296 ≤ 55296 + (c.toNat - 65536) / 1024 ∧
          55296 + (c.toNat - 65536) / 1024 < 56320 := by omega
      have h2 : 65536 + (55296 + (c.toNat - 65536) / 1024 - 55296) * 1024 +
          (56320 + (c.toNat - 65536) % 1024 - 56320) = c.toNat := by omega
      simp only [List.flatMap_cons,encodeChar,ite_eq_right h,List.cons_append,List.nil_append]
      rw [readUnits,ite_eq_left h1]
      simp only [h2,Char.ofNat_toNat,ih]

theorem text_injective (a b : String) : text a = text b ↔ a = b := by
  refine ⟨fun h => ?_,fun h => h ▸ rfl⟩
  have ht := (Value.array.inj h).2.2
  have hu : utf16 a = utf16 b := (List.map_inj_right (fun x y => by simp)).mp ht
  apply String.toList_injective
  simpa only [utf16,utf16_inverse] using congrArg readUnits hu

abbrev Args := List (String × Value)

def pairs (a : Args) := cellRow (a.flatMap fun (k,v) => [text k,v])

def missing := Value.array "double" [1,1] [.nan]

/-- Only odd positions are names. Search the complete current level first. -/
def direct (k : String) : Value → Option Value
  | .cons name (.cons v tail) => if name = text k then some v else direct k tail
  | _ => none

/-- The first defaults value owns the fallback, even when it has no match.
Both recursive calls descend to proper subtrees of the serialized cell. -/
def fallback (k : String) : Value → Value
  | .cons name (.cons v tail) =>
    if name = text "defaults" then
      match v with
      | .cell _ inner => (direct k inner).getD (fallback k inner)
      | _ => missing
    else fallback k tail
  | _ => missing

def lookupCell (k : String) : Value → Value
  | .cell _ fields => (direct k fields).getD (fallback k fields)
  | _ => missing

def getVar (k : String) (a : Args) := lookupCell k (pairs a)

theorem serialized_lookup (k : String) (a b : Args) (h : pairs a = pairs b) :
    getVar k a = getVar k b := congrArg (lookupCell k) h

theorem lookup_step (k name : String) (v tail : Value) :
    direct k (.cons (text name) (.cons v tail)) =
      (if name = k then some v else direct k tail) ∧
    fallback k (.cons (text name) (.cons v tail)) =
      (if name = "defaults" then lookupCell k v else fallback k tail) := by
  cases v <;> simp [direct,fallback,lookupCell,text_injective]

/-- A serialized list has exactly the first matching key and the first
defaults pair selected by MATLAB. No external split or fuel is supplied. -/
theorem recursive_lookup (k : String) (a : Args) :
    getVar k a = (a.lookup k).getD
      (((a.lookup "defaults").map (lookupCell k)).getD missing) := by
  have aux : ∀ xs : Args,
      let f := spine (xs.flatMap fun (n,v) => [text n,v])
      direct k f = xs.lookup k ∧
      fallback k f = ((xs.lookup "defaults").map (lookupCell k)).getD missing := by
    intro xs
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons head tail ih =>
      obtain ⟨name,v⟩ := head
      let rest := spine (tail.flatMap fun (n,v) => [text n,v])
      change direct k (.cons (text name) (.cons v rest)) = _ ∧
        fallback k (.cons (text name) (.cons v rest)) = _
      rw [(lookup_step k name v rest).1,(lookup_step k name v rest).2]
      rw [ih.1,ih.2]
      constructor
      · by_cases hk : name = k
        · subst name; simp [List.lookup]
        · simp [List.lookup,hk,beq_eq_false_iff_ne.mpr (Ne.symm hk)]
      · by_cases hd : name = "defaults"
        · subst name; simp [List.lookup]
        · simp [List.lookup,hd,beq_eq_false_iff_ne.mpr (Ne.symm hd)]
  exact congrArg₂ Option.getD (aux a).1 (aux a).2

theorem first_key (k : String) (x : Value) (xs : Args) :
    getVar k ((k,x)::xs) = x ∧
    getVar k [] = .array "double" [1,1] [.nan] := by
  simp [recursive_lookup,missing]

theorem first_defaults (k : String) (a b nested : Args)
    (h : a.lookup "defaults" = none) :
    getVar k (a ++ ("defaults",pairs nested)::b) =
      match a.lookup k with
      | some v => v
      | none => if k = "defaults" then pairs nested
                else (b.lookup k).getD (getVar k nested) := by
  rw [recursive_lookup]
  by_cases hk : k = "defaults"
  · subst k; simp [List.lookup_append,h]
  · cases he : a.lookup k <;>
      simp [List.lookup_append,h,he,hk,List.lookup,beq_eq_false_iff_ne.mpr hk,getVar]

theorem nested_lookup (k : String) (hk : k ≠ "defaults") (a b : Value) :
    getVar k [("defaults",pairs [("defaults",pairs [(k,a)])]),("defaults",pairs [(k,b)])] = a ∧
    getVar k [("defaults",pairs [(k,a)]),(k,b),(k,a)] = b ∧
    getVar k [("defaults",pairs []),("defaults",pairs [(k,b)])] = missing := by
  have step (d t : Args) : getVar k (("defaults",pairs d)::t) = (t.lookup k).getD (getVar k d) := by
    simpa [hk] using first_defaults k [] t d rfl
  simp only [step,List.lookup,beq_eq_false_iff_ne.mpr hk,beq_self_eq_true,
    Option.getD_none,Option.getD_some]
  simp [first_key,missing]
  rfl

abbrev Hash := Value → Nat

structure Saved where
  version : Option Value := none
  state : Option Nat := none
  snapshot : Option Value := none
  parameters : Option Args := none

/-- All three generators use ordinary name/value calls. The parameters
field is a setfield log, with last assignment winning on duplicate names. -/
def save (hash : Hash) (library : Bool) (a : Args) : Saved :=
  if library then {parameters := some a}
  else ⟨some (scalar 3),some (hash (pairs a)),some (pairs a),some a⟩

def expire (s : Saved) := {s with state := none}

def sameState (hash : Hash) (s : Saved) (a : Args) : Bool :=
  s.version.any (fun v => equalN v (scalar 3)) &&
  s.state == some (hash (pairs a)) &&
  s.snapshot.any (fun v => sameValues v (pairs a))

def matchesField (old : Args) (kv : String × Value) : Bool :=
  (old.reverse.lookup kv.1).any (fun v => className v == className kv.2 && equalN v kv.2)

def sameExact (hash : Hash) (s : Saved) (a : Args) : Bool :=
  sameState hash s a && s.parameters.any fun old =>
    (old.map Prod.fst).eraseDups.length == a.length && a.all (matchesField old)

theorem hit_iff (hash : Hash) (s : Saved) (a : Args) :
    sameState hash s a = true ↔
      (∃ v, s.version = some v ∧ canonical false v = .array "numeric" [1,1] [.finite 3]) ∧
      s.state = some (hash (pairs a)) ∧
      ∃ v, s.snapshot = some v ∧ canonical true v = canonical true (pairs a) := by
  simp [sameState,Option.any_eq_true,equalN,sameValues,scalar,canonical,shape,realIfZero,and_assoc]

theorem exact_iff (hash : Hash) (s : Saved) (a : Args) :
    sameExact hash s a = true ↔ sameState hash s a = true ∧
      ∃ old, s.parameters = some old ∧ (old.map Prod.fst).eraseDups.length = a.length ∧
        ∀ kv ∈ a, ∃ v, old.reverse.lookup kv.1 = some v ∧ className v = className kv.2 ∧
          canonical false v = canonical false kv.2 := by
  simp [sameExact,matchesField,Option.any_eq_true,equalN]

theorem collision_miss (hash : Hash) (s : Saved) (a : Args)
    (changed : ∀ v, s.snapshot = some v → canonical true v ≠ canonical true (pairs a)) :
    sameState hash s a = false ∧ sameExact hash s a = false := by
  have h : sameState hash s a = false := by
    rw [← Bool.not_eq_true,hit_iff]
    exact fun h => let ⟨v,hv,e⟩ := h.2.2; changed v hv e
  simp [sameExact,h]

theorem cache_writes (hash : Hash) (s : Saved) (a : Args) :
    save hash true a = ⟨none,none,none,some a⟩ ∧
    save hash false a = ⟨some (.array "double" [1,1] [.finite 3]),some (hash (pairs a)),
      some (pairs a),some a⟩ ∧
    expire s = ⟨s.version,none,s.snapshot,s.parameters⟩ ∧
    sameState hash (expire s) a = false ∧ sameState hash (save hash false a) a = true := by
  simp [save,expire,sameState,sameValues,equalN,scalar]

theorem parameter_cell (old now : Value) :
    matchesField [("defaults",old)] ("defaults",now) = true ↔
      className old = className now ∧ canonical false old = canonical false now := by
  simp [matchesField,equalN]

/-- Vary the version field and the contents of the saved defaults cell,
keeping the ordered snapshot exactly as written. -/
def defaultsHit (version prior current : Value) :=
  let a := [("defaults",cellRow [current])]
  let s := save (fun _ => 0) false a
  sameExact (fun _ => 0)
    {s with version := some version, parameters := some [("defaults",cellRow [prior])]} a

theorem defaults_hit_iff (v x y : Value) :
    defaultsHit v x y = true ↔ equalN v (scalar 3) = true ∧ equalN x y = true := by
  simp [defaultsHit,sameExact,sameState,save,sameValues,matchesField,className,equalN,
    cellRow,spine,canonical,List.eraseDups_cons]

theorem exact_supplementary :
    defaultsHit (scalar 3) (text "😀") (row [55357,56832]) = true ∧
    defaultsHit (scalar 3) (text "😀") (scalar 128512) = false ∧
    sameValues (cellRow [text "😀"]) (cellRow [row [55357,56832]]) = false := by
  simp only [← Bool.not_eq_true,defaults_hit_iff]
  decide

theorem exact_complex (r i j : Int) :
    defaultsHit (complexScalar 3 i) (complexScalar r j) (scalar r) = true ↔
      i = 0 ∧ j = 0 := by
  rw [defaults_hit_iff,(complex_numeric 3 i 3).1,(complex_numeric r j r).1]
  simp

end Mask
end Casper.BusLogical
