/-
  bus_constant at m2025a 6989d899ee09873333fdad1b6c182869bcfa027f.
  Source: casper_library/bus_constant_init.m:112-159. Numeric elaboration of
  the vendor Constant parameters is an explicit input boundary; the executable
  circuit uses the existing Constant primitive and actual bus_create runner.
-/
import CasperLean.Blocks.BusConstantParams
import CasperLean.Blocks.BusArith
import CasperLean.Core.IndexedRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Effective numeric parameters after literal and vendor-format elaboration.
`raw` is already in units of `2^(-bp)`. This is data, not a correctness callback.
All widths, including zero, all integer BPs, and all integer codes are represented.
Requested (possibly negative) source widths remain separately in the request. -/
structure BusConstantNumeric where
  width : ℕ
  bp : ℤ
  raw : ℤ
  deriving DecidableEq, Repr

structure BusConstantLane where
  request : BusConstantRequest
  numeric : BusConstantNumeric
  deriving DecidableEq, Repr

def BusConstantKind.text : BusConstantKind → String
  | .unsigned => "Unsigned"
  | .signed => "Signed (2's comp)"
  | .boolean => "Boolean"

def BusConstantLane.ty (l : BusConstantLane) : Ty :=
  { w := l.numeric.width
    arith := if l.request.kind = .signed then .signed else .unsigned
    bp := l.numeric.bp
    bool := l.request.kind = .boolean }

def busConstantDefaultLane : BusConstantLane :=
  ⟨⟨"0", 0, 0, .unsigned⟩, ⟨0, 0, 0⟩⟩

def busConstantLaneAt (ls : List BusConstantLane) (i : ℕ) : BusConstantLane :=
  ls.getD i busConstantDefaultLane

def busConstantCore (l : BusConstantLane) : Prim :=
  .constant l.ty l.numeric.raw l.request.valueText (some l.request.kind.text)

theorem busConstant_core_exact (l : BusConstantLane) :
    busConstantCore l = .constant l.ty l.numeric.raw l.request.valueText (some l.request.kind.text) := rfl

/-- Preserve the source Constant parameter keys, including the one-space signed
spelling, requested width/BP, and explicit sample period. Integers use canonical
Lean rendering; MATLAB num2str lexical correspondence is a frontend boundary. The
callback is the existing primitive semantics, not the public specification. -/
def busConstantPrimitive (l : BusConstantLane) : Prim :=
  .lib "xbsIndex_r4/Constant"
    [("const", l.request.valueText), ("arith_type", l.request.kind.text),
     ("n_bits", toString l.request.nBits), ("bin_pt", toString l.request.binPt),
     ("explicit_period", "on"), ("period", "1")]
    0 1 (fun ins T => runBlockStreams ins T
      (busConstantCore l) [])

/-- Constants occupy slots `0..N-1`; the actual bus_create child is N and dout
is N+1. The order is exactly the source's construction order. -/
def busConstantPrims (ls : List BusConstantLane) : Array Prim :=
  (ls.map busConstantPrimitive).toArray ++ #[bussifyPrim ls.length, .outport 1]

def busConstantDrivers (N : ℕ) : IndexedDrivers := fun i j =>
  if i = N then (if j < N then some (j, 1) else none)
  else if i = N + 1 ∧ j = 0 then some (N, 1) else none

def busConstantName (N i : ℕ) : String :=
  if i < N then s!"constant{i}" else if i = N then "bus_create" else "dout"

def busConstantCircuit (ls : List BusConstantLane) : Netlist ℕ :=
  indexedDrawing (busConstantPrims ls) (busConstantDrivers ls.length)
    (busConstantName ls.length)

def busConstantEmpty : Netlist ℕ := ⟨[], [], fun _ => ""⟩

/-- Complete effective family: zero constants is the source's successful
cleared drawing; every nonempty list draws the real hierarchical circuit. -/
def busConstantDrawing (ls : List BusConstantLane) : Netlist ℕ :=
  if ls.isEmpty then busConstantEmpty else busConstantCircuit ls

/-- Pair source requests with resolved numeric data at the same zero-based lane.
This does not evaluate MATLAB, parse num2str, or claim vendor type normalization. -/
def busConstantResolve (rs : List BusConstantRequest) (numeric : ℕ → BusConstantNumeric) :
    List BusConstantLane := rs.zipIdx.map fun (r, i) => ⟨r, numeric i⟩

/-- Normalized vector entry. Validation failures precede all graph changes. -/
def busConstantFull (p : BusConstantP) (numeric : ℕ → BusConstantNumeric) :
    Except String (Netlist ℕ) :=
  match busConstantPlan p with
  | .empty => .ok busConstantEmpty
  | .dimensionError => .error "conflicting component sizes"
  | .arithError i => .error s!"Invalid types at lane {i}: {p.types.getD (i-1) 0}"
  | .draw rs => .ok (busConstantDrawing (busConstantResolve rs numeric))

/-! The independent public arithmetic and time specification below has no
reference to Prim.evalComb, runBlockStreams, Netlist.run, or bus_create. -/

def busConstantSigned (l : BusConstantLane) : Bool := l.request.kind = .signed

/-- Exact clamped integer, before two's-complement encoding. -/
def busConstantCode (l : BusConstantLane) : ℤ :=
  let low := if busConstantSigned l then -(2 : ℤ)^(l.numeric.width-1) else 0
  let high := if busConstantSigned l then (2 : ℤ)^(l.numeric.width-1)-1
              else (2 : ℤ)^l.numeric.width-1
  max low (min high l.numeric.raw)

def busConstantBits (l : BusConstantLane) : ℕ :=
  (busConstantCode l % (2 : ℤ)^l.numeric.width).toNat

def busConstantValue (l : BusConstantLane) : TV := ⟨l.ty, busConstantBits l⟩

/-- Source lane zero occupies the most significant field; type metadata is
erased by the child reinterpretation. Zero-width fields are retained as fields. -/
def busConstantOutput (ls : List BusConstantLane) : TV :=
  ⟨{ w := (ls.map fun l => l.numeric.width).sum },
    Casper.concat (ls.map fun l => (busConstantBits l, l.numeric.width))⟩

def busConstantSpec (ls : List BusConstantLane) (T : ℕ) : Array (Array (Option TV)) :=
  if ls.isEmpty then #[] else #[Array.replicate (T+1) (some (busConstantOutput ls))]

namespace BusConstant

/- Evaluated MATLAB data. Finite values are exact rationals. Each NaN is
represented by the same atom for isequaln. A class labels a whole array. -/
inductive Class where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32
  | int64 | uint64 | logical | char
  deriving DecidableEq

inductive Component where
  | finite (value : Rat)
  | nan | posInf | negInf
  deriving DecidableEq

/-- MATLAB compares real and imaginary parts by value. A real has an
imaginary component of zero, including inside a typed snapshot. -/
structure Number where
  re : Component
  im : Component
  deriving DecidableEq

def Number.finite (r : Rat) : Number := ⟨.finite r, .finite 0⟩

def Number.complex (r i : Rat) : Number := ⟨.finite r, .finite i⟩

def Number.nan : Number := ⟨.nan, .finite 0⟩

def Number.posInf : Number := ⟨.posInf, .finite 0⟩

def Number.negInf : Number := ⟨.negInf, .finite 0⟩

theorem Number.finite.injEq (r s : Rat) : (Number.finite r = Number.finite s) = (r = s) := by
  simp [Number.finite]

def integer (z : ℤ) : Number := .finite (z : Rat)

inductive Value where
  | array (cls : Class) (dims : List Nat) (data : List Number)
  | cell (dims : List Nat) (items : List Value)

def scalar (cls : Class) (x : Number) : Value := .array cls [1,1] [x]

def row (cls : Class) (xs : List Number) : Value := .array cls [1,xs.length] xs

def column (cls : Class) (xs : List Number) : Value := .array cls [xs.length,1] xs

def double (z : ℤ) := scalar .double (integer z)

def logical (b : Bool) := scalar .logical (integer (if b then 1 else 0))

def utf16 (c : Char) : List Nat :=
  if c.toNat < 65536 then [c.toNat]
  else [55296 + (c.toNat - 65536) / 1024, 56320 + (c.toNat - 65536) % 1024]

def chars (s : String) := row .char ((s.toList.flatMap utf16).map fun u : Nat => integer u)

def cells (xs : List Value) := Value.cell [1,xs.length] xs

def Value.outer : Value → Option Class
  | .array c _ _ => some c
  | .cell .. => none

/-- Erase array classes recursively for MATLAB isequaln. Shape and position
remain visible even inside an arbitrarily nested parameter cell. -/
def Value.loose : Value → Value
  | .array _ ds xs => .array .double ds xs
  | .cell ds xs => .cell ds (xs.map Value.loose)

def equalN (a b : Value) : Prop := a.loose = b.loose

def Value.hasNaN : Value → Bool
  | .array _ _ xs => xs.any fun n => n.re == .nan || n.im == .nan
  | .cell _ xs => (xs.map Value.hasNaN).any id

/-- Once loose equality holds, the two operands have NaNs in the same positions. -/
def equal (a b : Value) : Prop := equalN a b ∧ b.hasNaN = false

def parameterEqual (a b : Value) : Prop := a.outer = b.outer ∧ equalN a b

/-- same_values keeps every class at every depth, including numeric leaves. -/
def typed (a b : Value) : Prop := a = b

theorem complex_identity (r i : Rat) :
    Number.complex r i = ⟨.finite r,.finite i⟩ ∧ Number.finite r = ⟨.finite r,.finite 0⟩ :=
  ⟨rfl,rfl⟩

theorem complex_equality (c d : Class) (r i : Rat) :
    (equal (scalar c (.complex r i)) (scalar d (.finite r)) ↔ i = 0) ∧
    (equalN (scalar c (.complex r i)) (scalar d (.finite r)) ↔ i = 0) ∧
    (typed (cells [cells [scalar c (.complex r i)]]) (cells [cells [scalar d (.finite r)]]) ↔
      c = d ∧ i = 0) := by
  simp [equal, equalN, typed, scalar, cells, Value.loose, Value.hasNaN, Number.complex, Number.finite]

theorem complex_zero_one (r : Rat) :
    let v := scalar .double (.finite r)
    let z := scalar .double (.complex r 0)
    let w := scalar .double (.complex r 1)
    equal z v ∧ equalN z v ∧ ¬equal w v ∧ ¬equalN w v := by
  have hz := complex_equality .double .double r 0
  have hw := complex_equality .double .double r 1
  exact ⟨hz.1.mpr rfl,hz.2.1.mpr rfl,fun h => one_ne_zero (hw.1.mp h),
    fun h => one_ne_zero (hw.2.1.mp h)⟩

theorem complex_parts (r i : Component) (c d : Class) :
    equal (scalar c ⟨r,i⟩) (scalar d ⟨r,i⟩) ↔ r ≠ .nan ∧ i ≠ .nan := by
  simp [equal, equalN, scalar, Value.loose, Value.hasNaN]

theorem nested_nan (r : Component) :
    let v := cells [cells [scalar .double ⟨r,.nan⟩]]
    equalN v v ∧ ¬equal v v := by
  simp [cells, scalar, equalN, equal, Value.hasNaN]

theorem utf16_scalar (c : Char) :
    utf16 c = if c.toNat < 0x10000 then [c.toNat] else
      [0xD800 + (c.toNat - 0x10000) / 1024, 0xDC00 + (c.toNat - 0x10000) % 1024] := by
  unfold utf16
  split <;> simp

theorem scalar_range (c : Char) :
    c.toNat < 55296 ∨ 57343 < c.toNat ∧ c.toNat < 1114112 := c.valid

theorem surrogate_pair (c : Char) (h : 65536 ≤ c.toNat) :
    ∃ hi lo, utf16 c = [hi,lo] ∧ 55296 ≤ hi ∧ hi < 56320 ∧
      56320 ≤ lo ∧ lo < 57344 ∧ 65536 + (hi - 55296) * 1024 + (lo - 56320) = c.toNat := by
  have hc := scalar_range c
  rw [utf16, ite_eq_right (by omega)]
  exact ⟨_,_,rfl,by omega,by omega,by omega,by omega,by omega⟩

theorem code_units (s : String) :
    let us := s.toList.flatMap utf16
    chars s = .array .char [1,us.length] (us.map fun u : Nat => .finite ((u : ℤ) : Rat)) := by
  simp [chars, row, integer]

theorem char_scalar (c : Char) (z : ℤ) :
    equalN (chars (String.singleton c)) (double z) ↔ c.toNat < 65536 ∧ (c.toNat : ℤ) = z := by
  by_cases h : c.toNat < 65536 <;>
    simp [chars, row, utf16, h, equalN, double, scalar, Value.loose, integer, Number.finite.injEq]
  norm_cast

theorem utf16_prefix (c d : Char) (xs ys : List Nat) :
    utf16 c ++ xs = utf16 d ++ ys → c = d ∧ xs = ys := by
  have hc := scalar_range c
  have hd := scalar_range d
  unfold utf16
  split_ifs <;> simp only [List.cons_append, List.nil_append, List.cons.injEq] <;> intro h
  · exact ⟨Char.toNat_inj.mp h.1,h.2⟩
  · omega
  · omega
  · exact ⟨Char.toNat_inj.mp (by omega),h.2.2⟩

theorem utf16_injective (xs ys : List Char) :
    xs.flatMap utf16 = ys.flatMap utf16 → xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons y ys => simp only [List.flatMap_nil,List.flatMap_cons,utf16]; split <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => simp only [List.flatMap_nil,List.flatMap_cons,utf16]; split <;> simp
    | cons y ys =>
      simp only [List.flatMap_cons]
      intro h
      obtain ⟨rfl,ht⟩ := utf16_prefix x y _ _ h
      rw [ih ys ht]

theorem chars_injective (s t : String) : chars s = chars t ↔ s = t := by
  constructor
  · intro h
    have inj : Function.Injective (fun u : Nat => integer u) := by
      intro x y hxy
      simpa only [integer, Number.finite.injEq, Rat.intCast_inj, Int.ofNat_inj] using hxy
    exact String.toList_inj.mp (utf16_injective _ _
      (List.map_injective_iff.mpr inj (Value.array.inj h).2.2))
  · rintro rfl; rfl

theorem char_injective (c d : Char) :
    equalN (chars (String.singleton c)) (chars (String.singleton d)) ↔ c = d := by
  rw [← show String.singleton c = String.singleton d ↔ c = d by
    rw [← String.toList_inj]; simp, ← chars_injective]
  simp [equalN, chars, row, Value.loose]

theorem emoji :
    let v := chars "😀"
    let pair := Value.array .double [1,2] [integer 55357,integer 56832]
    v = .array .char [1,2] [integer 55357,integer 56832] ∧ equal v pair ∧ equalN v pair ∧
    ¬equalN v (double 128512) ∧ ¬equal v (double 128512) ∧
    ¬typed (cells [v]) (cells [pair]) := by
  have he : chars "😀" = .array .char [1,2] [integer 55357,integer 56832] := rfl
  simp [he, equal, equalN, double, scalar, cells, Value.loose, Value.hasNaN, typed, integer, Number.finite]

theorem logical_scalar (b : Bool) (c : Char) :
    equalN (logical b) (chars (String.singleton c)) ↔ c.toNat = if b then 1 else 0 := by
  unfold equalN
  rw [eq_comm]
  unfold logical
  rw [show (scalar .logical (integer (if b then 1 else 0))).loose = (double (if b then 1 else 0)).loose from
    by simp [double, scalar, Value.loose]]
  rw [← equalN, char_scalar]
  cases b <;> simp <;> omega

theorem singleton (c : Class) (x : Number) :
    row c [x] = scalar c x ∧ column c [x] = scalar c x ∧
    cells [scalar c x] = .cell [1,1] [.array c [1,1] [x]] := ⟨rfl,rfl,rfl⟩

theorem strict_array (c d : Class) (s t : List Nat) (x y : List Number) :
    typed (.array c s x) (.array d t y) ↔ c = d ∧ s = t ∧ x = y := by simp [typed]

theorem strict_cell (s t : List Nat) (x y : List Value) :
    typed (.cell s x) (.cell t y) ↔ s = t ∧ x = y := by simp [typed]

theorem loose_cell (s t : List Nat) (x y : List Value) :
    parameterEqual (.cell s x) (.cell t y) ↔
      s = t ∧ x.map Value.loose = y.map Value.loose := by
  simp [parameterEqual, equalN, Value.loose, Value.outer]

theorem loose_array (c d : Class) (s t : List Nat) (x y : List Number) :
    equalN (.array c s x) (.array d t y) ↔ s = t ∧ x = y := by
  simp [equalN, Value.loose]

theorem nested_classes (c d : Class) (h : c ≠ d) (x : Number) :
    parameterEqual (cells [cells [scalar c x]]) (cells [cells [scalar d x]]) ∧
    ¬ typed (cells [cells [scalar c x]]) (cells [cells [scalar d x]]) ∧
    ¬ parameterEqual (scalar c x) (scalar d x) := by
  simp [cells, scalar, parameterEqual, Value.outer, equalN, Value.loose, typed, h]

abbrev Pairs := List (String × Value)

def ordered (ps : Pairs) := cells (ps.flatMap fun (k,v) => [chars k,v])

/-- A last-write-wins parameters struct. Its field count counts unique names. -/
def parameters (ps : Pairs) : Pairs :=
  ps.reverse

structure Saved where
  version : Option Value
  state : Option Nat
  snapshot : Option Value
  fields : Option Pairs
  persistent : Bool

abbrev Hash := Value → Nat

def save (hash : Hash) (library : Bool) (ps : Pairs) : Saved :=
  let key := ordered ps
  if library then ⟨none, none, none, some (parameters ps), true⟩
  else ⟨some (double 3), some (hash key), some key, some (parameters ps), true⟩

/-- Version uses isequal against the finite scalar 3. There is no NaN
on the right. Malformed or missing fields give a miss. -/
def sameState (hash : Hash) (old : Saved) (ps : Pairs) : Prop :=
  (∃ v, old.version = some v ∧ equal v (double 3)) ∧
  old.state = some (hash (ordered ps)) ∧
  ∃ s, old.snapshot = some s ∧ typed s (ordered ps)

/-- Additional same_state_exact check. The two actual callbacks use sameState. -/
def sameStateExact (hash : Hash) (old : Saved) (ps : Pairs) : Prop :=
  sameState hash old ps ∧ ∃ fs, old.fields = some fs ∧
    (fs.map Prod.fst).eraseDups.length = ps.length ∧
    ∀ p ∈ ps, ∃ v, fs.lookup p.1 = some v ∧ parameterEqual v p.2

theorem version_three (c : Class) (ds : List Nat) (xs : List Number) :
    equalN (.array c ds xs) (double 3) ↔ ds = [1,1] ∧ xs = [.finite 3] := by
  rw [double, scalar, loose_array]; rfl

theorem version_finite : (double 3).hasNaN = false := by
  simp [double, scalar, integer, Number.finite, Value.hasNaN]

theorem same_state_iff (hash : Hash) (old : Saved) (ps : Pairs) :
    sameState hash old ps ↔
      (∃ v, old.version = some v ∧ v.loose = .array .double [1,1] [.finite 3]) ∧
      old.state = some (hash (ordered ps)) ∧ old.snapshot = some (ordered ps) := by
  change ((_ ∧ _ ∧ ∃ s, old.snapshot = some s ∧ s = ordered ps) ↔ _)
  simp only [exists_eq_right, equal, version_finite, and_true]
  simp only [equalN, double, scalar, Value.loose, integer]
  rfl

theorem exact_iff (hash : Hash) (old : Saved) (ps : Pairs) :
    sameStateExact hash old ps ↔ sameState hash old ps ∧ ∃ fs, old.fields = some fs ∧
      (fs.map Prod.fst).eraseDups.length = ps.length ∧
      ∀ p ∈ ps, ∃ v, fs.lookup p.1 = some v ∧ v.outer = p.2.outer ∧
        v.loose = p.2.loose := Iff.rfl

theorem saved_fields (hash : Hash) (ps : Pairs) :
    save hash false ps = ⟨some (.array .double [1,1] [.finite 3]), some (hash (ordered ps)),
      some (ordered ps), some ps.reverse, true⟩ ∧
    save hash true ps = ⟨none, none, none, some ps.reverse, true⟩ := by
  simp [save, parameters, double, scalar, integer]

theorem saved_hit (hash : Hash) (ps : Pairs) : sameState hash (save hash false ps) ps :=
  ⟨⟨_,rfl,rfl,version_finite⟩,rfl,_,rfl,rfl⟩

theorem collision_rejected (hash : Hash) (old : Saved) (ps : Pairs)
    (diff : old.snapshot ≠ some (ordered ps)) : ¬sameState hash old ps :=
  fun hit => diff ((same_state_iff hash old ps).mp hit).2.2

theorem library_miss (hash : Hash) (ps qs : Pairs) : ¬sameState hash (save hash true ps) qs := by
  simp [same_state_iff, save]

/-- MATLAB provides the final spelling of mat2str. The class and precision
arguments here are observable, including the exact promotion of a single. -/
abbrev Printer := Class → Number → Option Nat → String

def word (x : Number) : Nat :=
  match x.re with
  | .finite r => (r.num % 18446744073709551616).toNat
  | _ => 0

def limbs (bits : Nat) : Nat × Nat := (bits / 4294967296, bits % 4294967296)

def wordText (bits : Nat) : String :=
  let (high, low) := limbs bits
  s!"bitor(bitshift(uint64({high}),32),uint64({low}))"

def literal (print : Printer) (c : Class) (x : Number) : String :=
  match c with
  | .double => print .double x (some 17)
  | .single => print .double x (some 17)
  | .uint64 => wordText (word x)
  | .int64 => "typecast(" ++ wordText (word x) ++ ",'int64')"
  | _ => print c x none

theorem precision (print : Printer) (x : Number) :
    literal print .double x = print .double x (some 17) ∧
    literal print .single x = print .double x (some 17) ∧
    ∀ c, c ≠ .double → c ≠ .single → c ≠ .int64 → c ≠ .uint64 →
      literal print c x = print c x none := by
  refine ⟨rfl,rfl,?_⟩
  intro c
  cases c <;> simp [literal]

theorem limb_round_trip (z : ℤ) :
    let b := word (integer z)
    (limbs b).1 < 2^32 ∧ (limbs b).2 < 2^32 ∧
      ((limbs b).1 * 2^32 + (limbs b).2 : Nat) = (z % 2^64).toNat := by
  change (z % 18446744073709551616).toNat / 4294967296 < 4294967296 ∧
    (z % 18446744073709551616).toNat % 4294967296 < 4294967296 ∧
    (z % 18446744073709551616).toNat / 4294967296 * 4294967296 +
    (z % 18446744073709551616).toNat % 4294967296 = (z % 18446744073709551616).toNat
  omega

theorem integer_literals (print : Printer) (z : ℤ) :
    let b := (z % 2^64).toNat
    let expr := s!"bitor(bitshift(uint64({b / 2^32}),32),uint64({b % 2^32}))"
    literal print .uint64 (integer z) = expr ∧
    literal print .int64 (integer z) = "typecast(" ++ expr ++ ",'int64')" := ⟨rfl,rfl⟩

theorem edge_literals (print : Printer) :
    literal print .uint64 (integer 9007199254740993) =
      "bitor(bitshift(uint64(2097152),32),uint64(1))" ∧
    literal print .int64 (integer (-1)) =
      "typecast(bitor(bitshift(uint64(4294967295),32),uint64(4294967295)),'int64')" :=
  ⟨rfl,rfl⟩

/-- Source shape is retained separately from column-major storage. A row
and column of length one both have MATLAB size [1,1]. -/
inductive Shape where
  | row | column | empty
  | matrix (rows cols : Nat)
  | higher (rows cols depth : Nat)
  | dimensions (dims : List Nat)
  deriving DecidableEq

def Shape.size (n : Nat) : Shape → List Nat
  | .row => [1,n]
  | .column => [n,1]
  | .empty => [0,0]
  | .matrix r c => [r+2,c+2]
  | .higher r c k => [r,c,k+2]
  | .dimensions ds => ds

structure Field where
  cls : Class
  shape : Shape
  data : List Number

def Field.dims (f : Field) := f.shape.size f.data.length

def Field.value (f : Field) := Value.array f.cls f.dims f.data

def Field.vector (f : Field) :=
  decide (f.dims = [1,f.data.length] ∨ f.dims = [f.data.length,1])

def Field.isEmpty (f : Field) := f.dims.contains 0

def emptyField (ds : List Nat) : Field := ⟨.double, .dimensions ds, []⟩

theorem dimensions_exact (ds : List Nat) (n : Nat) :
    Shape.size n (.dimensions ds) = ds := rfl

theorem empty_dimensions (ds : List Nat) (h : 0 ∈ ds) :
    (emptyField ds).isEmpty = true ∧ (emptyField ds).value = .array .double ds [] :=
  ⟨by simpa [Field.isEmpty, emptyField, Field.dims, Shape.size] using h,rfl⟩

def doubles (xs : List ℤ) : Field := ⟨.double,.row,xs.map integer⟩

theorem field_shapes (c : Class) (xs : List Number) (m n k : Nat) :
    (Field.mk c .row xs).value = .array c [1,xs.length] xs ∧
    (Field.mk c .column xs).value = .array c [xs.length,1] xs ∧
    (Field.mk c .empty []).value = .array c [0,0] [] ∧
    (Field.mk c (.matrix m n) xs).value = .array c [m+2,n+2] xs ∧
    (Field.mk c (.higher m n k) xs).value = .array c [m,n,k+2] xs := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem vector_iff (f : Field) :
    f.vector = true ↔ f.dims = [1,f.data.length] ∨ f.dims = [f.data.length,1] := by
  simp [Field.vector]

/-- A defaults entry contains another name/value list. Only names are
searched, and the first defaults entry is followed on a direct miss. -/
inductive Args where
  | nil
  | bind (key : String) (v : Field) (tail : Args)
  | defaults (inner tail : Args)

def Args.entries : Args → Pairs
  | .nil => []
  | .bind k v t => (k,v.value) :: t.entries
  | .defaults d t => ("defaults", ordered d.entries) :: t.entries

theorem defaults_entries (d t : Args) :
    let items := d.entries.flatMap fun (k,v) => [chars k,v]
    (Args.defaults d t).entries = ("defaults", .cell [1,items.length] items) :: t.entries := rfl

def direct (name : String) : Args → Option Field
  | .nil => none
  | .bind k v t => if name = k then some v else direct name t
  | .defaults _ t => direct name t

def nanField : Field := ⟨.double,.row,[.nan]⟩

def getVar (name : String) : Args → Field
  | .nil => nanField
  | .bind k v t => if name = k then v else getVar name t
  | .defaults d t => (direct name t).getD (getVar name d)

theorem lookup_first (k : String) (v : Field) (t : Args) :
    getVar k (.bind k v t) = v := by simp [getVar]

theorem lookup_skip (name k : String) (v : Field) (t : Args) (h : name ≠ k) :
    getVar name (.bind k v t) = getVar name t := by simp [getVar, h]

theorem lookup_defaults (name : String) (d t : Args) :
    getVar name (.defaults d t) =
      match direct name t with
      | some v => v
      | none => getVar name d := by
  rw [getVar]
  cases direct name t <;> rfl

theorem lookup_depth (name : String) (d : Args) (n : Nat) :
    getVar name (Nat.rec d (fun _ a => Args.defaults a .nil) n) = getVar name d := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem lookup_shadow (name : String) (x y : Field) (t : Args) :
    getVar name (.defaults (.bind name x .nil) (.defaults (.bind name y .nil) .nil)) = x ∧
    getVar name (.defaults t (.bind name y (.bind name x .nil))) = y ∧
    getVar name .nil = ⟨.double,.row,[.nan]⟩ := by
  simp [getVar, direct, nanField]

structure Mask where
  values : Field
  nBits : Field
  binPts : Field
  types : Field

def callback (m : Mask) : Args :=
  .bind "values" m.values (.bind "n_bits" m.nBits (.bind "bin_pts" m.binPts
    (.bind "types" m.types .nil)))

def library : Mask := ⟨⟨.double,.empty,[]⟩,doubles [8],doubles [7],doubles [1]⟩

def fallback : Mask :=
  ⟨doubles [1,1,1],doubles [8,8,1],doubles [7,0,0],doubles [1,0,2]⟩

def defaults := Args.bind "drawing_revision" (doubles [3]) (callback fallback)

def resolve (args : Args) : Mask :=
  let scope := Args.defaults defaults args
  ⟨getVar "values" scope, getVar "n_bits" scope, getVar "bin_pts" scope, getVar "types" scope⟩

theorem resolve_fields (a : Args) :
    resolve a = ⟨(direct "values" a).getD (doubles [1,1,1]),
      (direct "n_bits" a).getD (doubles [8,8,1]), (direct "bin_pts" a).getD (doubles [7,0,0]),
      (direct "types" a).getD (doubles [1,0,2])⟩ := rfl

theorem partial_overrides (w b t : Field) :
    resolve (.bind "n_bits" w .nil) = ⟨doubles [1,1,1],w,doubles [7,0,0],doubles [1,0,2]⟩ ∧
    resolve (.bind "bin_pts" b .nil) = ⟨doubles [1,1,1],doubles [8,8,1],b,doubles [1,0,2]⟩ ∧
    resolve (.bind "types" t .nil) = ⟨doubles [1,1,1],doubles [8,8,1],doubles [7,0,0],t⟩ ∧
    resolve (.bind "types" t (.bind "n_bits" w (.bind "bin_pts" b .nil))) =
      ⟨doubles [1,1,1],w,b,t⟩ := ⟨rfl,rfl,rfl,rfl⟩

/-- Nonintegral or nonfinite tags miss every legal member. Width and
binary-point descriptors have an integer source domain. -/
def realDescriptor : Component → ℤ
  | .finite x => if x.den = 1 then x.num else -1
  | _ => -1

def descriptor (x : Number) : ℤ :=
  if x.im = .finite 0 then realDescriptor x.re else -1

def literals (print : Printer) (v : Field) := v.data.map (literal print v.cls)

def keyPairs (print : Printer) (args : Args) : Pairs :=
  let v := (resolve args).values
  [("defaults", ordered defaults.entries),
   ("constant_literals", .cell v.dims ((literals print v).map chars))] ++ args.entries

theorem nested_defaults (print : Printer) (w b t : Field) (tail : Args) :
    let inner := Args.bind "n_bits" w (.bind "bin_pts" b .nil)
    let args := Args.defaults (.defaults inner (.bind "types" t .nil)) tail
    keyPairs print args =
      ("defaults", ordered defaults.entries) ::
      ("constant_literals", .cell (resolve args).values.dims
        ((literals print (resolve args).values).map chars)) ::
      ("defaults", .cell [1,4] [chars "defaults",
        .cell [1,4] [chars "n_bits", w.value, chars "bin_pts", b.value],
        chars "types", t.value]) :: tail.entries := rfl

def childPairs (n : Nat) : Pairs :=
  [("defaults", ordered [("inputNum",double 2)]), ("inputNum", double n)]

def vectors (m : Mask) : Bool :=
  m.values.vector && m.nBits.vector && m.binPts.vector && m.types.vector

def normalized (print : Printer) (m : Mask) : BusConstantP :=
  ⟨literals print m.values, m.nBits.data.map descriptor, m.binPts.data.map descriptor,
    m.types.data.map descriptor⟩

theorem source_defaults :
    ordered defaults.entries = .cell [1,10]
      [chars "drawing_revision", .array .double [1,1] [.finite 3],
       chars "values", .array .double [1,3] [.finite 1,.finite 1,.finite 1],
       chars "n_bits", .array .double [1,3] [.finite 8,.finite 8,.finite 1],
       chars "bin_pts", .array .double [1,3] [.finite 7,.finite 0,.finite 0],
       chars "types", .array .double [1,3] [.finite 1,.finite 0,.finite 2]] ∧
    resolve .nil = fallback ∧
    library = ⟨⟨.double,.empty,[]⟩,⟨.double,.row,[.finite 8]⟩,⟨.double,.row,[.finite 7]⟩,
      ⟨.double,.row,[.finite 1]⟩⟩ := ⟨rfl,rfl,rfl⟩

theorem callback_order (m : Mask) :
    (callback m).entries =
      [("values",m.values.value), ("n_bits",m.nBits.value),
       ("bin_pts",m.binPts.value), ("types",m.types.value)] ∧
    resolve (callback m) = m := ⟨rfl,rfl⟩

theorem key_order (print : Printer) (m : Mask) :
    ordered (keyPairs print (callback m)) = .cell [1,12]
      [chars "defaults", ordered defaults.entries,
       chars "constant_literals", .cell m.values.dims
        (m.values.data.map (chars ∘ literal print m.values.cls)),
       chars "values", m.values.value, chars "n_bits", m.nBits.value,
       chars "bin_pts", m.binPts.value, chars "types", m.types.value] := by
  rw [← List.map_map (f := literal print m.values.cls) (g := chars)]
  rfl

theorem key_all_args (print : Printer) (args : Args) :
    keyPairs print args =
      ("defaults", ordered defaults.entries) ::
      ("constant_literals", .cell (resolve args).values.dims
        ((literals print (resolve args).values).map chars)) :: args.entries := rfl

theorem key_identity (print : Printer) (m n : Mask) :
    ordered (keyPairs print (callback m)) = ordered (keyPairs print (callback n)) ↔
      (literals print m.values).map chars = (literals print n.values).map chars ∧
      m.values.value = n.values.value ∧ m.nBits.value = n.nBits.value ∧
      m.binPts.value = n.binPts.value ∧ m.types.value = n.types.value := by
  rw [key_order, key_order]
  simp only [Value.cell.injEq, List.cons.injEq, true_and, and_true, literals,
    List.map_map, Function.comp_def, Field.value, Value.array.injEq]
  tauto

theorem child_callback (n : Nat) :
    ordered (childPairs n) = .cell [1,4]
      [chars "defaults", .cell [1,2] [chars "inputNum",.array .double [1,1] [.finite 2]],
       chars "inputNum", .array .double [1,1] [.finite ((n : ℤ) : Rat)]] := rfl

theorem descriptor_integer (z : ℤ) : descriptor (integer z) = z := rfl

theorem descriptor_valid (x : Number) :
    (descriptor x = 0 ∨ descriptor x = 1 ∨ descriptor x = 2) ↔
      x = integer 0 ∨ x = integer 1 ∨ x = integer 2 := by
  rcases x with ⟨r,i⟩
  by_cases hi : i = .finite 0
  · subst i
    simp only [descriptor, ↓reduceIte, integer, Number.finite, Number.mk.injEq, and_true]
    cases r with
    | finite r =>
      by_cases h : r.den = 1
      · have he : r = (r.num : Rat) := by
          apply Rat.ext
          · rfl
          · exact h
        rw [he]
        change (r.num = 0 ∨ r.num = 1 ∨ r.num = 2) ↔ _
        simp only [Component.finite.injEq, Rat.intCast_inj]
      · have hn : ∀ z : ℤ, r ≠ ↑z := fun z e => h (by rw [e]; rfl)
        simp [realDescriptor, h]
        exact ⟨hn 0,hn 1,hn 2⟩
    | _ => simp [realDescriptor]
  · simp [descriptor, hi, integer, Number.finite]

theorem normalized_fields (print : Printer) (m : Mask) :
    normalized print (resolve (callback m)) =
      ⟨m.values.data.map (literal print m.values.cls), m.nBits.data.map descriptor,
       m.binPts.data.map descriptor, m.types.data.map descriptor⟩ := rfl

theorem vector_guard (m : Mask) :
    vectors m = true ↔
      ((m.values.dims = [1,m.values.data.length] ∨ m.values.dims = [m.values.data.length,1]) ∧
       (m.nBits.dims = [1,m.nBits.data.length] ∨ m.nBits.dims = [m.nBits.data.length,1]) ∧
       (m.binPts.dims = [1,m.binPts.data.length] ∨ m.binPts.dims = [m.binPts.data.length,1]) ∧
       (m.types.dims = [1,m.types.data.length] ∨ m.types.dims = [m.types.data.length,1])) := by
  simp [vectors, vector_iff, and_assoc]

theorem normalized_defaults (print : Printer) (one : print .double (integer 1) (some 17) = "1") :
    normalized print (resolve (callback library)) = busConstantLibraryDefaults ∧
    normalized print (resolve .nil) = busConstantInitializerDefaults := by
  refine ⟨rfl,?_⟩
  change BusConstantP.mk [print .double (integer 1) (some 17), print .double (integer 1) (some 17),
    print .double (integer 1) (some 17)] [8,8,1] [7,0,0] [1,0,2] = _
  rw [one]; rfl

theorem typed_hit_iff (hash : Hash) (print : Printer) (m n : Mask) :
    sameState hash (save hash false (keyPairs print (callback m))) (keyPairs print (callback n)) ↔
      (literals print m.values).map chars = (literals print n.values).map chars ∧
      m.values.value = n.values.value ∧ m.nBits.value = n.nBits.value ∧
      m.binPts.value = n.binPts.value ∧ m.types.value = n.types.value := by
  rw [← key_identity, same_state_iff]
  constructor
  · intro h
    exact Option.some.inj h.2.2
  · intro h
    exact ⟨⟨_,rfl,by simp [double,scalar,integer,Value.loose]⟩,
      congrArg some (congrArg hash h), congrArg some h⟩

def emptyArgs (ds : List Nat) := callback {library with values := emptyField ds}

theorem empty_cache (hash : Hash) (print : Printer) (ds es : List Nat) :
    sameState hash (save hash false (keyPairs print (emptyArgs ds))) (keyPairs print (emptyArgs es)) ↔
      ds = es := by
  unfold emptyArgs
  rw [typed_hit_iff]
  simp [emptyField, Field.value, Field.dims, Shape.size, literals]

theorem empty_shapes (hash : Hash) (print : Printer) :
    (emptyField [0,2]).isEmpty = true ∧ (emptyField [2,0]).isEmpty = true ∧
    (emptyField [0,0]).isEmpty = true ∧ (emptyField [1,0]).isEmpty = true ∧
    (emptyField [0,1]).isEmpty = true ∧ (emptyField [2,3,0,4]).isEmpty = true ∧
    ¬sameState hash (save hash false (keyPairs print (emptyArgs [0,2])))
      (keyPairs print (emptyArgs [2,0])) ∧
    ¬sameState hash (save hash false (keyPairs print (emptyArgs [0,0])))
      (keyPairs print (emptyArgs [0,2])) ∧
    ¬sameState hash (save hash false (keyPairs print (emptyArgs [0,0])))
      (keyPairs print (emptyArgs [2,0])) := by
  simp only [empty_cache]
  decide

theorem control_version (hash : Hash) (ps : Pairs) (c : Char) :
    sameState hash { save hash false ps with version := some (chars (String.singleton c)) } ps ↔
      c.toNat = 3 := by
  constructor
  · rintro ⟨⟨v,hv,he⟩,_⟩
    have hv' : chars (String.singleton c) = v := Option.some.inj hv
    rw [← hv', equal, char_scalar] at he
    omega
  · intro h
    exact ⟨⟨_,rfl,(char_scalar c 3).mpr (by omega),version_finite⟩, rfl, _, rfl, rfl⟩

theorem complex_version (hash : Hash) (ps : Pairs) (i : Rat) :
    sameState hash { save hash false ps with version := some (scalar .double (.complex 3 i)) } ps ↔
      i = 0 := by
  constructor
  · rintro ⟨⟨v,hv,he⟩,_⟩
    have hv' : scalar .double (.complex 3 i) = v := Option.some.inj hv
    subst v
    exact (complex_equality .double .double 3 i).1.mp he
  · intro hi
    exact ⟨⟨_,rfl,(complex_equality .double .double 3 i).1.mpr hi⟩,rfl,_,rfl,rfl⟩

theorem get_override (k : String) (x : Field) (t : Args) :
    direct k (.bind k x t) = some x ∧
    direct k (.defaults .nil t) = direct k t ∧ direct k .nil = none := by
  simp [direct]

theorem get_other (name k : String) (x : Field) (t d : Args) (h : name ≠ k) :
    direct name (.bind k x t) = direct name t ∧ direct name (.defaults d t) = direct name t :=
  ⟨by simp [direct,h],rfl⟩

end BusConstant

/-- Independent equations for the elaborated wrapper and the exact circuit
passed to the runner, including all callbacks and output port numbers. -/
theorem busConstant_constant_exact (l : BusConstantLane) :
    busConstantPrimitive l = .lib "xbsIndex_r4/Constant"
      [("const",l.request.valueText), ("arith_type",l.request.kind.text),
       ("n_bits",toString l.request.nBits), ("bin_pt",toString l.request.binPt),
       ("explicit_period","on"), ("period","1")] 0 1
      (fun ins T => runBlockStreams ins T
        (.constant l.ty l.numeric.raw l.request.valueText (some l.request.kind.text)) []) := rfl

theorem busConstant_types_exact (l : BusConstantLane) :
    l.ty = ⟨l.numeric.width, if l.request.kind = .signed then .signed else .unsigned,
      l.numeric.bp, decide (l.request.kind = .boolean)⟩ ∧
    BusConstantKind.unsigned.text = "Unsigned" ∧
    BusConstantKind.signed.text = "Signed (2's comp)" ∧
    BusConstantKind.boolean.text = "Boolean" := ⟨rfl,rfl,rfl,rfl⟩

theorem busConstant_graph_exact (ls : List BusConstantLane) :
    busConstantPrims ls = (ls.map busConstantPrimitive).toArray ++
      #[.lib "casper_library_flow_control/bus_create" [("inputNum",toString ls.length)] ls.length 1
        (Netlist.sem 64 (busCreate ls.length)), .outport 1] ∧
    busConstantCircuit ls = indexedDrawing (busConstantPrims ls) (busConstantDrivers ls.length)
      (busConstantName ls.length) ∧
    busConstantDrawing ls = (if ls.isEmpty then ⟨[],[],fun _ => ""⟩ else busConstantCircuit ls) :=
  ⟨rfl,rfl,rfl⟩

theorem busConstant_wiring_exact (n i j : Nat) :
    busConstantDrivers n i j = (if i = n then (if j < n then some (j,1) else none)
      else if i = n+1 ∧ j = 0 then some (n,1) else none) ∧
    busConstantName n i = (if i < n then s!"constant{i}" else if i = n then "bus_create" else "dout") :=
  ⟨rfl,rfl⟩

namespace BusConstant

theorem word_text (bits : Nat) :
    wordText bits =
      s!"bitor(bitshift(uint64({bits / 4294967296}),32),uint64({bits % 4294967296}))" := rfl

/-- The default in the archive is a scalar double. Every generated child
receives a natural count through the evaluated inputNum edit. -/
def childUserData : Saved :=
  ⟨none,none,none,some (parameters (childPairs 2)),true⟩

theorem child_first_draw (hash : Hash) (n : Nat) :
    childUserData.fields = some
      [("inputNum",.array .double [1,1] [.finite 2]),
       ("defaults", .cell [1,2] [chars "inputNum", .array .double [1,1] [.finite 2]])] ∧
    ¬sameState hash childUserData (childPairs n) ∧
    sameState hash (save hash false (childPairs n)) (childPairs n) := by
  exact ⟨rfl,by simp [sameState,childUserData],saved_hit _ _⟩

theorem child_count_identity (hash : Hash) (n m : Nat) :
    sameState hash (save hash false (childPairs n)) (childPairs m) ↔ n = m := by
  constructor
  · intro hit
    have h : ordered (childPairs n) = ordered (childPairs m) :=
      Option.some.inj ((same_state_iff hash _ _).mp hit).2.2
    rw [child_callback, child_callback] at h
    simpa only [Value.cell.injEq, Value.array.injEq, List.cons.injEq, Number.finite.injEq,
      Rat.intCast_inj, Int.ofNat_inj, and_true, true_and] using h
  · rintro rfl
    exact saved_hit _ _

theorem literal_change (h : Hash) (p q : Printer) (m : Mask)
    (diff : literals p m.values ≠ literals q m.values) :
    ¬sameState h (save h false (keyPairs p (callback m))) (keyPairs q (callback m)) := by
  apply collision_rejected
  intro he
  have key : ordered (keyPairs p (callback m)) = ordered (keyPairs q (callback m)) := Option.some.inj he
  rw [key_order, key_order] at key
  simp only [Value.cell.injEq, List.cons.injEq, true_and, and_true, ← List.map_map] at key
  exact diff (List.map_injective_iff.mpr (fun a b => (chars_injective a b).mp) key)

end BusConstant
end Casper.Blocks
