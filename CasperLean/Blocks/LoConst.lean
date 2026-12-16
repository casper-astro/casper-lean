import CasperLean.Core.IndexedRunLemmas
import CasperLean.Core.AddSubProofs

/-!
Source-grounded resolved model for casper_library_downconverter/lo_const.
Pinned initializer: m2025a 6989d899ee09873333fdad1b6c182869bcfa027f,
casper_library/lo_const_init.m:27-77. Requested scalar integer metadata and
raw phase text are kept separate from effective vendor Constant descriptors.
No vendor expression evaluator or quantizer is supplied as a correctness oracle.
-/

namespace Casper.LoConst
open Casper.HW Casper.HW.Netlist Casper.Fixed

structure Request where
  nBits : Int
  phase : String
  deriving DecidableEq, Repr

/-- Numeric data after frontend/vendor resolution. The raw integer is in units
of 2^(-ty.bp). All widths, signedness/Boolean combinations and integer BPs/codes
are represented, including effective width zero. -/
structure ConstantData where
  ty : Ty
  raw : Int
  deriving DecidableEq, Repr

structure Resolved where
  sin : ConstantData
  cos : ConstantData
  deriving DecidableEq, Repr

def maskDefault : Request := ⟨0, "0"⟩

def expression (sine : Bool) : String :=
  if sine then "-imag(exp(double(phase)*1j))" else "real(exp(double(phase)*1j))"

/-- Preserve the source annotation on the primitive before evaluation
erases it. -/
def constantChild (sine : Bool) (c : ConstantData) : Prim :=
  .constant c.ty c.raw (expression sine)

theorem constant_child_parameters (c : ConstantData) :
    constantChild true c = .constant c.ty c.raw "-imag(exp(double(phase)*1j))" ∧
    constantChild false c = .constant c.ty c.raw "real(exp(double(phase)*1j))" := ⟨rfl, rfl⟩

/-- These are the literal expressions assigned by set_param; they are not
decimal renderings. Unassigned arith_type/period/rounding keys are not invented.
The callback invokes the existing repository Constant primitive. -/
def constantPrimitive (sine : Bool) (c : ConstantData) : Prim :=
  let child := constantChild sine c
  .lib "xbsIndex_r4/Constant"
    (child.params.take 1 ++ [("n_bits", "double(n_bits)"),
     ("bin_pt", "double(n_bits) - 1"), ("explicit_period", "on"),
     ("Position", if sine then "[145 37 205 63]" else "[145 77 205 103]")])
    0 1 (fun ins T => runBlockStreams ins T child [])

/-- Source construction order, exact node names, ports and wires. -/
def circuit (r : Resolved) : Netlist Nat :=
  { blocks := [(0, constantPrimitive true r.sin), (1, constantPrimitive false r.cos),
               (2, .outport 1), (3, .outport 2)]
    wires := [⟨0, 1, 2, 1⟩, ⟨1, 1, 3, 1⟩]
    name := fun i => match i with
      | 0 => "const1" | 1 => "const" | 2 => "sin" | 3 => "cos" | _ => "" }

def empty : Netlist Nat := ⟨[], [], fun _ => ""⟩

/-- The only resolved initializer branch is equality with zero. Negative
requested widths reach construction; vendor legality remains a boundary. -/
def full (p : Request) (r : Resolved) : Netlist Nat :=
  if p.nBits = 0 then empty else circuit r

/-! Independent specification: no interpreter or primitive evaluation. -/

def isSigned (c : ConstantData) : Bool := c.ty.arith = .signed ∧ ¬c.ty.bool

def lower (c : ConstantData) : Int :=
  if isSigned c then -(2 : Int) ^ (c.ty.w - 1) else 0

def upper (c : ConstantData) : Int :=
  if isSigned c then (2 : Int) ^ (c.ty.w - 1) - 1 else (2 : Int) ^ c.ty.w - 1

def code (c : ConstantData) : Int := max (lower c) (min (upper c) c.raw)

def bits (c : ConstantData) : Nat := (code c % (2 : Int) ^ c.ty.w).toNat

def value (c : ConstantData) : TV := ⟨c.ty, bits c⟩

def stream (c : ConstantData) (T : Nat) : Array (Option TV) :=
  Array.replicate (T + 1) (some (value c))

def spec (p : Request) (r : Resolved) (T : Nat) : Array (Array (Option TV)) :=
  if p.nBits = 0 then #[] else #[stream r.sin T, stream r.cos T]

def sample (outs : Array (Array (Option TV))) (port t : Nat) : Option TV :=
  (outs[port]?.bind (·[t]?)).getD none

/-- A resolved format relation is data equality, not a behavioral premise. It
is optional: execution is specified for every effective descriptor regardless. -/
def AsRequested (p : Request) (r : Resolved) : Prop :=
  (r.sin.ty.w : Int) = p.nBits ∧ (r.cos.ty.w : Int) = p.nBits ∧
    r.sin.ty.bp = p.nBits - 1 ∧ r.cos.ty.bp = p.nBits - 1

theorem configuration_coverage (p : Request) (r : Resolved) :
    (p.nBits = 0 ∧ full p r = empty) ∨
      (p.nBits < 0 ∧ full p r = circuit r) ∨
      (0 < p.nBits ∧ full p r = circuit r) := by
  by_cases h : p.nBits = 0
  · exact Or.inl ⟨h, by simp [full, h]⟩
  · rcases lt_or_gt_of_ne h with hn | hp
    · exact Or.inr (Or.inl ⟨hn, by simp [full, h]⟩)
    · exact Or.inr (Or.inr ⟨hp, by simp [full, h]⟩)

theorem primitive_parameters (sine : Bool) (c : ConstantData) :
    (constantPrimitive sine c).kind = "xbsIndex_r4/Constant" ∧
    (constantPrimitive sine c).params =
      [("const", expression sine), ("n_bits", "double(n_bits)"),
       ("bin_pt", "double(n_bits) - 1"), ("explicit_period", "on"),
       ("Position", if sine then "[145 37 205 63]" else "[145 77 205 103]")] ∧
    (constantPrimitive sine c).arity = 0 ∧
    (constantPrimitive sine c).outPorts = 1 ∧
    (constantPrimitive sine c).stateful = false ∧
    (constantPrimitive sine c).latency = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem source_structure (r : Resolved) :
    (circuit r).blocks =
      [(0, constantPrimitive true r.sin), (1, constantPrimitive false r.cos),
       (2, .outport 1), (3, .outport 2)] ∧
    (circuit r).wires = [⟨0, 1, 2, 1⟩, ⟨1, 1, 3, 1⟩] ∧
    (circuit r).driver 2 1 = some (0, 1) ∧
    (circuit r).driver 3 1 = some (1, 1) := ⟨rfl, rfl, rfl, rfl⟩

/-- Check the complete children including the executable callbacks, without
reusing either the expression selector or the primitive builder on the right. -/
theorem exact_children (r : Resolved) :
    (circuit r).blocks =
      [(0, .lib "xbsIndex_r4/Constant"
        [("const", "-imag(exp(double(phase)*1j))"), ("n_bits", "double(n_bits)"),
         ("bin_pt", "double(n_bits) - 1"), ("explicit_period", "on"),
         ("Position", "[145 37 205 63]")] 0 1 (fun ins T =>
           runBlockStreams ins T (.constant r.sin.ty r.sin.raw "-imag(exp(double(phase)*1j))") [])),
       (1, .lib "xbsIndex_r4/Constant"
        [("const", "real(exp(double(phase)*1j))"), ("n_bits", "double(n_bits)"),
         ("bin_pt", "double(n_bits) - 1"), ("explicit_period", "on"),
         ("Position", "[145 77 205 103]")] 0 1 (fun ins T =>
           runBlockStreams ins T (.constant r.cos.ty r.cos.raw "real(exp(double(phase)*1j))") [])),
       (2, .outport 1), (3, .outport 2)] := rfl

theorem exact_graph (p : Request) (r : Resolved) :
    (full p r).blocks = (if p.nBits = 0 then [] else (circuit r).blocks) ∧
    (full p r).wires = (if p.nBits = 0 then [] else [⟨0, 1, 2, 1⟩, ⟨1, 1, 3, 1⟩]) ∧
    (full p r).name = (if p.nBits = 0 then fun _ => "" else
      fun i => match i with
      | 0 => "const1" | 1 => "const" | 2 => "sin" | 3 => "cos" | _ => "") := by
  by_cases h : p.nBits = 0 <;> simp [full, h, empty, circuit]

theorem circuit_interface (r : Resolved) (i : Nat) (b : Prim)
    (h : (i, b) ∈ (circuit r).blocks) :
    b.stateful = false ∧ b.latency = 0 ∧ (∀ k, b ≠ .inport k) ∧
      (∀ k, b = .outport k → k = 1 ∨ k = 2) := by
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h <;> cases h <;>
    simp [constantPrimitive, Prim.stateful, Prim.latency]

theorem full_interface (p : Request) (r : Resolved) (i : Nat) (b : Prim)
    (h : (i, b) ∈ (full p r).blocks) :
    b.stateful = false ∧ b.latency = 0 ∧ (∀ k, b ≠ .inport k) ∧
      (∀ k, b = .outport k → k = 1 ∨ k = 2) := by
  by_cases hz : p.nBits = 0
  · simp [full, hz, empty] at h
  · exact circuit_interface r i b (by simpa [full, hz] using h)

theorem code_fit (c : ConstantData) :
    code c = fit .saturate (c.ty.arith = .signed ∧ ¬c.ty.bool) c.ty.w c.raw := rfl

theorem constant_value (sine : Bool) (c : ConstantData) :
    (Prim.constant c.ty c.raw (expression sine)).evalComb [] = some (value c) := by
  simp [Prim.evalComb, value, bits, code_fit, toBits]

theorem constant_run (sine : Bool) (c : ConstantData)
    (ins : Array (Array (Option TV))) (T : Nat) :
    runBlockStreams ins T (constantPrimitive sine c) [] = #[stream c T] := by
  simp [constantPrimitive, constantChild, runBlockStreams, Prim.stateful, Prim.latency,
    constant_value, stream, show List.range 1 = [0] from rfl, Array.map_const']

theorem constant_bits_lt (c : ConstantData) : (value c).bits < 2 ^ c.ty.w :=
  toBits_lt _ _

theorem constant_decoded (c : ConstantData) (hw : 0 < c.ty.w) :
    (value c).val = code c := by
  change ofBits (c.ty.arith = .signed ∧ ¬c.ty.bool) c.ty.w
    (toBits c.ty.w (code c)) = code c
  rw [code_fit]
  exact ofBits_toBits_fit .saturate _ _ _ hw

theorem constant_zero_width (c : ConstantData) (hw : c.ty.w = 0) :
    (value c).bits = 0 ∧ (value c).val = 0 := by
  simp [value, bits, hw, TV.val, ofBits]

theorem in_range_exact (c : ConstantData) (hl : lower c ≤ c.raw) (hu : c.raw ≤ upper c) :
    code c = c.raw := by simp [code, min_eq_right hu, max_eq_right hl]

theorem requested_format (p : Request) (r : Resolved) (h : AsRequested p r) :
    ((value r.sin).ty.w : Int) = p.nBits ∧
    ((value r.cos).ty.w : Int) = p.nBits ∧
    (value r.sin).ty.bp = p.nBits - 1 ∧
    (value r.cos).ty.bp = p.nBits - 1 ∧ 0 ≤ p.nBits := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
  rw [← h.1]
  exact Int.natCast_nonneg _

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-! ## Evaluated callback data

The value domain records MATLAB size vectors (in size order) and elements
(in linear order). Numbers are *already evaluated*. A finite component denotes
its exact rational value after class conversion, including large integers. -/

inductive Numeric where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64 | logical
  deriving BEq

def className : Numeric → String
  | .double => "double"
  | .single => "single"
  | .int8 => "int8"
  | .uint8 => "uint8"
  | .int16 => "int16"
  | .uint16 => "uint16"
  | .int32 => "int32"
  | .uint32 => "uint32"
  | .int64 => "int64"
  | .uint64 => "uint64"
  | .logical => "logical"

inductive Component where
  | finite (x : Rat)
  | nan | posInf | negInf
  deriving BEq, ReflBEq, LawfulBEq

structure Number where
  re : Component
  im : Option Component := none

inductive Mat where
  | num (cls : Numeric) (dims : List Nat) (xs : List Number)
  | chars (dims : List Nat) (units : List UInt16)
  | cell (dims : List Nat) (xs : List Mat)

def scalar (cls : Numeric) (x : Rat) : Mat := .num cls [1, 1] [⟨.finite x, none⟩]

def utf16 (s : String) : List UInt16 :=
  s.toList.flatMap fun c =>
    let n := c.toNat
    if n < 65536 then [n.toUInt16]
    else [(0xD800 + (n - 65536) / 1024).toUInt16, (0xDC00 + (n - 65536) % 1024).toUInt16]

def charRow (s : String) : Mat :=
  let u := utf16 s
  .chars (if u.isEmpty then [0, 0] else [1, u.length]) u

def cellRow (xs : List Mat) : Mat := .cell [1, xs.length] xs

def shape : Mat → List Nat
  | .num _ d _ | .cell d _ | .chars d _ => d

def isEmpty (v : Mat) : Bool := (shape v).contains 0

/-- A preorder encoding with explicit cell arities keeps cell boundaries.
Only typed comparison retains the class of each numeric or char leaf. -/
inductive Frame where
  | leaf (cls : String) (dims : List Nat) (xs : List (Component × Component))
  | cell (dims : List Nat) (count : Nat)
  deriving BEq, ReflBEq, LawfulBEq

mutual
def frames (typed : Bool) : Mat → List Frame
  | .num c d xs => [.leaf (if typed then className c else "") d
      (xs.map fun x => (x.re, x.im.getD (.finite 0)))]
  | .chars d u => [.leaf (if typed then "char" else "") d
      (u.map fun x => (.finite x.toNat, .finite 0))]
  | .cell d xs => .cell d xs.length :: frameList typed xs

def frameList (typed : Bool) : List Mat → List Frame
  | [] => []
  | v :: vs => frames typed v ++ frameList typed vs
end

def hasNaN : Frame → Bool
  | .cell _ _ => false
  | .leaf _ _ xs => xs.any fun x => x.1 == .nan || x.2 == .nan

def isequaln (a b : Mat) : Bool := frames false a == frames false b
def isequal (a b : Mat) : Bool := isequaln a b && !(frames false a).any hasNaN
def sameValues (a b : Mat) : Bool := frames true a == frames true b

def missing : Mat := .num .double [1, 1] [⟨.nan, none⟩]

/-- The first matching odd slot selects its following value. The recursive
result travels with that same value, so fallback cannot come from a second
argument list. A missing variable gives NaN. A bad defaults expansion fails. -/
def firstPair (key : String) : List (Mat × Option Mat) → Option (Mat × Option Mat)
  | (k, _) :: v :: rest =>
      if sameValues k (charRow key) then some v else firstPair key rest
  | _ => none

mutual
def getVar (key : String) : Mat → Option Mat
  | .cell _ xs =>
    let pairs := getVars key xs
    match firstPair key pairs with
    | some (v, _) => some v
    | none =>
      match firstPair "defaults" pairs with
      | some (_, nested) => nested
      | none => some missing
  | _ => none

def getVars (key : String) : List Mat → List (Mat × Option Mat)
  | [] => []
  | v :: vs => (v, getVar key v) :: getVars key vs
end

def initializerDefaults : Mat := cellRow [charRow "vmc_parameter_version", scalar .double 1]

def callbackArgs (width phase : Mat) : Mat :=
  cellRow [charRow "defaults", initializerDefaults, charRow "n_bits", width,
           charRow "phase", phase]

theorem mask_and_initializer_defaults :
    maskDefault.nBits = 0 ∧ maskDefault.phase = "0" ∧
    initializerDefaults = .cell [1, 2] [charRow "vmc_parameter_version",
      .num .double [1, 1] [⟨.finite 1, none⟩]] ∧
    getVar "n_bits" initializerDefaults = some missing ∧
    getVar "phase" initializerDefaults = some missing := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem callback_lookup (w p : Mat) :
    callbackArgs w p = .cell [1, 6] [charRow "defaults", initializerDefaults,
      charRow "n_bits", w, charRow "phase", p] ∧
    getVar "n_bits" (callbackArgs w p) = some w ∧
    getVar "phase" (callbackArgs w p) = some p ∧
    getVar "vmc_parameter_version" (callbackArgs w p) = some (scalar .double 1) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem recursive_defaults (xs : Mat) :
    getVar "phase" (cellRow [charRow "defaults", xs, charRow "defaults", initializerDefaults]) =
      getVar "phase" xs ∧
    getVar "phase" (cellRow [charRow "n_bits", charRow "phase", charRow "defaults", xs,
      charRow "phase", scalar .single 2, charRow "phase", scalar .double 3]) =
        some (scalar .single 2) := ⟨rfl, rfl⟩

theorem numeric_classes :
    [Numeric.double, .single, .int8, .uint8, .int16, .uint16, .int32, .uint32,
      .int64, .uint64, .logical].map className =
    ["double", "single", "int8", "uint8", "int16", "uint16", "int32",
      "uint32", "int64", "uint64", "logical"] := rfl

theorem numeric_singletons (c : Numeric) :
    scalar c 1 = .num c [1, 1] [⟨.finite 1, none⟩] ∧
    isequal (scalar c 1) (scalar .logical 1) = true ∧
    sameValues (scalar c 1) (.num c [1, 1] [⟨.finite 1, some (.finite 0)⟩]) = true := by
  cases c <;> exact ⟨rfl, rfl, rfl⟩

theorem utf16_comparison :
    utf16 "A𝄞" = [65, 0xD834, 0xDD1E] ∧ shape (charRow "𝄞") = [1, 2] ∧
    isequal (charRow "𝄞") (.num .uint16 [1, 2]
      [⟨.finite 55348, none⟩, ⟨.finite 56606, none⟩]) = true ∧
    isequal (charRow "A") (scalar .uint8 65) = true ∧
    sameValues (charRow "A") (scalar .uint8 65) = false ∧
    charRow "" = .chars [0, 0] [] := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- U+1F600 and U+1F400 share a high surrogate and differ in bit 9 of the low one. -/
theorem utf16_low_surrogates :
    utf16 "😀" = [0xD83D, 0xDE00] ∧ utf16 "🐀" = [0xD83D, 0xDC00] ∧
    utf16 "😀" ≠ utf16 "🐀" := by decide

theorem array_comparison :
    isequal missing missing = false ∧ isequaln missing missing = true ∧
    sameValues (cellRow [missing]) (cellRow [missing]) = true ∧
    isequal (scalar .int64 9007199254740993) (scalar .uint64 9007199254740992) = false ∧
    isequal (scalar .single 3) (.num .double [1, 1] [⟨.finite 3, some (.finite 0)⟩]) = true ∧
    isequaln (scalar .double 3) (.num .double [1, 1] [⟨.finite 3, some .nan⟩]) = false ∧
    isequal (.num .double [1, 1] [⟨.finite 3, some .nan⟩])
      (.num .single [1, 1] [⟨.finite 3, some .nan⟩]) = false ∧
    sameValues (.num .double [1, 1] [⟨.posInf, none⟩])
      (.num .double [1, 1] [⟨.negInf, none⟩]) = false := by decide

theorem empty_shapes :
    isEmpty (.num .double [0, 0] []) = true ∧ isEmpty (.chars [0, 2] []) = true ∧
    isEmpty (.cell [2, 0] []) = true ∧ isEmpty (.num .single [7, 3, 0, 4] []) = true ∧
    sameValues (.num .single [0, 2] []) (.num .single [2, 0] []) = false ∧
    sameValues (.chars [0, 0] []) (.chars [0, 2] []) = false ∧
    sameValues (.cell [0, 0] []) (.cell [2, 0] []) = false ∧
    isequaln (.num .double [0, 0] []) (.num .logical [2, 0] []) = false := by decide

theorem typed_cell_comparison (d e : List Nat) (xs ys : List Mat) :
    sameValues (.cell d xs) (.cell e ys) =
      ((Frame.cell d xs.length :: frameList true xs) ==
       (Frame.cell e ys.length :: frameList true ys)) := rfl

theorem nested_class_change :
    let a := cellRow [cellRow [scalar .int32 1, missing]]
    let b := cellRow [cellRow [scalar .double 1, missing]]
    isequaln a b = true ∧ sameValues a b = false ∧
    sameValues a (cellRow [scalar .int32 1, cellRow [missing]]) = false ∧
    sameValues a (cellRow [cellRow [missing, scalar .int32 1]]) = false := by decide

/-! ## Cache and helper semantics for the generated mask -/

/-- The hash is supplied after flatstrcell/mat2str and hashcode. All collision
claims quantify over that result, with no injectivity assumption. -/
structure UserData where
  version : Option Mat
  state : Option Mat
  snapshot : Option Mat
  parameters : Option (List (String × Mat))
  persistent : Bool

def hashValue (h : Nat) : Mat := scalar .uint32 h

def sameState (u : UserData) (h : Nat) (args : Mat) : Bool :=
  match u.version, u.state, u.snapshot with
  | some v, some s, some a =>
    isequal v (scalar .double 3) && !isEmpty s && isequal s (hashValue h) && sameValues a args
  | _, _, _ => false

def emptyState : Mat := .num .double [0, 0] []

/-- invalidate_state receives a scalar UserData struct here. Missing fields
and nonstruct data cannot supply the cache triple. -/
def invalidate (u : UserData) : UserData :=
  match u.state, u.parameters with
  | some s, some _ => if isEmpty s then u else { u with state := some emptyState }
  | _, _ => u

/-- The leading key is the character vector 'defaults', so save_state
always follows its ordinary (non-separate-key) path. -/
def saveState (library : Bool) (h : Nat) (w p : Mat) : UserData :=
  let params := some [("defaults", initializerDefaults), ("n_bits", w), ("phase", p)]
  if library then ⟨none, some emptyState, none, params, true⟩
  else ⟨some (scalar .double 3), some (hashValue h), some (callbackArgs w p), params, true⟩

theorem cache_conditions (v s a args : Mat) (h : Nat) (params persist) :
    sameState ⟨some v, some s, some a, params, persist⟩ h args = true ↔
      isequal v (scalar .double 3) = true ∧ isEmpty s = false ∧
      isequal s (scalar .uint32 h) = true ∧ sameValues a args = true := by
  simp [sameState, hashValue, and_assoc]

theorem collision_miss (v s a args : Mat) (h : Nat) (params persist)
    (changed : sameValues a args = false) :
    sameState ⟨v, s, some a, params, persist⟩ h args = false := by
  cases v <;> cases s <;> simp [sameState, changed]

theorem old_cache_miss (u : UserData) (h : Nat) (a : Mat) :
    sameState {u with version := none} h a = false ∧
    sameState {u with state := none} h a = false ∧
    sameState {u with snapshot := none} h a = false ∧
    sameState {u with state := some emptyState} h a = false := by
  obtain ⟨v,s,k,p,b⟩ := u
  cases v <;> cases s <;> cases k <;>
    simp [sameState, emptyState, isEmpty, shape]

theorem version_comparison (args : Mat) :
    let hit := fun v => sameState ⟨some v, some (scalar .double 7),
      some (cellRow [missing]), none, false⟩ 7 (cellRow [missing])
    hit (scalar .single 3) = true ∧ hit (.chars [1, 1] [3]) = true ∧
    hit (.num .double [1, 1] [⟨.finite 3, some (.finite 0)⟩]) = true ∧
    hit (.num .double [1, 1] [⟨.finite 3, some (.finite 1)⟩]) = false ∧
    hit (scalar .uint8 2) = false ∧ hit (charRow "3") = false ∧
    hit (cellRow [scalar .double 3]) = false ∧
    sameState (saveState false 7 (scalar .int8 1) args) 7
      (callbackArgs (scalar .single 1) args) = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem imaginary_change_miss (h : Nat) :
    let a := Mat.num .double [1, 1] [⟨.finite 3, some (.finite 1)⟩]
    let b := Mat.num .double [1, 1] [⟨.finite 3, some (.finite 2)⟩]
    sameValues a b = false ∧
    sameState (saveState false h (scalar .double 8) a) h
      (callbackArgs (scalar .double 8) b) = false := by
  refine ⟨rfl, ?_⟩
  apply collision_miss
  rfl

theorem save_contract (h : Nat) (w p : Mat) :
    let fields := some [("defaults", initializerDefaults), ("n_bits", w), ("phase", p)]
    saveState true h w p = ⟨none, some (.num .double [0, 0] []), none, fields, true⟩ ∧
    saveState false h w p =
      ⟨some (scalar .double 3), some (scalar .uint32 h), some (callbackArgs w p), fields, true⟩ ∧
    invalidate (saveState false h w p) =
      ⟨some (scalar .double 3), some emptyState, some (callbackArgs w p), fields, true⟩ ∧
    sameState (saveState true h w p) h (callbackArgs w p) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem invalidate_contract (v s k fields b) (hne : isEmpty s = false) :
    invalidate ⟨v, some s, k, some fields, b⟩ =
      ⟨v, some (.num .double [0, 0] []), k, some fields, b⟩ ∧
    invalidate ⟨v, some s, k, none, b⟩ = ⟨v, some s, k, none, b⟩ ∧
    invalidate ⟨v, none, k, some fields, b⟩ = ⟨v, none, k, some fields, b⟩ := by
  simp [invalidate, hne, emptyState]

theorem cache_examples :
    sameState (saveState false 42 (scalar .uint16 4) missing) 42
      (callbackArgs (scalar .uint16 4) missing) = true ∧
    sameState (saveState false 42 (scalar .uint16 4) missing) 43
      (callbackArgs (scalar .uint16 4) missing) = false ∧
    sameState (saveState false 42 (scalar .uint16 4) missing) 42
      (callbackArgs (scalar .uint16 5) missing) = false ∧
    sameState (saveState false 42 (scalar .uint16 4) missing) 42
      (callbackArgs (scalar .uint16 4) (scalar .double 0)) = false ∧
    sameState (saveState false 42 (scalar .uint16 4) (.cell [2, 0] [])) 42
      (callbackArgs (scalar .uint16 4) (.cell [0, 2] [])) = false := by decide

/-- Both generated parameters are evaluated edits. Resolution is requested
only for a suspicious empty value with nonempty expression text. -/
structure EditField where
  value : Mat
  text : String
  resolved : Option Mat

inductive Validation where
  | ok | unresolved | inconsistent

def validate (f : EditField) : Validation :=
  if isEmpty f.value && !f.text.isEmpty then
    match f.resolved with
    | none => .unresolved
    | some v => if isEmpty v then .ok else .inconsistent
  else .ok

theorem evaluated_edit (x : Mat) (h : isEmpty x = true) :
    validate ⟨x, "", none⟩ = .ok ∧
    validate ⟨x, "var", none⟩ = .unresolved ∧
    validate ⟨x, "var", some (.cell [2, 0] [])⟩ = .ok ∧
    validate ⟨x, "var", some (scalar .logical 0)⟩ = .inconsistent ∧
    validate ⟨missing, "var", none⟩ = .ok := by
  simp only [validate, h]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem nonempty_evaluated_edit (x : Mat) (text : String) (result : Mat)
    (hne : isEmpty x = false) : validate ⟨x, text, some result⟩ = .ok := by
  simp [validate, hne]

theorem saved_hit (w p : Mat) (h : Nat) :
    sameState (saveState false h w p) h (callbackArgs w p) = true := by
  change (true && true && isequal (hashValue h) (hashValue h) &&
    sameValues (callbackArgs w p) (callbackArgs w p)) = true
  simp [sameValues, isequal, isequaln, hashValue, scalar, frames, hasNaN]

theorem recursive_identity (a : Mat) : sameValues a a = true := by simp [sameValues]

end Casper.LoConst
