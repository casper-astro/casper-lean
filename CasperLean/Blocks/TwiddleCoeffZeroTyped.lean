/- Finite, evaluated scalar MATLAB mask workspace for twiddle_coeff_0.
The Delay receives the expression as text. Unlike the caller, the leaf
does not widen the three operands before evaluating the additions. -/
import CasperLean.Blocks.TwiddleCoeffZeroSingleton

namespace Casper.Blocks.TwiddleCoeffZero
open Casper.HW

inductive WordSize | b8 | b16 | b32 | b64
  deriving DecidableEq

def WordSize.bits : WordSize → Nat
  | .b8 => 8 | .b16 => 16 | .b32 => 32 | .b64 => 64

inductive Class | double | single | integer (signed : Bool) (size : WordSize)
  deriving DecidableEq

/-- A finite already-stored value, represented exactly as a rational. -/
structure Scalar where
  tag : Class
  value : ℚ
  deriving DecidableEq

/-- Nearest integer to a nonnegative rational. On a tie choose even for
    binary arithmetic and the larger magnitude for integer conversion. -/
def nearestMagnitude (even : Bool) (x : ℚ) : Nat :=
  let n := x.num.natAbs
  let q := n / x.den
  let twice := 2 * (n % x.den)
  if twice < x.den ∨ (twice = x.den ∧ even ∧ q % 2 = 0) then q else q + 1

def roundedInt (even : Bool) (x : ℚ) : Int :=
  let m : Int := nearestMagnitude even x
  if x < 0 then -m else m

def saturate (signed : Bool) (size : WordSize) (x : ℚ) : ℚ :=
  let limit : Int := 2 ^ (if signed then size.bits - 1 else size.bits)
  let lo := if signed then -limit else 0
  (max lo (min (limit - 1) (roundedInt false x)) : Int)

/-- Round once at the binade spacing, using a constant spacing for subnormals.
    frac excludes the leading bit. The bias is also the maximum normal exponent.
    The input is finite. Overflow lies outside the finite result domain. -/
def binaryRound (frac bias : Nat) (x : ℚ) : Option ℚ :=
  if x = 0 then some 0 else
  let guess := (x.num.natAbs.log2 : Int) - (x.den.log2 : Int)
  let exponent := if |x| < (2 : ℚ) ^ guess then guess - 1 else guess
  let unit := (2 : ℚ) ^ (max (1 - (bias : Int)) exponent - (frac : Int))
  let result := (roundedInt true (x / unit) : ℚ) * unit
  if |result| < (2 : ℚ) ^ (bias + 1) then some result else none

def round64 := binaryRound 52 1023
def round32 := binaryRound 23 127

/-- Scalar double with an integer uses a double intermediate, except that
    64-bit integers use the extended format with 64 significand bits. -/
def mixedInteger (s : Bool) (w : WordSize) (x : ℚ) : Option Scalar :=
  let y := if w = .b64 then binaryRound 63 16383 x else round64 x
  y.map fun q => ⟨.integer s w, saturate s w q⟩

def scalarPlus (a b : Scalar) : Option Scalar :=
  let x := a.value + b.value
  match a.tag, b.tag with
  | .double, .double => (round64 x).map (Scalar.mk .double)
  | .single, .single => (round32 x).map (Scalar.mk .single)
  | .double, .single | .single, .double =>
      ((round64 x).bind round32).map (Scalar.mk .single)
  | .integer s w, .double | .double, .integer s w => mixedInteger s w x
  | .integer s w, .integer t v =>
      if s = t ∧ w = v then some ⟨.integer s w, saturate s w x⟩ else none
  | _, _ => none

theorem integer_plus (s t : Bool) (w v : WordSize) (x y : ℚ) :
    scalarPlus ⟨.integer s w,x⟩ ⟨.integer t v,y⟩ =
    if s = t ∧ w = v then some ⟨.integer s w,saturate s w (x+y)⟩ else none := rfl

structure Mask where
  nInputs : Scalar := ⟨.double,0⟩
  mult : Scalar := ⟨.double,2⟩
  add : Scalar := ⟨.double,1⟩
  bram : Scalar := ⟨.double,2⟩
  conv : Scalar := ⟨.double,2⟩
  async : Setting := .chars "off"
  deriving DecidableEq

def Mask.aggregate (m : Mask) : Option Scalar := do
  let first ← scalarPlus ⟨.double,1⟩ m.mult
  let second ← scalarPlus first m.add
  scalarPlus second m.conv

theorem typed_stage_order (m : Mask) (q : Scalar) :
    m.aggregate = some q ↔ ∃ x y,
      scalarPlus ⟨.double,1⟩ m.mult = some x ∧ scalarPlus x m.add = some y ∧
      scalarPlus y m.conv = some q := by
  simp [Mask.aggregate, Option.bind_eq_some_iff]

def scalarError := "twiddle_coeff_0: outside finite scalar addition domain"

/-- A zero discriminator bypasses all evaluation of the child expression. -/
def generateTyped (m : Mask) : Except String (Netlist Node) :=
  if m.nInputs.value = 0 then .ok empty
  else match m.aggregate with
    | none => .error scalarError
    | some result =>
      if result.value < 0 then .error negativeLatencyError
      else if result.value.den ≠ 1 then .error nonintegerLatencyError
      else .ok (drawing result.value.num.toNat (m.async.matches "on")).clean

def executeTyped (m : Mask) (ins : Streams) (T : Nat) : Except String Streams :=
  (generateTyped m).map fun g => g.run ins T

def typedContract (m : Mask) (ins : Streams) (T : Nat) : Except String Streams :=
  if m.nInputs.value = 0 then .ok #[]
  else match m.aggregate with
    | none => .error scalarError
    | some q =>
      if q.value < 0 then .error negativeLatencyError
      else if q.value.den = 1 then .ok (spec q.value.num.toNat (m.async.matches "on") ins T)
      else .error nonintegerLatencyError

theorem typed_complete_contract (m : Mask) (ins : Streams) (T : Nat) :
    executeTyped m ins T = typedContract m ins T := by
  unfold executeTyped generateTyped typedContract
  by_cases hn : m.nInputs.value = 0
  · simp [hn, Except.map, empty_run]
  cases h : m.aggregate with
  | none => simp [hn, Except.map]
  | some q =>
    by_cases ht : q.value < 0 <;> by_cases hi : q.value.den = 1 <;>
      simp [hn, ht, hi, Except.map, drawing_clean, drawing_run_spec]

theorem typed_success (m : Mask) (hn : m.nInputs.value ≠ 0) (q : Scalar) (L : Nat)
    (ha : m.aggregate = some q) (hl : q.value = L) :
    generateTyped m = .ok (drawing L (m.async.matches "on")) ∧
    Topology (drawing L (m.async.matches "on")) L (m.async.matches "on") := by
  refine ⟨?_,drawing_topology _ _⟩
  simp [generateTyped, hn, ha, hl, drawing_clean, not_lt_of_ge (Nat.cast_nonneg L)]

/-- A retained narrow type can change an intermediate even if the mathematical
    final sum is in range. Widening only the final value cannot undo this. -/
theorem narrow_intermediate :
    scalarPlus ⟨.integer true .b8,127⟩ ⟨.integer true .b8,1⟩ =
      some ⟨.integer true .b8,127⟩ ∧
    scalarPlus ⟨.integer true .b8,127⟩ ⟨.integer true .b8,-1⟩ =
      some ⟨.integer true .b8,126⟩ ∧
    scalarPlus ⟨.integer true .b8,1⟩ ⟨.integer false .b8,1⟩ = none := by
  norm_num [integer_plus, saturate, roundedInt, nearestMagnitude, WordSize.bits, max_def, min_def]

theorem rounding_ties :
    roundedInt true (5/2) = 2 ∧ roundedInt true (7/2) = 4 ∧
    roundedInt false (5/2) = 3 ∧ roundedInt false (-5/2) = -3 := by
  decide +kernel

/-- The wider butterfly arithmetic is local. The original typed mask remains
    part of its key. Only a finite projection is admitted. -/
structure TimingInputs where
  mult : Scalar
  add : Scalar
  bram : Scalar
  conv : Scalar
  addPipe : Scalar
  multPipe : Scalar
  deriving DecidableEq

def TimingInputs.widen (raw : TimingInputs) (base : Singleton) : Option Singleton := do
  let mult ← round64 raw.mult.value
  let add ← round64 raw.add.value
  let bram ← round64 raw.bram.value
  let conv ← round64 raw.conv.value
  let addPipe ← round64 raw.addPipe.value
  let multPipe ← round64 raw.multPipe.value
  return {base with mult, add, bram, conv, addPipe, multPipe}

/-- Parameters passed through num2str at the exact transport boundary.
    Both caller additions round as binary64 before the child is invoked. -/
def Singleton.workspace (p : Singleton) : Option Mask := do
  let fp := p.floatSetting.floatMode
  let base := if fp then (Nat.clog 2 p.lanes : ℚ) else p.conv
  let post ← round64 (base + max 0 p.addPipe)
  let conv ← if fp || (p.useHDL.matches "off" && p.embedded.matches "on")
             then round64 (post + max 0 p.multPipe) else some post
  return {nInputs := ⟨.double,p.lanes⟩, mult := ⟨.double,p.mult⟩,
          bram := ⟨.double,p.bram⟩, add := ⟨.double,p.child.addLatency⟩,
          conv := ⟨.double,conv⟩, async := p.async}

/-- Input-only representability conditions at the actual binary64 addition sites.
    No assumption about the generated graph, outputs or general path delay. -/
def Singleton.ExactSums (p : Singleton) : Prop :=
  let base := if p.floatSetting.floatMode then (Nat.clog 2 p.lanes : ℚ) else p.conv
  let a := 1 + p.mult
  let b := a + p.child.addLatency
  round64 (base + max 0 p.addPipe) = some (base + max 0 p.addPipe) ∧
  round64 p.adjustedConv = some p.adjustedConv ∧
  round64 a = some a ∧ round64 b = some b ∧
  round64 (b + p.adjustedConv) = some (b + p.adjustedConv)

theorem workspace_exact (p : Singleton) (he : p.ExactSums) :
    p.workspace = some {nInputs := ⟨.double,p.lanes⟩, mult := ⟨.double,p.mult⟩,
                        bram := ⟨.double,p.bram⟩, add := ⟨.double,p.child.addLatency⟩,
                        conv := ⟨.double,p.adjustedConv⟩, async := p.async} := by
  obtain ⟨hp,hc,_⟩ := he
  simp only [Singleton.workspace, hp]
  unfold Singleton.adjustedConv at hc ⊢
  split_ifs <;> simp_all

theorem typed_singleton_contract (p : Singleton) (h : p.route = .coeffZero)
    (he : p.ExactSums) (L : Nat) (hl : p.generalCycles = L) (ins : Streams) (T : Nat) :
    ∃ m, p.workspace = some m ∧ m.aggregate = some ⟨.double,L⟩ ∧
      generateTyped m = .ok (drawing L (p.async.matches "on")) ∧
      executeTyped m ins T = .ok (spec L (p.async.matches "on") ins T) := by
  let m : Mask := {nInputs := ⟨.double,p.lanes⟩, mult := ⟨.double,p.mult⟩,
                   bram := ⟨.double,p.bram⟩, add := ⟨.double,p.child.addLatency⟩,
                   conv := ⟨.double,p.adjustedConv⟩, async := p.async}
  have hn : m.nInputs.value ≠ 0 := by simp [m, ((zero_dispatch p).mp h).1]
  have ha : m.aggregate = some ⟨.double,L⟩ := by
    obtain ⟨_,_,h₁,h₂,h₃⟩ := he
    have hc : 1 + p.mult + p.child.addLatency + p.adjustedConv = (L : ℚ) :=
      (singleton_latency_alignment p).trans hl
    simp [m, Mask.aggregate, scalarPlus, h₁, h₂, h₃]
    exact hc
  have hg := (typed_success m hn _ L ha rfl).1
  refine ⟨m, workspace_exact p he, ha, hg, ?_⟩
  rw [executeTyped, hg]
  exact congrArg Except.ok (drawing_run_spec _ _ _ _)

set_option maxRecDepth 4096 in
theorem typed_saturation_example :
    Mask.aggregate {mult := ⟨.integer true .b8,127⟩, add := ⟨.integer true .b8,-1⟩,
                    conv := ⟨.integer true .b8,0⟩} = some ⟨.integer true .b8,126⟩ := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem binary_tie_examples :
    round32 16777217 = some 16777216 ∧ round64 9007199254740993 = some 9007199254740992 := by
  decide +kernel

/-- All four floating operand pairs, including the intermediate double
    rounding when the classes differ. The format constants are explicit. -/
theorem floating_plus (x y : ℚ) :
    scalarPlus ⟨.double,x⟩ ⟨.double,y⟩ =
      (binaryRound 52 1023 (x+y)).map (Scalar.mk .double) ∧
    scalarPlus ⟨.single,x⟩ ⟨.single,y⟩ =
      (binaryRound 23 127 (x+y)).map (Scalar.mk .single) ∧
    scalarPlus ⟨.double,x⟩ ⟨.single,y⟩ =
      ((binaryRound 52 1023 (x+y)).bind (binaryRound 23 127)).map (Scalar.mk .single) ∧
    scalarPlus ⟨.single,x⟩ ⟨.double,y⟩ =
      ((binaryRound 52 1023 (x+y)).bind (binaryRound 23 127)).map (Scalar.mk .single) := by
  simp only [scalarPlus, round64, round32, and_self]

/- The tie above tests the first missing integer. Cancellation below also
   requires the last fraction bit to be present in the intermediate sum. -/
set_option maxRecDepth 4096 in
theorem binary64_precision :
    let m : Mask := {nInputs := ⟨.double,1⟩, mult := ⟨.double,2^52⟩,
                     add := ⟨.double,-(2^52)⟩, conv := ⟨.double,0⟩}
    m.aggregate = some ⟨.double,1⟩ ∧ generateTyped m = .ok (drawing 1 false) ∧
    round64 (2^53 + 1) = some (2^53) := by
  intro m
  have ha : m.aggregate = some ⟨.double,1⟩ := by unfold m; decide +kernel
  exact ⟨ha, (typed_success m (by decide) _ 1 ha rfl).1, by decide +kernel⟩

set_option maxRecDepth 4096 in
theorem binary32_precision :
    let m : Mask := {nInputs := ⟨.double,1⟩, mult := ⟨.single,2^23⟩,
                     add := ⟨.single,-(2^23)⟩, conv := ⟨.single,0⟩}
    m.aggregate = some ⟨.single,1⟩ ∧ generateTyped m = .ok (drawing 1 false) ∧
    round32 (2^24 + 1) = some (2^24) := by
  intro m
  have ha : m.aggregate = some ⟨.single,1⟩ := by unfold m; decide +kernel
  exact ⟨ha, (typed_success m (by decide) _ 1 ha rfl).1, by decide +kernel⟩

/- Test the smallest normal, smallest subnormal, halfway to zero, largest
   finite value and first overflowing power of two in each format. -/
set_option maxRecDepth 4096 in
theorem binary64_range :
    round64 (1 / 2^1022) = some (1 / 2^1022) ∧
    round64 (1 / 2^1074) = some (1 / 2^1074) ∧
    round64 (1 / 2^1075) = some 0 ∧
    round64 ((2^53 - 1) * 2^971) = some ((2^53 - 1) * 2^971) ∧
    round64 (2^1024) = none := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem binary32_range :
    round32 (1 / 2^126) = some (1 / 2^126) ∧
    round32 (1 / 2^149) = some (1 / 2^149) ∧
    round32 (1 / 2^150) = some 0 ∧
    round32 ((2^24 - 1) * 2^104) = some ((2^24 - 1) * 2^104) ∧
    round32 (2^128) = none := by
  decide +kernel

/-- The integer operand selects both the intermediate format and the final
    clamp interval. A single cannot substitute for the scalar double. -/
theorem mixed_integer_plus (s : Bool) (w : WordSize) (x y : ℚ) :
    let intermediate := match w with
      | .b64 => binaryRound 63 16383 (x+y)
      | _ => binaryRound 52 1023 (x+y)
    let bound : Int := 2 ^ (if s then w.bits - 1 else w.bits)
    let result := intermediate.map fun q =>
      Scalar.mk (.integer s w)
        (max (if s then -bound else 0) (min (bound - 1) (roundedInt false q)) : Int)
    scalarPlus ⟨.integer s w,x⟩ ⟨.double,y⟩ = result ∧
    scalarPlus ⟨.double,y⟩ ⟨.integer s w,x⟩ = result ∧
    scalarPlus ⟨.integer s w,x⟩ ⟨.single,y⟩ = none ∧
    scalarPlus ⟨.single,y⟩ ⟨.integer s w,x⟩ = none := by
  cases w <;> simp [scalarPlus, mixedInteger, round64, saturate, add_comm y x]

set_option maxRecDepth 4096 in
theorem mixed_integer_boundaries :
    scalarPlus ⟨.integer false .b64,2^63⟩ ⟨.double,1⟩ =
      some ⟨.integer false .b64,2^63 + 1⟩ ∧
    scalarPlus ⟨.double,-(1/2)⟩ ⟨.integer true .b16,-2⟩ =
      some ⟨.integer true .b16,-3⟩ ∧
    scalarPlus ⟨.double,1/2⟩ ⟨.integer false .b32,2⟩ =
      some ⟨.integer false .b32,3⟩ ∧
    scalarPlus ⟨.integer false .b8,0⟩ ⟨.double,-1⟩ =
      some ⟨.integer false .b8,0⟩ ∧
    scalarPlus ⟨.integer true .b8,127⟩ ⟨.double,1⟩ =
      some ⟨.integer true .b8,127⟩ := by
  decide +kernel

end Casper.Blocks.TwiddleCoeffZero
