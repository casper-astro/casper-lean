import CasperLean.Blocks.SharedBramSource

/-!
# Shared BRAM resolved configuration and exact word lanes

The finite width choices and register flags are transcribed from the pinned
`xps_library/Memory/shared_bram` mask. Raw MATLAB expressions, vendor parameter
validation and floating-point conversions are not implicitly certified here.
A lane word is an exact resolved representation, indexed least significant
lane first; the generic memory interpreter does not require this representation.
-/

namespace Casper.SharedBram

inductive Width where
  | w8 | w16 | w32 | w64 | w128
  deriving DecidableEq, Repr

namespace Width

def bits : Width → Nat
  | .w8 => 8 | .w16 => 16 | .w32 => 32 | .w64 => 64 | .w128 => 128

abbrev laneCount : Width → Nat
  | .w8 | .w16 | .w32 => 1 | .w64 => 2 | .w128 => 4

def laneBits : Width → Nat
  | .w8 => 8 | .w16 => 16 | .w32 | .w64 | .w128 => 32

end Width

theorem width_partition (w : Width) :
    w = .w8 ∨ w = .w16 ∨ w = .w32 ∨ w = .w64 ∨ w = .w128 := by
  cases w <;> simp

theorem lane_width_product (w : Width) :
    w.laneCount * w.laneBits = w.bits := by
  cases w <;> decide

/-- The mask's `ceil(data_width / 32)` and `min(32, data_width)`
resolve to this exact finite lane representation in every exposed width mode. -/
theorem lane_plan_matches_initializer (w : Width) :
    w.laneCount = (w.bits + 31) / 32 ∧ w.laneBits = min 32 w.bits := by
  cases w <;> decide

theorem width_positive (w : Width) : 0 < w.bits := by
  cases w <;> decide

theorem lane_count_positive (w : Width) : 0 < w.laneCount := by
  cases w <;> decide

/-- Exact public bits; no implicit IEEE-double representation claim. -/
abbrev Word (w : Width) := Fin w.laneCount → BitVec w.laneBits

/-- The source-generated split/reversed wiring/concatenation operation. -/
def reverseLanes {w : Width} (x : Word w) : Word w :=
  fun i => x i.rev

/-- Two source munge stages cancel, for every lane and every exposed width. -/
theorem reverseLanes_involutive {w : Width} (x : Word w) :
    reverseLanes (reverseLanes x) = x := by
  funext i
  simp [reverseLanes]

/-- All three narrow modes have one unchanged chunk. -/
theorem narrow_lane_identity (w : Width) (h : w.bits ≤ 32) (x : Word w) :
    reverseLanes x = x := by
  cases w with
  | w8 =>
    funext i
    have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    subst i
    rfl
  | w16 =>
    funext i
    have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    subst i
    rfl
  | w32 =>
    funext i
    have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    subst i
    rfl
  | w64 => exact False.elim ((by decide : ¬ (64 ≤ 32)) h)
  | w128 => exact False.elim ((by decide : ¬ (128 ≤ 32)) h)

theorem reverseLanes_injective {w : Width} (x y : Word w)
    (h : reverseLanes x = reverseLanes y) : x = y := by
  have hh := congrArg reverseLanes h
  simpa only [reverseLanes_involutive] using hh

/-- Explicit concatenation fixes the bit significance of every lane. -/
def packedWord : (w : Width) → Word w → BitVec w.bits
  | .w8, x => x 0
  | .w16, x => x 0
  | .w32, x => x 0
  | .w64, x => (x 1).append (x 0)
  | .w128, x => ((x 3).append (x 2)).append ((x 1).append (x 0))

theorem packedWord_bound (w : Width) (x : Word w) :
    (packedWord w x).toNat < 2 ^ w.bits :=
  (packedWord w x).isLt

/-- Two's-complement coefficient; fixed-point scale is separate metadata. -/
def decodedCoefficient (signed : Bool) {w : Width} (x : Word w) : Int :=
  if signed then (packedWord w x).toInt else Int.ofNat (packedWord w x).toNat

theorem decode_unsigned {w : Width} (x : Word w) :
    decodedCoefficient false x = Int.ofNat (packedWord w x).toNat := rfl

theorem decode_signed {w : Width} (x : Word w) :
    decodedCoefficient true x = (packedWord w x).toInt := rfl

theorem decode_signed_formula {w : Width} (x : Word w) :
    decodedCoefficient true x =
      if 2 * (packedWord w x).toNat < 2 ^ w.bits then
        Int.ofNat (packedWord w x).toNat
      else Int.ofNat (packedWord w x).toNat - Int.ofNat (2 ^ w.bits) := rfl

/-- A dyadic value denotes coefficient * 2^(-binaryPoint), including negative bp. -/
structure Dyadic where
  coefficient : Int
  binaryPoint : Int
  deriving DecidableEq, Repr

def decodedValue (signed : Bool) (binaryPoint : Int) {w : Width} (x : Word w) : Dyadic :=
  ⟨decodedCoefficient signed x, binaryPoint⟩

theorem decodedValue_preserves_binaryPoint (signed : Bool) (bp : Int)
    {w : Width} (x : Word w) : (decodedValue signed bp x).binaryPoint = bp := rfl

theorem decodedValue_munge_roundtrip (signed : Bool) (bp : Int)
    {w : Width} (x : Word w) :
    decodedValue signed bp (reverseLanes (reverseLanes x)) = decodedValue signed bp x := by
  rw [reverseLanes_involutive]

theorem signed_negative_witness :
    decodedCoefficient true (w := .w8) (fun _ => BitVec.ofNat 8 255) = -1 := by decide

theorem wide_lane_order_witness :
    ((reverseLanes (w := .w64)
      (fun i => if i.val = 0 then BitVec.ofNat 32 1 else BitVec.ofNat 32 2)) 0).toNat = 2 := by
  decide

/-- Source menu metadata: neither choice changes the represented Update callback. -/
inductive Optimization where
  | minimumArea | lowPower
  deriving DecidableEq, Repr

/-- Resolved scheduling metadata, without a claim of vendor legality. -/
inductive SampleRate where
  | inherited
  | continuous
  | discrete (numerator : Int) (denominator : Nat)
  | raw (expression : String)
  deriving DecidableEq, Repr

structure Config where
  bus : Bus := .standalone
  width : Width := .w32
  signed : Bool := false
  addrWidth : Int := 10
  binPoint : Int := 0
  prim : Bool := false
  core : Bool := false
  optimization : Optimization := .minimumArea
  sampleRate : SampleRate := .discrete 1 1
  deriving DecidableEq, Repr

/-- Explicit resolved-integer adapter; this is not the MATLAB initializer's validator. -/
def resolveDepthBits (n : Int) : Option Nat :=
  if n < 0 then none else some n.toNat

theorem resolveDepthBits_negative (n : Int) (h : n < 0) :
    resolveDepthBits n = none := by simp [resolveDepthBits, h]

theorem resolveDepthBits_nonnegative (n : Int) (h : 0 ≤ n) :
    resolveDepthBits n = some n.toNat := by
  simp [resolveDepthBits, Int.not_lt.mpr h]

theorem resolveDepthBits_zero : resolveDepthBits 0 = some 0 := rfl

/-- Value passed by the mask to the S-function's latency parameter. -/
def requestedLatency (prim core : Bool) : Nat :=
  1 + (if prim then 1 else 0) + (if core then 1 else 0)

/-- All legal FIFO depths reached from the mask and the AXI override. -/
inductive Latency where
  | one | two | three
  deriving DecidableEq, Repr

def Latency.cycles : Latency → Nat
  | .one => 1 | .two => 2 | .three => 3

def maskLatency (prim core : Bool) : Latency :=
  if prim && core then .three
  else if prim || core then .two else .one

/-- AXI's generated user port has one cycle independently of mask flags. -/
def effectiveLatency (bus : Bus) (prim core : Bool) : Latency :=
  if bus = .axi then .one else maskLatency prim core

/-- Number of complete pipeline slots, including the synchronous memory stage. -/
def callbackDelay (bus : Bus) (prim core : Bool) : Nat :=
  (effectiveLatency bus prim core).cycles

theorem latency_partition (prim core : Bool) :
    (requestedLatency prim core = 1 ∧ maskLatency prim core = .one) ∨
    (requestedLatency prim core = 2 ∧ maskLatency prim core = .two) ∨
    (requestedLatency prim core = 3 ∧ maskLatency prim core = .three) := by
  cases prim <;> cases core <;> decide

theorem latency_positive (latency : Latency) : 0 < latency.cycles := by
  cases latency <;> decide

theorem mask_latency_matches_requested (prim core : Bool) :
    (maskLatency prim core).cycles = requestedLatency prim core := by
  cases prim <;> cases core <;> decide

/-- Full allocation replaces the defective latency-minus-one callback guard. -/
theorem callbackDelay_source_pipeline (bus : Bus) (prim core : Bool) :
    callbackDelay bus prim core =
      if bus = .axi then 1 else requestedLatency prim core := by
  by_cases hb : bus = .axi
  · simp [callbackDelay, effectiveLatency, hb, Latency.cycles]
  · simp [callbackDelay, effectiveLatency, hb, mask_latency_matches_requested]

theorem one_register_latency_fixed (bus : Bus) (nonAxi : bus ≠ .axi) :
    callbackDelay bus true false = 2 ∧ callbackDelay bus false true = 2 := by
  simp [callbackDelay_source_pipeline, nonAxi, requestedLatency]

theorem axi_latency_independent (prim core : Bool) :
    effectiveLatency .axi prim core = .one ∧ callbackDelay .axi prim core = 1 := by
  simp [effectiveLatency, callbackDelay, Latency.cycles]

end Casper.SharedBram
