/-
Independent public history and word specifications for `bus_replicate`.
These definitions do not call a generator, a netlist interpreter, a primitive,
or the `bus_create` child. `History.lean` characterizes the recurrence by an
input-time interval, including its optional-value extension.
-/
import CasperLean.Core.Netlist
import CasperLean.Core.Bits

namespace Casper.Blocks.BusReplicateResolved
open Casper.HW

abbrev History := ℕ → Option TV

def inputSample (ins : Array (Array (Option TV))) (q t : ℕ) : Option TV :=
  (ins[q]?.bind (·[t]?)).getD none

def «prefix» (T : ℕ) (x : History) : Array (Option TV) :=
  (List.range (T+1)).toArray.map x

/-- A history-level register convention. Absence is a model value, not an
enable or a physical valid pin. In particular, the current sample gates output. -/
def oneDelay (L : ℕ) (x : History) (t : ℕ) : Option TV := do
  let now ← x t
  if L ≤ t then x (t-L) else pure {now with bits := 0}

/-- A sequence of unit-clock register layers, defined only on input histories. -/
def chainSample : ℕ → History → History
  | 0, x => x
  | L+1, x => oneDelay 1 (chainSample L x)

/-- Independent arithmetic specification: one copy at every base-2^w digit. -/
def packedBits (R w x : ℕ) : ℕ :=
  ((List.range R).map fun j => x * 2^(j*w)).sum

def packedWord (R : ℕ) (v : TV) : TV :=
  ⟨{w := R*v.ty.w}, packedBits R v.ty.w v.bits⟩

def packedSample (R : ℕ) (v : Option TV) : Option TV := v.map (packedWord R)

def dataSpec (R L : ℕ) (x : History) (t : ℕ) : Option TV :=
  packedSample R (chainSample L x t)

def miscSpec (L : ℕ) (x : History) (t : ℕ) : Option TV := oneDelay L x t

/-- The precise input interval inspected by the cascaded data registers. -/
def PresentWindow (L : ℕ) (x : History) (t : ℕ) : Prop :=
  ∀ u, t-L ≤ u → u ≤ t → ∃ v, x u = some v

/-- Source-event identity is independent of payload equality. Startup has no
input event; after fill each lane refers to exactly clock t-L. -/
def sourceEvent (L t : ℕ) : Option ℕ := if L ≤ t then some (t-L) else none

/-- Each copy is identified by both its contributing clock and its output lane. -/
def deliverySlot (L : ℕ) (event lane : ℕ) : ℕ × ℕ := (event+L,lane)

/-- Public fitted-word domain. Width zero is retained as a mathematical boundary;
the only fitted width-zero word is zero. Physical width legality is external. -/
def Fitted (v : TV) : Prop := v.bits < 2^v.ty.w

/-- Independent complete packed-word contract, with all metadata and lane digits.
Input metadata is arbitrary; packing is raw-bit reinterpretation. -/
def WordContract (R : ℕ) (v out : TV) : Prop :=
  out.ty = {w := R*v.ty.w} ∧
  out.bits < 2^(R*v.ty.w) ∧
  out.bits = packedBits R v.ty.w v.bits ∧
  (∀ lane < R, Casper.field (List.replicate R v.ty.w) out.bits lane = v.bits) ∧
  out.val = (out.bits : ℤ)

@[simp] theorem prefix_size (T : ℕ) (x : History) : («prefix» T x).size = T+1 := by
  simp [«prefix»]

theorem prefix_at (T t : ℕ) (x : History) (ht : t ≤ T) :
    («prefix» T x)[t]?.getD none = x t := by
  simp [«prefix», show t < T+1 by omega]

@[simp] theorem oneDelay_zero (x : History) : oneDelay 0 x = x := by
  funext t
  cases h : x t <;> simp [oneDelay,h]

@[simp] theorem packedBits_zero (R w : ℕ) : packedBits R w 0 = 0 := by
  induction R with
  | zero => rfl
  | succ R ih =>
    simpa only [packedBits, List.range_succ, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.zero_mul, Nat.add_zero] using ih

@[simp] theorem packedBits_one (w x : ℕ) : packedBits 1 w x = x := by
  simp [packedBits]

/-- Realize the definitional equation lemmas of the shared specification in
their defining module. Otherwise sibling family modules that do not import each
other (`History`, `Semantics`, `Word`) each serialize their own lazy copy, and
the audit rightly rejects a theorem whose resolved module differs from the
module that emitted it. This theorem has no mathematical content. -/
theorem spec_equations_realized : True := by
  have _ := @inputSample.eq_1
  have _ := @chainSample.eq_1
  have _ := @chainSample.eq_2
  have _ := @chainSample.eq_def
  have _ := @packedWord.eq_1
  have _ := @packedSample.eq_1
  have _ := @dataSpec.eq_1
  have _ := @miscSpec.eq_1
  trivial

end Casper.Blocks.BusReplicateResolved
