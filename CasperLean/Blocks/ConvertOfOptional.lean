/- An executable acyclic primitive interpreter and an independent scalar stream contract. -/
import CasperLean.Blocks.ConvertOfArithmetic

namespace Casper.ConvertOfFamily
open Casper.HW
abbrev Stream := Nat → Option TV
abbrev Inputs := Array (Array (Option TV))

namespace Optional
/-- Missing ports, short arrays and explicit missing samples all read as None. -/
def inputAt (ins : Array (Array (Option TV))) (t : Nat) : Option TV :=
  (ins[0]?.bind (·[t]?)).getD none

/-- Decode the actual supplied type; configured input metadata is not asserted. -/
def inputInteger (v : TV) : Int :=
  Fixed.ofBits (v.ty.arith = .signed ∧ ¬ v.ty.bool) v.ty.w v.bits

/-- Pure arithmetic conversion of an inherited typed value. Error is the
explicit wrap-hardware interpretation; simulation diagnostics are separate. -/
def dataValue (c : Config) (v : TV) : TV :=
  ⟨{ w := c.wo.toNat, arith := .signed, bp := c.bo },
    Fixed.toBits c.wo.toNat (Fixed.fit c.overflow.hardware true c.wo.toNat
      (Fixed.requant c.quantization.toFixed (inputInteger v) v.ty.bp c.bo))⟩

/-- The reference register requires the present combinational result, uses the
historical result after fill, and otherwise emits a typed zero. Missing samples
are not stalls and do not hold a prior value. -/
def registerTV (latency : Nat) (s : Nat → Option TV) (t : Nat) : Option TV := do
  let now ← s t
  if latency ≤ t then s (t - latency) else some { now with bits := 0 }

def boolean (b : Bool) : TV := ⟨{ w := 1, bool := true }, if b then 1 else 0⟩

/-- Boolean specialization of the same current-presence-gated register. -/
def registerBool (latency : Nat) (s : Nat → Option Bool) (t : Nat) : Option Bool := do
  let _ ← s t
  if latency ≤ t then s (t - latency) else some false

def trace (T : Nat) (s : Stream) : Array (Option TV) :=
  (List.range (T + 1)).toArray.map s

@[simp] theorem trace_size (T : Nat) (s : Stream) : (trace T s).size = T + 1 := by simp [trace]
@[simp] theorem trace_at (T : Nat) (s : Stream) (t : Nat) (ht : t ≤ T) :
    (trace T s)[t]?.getD none = s t := by simp [trace, show t < T + 1 by omega]

def dataOutput (c : Config) (ins : Inputs) : Stream :=
  registerTV c.latency.toNat (fun t => (inputAt ins t).map (dataValue c))

def highValue (n : Nat) (v : TV) : Option TV :=
  if n ≤ v.ty.w then some (boolean (outside (field v.ty.w n v.bits))) else none

def roundedValue (c : Config) (v : TV) : TV :=
  let w := (roundedWidth c).toNat
  ⟨{w, arith := .signed, bp := c.bo}, Fixed.toBits w
    (Fixed.requant c.quantization.toFixed (Fixed.ofBits true v.ty.w v.bits) c.bi c.bo)⟩

def flagOutput (c : Config) (ins : Inputs) : Stream :=
  let x := inputAt ins
  match detector c with
  | .never => fun _ => some (boolean false)
  | .raw => registerTV c.latency.toNat fun t =>
      (x t).map fun v => boolean (decide (Fixed.ofBits true v.ty.w v.bits ≠ 0))
  | .direct => registerTV c.latency.toNat fun t => (x t).bind (highValue (sliceCount c))
  | .rounded => fun t =>
      (registerTV c.latency.toNat (fun u => (x u).map (roundedValue c)) t).bind
        (highValue (sliceCount c))

def specTrace (c : Config) (ins : Inputs) (T : Nat) : Inputs :=
  if Empty c then #[] else #[trace T (dataOutput c ins), trace T (flagOutput c ins)]

end Optional
open Optional

def castSigned (bp : Int) (v : TV) : TV := ⟨{w := v.ty.w, arith := .signed, bp}, v.bits⟩

def cut (n : Nat) (v : TV) : Option TV :=
  if n ≤ v.ty.w then some ⟨{w := n},v.bits / 2^(v.ty.w-n)⟩ else none

def binary (f : Int → Int → Bool) (a b : Stream) : Stream := fun t => do
  let u ← a t
  let v ← b t
  return boolean (f (inputInteger u) (inputInteger v))

def Op.eval (op : Op) (ins : Inputs) (a b : Stream) : Stream :=
  match op with
  | .input => inputAt ins
  | .output _ => a
  | .convert w p q o l => registerTV l.toNat fun t => (a t).map fun v =>
      ⟨{w := w.toNat,arith := .signed,bp := p},Fixed.toBits w.toNat (Fixed.fit o.hardware true w.toNat
        (Fixed.requant q.toFixed (inputInteger v) v.ty.bp p))⟩
  | .reinterpret p => fun t => (a t).map (castSigned p)
  | .never => fun _ => some (boolean false)
  | .constant z => fun _ => some ⟨{w := 2,arith := .signed}, Fixed.toBits 2 z⟩
  | .slice n => fun t => (a t).bind (cut n)
  | .nonzero l => registerTV l.toNat (binary (fun x y => decide (x ≠ y)) a b)
  | .gt => binary (fun x y => decide (x > y)) a b
  | .lt => binary (fun x y => decide (x < y)) a b
  | .disjunction l => registerTV l.toNat (binary (fun x y => decide (x ≠ 0) || decide (y ≠ 0)) a b)

/-- Lookup by destination and port. Each source has one output. Fuel bounds
    traversal of arbitrary graphs, including disconnected or cyclic inputs. -/
def Graph.signal (g : Graph) (ins : Inputs) : Nat → Id → Stream
  | 0, _ => fun _ => none
  | k+1, id =>
    let src := fun port =>
      match g.wires.find? (fun w => w.2.1 == id && w.2.2 == port) with
      | some w => g.signal ins k w.1
      | none => fun _ => none
    match g.nodes.find? (fun n => n.id == id) with
    | none => fun _ => none
    | some n => n.op.eval ins (src 1) (src 2)

def Graph.run (g : Graph) (ins : Inputs) (T : Nat) : Inputs :=
  if g.nodes.isEmpty then #[]
  else #[trace T (g.signal ins 8 .dout),trace T (g.signal ins 8 .of)]

theorem generated_empty_run (c : Config) (he : Empty c) (ins : Inputs) (T : Nat) :
    (generated c).run ins T = #[] := by rw [generated_empty c he]; rfl

namespace Optional

@[simp] theorem registerTV_zero (s : Stream) (t : Nat) : registerTV 0 s t = s t := by
  cases h : s t <;> simp [registerTV,h]

def highCircuit (n : Nat) (x : Stream) : Stream :=
  let s := fun t => ((x t).bind (cut n)).map (castSigned 0)
  binary (fun u v => decide (u ≠ 0) || decide (v ≠ 0))
    (binary (fun u v => decide (u > v)) s (fun _ => some ⟨{w := 2,arith := .signed},0⟩))
    (binary (fun u v => decide (u < v)) s (fun _ => some ⟨{w := 2,arith := .signed},3⟩))

theorem bit_true (b : Bool) : decide (inputInteger (boolean b) ≠ 0) = b := by cases b <;> decide

theorem highCircuit_exact (n : Nat) (x : Stream) :
    highCircuit n x = fun t => (x t).bind (highValue n) := by
  funext t
  cases h : x t with
  | none => simp [highCircuit,binary,h]
  | some v =>
    by_cases hw : n ≤ v.ty.w
    · simp only [highCircuit,binary,h,Option.bind_eq_bind,Option.bind_some,cut,highValue,hw,
        ↓reduceIte,Option.map_some,pure,bit_true]
      unfold field
      rw [decode_eq_fixed]
      rfl
    · simp [highCircuit,binary,h,cut,highValue,hw]

theorem wrap_bits (w : Nat) (z : Int) :
    Fixed.toBits w (Fixed.fit .wrap true w z) = Fixed.toBits w z := by
  simp only [Fixed.toBits,Fixed.fit,true_and]
  split <;> simp

def carryStream (c : Config) (ins : Inputs) : Stream :=
  (Op.convert (roundedWidth c) c.bo c.quantization .wrap c.latency).eval ins
    (fun t => (inputAt ins t).map (castSigned c.bi)) (fun _ => none)

theorem carryStream_exact (c : Config) (ins : Inputs) :
    carryStream c ins =
      registerTV c.latency.toNat (fun t => (inputAt ins t).map (roundedValue c)) := by
  simp only [carryStream,Op.eval]
  congr 1
  funext t
  cases h : inputAt ins t with
  | none => rfl
  | some v =>
    simp only [Option.map_some,roundedValue,Overflow.hardware,wrap_bits]
    rfl

set_option maxHeartbeats 1800000 in
theorem flag_signal (c : Config) (ins : Inputs) :
    (drawing c (detector c)).signal ins 8 .of = flagOutput c ins := by
  unfold flagOutput
  cases detector c with
  | never => rfl
  | raw =>
    change registerTV _ (binary _ (fun t => (inputAt ins t).map (castSigned 0))
      (fun _ => some ⟨{w := 2,arith := .signed},0⟩)) = _
    congr 1
    funext t
    unfold binary
    dsimp only
    cases inputAt ins t <;> rfl
  | direct =>
    change registerTV c.latency.toNat (highCircuit (sliceCount c) (inputAt ins)) = _
    rw [highCircuit_exact]
  | rounded =>
    change registerTV 0 (highCircuit (sliceCount c) (carryStream c ins)) = _
    rw [highCircuit_exact,carryStream_exact]
    funext t
    exact registerTV_zero _ t

theorem data_signal (c : Config) (p : Path) (ins : Inputs) :
    (drawing c p).signal ins 8 .dout = dataOutput c ins := by cases p <;> rfl

theorem generated_run_spec (c : Config) (ins : Inputs) (T : Nat) :
    (generated c).run ins T = specTrace c ins T := by
  by_cases he : Empty c
  · simp [generated_empty_run c he,specTrace,he]
  rw [generated_nonempty c he,Graph.run, data_signal,flag_signal]
  simp [specTrace,he,drawing,ports]

theorem generated_run_shape (c : Config) (ins : Inputs) (T : Nat) :
    ((generated c).run ins T).size = (if Empty c then 0 else 2) ∧
    (∀ i < ((generated c).run ins T).size,
      (((generated c).run ins T)[i]?.getD #[]).size = T+1) := by
  rw [generated_run_spec]
  by_cases he : Empty c
  · simp [specTrace,he]
  simp only [specTrace,he,↓reduceIte]
  refine ⟨rfl,?_⟩
  intro i hi
  change i < 2 at hi
  interval_cases i <;> simp

theorem generated_data_delivery (c : Config) (ins : Inputs) (T t : Nat)
    (current origin : TV) (he : ¬Empty c) (hl : c.latency.toNat ≤ t) (ht : t ≤ T)
    (hc : inputAt ins t = some current) (ho : inputAt ins (t-c.latency.toNat) = some origin) :
    (((generated c).run ins T)[0]?.bind (·[t]?)).getD none = some (dataValue c origin) := by
  rw [generated_run_spec]
  simp [specTrace,he,trace_at T _ t ht,dataOutput,registerTV,hc,ho,hl]

theorem generated_constant_flag (c : Config) (ins : Inputs) (T t : Nat) (he : ¬Empty c)
    (h : detector c = .never) (ht : t ≤ T) :
    (((generated c).run ins T)[1]?.bind (·[t]?)).getD none = some (boolean false) := by
  rw [generated_run_spec]
  simp [specTrace,he,trace_at T _ t ht,flagOutput,h]

theorem generated_absent_data (c : Config) (ins : Inputs) (T t : Nat) (he : ¬Empty c)
    (h : inputAt ins t = none) (ht : t ≤ T) :
    (((generated c).run ins T)[0]?.bind (·[t]?)).getD none = none := by
  rw [generated_run_spec]
  simp [specTrace,he,trace_at T _ t ht,dataOutput,registerTV,h]

end Optional
end Casper.ConvertOfFamily

namespace Casper.ConvertOfFamily.Optional
open Casper.HW

theorem generated_flag_delivery (c : Config) (ins : Inputs) (T t : Nat)
    (now origin : TV) (he : ¬Empty c) (hl : c.latency.toNat ≤ t) (ht : t ≤ T)
    (hc : inputAt ins t = some now) (ho : inputAt ins (t-c.latency.toNat) = some origin) :
    (((generated c).run ins T)[1]?.bind (·[t]?)).getD none =
      match detector c with
      | .never => some (boolean false)
      | .raw => some (boolean (decide (Fixed.ofBits true origin.ty.w origin.bits ≠ 0)))
      | .direct => if sliceCount c ≤ now.ty.w then highValue (sliceCount c) origin else none
      | .rounded => highValue (sliceCount c) (roundedValue c origin) := by
  rw [generated_run_spec]
  simp [specTrace,he,trace_at T _ t ht,flagOutput]
  cases detector c <;> simp [registerTV,hc,ho,hl]
  by_cases h : sliceCount c ≤ now.ty.w <;> simp [highValue,h]

theorem generated_prefix_consistency (c : Config) (a b : Inputs) (T U t : Nat)
    (h : ∀ u ≤ t, inputAt a u = inputAt b u) (ht : t ≤ T) (hu : t ≤ U) (i : Nat) :
    (((generated c).run a T)[i]?.bind (·[t]?)).getD none =
    (((generated c).run b U)[i]?.bind (·[t]?)).getD none := by
  rw [generated_run_spec,generated_run_spec]
  by_cases he : Empty c
  · simp [specTrace,he]
  have hs := h (t-c.latency.toNat) (by omega)
  match i with
  | 0 => simp [specTrace,he,trace_at T _ t ht,trace_at U _ t hu,dataOutput,registerTV,h t le_rfl,hs]
  | 1 =>
    simp [specTrace,he,trace_at T _ t ht,trace_at U _ t hu,flagOutput]
    cases detector c <;> simp [registerTV,h t le_rfl,hs]
  | j+2 => simp [specTrace,he]

theorem inherited_unsigned_witness :
    (generated {wi := 2,bi := 0,wo := 4,bo := 0,latency := 0}).run
      #[#[some ⟨{w := 2,arith := .unsigned},3⟩]] 0 =
      #[#[some ⟨{w := 4,arith := .signed},3⟩],#[some (boolean false)]] := by
  rw [generated_run_spec]; decide +kernel

theorem missing_current_witness :
    (generated {wi := 2,bi := 0,wo := 2,bo := 0,latency := 1}).run
      #[#[some ⟨{w := 2,arith := .signed},1⟩,none]] 1 =
      #[#[some ⟨{w := 2,arith := .signed},0⟩,none],
        #[some (boolean false),some (boolean false)]] := by
  rw [generated_run_spec]; decide +kernel

end Casper.ConvertOfFamily.Optional
