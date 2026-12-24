import CasperLean.Core.Ports

/-! Streaming models of the extended SysGen primitives. State at cycle t is
observed before sampling the controls that determine state at t + 1. -/
namespace Casper.Simulink.SysgenExt
open HW

/-- Match the pipeline's source, unary, and heterogeneous fan-in signatures.
Pin numbers inside the models are zero-based, including optional pins. -/
def pins : {n : Nat} → (Fin n → Ty) → Ports
  | 0, _ => syncOnly
  | 1, tys => single (tys 0)
  | n + 2, tys => ⟨Fin (n + 2), tys, true⟩

def read : {n : Nat} → (tys : Fin n → Ty) → PortFrame (pins tys) → Nat → Nat
  | 0, _, _, _ => 0
  | 1, _, x, i => if i == 0 then (x.data ()).toNat else 0
  | n + 2, _, x, i => if h : i < n + 2 then (x.data ⟨i, h⟩).toNat else 0

theorem pins_sync {n : Nat} (tys : Fin n → Ty) : (pins tys).hasSync = true := by
  match n with
  | 0 | 1 | _ + 2 => rfl

private def optional (on : Bool) (xs : List α) := if on then xs else []

/-- Combinationally expose the current register. Only a source without
control pins promises to forward each timing pulse. -/
private def observe {n : Nat} {tys : Fin n → Ty} (ty : Ty)
    (x : Stream (pins tys)) (t value : Nat) : PortFrame (single ty) :=
  ⟨fun _ => BitVec.ofNat ty.w value, n == 0 && (x t).sync⟩

structure CountLimitedCfg where
  w : Nat
  up : Bool := true
  start : Nat := 0
  step : Nat := 1
  limit : Nat
  rst : Bool := false
  load : Bool := false
  en : Bool := false
  ty : Ty := packed w

namespace CountLimited

def pinTypes (c : CountLimitedCfg) : List Ty :=
  optional c.rst [flagTy] ++ optional c.load [flagTy, c.ty] ++ optional c.en [flagTy]

variable (c : CountLimitedCfg)

def inputs (tys : Fin (pinTypes c).length → Ty := (pinTypes c).get) := pins tys
def outputs := single c.ty

/-- Reset dominates enable. An enabled load takes precedence over the
terminal comparison, which tests equality even for non-unit steps. -/
def step (s : Nat) (v : Nat → Nat) : Nat :=
  let m := 2 ^ c.w
  let ld := c.rst.toNat
  let en := ld + 2 * c.load.toNat
  if c.rst && (v 0).testBit 0 then c.start % m
  else if c.en && !(v en).testBit 0 then s
  else if c.load && (v ld).testBit 0 then v (ld + 1) % m
  else if s == c.limit % m then c.start % m
  else if c.up then (s + c.step) % m
  else (s + m - c.step % m) % m

def state (x : Nat → Nat → Nat) : Nat → Nat
  | 0 => c.start % 2 ^ c.w
  | t + 1 => step c (state x t) (x t)

theorem state_zero (x : Nat → Nat → Nat) : state c x 0 = c.start % 2 ^ c.w := rfl

theorem state_succ (x : Nat → Nat → Nat) (t : Nat) :
    state c x (t + 1) = step c (state c x t) (x t) := rfl

def block (tys : Fin (pinTypes c).length → Ty := (pinTypes c).get) :
    SimulinkBlock (inputs c tys) (outputs c) :=
  ⟨fun x t => observe (tys := tys) c.ty x t (state c (fun k => read tys (x k)) t)⟩

theorem spec (tys : Fin (pinTypes c).length → Ty := (pinTypes c).get) :
    Spec (block c tys) (fun x t =>
      ⟨fun _ => BitVec.ofNat c.ty.w (state c (fun k => read tys (x k)) t),
       (pinTypes c).length == 0 && (x t).sync⟩) := fun _ => rfl

theorem shape (tys : Fin (pinTypes c).length → Ty := (pinTypes c).get) :
    ShapeContract (block c tys) := typed _

theorem sync (h : (pinTypes c).length = 0) : SyncContract (block c) 0 := by
  refine ⟨pins_sync _, rfl, fun x => ?_⟩
  funext t
  simp [pulses, block, observe, PortFrame.sync, inputs, outputs, single, bus, shift, h]

end CountLimited

structure FifoCfg where
  depth : Nat
  fwft : Bool
  rst : Bool := false
  rstLatency : Nat := 1
  en : Bool := false
  almostEmpty : Option Nat := none
  dcount : Bool := false
  percentBits : Option Nat := none
  almostFull : Option Nat := none

namespace Fifo
variable (c : FifoCfg)

def inputTypes (dinTy : Ty) : List Ty :=
  [dinTy, flagTy, flagTy] ++ optional c.rst [flagTy] ++ optional c.en [flagTy]

def inputs (dinTy : Ty) := pins (inputTypes c dinTy).get

/-- Include the full count, even when depth is a power of two. -/
def dcountBits := c.depth.log2 + 1

inductive OutputPin
  | dout | empty | almostEmpty (threshold : Nat) | dcount | percent (bits : Nat)
  | full | almostFull (threshold : Nat)

def outputPins : List OutputPin :=
  [.dout, .empty] ++ (c.almostEmpty.map OutputPin.almostEmpty).toList ++
  optional c.dcount [.dcount] ++ (c.percentBits.map OutputPin.percent).toList ++
  [.full] ++ (c.almostFull.map OutputPin.almostFull).toList

def outputTy (dinTy : Ty) : OutputPin → Ty
  | .dout => dinTy
  | .dcount => packed (dcountBits c)
  | .percent n => packed n
  | _ => flagTy

def outputs (dinTy : Ty) : Ports :=
  ⟨Fin (outputPins c).length, fun i => outputTy c dinTy ((outputPins c).get i), true⟩

structure State (depth : Nat) where
  queue : List Nat := []
  lastRead : Nat := 0
  bounded : queue.length ≤ depth := by simp

/-- Both transfer requests are qualified by the pre-edge flags. In
particular a simultaneous read cannot make a full FIFO accept a write.
The standard output register holds its value until a successful read. -/
def step (s : State c.depth) (din : Nat) (we re rst en : Bool) : State c.depth :=
  if c.rst && rst then {}
  else if c.en && !en then s
  else
    let q := if re then s.queue.tail else s.queue
    let dout := if re then s.queue.headD s.lastRead else s.lastRead
    have hq : q.length ≤ s.queue.length := by
      simp only [q]
      split <;> simp
    if h : we = true ∧ s.queue.length < c.depth then
      ⟨q ++ [din], dout, by simp; omega⟩
    else
      ⟨q, dout, Nat.le_trans hq s.bounded⟩

/-- A reset latency of one clears the queue on the sampled edge. Each
additional reset register delays just that control by one cycle. -/
def resetAt (x : Nat → Nat → Nat) : Nat → Bool :=
  shift (c.rstLatency - 1) false (fun k => (x k 3).testBit 0)

def state (x : Nat → Nat → Nat) : Nat → State c.depth
  | 0 => {}
  | t + 1 =>
    step c (state x t) (x t 0) ((x t 1).testBit 0) ((x t 2).testBit 0)
      (resetAt c x t) ((x t (3 + c.rst.toNat)).testBit 0)

theorem state_zero (x : Nat → Nat → Nat) : state c x 0 = {} := rfl

theorem state_succ (x : Nat → Nat → Nat) (t : Nat) :
    state c x (t + 1) =
      step c (state c x t) (x t 0) ((x t 1).testBit 0) ((x t 2).testBit 0)
        (resetAt c x t) ((x t (3 + c.rst.toNat)).testBit 0) := rfl

theorem bounded (x : Nat → Nat → Nat) (t : Nat) :
    (state c x t).queue.length ≤ c.depth := (state c x t).bounded

def value (s : State c.depth) (pin : OutputPin) : Nat :=
  let n := s.queue.length
  match pin with
  | .dout => if c.fwft then s.queue.headD 0 else s.lastRead
  | .empty => (n == 0).toNat
  | .almostEmpty k => decide (n ≤ k) |>.toNat
  | .dcount => n
  | .percent bits => min (2 ^ bits - 1) (n * 2 ^ bits / c.depth)
  | .full => (n == c.depth).toNat
  | .almostFull k => decide (k ≤ n) |>.toNat

variable (dinTy : Ty)

def block : SimulinkBlock (inputs c dinTy) (outputs c dinTy) :=
  ⟨fun x t =>
    let s := state c (fun k => read (inputTypes c dinTy).get (x k)) t
    ⟨fun i => BitVec.ofNat _ (value c s ((outputPins c).get i)), false⟩⟩

theorem spec : Spec (block c dinTy) (fun x t =>
    ⟨fun i => BitVec.ofNat _ (value c
      (state c (fun k => read (inputTypes c dinTy).get (x k)) t) ((outputPins c).get i)),
     false⟩) := fun _ => rfl

theorem shape : ShapeContract (block c dinTy) := typed _

end Fifo

structure LfsrCfg where
  w : Nat
  galois : Bool
  xnor : Bool
  polynomial : Nat
  seed : Nat
  rst : Bool := false
  en : Bool := false
  reloadable : Bool := false
  parallelIn : Bool := true
  parallelOut : Bool := true
  ty : Ty := packed w

namespace Lfsr
variable (c : LfsrCfg)

/-- Optional inputs are din, load, rst, en, in that order. -/
def pinTypes : List Ty :=
  optional c.reloadable [if c.parallelIn then packed c.w else packed 1, flagTy] ++
  optional c.rst [flagTy] ++ optional c.en [flagTy]

def inputs (tys : Fin (pinTypes c).length → Ty := (pinTypes c).get) := pins tys
def outTy := if c.parallelOut then c.ty else packed 1
def outputs := single (outTy c)

/-- VMC shifts toward the MSB. Serial output observes the bit about to leave. -/
def output (s : Nat) : Nat :=
  if c.parallelOut then s else (s.testBit (c.w - 1)).toNat

private def shifted (s : Nat) : Nat := (s <<< 1) % 2 ^ c.w

/-- Fibonacci reads the polynomial in reverse bit order. Galois feeds the
old MSB directly into bit zero. XNOR inverts only the interior tap gate. -/
def advance (s : Nat) : Nat :=
  let v := shifted c s
  if c.galois then
    let h := s.testBit (c.w - 1)
    let taps := if h ^^ c.xnor then c.polynomial &&& (2 ^ c.w - 2) else 0
    (v ^^^ taps) + h.toNat
  else
    let taps := (BitVec.ofNat c.w c.polynomial).reverse
    let parity := (BitVec.ofNat c.w s &&& taps).cpop.toNat.testBit 0
    v + (parity ^^ c.xnor).toNat

def step (s : Nat) (v : Nat → Nat) : Nat :=
  let rst := 2 * c.reloadable.toNat
  if c.rst && (v rst).testBit 0 then c.seed % 2 ^ c.w
  else if c.en && !(v (rst + c.rst.toNat)).testBit 0 then s
  else if c.reloadable && (v 1).testBit 0 then
    if c.parallelIn then v 0 % 2 ^ c.w
    else shifted c s + v 0 % 2
  else advance c s

def state (x : Nat → Nat → Nat) : Nat → Nat
  | 0 => c.seed % 2 ^ c.w
  | t + 1 => step c (state x t) (x t)

theorem state_zero (x : Nat → Nat → Nat) : state c x 0 = c.seed % 2 ^ c.w := rfl

theorem state_succ (x : Nat → Nat → Nat) (t : Nat) :
    state c x (t + 1) = step c (state c x t) (x t) := rfl

def block (tys : Fin (pinTypes c).length → Ty := (pinTypes c).get) :
    SimulinkBlock (inputs c tys) (outputs c) :=
  ⟨fun x t => observe (tys := tys) (outTy c) x t (output c (state c (fun k => read tys (x k)) t))⟩

theorem spec (tys : Fin (pinTypes c).length → Ty := (pinTypes c).get) :
    Spec (block c tys) (fun x t =>
      ⟨fun _ => BitVec.ofNat (outTy c).w (output c (state c (fun k => read tys (x k)) t)),
       (pinTypes c).length == 0 && (x t).sync⟩) := fun _ => rfl

theorem shape (tys : Fin (pinTypes c).length → Ty := (pinTypes c).get) :
    ShapeContract (block c tys) := typed _

theorem sync (h : (pinTypes c).length = 0) : SyncContract (block c) 0 := by
  refine ⟨pins_sync _, rfl, fun x => ?_⟩
  funext t
  simp [pulses, block, observe, PortFrame.sync, inputs, outputs, single, bus, shift, h]

end Lfsr

inductive BitTerm
  | slice (inputIdx hi lo : Nat)
  | constBits (width val : Nat)
  | repeat (count : Nat) (term : BitTerm)

def BitTerm.width : BitTerm → Nat
  | .slice _ hi lo => hi + 1 - lo
  | .constBits w _ => w
  | .repeat n term => n * term.width

def BitTerm.eval (v : Nat → Nat) : BitTerm → Nat
  | .slice i hi lo => (v i >>> lo) % 2 ^ (hi + 1 - lo)
  | .constBits w val => val % 2 ^ w
  | .repeat n term =>
    let word := term.eval v
    Nat.repeat (fun acc => (acc <<< term.width) + word) n 0

abbrev BitExpr := List BitTerm

namespace BitBasher

def outWidth (e : BitExpr) : Nat := (e.map BitTerm.width).sum

/-- Leftmost term supplies the high bits of the result. -/
def eval (e : BitExpr) (v : Nat → Nat) : Nat :=
  e.foldl (fun acc term => (acc <<< term.width) + term.eval v) 0

variable (e : BitExpr) {n : Nat} (tys : Fin n → Ty)

def inputs := pins tys
def outputs (ty : Ty := packed (outWidth e)) := single { ty with w := outWidth e }

def block (ty : Ty := packed (outWidth e)) : SimulinkBlock (inputs tys) (outputs e ty) :=
  ⟨fun x t => ⟨fun _ => BitVec.ofNat (outWidth e) (eval e (read tys (x t))), (x t).sync⟩⟩

theorem spec (ty : Ty := packed (outWidth e)) :
    Spec (block e tys ty) (fun x t =>
      ⟨fun _ => BitVec.ofNat (outWidth e) (eval e (read tys (x t))), (x t).sync⟩) :=
  fun _ => rfl

theorem shape (ty : Ty := packed (outWidth e)) : ShapeContract (block e tys ty) := typed _

theorem sync (ty : Ty := packed (outWidth e)) : SyncContract (block e tys ty) 0 :=
  ⟨pins_sync _, rfl, fun _ => rfl⟩

end BitBasher
end Casper.Simulink.SysgenExt
