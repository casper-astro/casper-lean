import CasperLean.Core.Ports
import CasperLean.Core.Netlist

/-! Generic bridge lifting any `Casper.HW.Netlist` block into `Casper.Simulink.SimulinkBlock`
without introducing circular imports with `CasperLean/Blocks/*`. Port indices are
zero-based, matching the arrays passed to `Netlist.sem`. -/
namespace Casper.Simulink.Bridge
open HW

abbrev Bank := Array (Array (Option TV))

def history (x : Nat → TV) (t : Nat) : Array (Option TV) :=
  (List.range (t + 1)).toArray.map fun k => some (x k)

def read (out : Bank) (i t : Nat) : Option TV :=
  (out[i]?.bind (·[t]?)).getD none

def unary {ty : Ty} (x : Stream (single ty)) (t : Nat) : Bank :=
  #[history (fun k => (x k).tv ()) t]

theorem unary_read {ty : Ty} (x : Stream (single ty)) (t k : Nat) (hk : k ≤ t) :
    read (unary x t) 0 k = some ((x k).tv ()) := by
  simp [read, unary, history, show k < t + 1 by omega]

def binary {ty0 ty1 : Ty} (x : Stream (join (single ty0) (single ty1))) (t : Nat) : Bank :=
  #[history (fun k => (x k).tv (.inl ())) t, history (fun k => (x k).tv (.inr ())) t]

theorem binary_read0 {ty0 ty1 : Ty} (x : Stream (join (single ty0) (single ty1))) (t k : Nat)
    (hk : k ≤ t) : read (binary x t) 0 k = some ((x k).tv (.inl ())) := by
  simp [read, binary, history, show k < t + 1 by omega]

theorem binary_read1 {ty0 ty1 : Ty} (x : Stream (join (single ty0) (single ty1))) (t k : Nat)
    (hk : k ≤ t) : read (binary x t) 1 k = some ((x k).tv (.inr ())) := by
  simp [read, binary, history, show k < t + 1 by omega]

def busBank {n : Nat} {ty : Ty} (x : Stream (bus (Fin n) ty)) (t : Nat) : Bank :=
  (List.range n).toArray.map fun i =>
    history (fun k => if h : i < n then (x k).tv ⟨i, h⟩ else ⟨ty, 0⟩) t

theorem busBank_read {n : Nat} {ty : Ty} (x : Stream (bus (Fin n) ty)) (t k i : Nat)
    (hi : i < n) (hk : k ≤ t) :
    read (busBank x t) i k = some ((x k).tv ⟨i, hi⟩) := by
  simp [read, busBank, history, hi, show k < t + 1 by omega]

variable {ι : Type} [DecidableEq ι] {p q : Ports}

/-- Raw optional observation, also available for failed initializers. -/
def sample (n : Except String (Netlist ι)) (ins : Bank) (t i : Nat) : Option TV :=
  read (Netlist.sem 0 n ins t) i t

theorem sample_run (n : Netlist ι) (ins : Bank) (t i : Nat) :
    sample (.ok n) ins t i = read (n.run ins t) i t := rfl

/-- Generic lift with explicit pin encoders and decoder. No implicit
interpretation of missing values or embedded control pins. -/
def lift (n : Except String (Netlist ι)) (encode : Stream p → Nat → Bank)
    (decode : Stream p → Nat → (Nat → Option TV) → PortFrame q) :
    SimulinkBlock p q :=
  ⟨fun x t => decode x t (sample n (encode x t) t)⟩

theorem lift_run (n : Netlist ι) (encode : Stream p → Nat → Bank)
    (decode : Stream p → Nat → (Nat → Option TV) → PortFrame q) (x : Stream p) (t : Nat) :
    (lift (.ok n) encode decode).run x t =
      decode x t (fun i => read (n.run (encode x t) t) i t) := rfl

/-- Data-only pin convention. Missing samples read as zero and raw bits
are taken modulo the width. For a present, fitted sample, unpacking
preserves the whole TV. Concrete contracts prove presence from the runner. -/
def unpack (ty : Ty) (v : Option TV) : BitVec ty.w :=
  BitVec.ofNat ty.w ((v.map TV.bits).getD 0)

theorem unpack_exact (v : TV) (h : v.bits < 2 ^ v.ty.w) :
    (unpack v.ty (some v)).toNat = v.bits := by
  simp [unpack, Nat.mod_eq_of_lt h]

def dataBlock (n : Except String (Netlist ι)) (encode : Stream p → Nat → Bank)
    (port : q.Lane → Nat) (L : Nat) : SimulinkBlock p q :=
  lift n encode fun x t y =>
    ⟨fun i => unpack (q.ty i) (y (port i)), shift L false (pulses x) t⟩

theorem data_sync (n : Except String (Netlist ι)) (encode : Stream p → Nat → Bank)
    (port : q.Lane → Nat) (L : Nat) (hp : p.hasSync = true) (hq : q.hasSync = true) :
    SyncContract (dataBlock n encode port L) L := by
  refine ⟨hp, hq, fun x => ?_⟩
  funext t
  simp [pulses, PortFrame.sync, dataBlock, lift, hq]

theorem data_exact (n : Except String (Netlist ι)) (encode : Stream p → Nat → Bank)
    (port : q.Lane → Nat) (L : Nat) (x : Stream p) (t : Nat) (i : q.Lane)
    (v : TV) (hs : sample n (encode x t) t (port i) = some v)
    (ht : v.ty = q.ty i) (hb : v.bits < 2 ^ v.ty.w) :
    (((dataBlock n encode port L : SimulinkBlock p q).run x t).tv i) = v := by
  change TV.mk (q.ty i) (unpack (q.ty i) (sample n (encode x t) t (port i))).toNat = v
  rw [hs, ← ht, unpack_exact v hb]

end Casper.Simulink.Bridge
