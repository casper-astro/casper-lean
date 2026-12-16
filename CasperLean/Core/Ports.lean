import CasperLean.Core.WireType

/-! Canonical Simulink streaming port and block interface shared across all
CASPER block families. Lane indices can be physical names, finite indices, or
pairs (polarization, lane). Every junction shares the full wire signature,
including width, binary point, signedness, Boolean tag, and sync presence. -/
namespace Casper.Simulink
open HW

structure Ports where
  Lane : Type
  ty : Lane → Ty
  hasSync : Bool := true

def bus (ι : Type) (ty : Ty) : Ports := ⟨ι, fun _ => ty, true⟩
def single (ty : Ty) : Ports := bus Unit ty
def empty : Ports := ⟨Empty, Empty.elim, false⟩
def syncOnly : Ports := ⟨Empty, Empty.elim, true⟩
def noSync (p : Ports) : Ports := { p with hasSync := false }
def flagTy : Ty := { w := 1, bool := true }
def packed (w : Nat) : Ty := { w := w }
def signedTy (w : Nat) (bp : Int := 0) : Ty := { w := w, arith := .signed, bp := bp }
def unsignedTy (w : Nat) (bp : Int := 0) : Ty := { w := w, arith := .unsigned, bp := bp }

abbrev Grid (m n : Nat) := Fin m × Fin n

structure PortFrame (p : Ports) where
  data : (i : p.Lane) → BitVec (p.ty i).w
  pulse : Bool

/-- The public sync accessor reads low on a signature with no sync pin. -/
def PortFrame.sync {p : Ports} (x : PortFrame p) : Bool := p.hasSync && x.pulse

def PortFrame.tv {p : Ports} (x : PortFrame p) (i : p.Lane) : TV :=
  ⟨p.ty i, (x.data i).toNat⟩

def gridAt {m n w : Nat} (x : PortFrame (bus (Grid m n) (packed w))) (s i : Nat) : Nat :=
  if hs : s < m then
    if hi : i < n then (x.data (⟨s, hs⟩, ⟨i, hi⟩)).toNat else 0
  else 0

theorem gridAt_pin {m n w : Nat} (x : PortFrame (bus (Grid m n) (packed w))) (i : Grid m n) :
    gridAt x i.1 i.2 = (x.data i).toNat := by
  simp [gridAt]

abbrev Stream (p : Ports) := Nat → PortFrame p
def pulses {p : Ports} (x : Stream p) : Nat → Bool := fun t => (x t).sync

def shift {α : Type} (L : Nat) (z : α) (x : Nat → α) (t : Nat) : α :=
  if L ≤ t then x (t - L) else z

theorem shift_add {α : Type} (a b : Nat) (z : α) (x : Nat → α) :
    shift b z (shift a z x) = shift (a + b) z x := by
  funext t
  unfold shift
  by_cases hb : b ≤ t
  · simp only [hb, ↓reduceIte]
    by_cases ha : a ≤ t - b
    · have hab : a + b ≤ t := by omega
      simp only [ha, hab, ↓reduceIte]
      congr 1
      omega
    · have hnab : ¬ (a + b ≤ t) := by omega
      simp only [ha, hnab, ↓reduceIte]
  · have hnab : ¬ (a + b ≤ t) := by omega
    simp only [hb, hnab, ↓reduceIte]

structure SimulinkBlock (p q : Ports) where
  run : Stream p → Stream q

/-- Metadata descriptor for non-dataflow platform, constraint, or build blocks
that have no Simulink streaming data wires. -/
structure PlatformBlock where
  family : String
  kind : String
  notes : String
  deriving DecidableEq, Repr

variable {p q r : Ports} {a b : Nat}

def Shape {p : Ports} (x : Stream p) : Prop :=
  ∀ t i, ((x t).tv i).ty = p.ty i ∧ ((x t).tv i).bits < 2 ^ (p.ty i).w

def ShapeContract (f : SimulinkBlock p q) : Prop := ∀ x, Shape (f.run x)

theorem typed (f : SimulinkBlock p q) : ShapeContract f :=
  fun x t i => ⟨rfl, ((f.run x t).data i).isLt⟩

/-- Exact stream equality, including silence during fill. -/
def SyncContract (f : SimulinkBlock p q) (L : Nat) : Prop :=
  p.hasSync = true ∧ q.hasSync = true ∧
    ∀ x, pulses (f.run x) = shift L false (pulses x)

theorem SyncContract.delivery {f : SimulinkBlock p q} (h : SyncContract f a)
    (x : Stream p) (t : Nat) : (f.run x (t + a)).sync = (x t).sync := by
  change pulses _ _ = _
  rw [h.2.2]
  simp [shift, pulses]

def Spec (f : SimulinkBlock p q) (F : Stream p → Stream q) : Prop :=
  ∀ x, f.run x = F x

def series (f : SimulinkBlock p q) (g : SimulinkBlock q r) : SimulinkBlock p r :=
  ⟨fun x => g.run (f.run x)⟩

theorem series_sync {f : SimulinkBlock p q} {g : SimulinkBlock q r}
    (hf : SyncContract f a) (hg : SyncContract g b) : SyncContract (series f g) (a + b) := by
  refine ⟨hf.1, hg.2.1, fun x => ?_⟩
  rw [series, hg.2.2, hf.2.2, shift_add]

theorem series_shape (f : SimulinkBlock p q) (g : SimulinkBlock q r) (x : Stream p) :
    Shape (f.run x) ∧ Shape ((series f g).run x) :=
  ⟨typed f x, typed g (f.run x)⟩

theorem series_types (f : SimulinkBlock p q) (g : SimulinkBlock q r) (x : Stream p)
    (t : Nat) (i : q.Lane) :
    ((f.run x t).tv i).ty = q.ty i ∧ ((f.run x t).tv i).ty.w = (q.ty i).w ∧
    (series f g).run x t = g.run (f.run x) t := ⟨rfl, rfl, rfl⟩

theorem series_spec {f : SimulinkBlock p q} {g : SimulinkBlock q r}
    {F : Stream p → Stream q} {G : Stream q → Stream r}
    (hf : Spec f F) (hg : Spec g G) : Spec (series f g) (G ∘ F) := by
  intro x
  exact (hg (f.run x)).trans (congrArg G (hf x))

/-- Fanout, permutation, and projection copy words without reinterpretation. -/
def wire (pick : q.Lane → p.Lane) (same : ∀ i, p.ty (pick i) = q.ty i) :
    SimulinkBlock p q :=
  ⟨fun x t => ⟨fun i => ((x t).data (pick i)).cast (congrArg Ty.w (same i)), (x t).sync⟩⟩

theorem wire_tv (pick : q.Lane → p.Lane) (same : ∀ i, p.ty (pick i) = q.ty i)
    (x : Stream p) (t : Nat) (i : q.Lane) :
    ((wire pick same).run x t).tv i = (x t).tv (pick i) := by
  simp [wire, PortFrame.tv, same]

theorem wire_sync (pick : q.Lane → p.Lane) (same : ∀ i, p.ty (pick i) = q.ty i)
    (hp : p.hasSync = true) (hq : q.hasSync = true) : SyncContract (wire pick same) 0 := by
  refine ⟨hp, hq, fun x => ?_⟩
  funext t
  simp [wire, pulses, PortFrame.sync, hq, shift]

def project (p : Ports) (i : p.Lane) : SimulinkBlock p (single (p.ty i)) :=
  wire (fun _ => i) (fun _ => rfl)

theorem project_sync (hp : p.hasSync = true) (i : p.Lane) :
    SyncContract (project p i) 0 := by
  exact ⟨hp, rfl, fun _ => rfl⟩

def join (q r : Ports) : Ports := ⟨Sum q.Lane r.Lane, Sum.elim q.ty r.ty, q.hasSync⟩

/-- Codegen-friendly dependent sum eliminator for `PortFrame (join q r)`. -/
def sumCase {α β : Type} {motive : Sum α β → Type}
    (f : (a : α) → motive (.inl a)) (g : (b : β) → motive (.inr b)) :
    (s : Sum α β) → motive s
  | .inl a => f a
  | .inr b => g b

/-- Parallel branches share input and the left sync pin. For equal latency,
the alignment theorem also identifies that pin with the right branch. -/
def parallel (f : SimulinkBlock p q) (g : SimulinkBlock p r) :
    SimulinkBlock p (join q r) :=
  ⟨fun x t => ⟨fun i => match i with
      | .inl j => (f.run x t).data j
      | .inr j => (g.run x t).data j,
    (f.run x t).pulse⟩⟩

theorem parallel_tv (f : SimulinkBlock p q) (g : SimulinkBlock p r)
    (x : Stream p) (t : Nat) :
    (∀ i, ((parallel f g).run x t).tv (.inl i) = (f.run x t).tv i) ∧
    (∀ i, ((parallel f g).run x t).tv (.inr i) = (g.run x t).tv i) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem parallel_sync {f : SimulinkBlock p q} {g : SimulinkBlock p r}
    (hf : SyncContract f a) (hg : SyncContract g a) :
    SyncContract (parallel f g) a ∧ ∀ x, pulses (f.run x) = pulses (g.run x) :=
  ⟨⟨hf.1, hf.2.1, hf.2.2⟩, fun x => (hf.2.2 x).trans (hg.2.2 x).symm⟩

/-- A heterogeneous builder carrying the latency proof as each stage is added. -/
structure Pipeline (p q : Ports) (latency : Nat) where
  block : SimulinkBlock p q
  sync : SyncContract block latency

def Pipeline.next (chain : Pipeline p q a) (g : SimulinkBlock q r) (h : SyncContract g b) :
    Pipeline p r (a + b) := ⟨series chain.block g, series_sync chain.sync h⟩

end Casper.Simulink
