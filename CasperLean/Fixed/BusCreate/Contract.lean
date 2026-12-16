import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts
import CasperLean.Fixed.BusCreate.Initialize

namespace Casper.Fixed.BusCreate
open Casper.HW Casper.Blocks

abbrev Streams := Array (Array (Option TV))

def sample (xs : Streams) (i t : ℕ) := (xs[i]?.bind (·[t]?)).getD none

def run (n : ℕ) (xs : Streams) (T : ℕ) := (drawing n).run xs T

theorem run_eq (n : ℕ) (xs : Streams) (T fuel : ℕ) :
    run n xs T = Netlist.sem fuel (busCreate (n : ℤ)) xs T := by
  rw [runner_bridge]
  rfl

theorem empty_run (xs : Streams) (T : ℕ) : run 0 xs T = #[] := by
  simp [run, Netlist.run, zero_cleanup.2.1]

theorem all_histories (n : ℕ) (hn : 0 < n) (xs : Streams) (T : ℕ) :
    run n xs T = busCreateRunStreams n xs T ∧
    ∃ ys, run n xs T = #[ys] ∧ ys.size = T + 1 := by
  rw [run_eq n xs T 0]
  exact ⟨busCreate_sem n hn 0 T xs, busCreate_output_shape n hn 0 T xs⟩

theorem raw_value (n : ℕ) (hn : 0 < n) (xs : Streams) (T t : ℕ) (ht : t ≤ T)
    (v : ℕ → TV) (hx : ∀ i < n, sample xs i t = some (v i)) :
    sample (run n xs T) 0 t = some
      ⟨{w := ((List.range n).map fun i => (v i).ty.w).sum},
        Casper.concat ((List.range n).map fun i => ((v i).bits, (v i).ty.w))⟩ := by
  rw [run_eq n xs T 0]
  exact busCreate_sem_value n hn 0 T t xs v ht hx

private def readLane (xs : Streams) (T i : ℕ) :=
  (List.range (T+1)).toArray.map fun t => sample xs i t

private def castLane (xs : Streams) (T i : ℕ) :=
  (List.range (T+1)).toArray.map fun t => do
    (Prim.reinterpret .unsigned 0).evalComb (← [(readLane xs T i)[t]?.getD none].mapM id)

private theorem missing_map (l : List ℕ) (f : ℕ → Option TV) (i : ℕ)
    (hi : i ∈ l) (h : f i = none) : (l.map f).mapM id = none := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rcases List.mem_cons.mp hi with rfl | hmem
    · simp [h]
    · simp only [List.map_cons, List.mapM_cons, ih hmem, id_eq]
      cases f a <;> rfl

theorem missing_lane (n i : ℕ) (hi : i < n) (xs : Streams) (T t : ℕ) (ht : t ≤ T)
    (h : sample xs i t = none) : sample (run n xs T) 0 t = none := by
  have ht' : t < T+1 := by omega
  have hcast : (castLane xs T i)[t]?.getD none = none := by
    simp [castLane, readLane, ht', h]
  rw [(all_histories n (by omega) xs T).1]
  unfold busCreateRunStreams
  split
  · obtain rfl : i = 0 := by omega
    exact hcast
  · let f := fun j => (castLane xs T j)[t]?.getD none
    have hm := missing_map (List.range n) f i (List.mem_range.mpr hi) hcast
    let packed := (List.range (T+1)).toArray.map fun u => do
      (Prim.concat n).evalComb (← ((List.range n).map fun j =>
        (castLane xs T j)[u]?.getD none).mapM id)
    change packed[t]?.getD none = none
    unfold f at hm
    simp at hm
    simp [packed, ht', hm]

theorem same_cycle (n : ℕ) (hn : 0 < n) (xs ys : Streams)
    (T U t u : ℕ) (ht : t ≤ T) (hu : u ≤ U)
    (h : ∀ i < n, sample xs i t = sample ys i u) :
    sample (run n xs T) 0 t = sample (run n ys U) 0 u := by
  by_cases hm : ∃ i < n, sample xs i t = none
  · obtain ⟨i, hi, hx⟩ := hm
    rw [missing_lane n i hi xs T t ht hx, missing_lane n i hi ys U u hu ((h i hi).symm.trans hx)]
  · let v := fun i => (sample xs i t).getD ⟨{w := 1}, 0⟩
    have hv : ∀ i < n, sample xs i t = some (v i) := by
      intro i hi
      unfold v
      cases he : sample xs i t with
      | none => exact (hm ⟨i, hi, he⟩).elim
      | some _ => rfl
    rw [raw_value n hn xs T t ht v hv, raw_value n hn ys U u hu v
      (fun i hi => (h i hi).symm.trans (hv i hi))]

/-- Independent field specification and bit positions on the actual runner. -/
theorem complete (n : ℕ) (hn : 0 < n) (xs : Streams) (T t : ℕ) (ht : t ≤ T)
    (v : ℕ → TV) (hx : ∀ i < n, sample xs i t = some (v i))
    (fit : ∀ i < n, 0 < (v i).ty.w ∧ (v i).bits < 2^(v i).ty.w) :
    let lanes := (List.range n).map v
    let widths := lanes.map (·.ty.w)
    ∃ y, sample (run n xs T) 0 t = some y ∧ BusCreateWord lanes y ∧
      ∀ i < n, ∀ j < (v i).ty.w,
        y.bits.testBit ((widths.drop (i+1)).sum + j) = (v i).bits.testBit j := by
  rw [run_eq n xs T 0]
  obtain ⟨y, hy, hw⟩ := busCreate_complete n hn 0 T t xs v ht fit hx
  refine ⟨y, hy, hw, ?_⟩
  intro i hi j hj
  have hh := busCreate_word_bits _ _ hw i (by simpa using hi) j (by simpa [hi] using hj)
  simpa [hi] using hh

theorem productive (n w T : ℕ) (hn : 0 < n) (hw : 0 < w) (a : Arith) (bp : ℤ)
    (bo : Bool) :
    ∃ xs : Streams, ∀ t ≤ T, ∃ y,
      (∀ i < n, sample xs i t = some ⟨⟨w, a, bp, bo⟩, 0⟩) ∧
      sample (run n xs T) 0 t = some y ∧ y.ty.w = n*w := by
  let v : TV := ⟨⟨w, a, bp, bo⟩, 0⟩
  let xs := Array.replicate n (Array.replicate (T+1) (some v))
  refine ⟨xs, ?_⟩
  intro t ht
  have hx : ∀ i < n, sample xs i t = some v := by
    intro i hi
    simp [sample, xs, hi, show t < T+1 by omega]
  obtain ⟨y,hy,hw',_⟩ := complete n hn xs T t ht (fun _ => v) hx
    (fun _ _ => ⟨hw, Nat.pow_pos (by omega)⟩)
  refine ⟨y, hx, hy, ?_⟩
  simp [hw'.1, v]

/-- Initialization through delivery on a cold or stale key. -/
theorem delivery (e : Env) (old : State) (a : Args) (c : NumClass) (n : ℕ)
    (hv : resolve a = .integral c n) (miss : sameState e.hash old.cache a = false)
    (ok : e.interrupted = false) (unique : conflict e.children n = false)
    (off : e.children.force = false) (xs : Streams) (T : ℕ) :
    ∃ g, (init e old "bus_create" a).after.graph = some g ∧
      ((n = 0 ∧ g.blocks = [] ∧ g.wires = [] ∧ g.run xs T = #[]) ∨
       (0 < n ∧ g = bcBase n ∧ g.run xs T = busCreateRunStreams n xs T ∧
        ∀ t ≤ T, ∀ v : ℕ → TV, (∀ i < n, sample xs i t = some (v i)) →
          (∀ i < n, 0 < (v i).ty.w ∧ (v i).bits < 2^(v i).ty.w) →
          ∃ y, sample (g.run xs T) 0 t = some y ∧ BusCreateWord ((List.range n).map v) y)) := by
  rw [rebuild_contract e old a c n hv miss ok unique off]
  refine ⟨drawing n, rfl, ?_⟩
  by_cases hn : n = 0
  · subst n
    exact Or.inl ⟨rfl, zero_cleanup.2.1, zero_cleanup.2.2, empty_run xs T⟩
  have hp : 0 < n := by omega
  refine Or.inr ⟨hp, drawing_exact n hp, (all_histories n hp xs T).1, ?_⟩
  intro t ht v hx fit
  obtain ⟨y,hy,hw,_⟩ := complete n hp xs T t ht v hx fit
  exact ⟨y,hy,hw⟩

end Casper.Fixed.BusCreate

namespace Casper.Fixed.BusCreate
namespace Simulink
open Casper.Simulink Casper.HW

open Casper.Blocks

def inputs (n : Nat) (ty : Nat → Ty) : Ports := ⟨Fin n, fun i => ty i.val, true⟩
def outputs (n : Nat) (ty : Nat → Ty) : Ports :=
  single (packed (((List.range n).map fun i => (ty i).w).sum))

def lane {n : Nat} {ty : Nat → Ty} (x : Stream (inputs n ty)) (t i : Nat) : TV :=
  ⟨ty i, if h : i < n then ((x t).data ⟨i, h⟩).toNat else 0⟩

def encode {n : Nat} {ty : Nat → Ty} (x : Stream (inputs n ty)) (t : Nat) : Streams :=
  (List.range n).toArray.map fun i => Bridge.history (fun k => lane x k i) t

def block (n : Nat) (ty : Nat → Ty) : SimulinkBlock (inputs n ty) (outputs n ty) :=
  Bridge.dataBlock (.ok (drawing n)) encode (fun _ => 0) 0

theorem spec (n : Nat) (ty : Nat → Ty) (hn : 0 < n) (hw : ∀ i < n, 0 < (ty i).w)
    (x : Stream (inputs n ty)) (t : Nat) :
    BusCreateWord ((List.range n).map (lane x t)) (((block n ty).run x t).tv ()) := by
  obtain ⟨y, hy, h, _⟩ := complete n hn (encode x t) t t le_rfl (lane x t)
    (by intro i hi; simp [sample, encode, Bridge.history, hi])
    (by
      intro i hi
      refine ⟨hw i hi, ?_⟩
      simp only [lane, hi, ↓reduceDIte]
      exact ((x t).data ⟨i, hi⟩).isLt)
  have ht : y.ty = (outputs n ty).ty () := by
    rw [h.1, List.map_map]
    rfl
  unfold block
  rw [Bridge.data_exact (q := outputs n ty) (.ok (drawing n)) encode
    (fun _ => 0) 0 x t () y hy ht (by rw [h.1]; exact h.2.1)]
  exact h

theorem sync (n : Nat) (ty : Nat → Ty) : SyncContract (block n ty) 0 :=
  Bridge.data_sync _ _ _ _ rfl rfl

end Simulink
end Casper.Fixed.BusCreate
