/- Exact scalar source-mask form of butterfly bus_scale. -/
import CasperLean.Blocks.BusScaleRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Source butterfly mask, with scalar binary point, signedness and factor. -/
def busScaleButterflyParams (n w : ℕ) (bp : ℤ) : BusScaleP :=
  ⟨List.replicate (2*n) (w : ℤ),[bp],[1],[-1],true,false⟩

/-- Explicit semantic lane representing the source's factor minus one. -/
def busScaleButterflyLane (w : ℕ) (bp : ℤ) : BusScaleLane :=
  ⟨⟨w,bp,true⟩,-1⟩

private theorem bsr_count_vector_scalar (k : ℕ) (hk : 0 < k) :
    compCount [k,1,1,1] "input" = .ok k := by
  by_cases h : k = 1
  · subst k
    simp [compCount,List.eraseDups_cons]
    rfl
  · have hgt : ¬ k ≤ 1 := by omega
    have hne : 1 ≠ k := Ne.symm h
    simp [compCount,List.eraseDups_cons,hne,hgt]
    rfl

/-- Scalar source mask and explicit vector generate exactly the same graph. -/
theorem busScaleButterfly_eq_explicit (n w : ℕ) (hn : 0 < n) (bp : ℤ) :
    busScale (busScaleButterflyParams n w bp) =
      busScale (busScaleParams (List.replicate (2*n) (busScaleButterflyLane w bp)) true false) := by
  have hk : 0 < 2*n := by omega
  have hr (v : ℤ) : repTo (List.replicate (2*n) v) (2*n) =
      .ok (List.replicate (2*n) v) := repTo_of_length _ _ hk (by simp)
  simp [busScale,busScaleButterflyParams,busScaleParams,busScaleButterflyLane,
    bsr_count_vector_scalar _ hk,compCount_four,repTo_singleton,hr,
    Nat.ne_of_gt hk,Bind.bind,Except.bind,pure,Except.pure]
/-- Four physical real components per butterfly parameter lane after complex expansion. -/
def busScaleButterflyLanes (n w : ℕ) (bp : ℤ) : List BusScaleLane :=
  List.replicate (4*n) (busScaleButterflyLane w bp)

private theorem bsr_dup_replicate (k : ℕ) (l : BusScaleLane) :
    busScaleExpanded (List.replicate k l) true = List.replicate (2*k) l := by
  simp only [busScaleExpanded,ite_true]
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ,ih,show 2*(k+1)=2+2*k by omega,List.replicate_add]

private theorem bsr_butterfly_expanded (n w : ℕ) (bp : ℤ) :
    busScaleExpanded (List.replicate (2*n) (busScaleButterflyLane w bp)) true =
      busScaleButterflyLanes n w bp := by
  simp [busScaleButterflyLanes,bsr_dup_replicate,show 2*(2*n)=4*n by omega]

/-- The actual source scalar mask reaches the explicit generated drawing. -/
theorem busScaleButterfly_generate (n w : ℕ) (hn : 0 < n) (bp : ℤ) :
    busScale (busScaleButterflyParams n w bp) =
      .ok (busScaleDrawing (busScaleButterflyLanes n w bp) false) := by
  rw [busScaleButterfly_eq_explicit n w hn bp,
    busScale_generate _ true false (by simp; omega),bsr_butterfly_expanded]

/-- Exact optional streams for the original scalar butterfly mask. -/
theorem busScaleButterfly_sem (n w : ℕ) (hn : 0 < n) (bp : ℤ)
    (fuel T : ℕ) (ins : Array BusScaleRunStream) :
    Netlist.sem fuel (busScale (busScaleButterflyParams n w bp)) ins T =
      busScaleRunStreams (busScaleButterflyLanes n w bp) false ins T := by
  rw [busScaleButterfly_generate n w hn bp]
  exact busScaleDrawing_run _ false ins T

/-- The physical output width has four component words. -/
theorem busScaleButterfly_widths (n w : ℕ) (bp : ℤ) :
    busScaleWidths (busScaleButterflyLanes n w bp) = List.replicate (4*n) w := by
  simp [busScaleWidths,busScaleButterflyLanes,busScaleButterflyLane]

/-- Current present input produces exactly its low packed bits; factor minus one
changes the internal binary point but never shifts raw output bits. -/
theorem busScaleButterfly_sem_value (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (fuel T t : ℕ) (ins : Array BusScaleRunStream)
    (v : TV) (ht : t ≤ T) (hwidth : v.ty.w = 4*n*w)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ((Netlist.sem fuel (busScale (busScaleButterflyParams n w bp)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := 4*n*w},v.bits % 2^(4*n*w)⟩ := by
  rw [busScaleButterfly_eq_explicit n w hn bp]
  have hlen : 0 < (List.replicate (2*n) (busScaleButterflyLane w bp)).length := by simp; omega
  have hv : ∀ l ∈ List.replicate (2*n) (busScaleButterflyLane w bp), l.Valid := by
    intro l hl
    have he : l = busScaleButterflyLane w bp := by simpa [Nat.ne_of_gt hn] using hl
    subst l
    exact ⟨hw,hbp⟩
  have hwidth' : v.ty.w = (busScaleWidths
      (busScaleExpanded (List.replicate (2*n) (busScaleButterflyLane w bp)) true)).sum := by
    simpa [bsr_butterfly_expanded,busScaleButterfly_widths] using hwidth
  have h := busScale_sem_value _ true false hlen hv fuel T t ins v ht hwidth' hx
  simpa [bsr_butterfly_expanded,busScaleOutput,busScaleButterfly_widths] using h

/-- A fitted raw input word is preserved bit for bit at the physical output. -/
theorem busScaleButterfly_sem_fitted (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (fuel T t : ℕ) (ins : Array BusScaleRunStream)
    (v : TV) (ht : t ≤ T) (hwidth : v.ty.w = 4*n*w)
    (hfit : v.bits < 2^(4*n*w))
    (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ((Netlist.sem fuel (busScale (busScaleButterflyParams n w bp)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := 4*n*w},v.bits⟩ := by
  rw [busScaleButterfly_sem_value n w hn hw bp hbp fuel T t ins v ht hwidth hx]
  simp [Nat.mod_eq_of_lt hfit]


end Casper.Blocks
