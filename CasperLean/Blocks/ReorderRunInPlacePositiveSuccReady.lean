/- Inert successor pass once all candidate source cells are computed. -/
import CasperLean.Blocks.ReorderRunInPlaceTrace
import CasperLean.Blocks.ReorderRunInPlacePrefix
import CasperLean.Blocks.ReorderRunInPlacePositiveEquations
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem reorderInPlacePositiveExpected_ready (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s i : ℕ) (hs : s≤T)
    (hi : i∈reorderInPlaceActiveNodes b) :
    (((reorderInPlacePositiveExpected map ml bl fl b ins T (s+1))[i]!)[0]!)[s]!.isSome = true := by
  cases b with
  | false =>
    simp [reorderInPlaceActiveNodes,reorderInPlaceExtra] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [reorderInPlacePositiveExpected,reorderInPlaceExtra,sdrPast,
        show s<T+1 by omega]
  | true =>
    simp [reorderInPlaceActiveNodes,reorderInPlaceExtra] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [reorderInPlacePositiveExpected,reorderInPlaceExtra,sdrPast,
        show s<T+1 by omega]

theorem reorderInPlaceVisit_ready (prim : ℕ → Prim) (drv : SDRDrivers) (T : ℕ) (st : RunState)
    (R : Array Bool) (s : ℕ) (v : SDRTrace) (changed : Bool) (i : ℕ)
    (h : (((v[i]!)[0]!)[s]!).isSome = true) :
    sdrVisit prim drv T st R s (v,changed) i = .yield (v,changed) := by
  simp [sdrVisit,h]

private theorem forIn_fixed' {α β : Type} (xs : List α) (s : β)
    (f : α → β → Id (ForInStep β)) (hf : ∀ x∈xs, f x s=.yield s) :
    forIn xs s f=(pure s : Id β) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,hf x (by simp)]
    exact ih (fun y hy => hf y (by simp [hy]))

/-- A fully computed candidate cycle makes the real source pass inert. -/
theorem reorderInPlacePass_positive_stop (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s : ℕ) (hs : s≤T) :
    reorderInPlacePass map ml bl fl b ins T s
      (reorderInPlacePositiveExpected map ml bl fl b ins T (s+1)) =
      (reorderInPlacePositiveExpected map ml bl fl b ins T (s+1),false) := by
  unfold reorderInPlacePass
  apply forIn_fixed'
  intro i hi
  exact reorderInPlaceVisit_ready _ _ _ _ _ _ _ _ _
    (reorderInPlacePositiveExpected_ready map ml bl fl b ins T s i hs hi)

end Casper.Blocks
