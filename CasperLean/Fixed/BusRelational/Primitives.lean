import CasperLean.Fixed.BusDelay.Execution
import CasperLean.Blocks.BusRelationalCompleteDelivery

namespace Casper.Fixed.BusRelational
open Casper.HW Casper.Blocks Casper.HW.Netlist
open BusDelay (traceOf Signal)

def compareAt (r : BusRelation) (l : Nat) (x y : Signal) (t : Nat) :=
  BusCreate.sample (runBlockStreams #[] t (.relational r.mode l) [traceOf x t,traceOf y t]) 0 t

def enabledAt (r : BusRelation) (l : Nat) (x y ce : Signal) (t : Nat) :=
  delayEnInput (enabledRelationalSem r l #[traceOf x t,traceOf y t,traceOf ce t] t) 0 t

theorem compare_exact (r : BusRelation) (l : Nat) (x y : Signal) (t : Nat) :
    compareAt r l x y t = busRelationalDisabledSample r l x y t := by
  unfold compareAt BusCreate.sample
  rw [busRelational_disabled_runBlockStreams _ _ _ _ _ _ _ (Nat.le_refl t)]
  apply busRelational_disabled_congr <;> intro s hs <;> simp [traceOf,show s<t+1 by omega]

theorem enabled_exact (r : BusRelation) (l : Nat) (x y ce : Signal) (t : Nat) :
    enabledAt r l x y ce t =
      servicedOutput l (some ⟨{w:=1,bool:=true},0⟩)
        (fun s => busRelationalCompareSample r (x s) (y s))
        (fun s => match ce s with | some v => v.bits != 0 | none => false) t := by
  unfold enabledAt
  rw [enabledRelationalSem_serviced _ _ _ _ _ (Nat.le_refl t)]
  apply servicedOutput_congr
  · intro s hs
    simp [enabledRelationalCompare,delayEnInput_eq_sample,traceOf,show s<t+1 by omega,
      BusRelation.evalComb,busRelationalCompareSample]
  · intro s hs
    simp [enabledRelationalCE,delayEnInput_eq_sample,traceOf,show s<t+1 by omega]
    rfl

def alignValue (x y : TV) := x.val * 2^(max x.ty.bp y.ty.bp - x.ty.bp).toNat

theorem six_comparisons (x y : TV) (l : Nat) :
    let a := alignValue x y
    let b := alignValue y x
    let bit := fun v : Bool => some (⟨{w:=1,bool:=true},if v then 1 else 0⟩ : TV)
    (Prim.relational "a=b" l).evalComb [x,y] = bit (a = b) ∧
    (Prim.relational "a!=b" l).evalComb [x,y] = bit (a ≠ b) ∧
    (Prim.relational "a<b" l).evalComb [x,y] = bit (a < b) ∧
    (Prim.relational "a>b" l).evalComb [x,y] = bit (a > b) ∧
    (Prim.relational "a<=b" l).evalComb [x,y] = bit (a ≤ b) ∧
    (Prim.relational "a>=b" l).evalComb [x,y] = bit (a ≥ b) := by
  dsimp only [alignValue]
  rw [max_comm y.ty.bp x.ty.bp]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Casper.Fixed.BusRelational
