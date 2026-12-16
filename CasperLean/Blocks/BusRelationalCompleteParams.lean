import CasperLean.Blocks.BusExpandComplete
import CasperLean.Blocks.BusRelationalProofs

namespace Casper.Blocks
open Casper.HW

/-- MATLAB row-vector `if a<=0 | b<=0`: scalar expansion, then NONEMPTY all.
This is deliberately neither `.any` nor `all(a) || all(b)`: crossed masks matter.
This adapter represents resolved ROW vectors. MATLAB array orientation/evaluation
and prior mutable drawings are external bridges. Every legal configured graph
from other orientations instantiates the universal checked effective graph API. -/
def busRelationalWidthShutdown (as bs : List ℤ) : Except String Bool :=
  if as.length=bs.length then .ok (!as.isEmpty && (as.zip bs).all (fun p => p.1≤0 || p.2≤0))
  else if as.length=1 then .ok (!bs.isEmpty && bs.all (fun b => as.getD 0 0≤0 || b≤0))
  else if bs.length=1 then .ok (!as.isEmpty && as.all (fun a => a≤0 || bs.getD 0 0≤0))
  else .error "Arrays have incompatible sizes for relational width comparison"

def busRelationalDecodeMode : String → Except String BusRelation
  | "a=b" => .ok .eq
  | "a!=b" => .ok .ne
  | "a<b" => .ok .lt
  | "a>b" => .ok .gt
  | "a<=b" => .ok .le
  | "a>=b" => .ok .ge
  | _ => .error "Invalid relational comparison mode"

structure BusRelationalChecked where
  a : List BusExpandCheckedLane
  b : List BusExpandCheckedLane
  aNonempty : 0<a.length
  bNonempty : 0<b.length
  aKept : ∀ l∈a, l.val.kind≠.ignored
  bKept : ∀ l∈b, l.val.kind≠.ignored
  relation : BusRelation

def BusRelationalChecked.components (r : BusRelationalChecked) : ℕ := max r.a.length r.b.length

theorem BusRelationalChecked.components_positive (r : BusRelationalChecked) : 0<r.components := by
  exact lt_of_lt_of_le r.aNonempty (Nat.le_max_left _ _)

/-- Source early-return state is distinct from initialization ERROR. Canonical
fresh cleared/unwired drawings expose no configured dataflow; mutable preexisting
unwired blocks remain a separate raw-state bridge, never a claimed normal run. -/
inductive BusRelationalResolved where
  | cleared
  | unwired
  | configured (r : BusRelationalChecked)

def busRelationalFullResolve (p : BusRelationalP) : Except String BusRelationalResolved := do
  if ← busRelationalWidthShutdown p.nBitsA p.nBitsB then return .cleared
  let la := [p.nBitsA.length,p.binPtA.length,p.typeA.length]
  let lb := [p.nBitsB.length,p.binPtB.length,p.typeB.length]
  let unique := (la++lb).eraseDups.mergeSort (·≤·)
  if unique.length>2 ∨ (unique.length=2 ∧ unique.head?≠some 1) then return .unwired
  let ca := la.foldl max 0
  let cb := lb.foldl max 0
  let comp := max ca cb
  if comp%ca≠0 ∨ comp%cb≠0 then throw "Replication factors must be integers"
  let wa ← repTo p.nBitsA ca
  let ba ← repTo p.binPtA ca
  let ta ← repTo p.typeA ca
  let wb ← repTo p.nBitsB cb
  let bb ← repTo p.binPtB cb
  let tb ← repTo p.typeB cb
  let a ← busExpandDecodeVector wa ba ta
  let b ← busExpandDecodeVector wb bb tb
  if ha : ∀ l∈a, l.val.kind≠.ignored then
    if hb : ∀ l∈b, l.val.kind≠.ignored then
      let mode ← busRelationalDecodeMode p.mode
      if hna : 0<a.length then
        if hnb : 0<b.length then return .configured ⟨a,b,hna,hnb,ha,hb,mode⟩
        else throw "Input b has no components"
      else throw "Input a has no components"
    else throw "Invalid Simulink object name: b_debus port after discarded division"
  else throw "Invalid Simulink object name: a_debus port after discarded division"

/-- Source broadcast and vector-if branches are demonstrably nontrivial. -/
theorem busRelational_shutdown_examples :
    busRelationalWidthShutdown [0,1] [1,0]=.ok true ∧
    busRelationalWidthShutdown [0,1] [1,1]=.ok false ∧
    busRelationalWidthShutdown [] []=.ok false ∧
    busRelationalWidthShutdown [1,1] [1,1,1]=
      .error "Arrays have incompatible sizes for relational width comparison" := by decide

/-- The complete represented raw-mask partition has no output/step premise. -/
theorem busRelational_configuration_partition (p : BusRelationalP) :
    (∃ err, busRelationalFullResolve p=.error err) ∨
    busRelationalFullResolve p=.ok .cleared ∨
    busRelationalFullResolve p=.ok .unwired ∨
    ∃ r, busRelationalFullResolve p=.ok (.configured r) := by
  cases h : busRelationalFullResolve p with
  | error err => exact Or.inl ⟨err,rfl⟩
  | ok result =>
    cases result with
    | cleared => exact Or.inr (Or.inl rfl)
    | unwired => exact Or.inr (Or.inr (Or.inl rfl))
    | configured r => exact Or.inr (Or.inr (Or.inr ⟨r,rfl⟩))

end Casper.Blocks
