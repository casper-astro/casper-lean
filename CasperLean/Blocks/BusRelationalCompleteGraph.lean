import CasperLean.Blocks.BusRelationalCompleteParams
import CasperLean.Blocks.BusRelationalCompleteEnable
import CasperLean.Core.IndexedRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Exact topological source-node indices. Optional ports retain source numbering. -/
structure BusRelationalLayout where
  count : ℕ
  enabled : Bool
  misc : Bool

def BusRelationalLayout.e (l : BusRelationalLayout) : ℕ := if l.enabled then 1 else 0
def BusRelationalLayout.m (l : BusRelationalLayout) : ℕ := if l.misc then 1 else 0
def BusRelationalLayout.splitA (l : BusRelationalLayout) : ℕ := 2+l.e+l.m
def BusRelationalLayout.splitB (l : BusRelationalLayout) : ℕ := 3+l.e+l.m
def BusRelationalLayout.splitEn (l : BusRelationalLayout) : ℕ := 4+l.e+l.m
def BusRelationalLayout.first (l : BusRelationalLayout) : ℕ := 4+2*l.e+l.m
def BusRelationalLayout.delayMisc (l : BusRelationalLayout) : ℕ := l.first+l.count
def BusRelationalLayout.pack (l : BusRelationalLayout) : ℕ := l.first+l.count+l.m
def BusRelationalLayout.out (l : BusRelationalLayout) : ℕ := l.pack+1
def BusRelationalLayout.miscOut (l : BusRelationalLayout) : ℕ := l.pack+2
def BusRelationalLayout.size (l : BusRelationalLayout) : ℕ := l.pack+2+l.m

def busRelationalCompleteLayout (r : BusRelationalChecked) (p : BusRelationalP) : BusRelationalLayout :=
  ⟨r.components,p.en,p.misc⟩

def busRelationalCompleteSplit (ls : List BusExpandCheckedLane) : Prim :=
  debusPrim (ls.map fun l => (l.val.width:ℤ)) (ls.map fun l => l.val.bp)
    (ls.map fun l => l.val.kind.code) bracketNum

def busRelationalCompleteEnSplit (n : ℕ) : Prim :=
  .lib "casper_library_flow_control/bus_expand"
    [("mode","divisions of equal size"),("outputNum",toString n),
     ("outputWidth","1"),("outputBinaryPt","0"),("outputArithmeticType","2")]
    1 n (Netlist.sem 64 (busExpand ⟨true,n,[1],[0],[2]⟩))

/-- Every source primitive, including actual three-input enabled child callback. -/
def busRelationalCompletePrim (r : BusRelationalChecked) (p : BusRelationalP) (i : ℕ) : Prim :=
  let l := busRelationalCompleteLayout r p
  if i=0 then .inport 1
  else if i=1 then .inport 2
  else if l.enabled && decide (i=2) then .inport 3
  else if l.misc && decide (i=2+l.e) then .inport (3+l.e)
  else if i=l.splitA then busRelationalCompleteSplit r.a
  else if i=l.splitB then busRelationalCompleteSplit r.b
  else if l.enabled && decide (i=l.splitEn) then busRelationalCompleteEnSplit l.count
  else if l.first ≤ i ∧ i < l.first+l.count then
    if l.enabled then enabledRelational r.relation p.latency else .relational r.relation.mode p.latency
  else if l.misc && decide (i=l.delayMisc) then .delay p.latency true
  else if i=l.pack then bussifyPrim l.count
  else if i=l.out then .outport 1
  else if l.misc && decide (i=l.miscOut) then .outport 2
  else .inport 0

def busRelationalCompletePrims (r : BusRelationalChecked) (p : BusRelationalP) : Array Prim :=
  (List.range (busRelationalCompleteLayout r p).size).toArray.map (busRelationalCompletePrim r p)

/-- Source add_line calls, with scalar/vector component broadcasting and the
independent per-lane Boolean CE input when enabled. No driver is guessed. -/
def busRelationalCompleteDrivers (r : BusRelationalChecked) (p : BusRelationalP) : IndexedDrivers := fun i j =>
  let l := busRelationalCompleteLayout r p
  if i=l.splitA ∧ j=0 then some (0,1)
  else if i=l.splitB ∧ j=0 then some (1,1)
  else if l.enabled && decide (i=l.splitEn ∧ j=0) then some (2,1)
  else if l.first ≤ i ∧ i < l.first+l.count then
    if j=0 then some (l.splitA,(i-l.first)%r.a.length+1)
    else if j=1 then some (l.splitB,(i-l.first)%r.b.length+1)
    else if l.enabled && decide (j=2) then some (l.splitEn,i-l.first+1)
    else none
  else if l.misc && decide (i=l.delayMisc ∧ j=0) then some (2+l.e,1)
  else if i=l.pack ∧ j < l.count then some (l.first+j,1)
  else if i=l.out ∧ j=0 then some (l.pack,1)
  else if l.misc && decide (i=l.miscOut ∧ j=0) then some (l.delayMisc,1)
  else none

/-- Names bind indexed internal identities to the pinned MATLAB constructor. -/
def busRelationalCompleteName (r : BusRelationalChecked) (p : BusRelationalP) (i : ℕ) : String :=
  let l := busRelationalCompleteLayout r p
  if i=0 then "a"
  else if i=1 then "b"
  else if l.enabled && decide (i=2) then "en"
  else if l.misc && decide (i=2+l.e) then "misci"
  else if i=l.splitA then "a_debus"
  else if i=l.splitB then "b_debus"
  else if l.enabled && decide (i=l.splitEn) then "en_debus"
  else if l.first ≤ i ∧ i < l.first+l.count then "relational"++toString (i-l.first+1)
  else if l.misc && decide (i=l.delayMisc) then "dmisc"
  else if i=l.pack then "bussify"
  else if i=l.out then r.relation.mode
  else if l.misc && decide (i=l.miscOut) then "misco"
  else ""

def busRelationalCompleteDrawing (r : BusRelationalChecked) (p : BusRelationalP) : Netlist ℕ :=
  indexedDrawing (busRelationalCompletePrims r p) (busRelationalCompleteDrivers r p)
    (busRelationalCompleteName r p)

/-- Pure wiring-order fact, proved from source indices rather than an assumed
local step/output law. Optional source ports and every latency are covered. -/
theorem busRelational_complete_topological (r : BusRelationalChecked) (p : BusRelationalP) :
    IndexedTopological (busRelationalCompletePrims r p) (busRelationalCompleteDrivers r p) := by
  cases he : p.en <;> cases hm : p.misc
  all_goals
    intro i hi j hj s q hd
    unfold busRelationalCompleteDrivers at hd
    simp only [busRelationalCompleteLayout,BusRelationalLayout.splitA,BusRelationalLayout.splitB,
      BusRelationalLayout.splitEn,BusRelationalLayout.first,BusRelationalLayout.delayMisc,
      BusRelationalLayout.pack,BusRelationalLayout.out,BusRelationalLayout.miscOut,
      BusRelationalLayout.e,BusRelationalLayout.m,he,hm,Bool.false_eq_true,
      ite_true,ite_false,Bool.false_and,Bool.true_and] at hd
    split_ifs at hd <;> simp_all only [Option.some.injEq,Prod.mk.injEq,
      reduceCtorEq,decide_eq_true_eq,Bool.and_eq_true] <;> omega

/-- Actual optimized run equals forward execution of the explicit source graph;
all primitive/child proofs remain to be instantiated in independent word laws. -/
theorem busRelational_complete_forward (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (busRelationalCompleteDrawing r p).run ins T =
      runCollect (busRelationalCompleteDrawing r p) T
        ((forwardPrefix (busRelationalCompleteDrawing r p) ins T
          (busRelationalCompleteLayout r p).size).map some) := by
  have hn : 0<(busRelationalCompletePrims r p).size := by
    simp [busRelationalCompletePrims,BusRelationalLayout.size,BusRelationalLayout.pack]
  simpa [busRelationalCompleteDrawing,busRelationalCompletePrims] using
    indexedDrawing_run (busRelationalCompletePrims r p) (busRelationalCompleteDrivers r p)
      (busRelationalCompleteName r p) ins T (busRelational_complete_topological r p) hn

end Casper.Blocks
