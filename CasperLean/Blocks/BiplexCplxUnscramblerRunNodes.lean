/- Named source nodes, indices and actual dependencies of the unscrambler. -/
import CasperLean.Blocks.BiplexCplxUnscramblerRunStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def bcurKeys (async : Bool) : List BiplexCplxUnscramblerV :=
  [.even,.odd,.sync] ++ (if async then [.en] else []) ++
  [.counter,.constant1,.relational,.convert,.barrel,.reorder,.reorder1,.term0,
   .constant2,.counter1,.relational1,.convert1,.barrel1,.pol1,.pol2,.syncOut] ++
  if async then [.valid] else [.term1,.term2,.enableConst]

def bcurPrim (p : BiplexCplxUnscramblerP) : BiplexCplxUnscramblerV → Prim
  | .even => .inport 1 | .odd => .inport 2 | .sync => .inport 3 | .en => .inport 4
  | .counter | .counter1 => bcuCounter p
  | .constant1 | .constant2 => bcuThreshold p
  | .relational | .relational1 => .relational "a<=b" 0
  | .convert | .convert1 => bcuConvert
  | .barrel | .barrel1 => bcuBarrelPrim p
  | .reorder => bcuReorderPrim p false | .reorder1 => bcuReorderPrim p true
  | .term0 | .term1 | .term2 => .sink "Terminator" []
  | .pol1 => .outport 1 | .pol2 => .outport 2 | .syncOut => .outport 3
  | .valid => .outport 4 | .enableConst => bcuEnableConstant p

def bcurIndex (async : Bool) : BiplexCplxUnscramblerV → ℕ
  | .even => 0 | .odd => 1 | .sync => 2 | .en => 3
  | .counter => if async then 4 else 3 | .constant1 => if async then 5 else 4
  | .relational => if async then 6 else 5 | .convert => if async then 7 else 6
  | .barrel => if async then 8 else 7 | .reorder => if async then 9 else 8
  | .reorder1 => if async then 10 else 9 | .term0 => if async then 11 else 10
  | .constant2 => if async then 12 else 11 | .counter1 => if async then 13 else 12
  | .relational1 => if async then 14 else 13 | .convert1 => if async then 15 else 14
  | .barrel1 => if async then 16 else 15 | .pol1 => if async then 17 else 16
  | .pol2 => if async then 18 else 17 | .syncOut => if async then 19 else 18
  | .valid => 20 | .term1 => 19 | .term2 => 20 | .enableConst => 21

/-- Source input dependencies in physical-port order. -/
def bcurDeps (async : Bool) : BiplexCplxUnscramblerV → List (BiplexCplxUnscramblerV × ℕ)
  | .even | .odd | .sync | .en | .constant1 | .constant2 | .enableConst => []
  | .counter => [(.sync,1)] ++ if async then [(.en,1)] else []
  | .relational => [(.constant1,1),(.counter,1)]
  | .convert => [(.relational,1)]
  | .barrel => [(.convert,1),(.sync,1),(.even,1),(.odd,1)] ++ if async then [(.en,1)] else []
  | .reorder => [(.barrel,1),(if async then .barrel else .enableConst,if async then 4 else 1),(.barrel,2)]
  | .reorder1 => [(.barrel,1),(if async then .barrel else .enableConst,if async then 4 else 1),(.barrel,3)]
  | .term0 => [(.reorder1,1)]
  | .counter1 => [(.reorder,1)] ++ if async then [(.reorder,2)] else []
  | .relational1 => [(.constant2,1),(.counter1,1)]
  | .convert1 => [(.relational1,1)]
  | .barrel1 => [(.convert1,1),(.reorder,1),(.reorder,3),(.reorder1,3)] ++
      if async then [(.reorder1,2)] else []
  | .pol1 => [(.barrel1,2)] | .pol2 => [(.barrel1,3)] | .syncOut => [(.barrel1,1)]
  | .valid => [(.barrel1,4)] | .term1 => [(.reorder1,2)] | .term2 => [(.reorder,2)]

/-- The named table is exactly the block list in the source-created drawing. -/
theorem bcurRaw_blocks (p : BiplexCplxUnscramblerP) :
    (biplexCplxUnscramblerRaw p).blocks=(bcurKeys p.async).map fun k => (k,bcurPrim p k) := by
  cases hp : p.async <;> simp [biplexCplxUnscramblerRaw,bcurKeys,bcurPrim,hp]

@[simp] theorem bcurKeys_length (async : Bool) :
    (bcurKeys async).length=if async then 21 else 22 := by
  cases async <;> rfl

theorem bcurKeys_index (async : Bool) (key : BiplexCplxUnscramblerV)
    (hk : key∈bcurKeys async) : (bcurKeys async)[bcurIndex async key]?=some key := by
  cases async <;> cases key <;> simp [bcurKeys,bcurIndex] at *

theorem bcurKeys_at (async : Bool) (i : ℕ) (hi : i<(bcurKeys async).length) :
    ((bcurKeys async)[i]?).map (bcurIndex async)=some i := by
  cases async <;> simp only [bcurKeys_length,Bool.false_eq_true,↓reduceIte] at hi
  all_goals interval_cases i <;> simp [bcurKeys,bcurIndex]

theorem bcurPrim_at (p : BiplexCplxUnscramblerP) (key : BiplexCplxUnscramblerV)
    (hk : key∈bcurKeys p.async) :
    runPrim (biplexCplxUnscramblerRaw p) (bcurIndex p.async key)=bcurPrim p key := by
  simp [runPrim,bcurRaw_blocks,bcurKeys_index p.async key hk]

theorem bcurValues_size (p : BiplexCplxUnscramblerP) (ins : Array BcuStream) (T : ℕ) :
    (bcurValues p ins T).size=(biplexCplxUnscramblerRaw p).blocks.length := by
  simp [bcurValues]

theorem bcurValues_get (p : BiplexCplxUnscramblerP) (ins : Array BcuStream) (T : ℕ)
    (key : BiplexCplxUnscramblerV) (hk : key∈bcurKeys p.async) :
    (bcurValues p ins T)[bcurIndex p.async key]?=some (bcurValue p ins T key) := by
  simp [bcurValues,bcurRaw_blocks,bcurKeys_index p.async key hk]

/-- Every referenced source block is present in its corresponding branch. -/
theorem bcurDeps_mem (async : Bool) (key : BiplexCplxUnscramblerV)
    (hk : key∈bcurKeys async) (v : BiplexCplxUnscramblerV × ℕ) (hv : v∈bcurDeps async key) :
    v.1∈bcurKeys async := by
  cases async <;> cases key <;> simp [bcurKeys,bcurDeps] at hk hv ⊢ <;> aesop

theorem bcurDeps_length (p : BiplexCplxUnscramblerP) (key : BiplexCplxUnscramblerV)
    (hk : key∈bcurKeys p.async) : (bcurDeps p.async key).length=(bcurPrim p key).arity := by
  cases hp : p.async <;> cases key <;> simp [bcurKeys,hp] at hk
  all_goals simp [bcurDeps,bcurPrim,bcuCounter,bcuThreshold,bcuBarrelPrim,bcuReorderPrim,
    bcuConvert,bcuEnableConstant,Prim.arity,hp]

/-- Each compiled driver row is exactly the source dependency list. -/
theorem bcurDrivers_row (p : BiplexCplxUnscramblerP) (key : BiplexCplxUnscramblerV)
    (hk : key∈bcurKeys p.async) :
    (runDrivers (biplexCplxUnscramblerRaw p))[bcurIndex p.async key]?=
      some ((bcurDeps p.async key).toArray.map fun v => some (bcurIndex p.async v.1,v.2)) := by
  rw [bcurDrivers_eq]
  cases hp : p.async <;> cases key <;> simp [bcurKeys,hp] at hk
  all_goals simp [bcurDrivers,bcurIndex,bcurDeps]

end Casper.Blocks
