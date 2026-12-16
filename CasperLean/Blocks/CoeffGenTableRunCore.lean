/- Actual source-order scan certificate for table-mode coeff_gen. -/
import CasperLean.Blocks.CoeffGenTableRunStreams

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def cgtNodes (c : CGTableContext) : List CG :=
  [.rst,.riToC,.w] ++ (if c.p.async then [.en,.dvalid] else []) ++
  (if c.p.misc then [.misci,.misco] else []) ++ [.counter,.slice] ++
  (if c.plan.inorder then [.bitReverse] else []) ++ [.cosin] ++
  (if c.p.async ∧ c.p.misc then [.concat,.slice1,.slice2] else [])

def cgtRank (c : CGTableContext) : CG → ℕ
  | .riToC | .w | .dvalid | .misco => if c.p.async ∧ c.p.misc then 2 else 1
  | .cosin => if c.p.async ∧ c.p.misc then 1 else 0
  | .slice1 | .slice2 => 1
  | _ => 0

def cgtValue (c : CGTableContext) (ins : Array CGTableStream) (T : ℕ) : CG → CGTableOutputs
  | .rst => #[cgtInput ins T 0]
  | .en => #[cgtInput ins T 1]
  | .misci => #[cgtInput ins T (if c.p.async then 2 else 1)]
  | .counter => cgtCounter c ins T
  | .slice => cgtSlice c ins T
  | .bitReverse => cgtReverse c ins T
  | .cosin => cgtCosin c ins T
  | .concat => cgtConcat c ins T
  | .slice1 => cgtSlice1 c ins T
  | .slice2 => cgtSlice2 c ins T
  | .riToC => cgtPack c ins T
  | .w => #[cgtAt (cgtPack c ins T) T 0]
  | .dvalid => #[cgtValid c ins T]
  | .misco => #[cgtMisc c ins T]
  | _ => #[]

def cgtState (c : CGTableContext) (ins : Array CGTableStream) (T pass : ℕ) : RunState :=
  (cgtNodes c).toArray.map fun key => if cgtRank c key < pass then some (cgtValue c ins T key) else none

theorem cgt_length (c : CGTableContext) :
    c.graph.blocks.length = 6+(if c.p.async then 2 else 0)+(if c.p.misc then 2 else 0)+
      (if c.plan.inorder then 1 else 0)+(if c.p.async ∧ c.p.misc then 3 else 0) := by
  cases ha : c.p.async <;> cases hm : c.p.misc <;> cases ho : c.plan.inorder <;>
    simp [CGTableContext.graph,coeffGenTableDrawing,ha,hm,ho]

private theorem cgt_drivers (c : CGTableContext) : runDrivers c.graph =
  if c.p.async then
    if c.p.misc then
      if c.plan.inorder then #[ #[],#[some (10,1),some (10,2)],#[some (1,1)],#[],#[some (12,1)],#[],#[some (13,1)],#[some (0,1),some (3,1)],#[some (7,1)],#[some (8,1)],#[some (9,1),some (11,1)],#[some (3,1),some (5,1)],#[some (10,3)],#[some (10,3)] ]
      else #[ #[],#[some (9,1),some (9,2)],#[some (1,1)],#[],#[some (11,1)],#[],#[some (12,1)],#[some (0,1),some (3,1)],#[some (7,1)],#[some (8,1),some (10,1)],#[some (3,1),some (5,1)],#[some (9,3)],#[some (9,3)] ]
    else if c.plan.inorder then #[ #[],#[some (8,1),some (8,2)],#[some (1,1)],#[],#[some (8,3)],#[some (0,1),some (3,1)],#[some (5,1)],#[some (6,1)],#[some (7,1),some (3,1)] ]
      else #[ #[],#[some (7,1),some (7,2)],#[some (1,1)],#[],#[some (7,3)],#[some (0,1),some (3,1)],#[some (5,1)],#[some (6,1),some (3,1)] ]
  else if c.p.misc then
    if c.plan.inorder then #[ #[],#[some (8,1),some (8,2)],#[some (1,1)],#[],#[some (8,3)],#[some (0,1)],#[some (5,1)],#[some (6,1)],#[some (7,1),some (3,1)] ]
    else #[ #[],#[some (7,1),some (7,2)],#[some (1,1)],#[],#[some (7,3)],#[some (0,1)],#[some (5,1)],#[some (6,1),some (3,1)] ]
  else if c.plan.inorder then #[ #[],#[some (6,1),some (6,2)],#[some (1,1)],#[some (0,1)],#[some (3,1)],#[some (4,1)],#[some (5,1)] ]
    else #[ #[],#[some (5,1),some (5,2)],#[some (1,1)],#[some (0,1)],#[some (3,1)],#[some (4,1)] ] := by
  cases ha : c.p.async <;> cases hm : c.p.misc <;> cases ho : c.plan.inorder <;>
    simp [runDrivers,CGTableContext.graph,coeffGenTableDrawing,ha,hm,ho,
      coeffGenTablePack,coeffGenStaticPack,coeffGenTableReverse,coeffGenTableLookup,
      Netlist.driver,Prim.arity,List.findIdx?_cons,List.find?_cons,List.range_succ]

private def cgtPrims (c : CGTableContext) : Array Prim :=
  ([(Prim.inport 1),coeffGenTablePack,(Prim.outport 1)] ++
    (if c.p.async then [(Prim.inport 2),(Prim.outport 2)] else []) ++
    (if c.p.misc then [(Prim.inport (if c.p.async then 3 else 2)),
      (Prim.outport (if c.p.async then 3 else 2))] else []) ++
    [(Prim.counter {w := c.plan.tableBits+c.p.stepPeriod,rst:=true,en:=c.p.async}),
      (Prim.sliceU c.plan.tableBits 0 false)] ++
    (if c.plan.inorder then [coeffGenTableReverse c.plan] else []) ++
    [coeffGenTableLookup c.p c.plan c.override] ++
    (if c.p.async ∧ c.p.misc then [(Prim.concat 2),(Prim.sliceU 1 0 false),(Prim.sliceT (-1) 0)] else [])).toArray

private theorem cgt_prim (c : CGTableContext) (i : ℕ) :
    runPrim c.graph i = (cgtPrims c)[i]?.getD (.inport 0) := by
  cases ha : c.p.async <;> cases hm : c.p.misc <;> cases ho : c.plan.inorder <;>
    simp [runPrim,cgtPrims,CGTableContext.graph,coeffGenTableDrawing,ha,hm,ho]


private theorem cgt_in_arity (i : ℕ) : (Prim.inport i).arity = 0 := rfl
private theorem cgt_out_arity (i : ℕ) : (Prim.outport i).arity = 1 := rfl
private theorem cgt_sliceU_arity (n : ℕ) (b : ℤ) (x : Bool) : (Prim.sliceU n b x).arity = 1 := rfl
private theorem cgt_sliceT_arity (a b : ℤ) : (Prim.sliceT a b).arity = 1 := rfl
private theorem cgt_concat_arity (n : ℕ) : (Prim.concat n).arity = n := rfl
private theorem cgt_counter_arity (w : ℕ) (en : Bool) :
    (Prim.counter {w:=w,rst:=true,en:=en}).arity = if en then 2 else 1 := by cases en <;> rfl

private theorem cgt_pack_arity : coeffGenTablePack.arity = 2 := rfl
private theorem cgt_reverse_arity (c : CGTableContext) : (coeffGenTableReverse c.plan).arity = 1 := rfl
private theorem cgt_lookup_arity (c : CGTableContext) : (coeffGenTableLookup c.p c.plan c.override).arity =
    if c.p.misc ∨ c.p.async then 2 else 1 := rfl

set_option maxHeartbeats 1600000 in
theorem cgt_scan0 (c : CGTableContext) (ins : Array CGTableStream) (T : ℕ) :
    runScan c.graph ins T (Array.replicate c.graph.blocks.length none) = (cgtState c ins T 1,true) := by
  have h0 : runBlockStreams ins T (.inport 1) [] = #[cgtInput ins T 0] := rfl
  have h1 : runBlockStreams ins T (.inport 2) [] = #[cgtInput ins T 1] := rfl
  have h2 : runBlockStreams ins T (.inport 3) [] = #[cgtInput ins T 2] := rfl
  rw [runScan_eq_foldl,cgt_length]
  cases ha : c.p.async <;> cases hm : c.p.misc <;> cases ho : c.plan.inorder <;>
    simp [ha,hm,ho,runStep,runInputs,cgt_prim,cgtPrims,cgt_drivers,cgt_in_arity,cgt_out_arity,cgt_sliceU_arity,cgt_sliceT_arity,
      cgt_concat_arity,cgt_counter_arity,cgt_pack_arity,cgt_reverse_arity,cgt_lookup_arity,
      h0,h1,h2,cgtState,cgtNodes,cgtRank,cgtValue,cgtCounter,cgtSlice,cgtReverse,cgtAddress,cgtCosin,
      cgtConcat,cgtAt,cgtNone,List.range_succ,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      show (Array.replicate 6 none : RunState) = #[none,none,none,none,none,none] from rfl,
      show (Array.replicate 7 none : RunState) = #[none,none,none,none,none,none,none] from rfl,
      show (Array.replicate 8 none : RunState) = #[none,none,none,none,none,none,none,none] from rfl,
      show (Array.replicate 9 none : RunState) = #[none,none,none,none,none,none,none,none,none] from rfl,
      show (Array.replicate 13 none : RunState) = #[none,none,none,none,none,none,none,none,none,none,none,none,none] from rfl,
      show (Array.replicate 14 none : RunState) = #[none,none,none,none,none,none,none,none,none,none,none,none,none,none] from rfl,      ]


set_option maxHeartbeats 1600000 in
theorem cgt_scan1 (c : CGTableContext) (ins : Array CGTableStream) (T : ℕ) :
    runScan c.graph ins T (cgtState c ins T 1) = (cgtState c ins T 2,true) := by
  have hout (n : ℕ) (x : CGTableStream) : runBlockStreams ins T (.outport n) [x] = #[x] := rfl
  rw [runScan_eq_foldl,cgt_length]
  cases ha : c.p.async <;> cases hm : c.p.misc <;> cases ho : c.plan.inorder <;>
    simp [ha,hm,ho,runStep,runInputs,cgt_prim,cgtPrims,cgt_drivers,
      cgt_out_arity,cgt_sliceU_arity,cgt_sliceT_arity,
      cgt_pack_arity,cgt_lookup_arity,hout,cgtState,cgtNodes,cgtRank,cgtValue,
      cgtCounter,cgtSlice,cgtReverse,cgtAddress,cgtCosin,cgtConcat,cgtSlice1,cgtSlice2,
      cgtPack,cgtValid,cgtMisc,cgtAt,cgtNone,List.range_succ,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

set_option maxHeartbeats 1600000 in
theorem cgt_scan2 (c : CGTableContext) (ins : Array CGTableStream) (T : ℕ)
    (ha : c.p.async = true) (hm : c.p.misc = true) :
    runScan c.graph ins T (cgtState c ins T 2) = (cgtState c ins T 3,true) := by
  have hout (n : ℕ) (x : CGTableStream) : runBlockStreams ins T (.outport n) [x] = #[x] := rfl
  rw [runScan_eq_foldl,cgt_length]
  cases ho : c.plan.inorder <;>
    simp [ha,hm,ho,runStep,runInputs,cgt_prim,cgtPrims,cgt_drivers,
      cgt_out_arity,
      cgt_pack_arity,hout,cgtState,cgtNodes,cgtRank,cgtValue,
      cgtCounter,cgtSlice,cgtReverse,cgtAddress,cgtCosin,cgtConcat,cgtSlice1,cgtSlice2,
      cgtPack,cgtValid,cgtMisc,cgtAt,cgtNone,List.range_succ,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

end Casper.Blocks
