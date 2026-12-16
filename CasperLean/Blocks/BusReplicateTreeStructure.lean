import CasperLean.Blocks.BusReplicateShallowRunProofs
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks
open Casper.HW

private def brtName : BR → String
  | .inp => "in" | .misci => "misci" | .din s r => s!"din{s}_{r}" | .dmisc => "dmisc"
  | .bussify => "bussify" | .out => "out" | .misco => "misco"

/-- The exact Float-derived fanout used by the initializer at stage `s`. -/
def busReplicateTreeFanout (p : BusReplicateP) (s : ℕ) : ℕ :=
  if s = 0 then p.rps.floor.toUInt64.toNat else p.rps.ceil.toUInt64.toNat

/-- Exact number of copies emitted by one stage from `prev` sources. -/
def busReplicateTreeReq (p : BusReplicateP) (s prev : ℕ) : ℕ :=
  if s = p.latency-1 then p.replication else
    min (prev * busReplicateTreeFanout p s) p.replication

/-- Number of sources before stage `s`; stage zero starts with the input port. -/
def busReplicateTreeCount (p : BusReplicateP) : ℕ → ℕ
  | 0 => 1
  | s+1 => busReplicateTreeReq p s (busReplicateTreeCount p s)

/-- Physical delay blocks drawn at a stage, in initializer order. -/
def busReplicateTreeStageBlocks (p : BusReplicateP) (s : ℕ) : List (BR × Prim) :=
  let req := busReplicateTreeCount p (s+1)
  (List.range req).map fun i =>
    (.din s i,.delay 1 (if req = p.replication ∧ s ≠ p.latency-1 then true else p.behavioral))

/-- Physical wires drawn at a stage; `i % previousCount` is retained exactly. -/
def busReplicateTreeStageWires (p : BusReplicateP) (s : ℕ) : List (Wire BR) :=
  (List.range (busReplicateTreeCount p (s+1))).map fun i =>
    if s = 0 then ⟨.inp,1,.din s i,1⟩
    else ⟨.din (s-1) (i % busReplicateTreeCount p s),1,.din s i,1⟩

/-- All intermediate stage counts must be positive so every parent link exists. -/
def BusReplicateP.TreeValid (p : BusReplicateP) : Prop :=
  0 < p.replication ∧ 0 < p.latency ∧
    ∀ s < p.latency, 0 < busReplicateTreeCount p (s+1)

def brtPack (R : ℕ) : Prim :=
  .lib "casper_library_flow_control/bus_create" [("inputNum",toString R)] R 1
    (Netlist.sem 64 (busCreate R))

/-- Exact stage-indexed raw drawing of the original initializer. -/
def busReplicateTreeDrawing (p : BusReplicateP) : Netlist BR where
  blocks := [(.inp,.inport 1)] ++ (if p.misc then [(.misci,.inport 2)] else []) ++
    ((List.range p.latency).flatMap (busReplicateTreeStageBlocks p)) ++
    (if p.misc then [(.dmisc,.delay p.latency true)] else []) ++
    [(.bussify,brtPack p.replication),(.out,.outport 1)] ++
    (if p.misc then [(.misco,.outport 2)] else [])
  wires := ((List.range p.latency).flatMap (busReplicateTreeStageWires p)) ++
    (if p.misc then [⟨.misci,1,.dmisc,1⟩] else []) ++
    (List.range p.replication).map (fun i =>
      ⟨.din (p.latency-1) i,1,.bussify,i+1⟩) ++
    [⟨.bussify,1,.out,1⟩] ++
    (if p.misc then [⟨.dmisc,1,.misco,1⟩] else [])
  name := brtName

private theorem brt_fold_append {α β γ : Type} (l : List α) (a : List β) (b : List γ)
    (f : α → β) (g : α → γ) :
    l.foldl (fun s x => (s.1 ++ [f x],s.2 ++ [g x])) (a,b) =
      (a ++ l.map f,b ++ l.map g) := by
  induction l generalizing a b with
  | nil => simp
  | cons x xs ih => simp [ih,List.append_assoc]

private def brtStep (p : BusReplicateP) (s : ℕ)
    (st : List (BR × Prim) × List (Wire BR) × ℕ) :
    List (BR × Prim) × List (Wire BR) × ℕ :=
  let req := busReplicateTreeReq p s st.2.2
  let blocks := (List.range req).map fun i =>
    (.din s i,.delay 1 (if req = p.replication ∧ s ≠ p.latency-1 then true else p.behavioral))
  let wires := (List.range req).map fun i =>
    if s = 0 then ⟨.inp,1,.din s i,1⟩
    else ⟨.din (s-1) (i % st.2.2),1,.din s i,1⟩
  (st.1 ++ blocks,st.2.1 ++ wires,req)

private theorem brtFold (p : BusReplicateP) (k : ℕ)
    (blocks : List (BR × Prim)) (wires : List (Wire BR)) :
    (List.range k).foldl (fun st s => brtStep p s st) (blocks,wires,1) =
      (blocks ++ (List.range k).flatMap (busReplicateTreeStageBlocks p),
       wires ++ (List.range k).flatMap (busReplicateTreeStageWires p),
       busReplicateTreeCount p k) := by
  induction k with
  | zero => simp [busReplicateTreeCount]
  | succ k ih =>
    rw [List.range_succ,List.foldl_append,ih]
    simp [brtStep,busReplicateTreeCount,busReplicateTreeStageBlocks,
      busReplicateTreeStageWires,List.flatMap_append,List.append_assoc]
    intro a ha
    by_cases hR : busReplicateTreeReq p k (busReplicateTreeCount p k) = p.replication <;>
      by_cases hlast : k = p.latency-1 <;> cases p.behavioral <;> simp [hR,hlast]

private def brtSourceStep (p : BusReplicateP) (st : List (BR × Prim) × List (Wire BR) × ℕ)
    (s : ℕ) : List (BR × Prim) × List (Wire BR) × ℕ :=
  let n := if s = 0 then st.2.2 * p.rps.floor.toUInt64.toNat
    else st.2.2 * p.rps.ceil.toUInt64.toNat
  let req := if s = p.latency-1 then p.replication else min n p.replication
  let ret := ((decide (s = p.latency-1) || decide (p.replication ≤ n)) &&
    !decide (s = p.latency-1)) || p.behavioral
  (st.1 ++ (List.range req).map (fun i => (.din s i,.delay 1 ret)),
   st.2.1 ++ (List.range req).map (fun i => if s = 0 then ⟨.inp,1,.din s i,1⟩
     else ⟨.din (s-1) (i % st.2.2),1,.din s i,1⟩),req)

private theorem brtSourceFun_eq (p : BusReplicateP) :
    (fun b a =>
      (b.1 ++ (List.range
        (if a = p.latency-1 then p.replication else
          min (if a = 0 then b.2.2 * p.rps.floor.toUInt64.toNat
            else b.2.2 * p.rps.ceil.toUInt64.toNat) p.replication)).map (fun x =>
        (.din a x,.delay 1
          (((decide (a = p.latency-1) || decide (p.replication ≤
            if a = 0 then b.2.2 * p.rps.floor.toUInt64.toNat
            else b.2.2 * p.rps.ceil.toUInt64.toNat)) &&
            !decide (a = p.latency-1)) || p.behavioral))),
       b.2.1 ++ (List.range
        (if a = p.latency-1 then p.replication else
          min (if a = 0 then b.2.2 * p.rps.floor.toUInt64.toNat
            else b.2.2 * p.rps.ceil.toUInt64.toNat) p.replication)).map (fun x =>
        if a = 0 then ⟨.inp,1,.din a x,1⟩
        else ⟨.din (a-1) (x % b.2.2),1,.din a x,1⟩),
       if a = p.latency-1 then p.replication else
          min (if a = 0 then b.2.2 * p.rps.floor.toUInt64.toNat
            else b.2.2 * p.rps.ceil.toUInt64.toNat) p.replication)) =
      brtSourceStep p := by
  funext b a
  rfl

private theorem brtSourceStep_eq (p : BusReplicateP)
    (st : List (BR × Prim) × List (Wire BR) × ℕ) (s : ℕ) :
    brtSourceStep p st s = brtStep p s st := by
  simp [brtSourceStep,brtStep,busReplicateTreeReq,busReplicateTreeFanout,mul_ite]

private theorem brtSourceFold (p : BusReplicateP)
    (blocks : List (BR × Prim)) (wires : List (Wire BR)) :
    (List.range p.latency).foldl (brtSourceStep p) (blocks,wires,1) =
      (blocks ++ (List.range p.latency).flatMap (busReplicateTreeStageBlocks p),
       wires ++ (List.range p.latency).flatMap (busReplicateTreeStageWires p),
       busReplicateTreeCount p p.latency) := by
  have h : brtSourceStep p = fun st s => brtStep p s st := by
    funext st s
    exact brtSourceStep_eq p st s
  rw [h]
  exact brtFold p p.latency blocks wires

/-- Exact Float-stage generator equation before cleanup. -/
theorem busReplicate_tree_generate (p : BusReplicateP)
    (hR : 0 < p.replication) (hL : 0 < p.latency) :
    busReplicate p = .ok (busReplicateTreeDrawing p).clean := by
  have hr0 : p.replication ≠ 0 := Nat.ne_of_gt hR
  cases hm : p.misc <;>
    simp [busReplicate,busReplicateTreeDrawing,hr0,hL,hm,
      List.forIn_pure_yield_eq_foldl,brt_fold_append,brtSourceFun_eq,brtSourceFold,
      ← List.flatMap_def,← List.map_eq_flatMap,List.append_assoc]
  all_goals rfl


/-- The final stage always has exactly the requested number of copies. -/
theorem busReplicateTree_final_count (p : BusReplicateP) (hL : 0 < p.latency) :
    busReplicateTreeCount p p.latency = p.replication := by
  obtain ⟨k,hk⟩ : ∃ k, p.latency = k+1 := ⟨p.latency-1,by omega⟩
  rw [hk]
  simp [busReplicateTreeCount,busReplicateTreeReq,hk]

theorem brt_mem_blocks (p : BusReplicateP) (v : BR × Prim) :
    v ∈ (busReplicateTreeDrawing p).blocks ↔
      v = (.inp,.inport 1) ∨ (p.misc = true ∧ v = (.misci,.inport 2)) ∨
      (∃ s < p.latency, ∃ i < busReplicateTreeCount p (s+1),
        v = (.din s i,.delay 1
          (if busReplicateTreeCount p (s+1) = p.replication ∧ s ≠ p.latency-1
            then true else p.behavioral))) ∨
      (p.misc = true ∧ v = (.dmisc,.delay p.latency true)) ∨
      v = (.bussify,brtPack p.replication) ∨ v = (.out,.outport 1) ∨
      (p.misc = true ∧ v = (.misco,.outport 2)) := by
  cases hm : p.misc <;>
    simp [busReplicateTreeDrawing,hm,List.mem_flatMap,List.mem_map,List.mem_range,
      busReplicateTreeStageBlocks] <;> aesop

theorem brt_mem_wires (p : BusReplicateP) (v : Wire BR) :
    v ∈ (busReplicateTreeDrawing p).wires ↔
      (∃ s < p.latency, ∃ i < busReplicateTreeCount p (s+1),
        v = if s = 0 then ⟨.inp,1,.din s i,1⟩
          else ⟨.din (s-1) (i % busReplicateTreeCount p s),1,.din s i,1⟩) ∨
      (p.misc = true ∧ v = ⟨.misci,1,.dmisc,1⟩) ∨
      (∃ i < p.replication, v = ⟨.din (p.latency-1) i,1,.bussify,i+1⟩) ∨
      v = ⟨.bussify,1,.out,1⟩ ∨
      (p.misc = true ∧ v = ⟨.dmisc,1,.misco,1⟩) := by
  cases hm : p.misc <;>
    simp [busReplicateTreeDrawing,hm,List.mem_flatMap,List.mem_map,List.mem_range,
      busReplicateTreeStageWires] <;> aesop

private theorem brt_driver_isSome_of_mem (nl : Netlist BR) (w : Wire BR)
    (hw : w ∈ nl.wires) : (nl.driver w.dst w.dp).isSome = true := by
  unfold Netlist.driver
  cases hf : nl.wires.find? (fun x => x.dst = w.dst ∧ x.dp = w.dp) with
  | some v => rfl
  | none =>
    have hn := List.find?_eq_none.mp hf w hw
    simp at hn

/-- The exact indexed tree survives the generator's real cleanup when every
stage produces at least one source. -/
theorem busReplicateTree_clean (p : BusReplicateP) (hv : p.TreeValid) :
    (busReplicateTreeDrawing p).clean = busReplicateTreeDrawing p := by
  rcases hv with ⟨hR,hL,hstage⟩
  apply Netlist.clean_eq_self
  · intro b prim hb j hj
    rcases (brt_mem_blocks p _).mp hb with h | ⟨hm,h⟩ | ⟨s,hs,i,hi,h⟩ |
      ⟨hm,h⟩ | h | h | ⟨hm,h⟩ <;> cases h
    · simp [Prim.arity] at hj
    · simp [Prim.arity] at hj
    · have hj0 : j = 0 := by simpa [Prim.arity] using hj
      subst j
      by_cases hs0 : s = 0 <;> simpa [hs0] using
        brt_driver_isSome_of_mem _ _ ((brt_mem_wires p _).mpr
          (Or.inl ⟨s,hs,i,hi,rfl⟩))
    · have hj0 : j = 0 := by simpa [Prim.arity] using hj
      subst j
      simpa using brt_driver_isSome_of_mem _ _ ((brt_mem_wires p _).mpr
        (Or.inr (Or.inl ⟨hm,rfl⟩)))
    · have hjR : j < p.replication := by simpa [brtPack,Prim.arity] using hj
      simpa using brt_driver_isSome_of_mem _ _ ((brt_mem_wires p _).mpr
        (Or.inr (Or.inr (Or.inl ⟨j,hjR,rfl⟩))))
    · have hj0 : j = 0 := by simpa [Prim.arity] using hj
      subst j
      simpa using brt_driver_isSome_of_mem _ _ ((brt_mem_wires p _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · have hj0 : j = 0 := by simpa [Prim.arity] using hj
      subst j
      simpa using brt_driver_isSome_of_mem _ _ ((brt_mem_wires p _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨hm,rfl⟩)))))
  · intro b prim hb
    rcases (brt_mem_blocks p _).mp hb with h | ⟨hm,h⟩ | ⟨s,hs,i,hi,h⟩ |
      ⟨hm,h⟩ | h | h | ⟨hm,h⟩ <;> cases h
    · have h0 := hstage 0 hL
      refine ⟨_,(brt_mem_wires p _).mpr (Or.inl ⟨0,hL,0,h0,rfl⟩),?_⟩
      simp
    · refine ⟨_,(brt_mem_wires p _).mpr (Or.inr (Or.inl ⟨hm,rfl⟩)),?_⟩
      simp
    · refine ⟨_,(brt_mem_wires p _).mpr (Or.inl ⟨s,hs,i,hi,rfl⟩),?_⟩
      by_cases hs0 : s = 0 <;> simp [hs0]
    · refine ⟨_,(brt_mem_wires p _).mpr (Or.inr (Or.inl ⟨hm,rfl⟩)),?_⟩
      simp
    · refine ⟨_,(brt_mem_wires p _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),?_⟩
      simp
    · refine ⟨_,(brt_mem_wires p _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),?_⟩
      simp
    · refine ⟨_,(brt_mem_wires p _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨hm,rfl⟩)))),?_⟩
      simp

/-- The original generator succeeds with exactly the indexed tree under the
explicit machine-stage nonemptiness condition. -/
theorem busReplicate_tree_eq (p : BusReplicateP) (hv : p.TreeValid) :
    busReplicate p = .ok (busReplicateTreeDrawing p) := by
  rw [busReplicate_tree_generate p hv.1 hv.2.1,busReplicateTree_clean p hv]


end Casper.Blocks
