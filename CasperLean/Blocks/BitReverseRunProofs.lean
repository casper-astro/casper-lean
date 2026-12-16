/- Exact original generated bit_reverse runner, for arbitrary optional streams. -/
import CasperLean.Blocks.BitReverseRunStructure
import CasperLean.Blocks.ConvertOfRunLemmas
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Convert

abbrev BRStream := Array (Option TV)
abbrev BROutputs := Array BRStream

def brRunInput (ins : Array BRStream) (T : ℕ) : BRStream :=
  (List.range (T+1)).toArray.map fun t => (ins[0]?.bind (·[t]?)).getD none

def brRunAt (out : BROutputs) (T q : ℕ) : BRStream :=
  out[q]?.getD (Array.replicate (T+1) none)

def brRunBit (i : ℕ) (ins : Array BRStream) (T : ℕ) : BROutputs :=
  runBlockStreams ins T (.sliceL 1 i false) [brRunInput ins T]

def brRunConcat (n : ℕ) (ins : Array BRStream) (T : ℕ) : BROutputs :=
  runBlockStreams ins T (.concat n) ((List.range n).map fun i => brRunAt (brRunBit i ins T) T 0)

/-- Exact stream expression retains missing/ill-typed slice and concat behavior. -/
def bitReverseRunStreams (n : ℕ) (ins : Array BRStream) (T : ℕ) : Array BRStream :=
  #[brRunAt (brRunConcat n ins T) T 0]

private def brNode (n : ℕ) (ins : Array BRStream) (T : ℕ) : BRev → BROutputs
  | .inp => #[brRunInput ins T]
  | .out => #[brRunAt (brRunConcat n ins T) T 0]
  | .concat => brRunConcat n ins T
  | .bit i => brRunBit i ins T

private def brTable (n : ℕ) (ins : Array BRStream) (T : ℕ) : CORTable :=
  (bitReverseDrawing n).blocks.toArray.map fun v => brNode n ins T v.1

@[simp] private theorem brTable_size (n : ℕ) (ins : Array BRStream) (T : ℕ) :
    (brTable n ins T).size = 3+n := by simp [brTable]

private theorem brTable_get (n i : ℕ) (key : BRev) (prim : Prim)
    (hb : (bitReverseDrawing n).blocks[i]? = some (key,prim))
    (ins : Array BRStream) (T : ℕ) : (brTable n ins T)[i]? = some (brNode n ins T key) := by
  simp [brTable,hb]

private theorem brInputs_in (n T : ℕ) (st : RunState) :
    runInputs (bitReverseDrawing n) T st 0 = some [] := by
  simp [runInputs,bitReverseRun_prim n 0 _ _ (bitReverseRun_get_in n),Prim.arity]

private theorem brInputs_out (n T : ℕ) (st : RunState) :
    runInputs (bitReverseDrawing n) T st 1 = (do
      let x ← st[2]!
      pure [x[0]?.getD (Array.replicate (T+1) none)]) := by
  simp [runInputs,bitReverseRun_prim n 1 _ _ (bitReverseRun_get_out n),Prim.arity,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bitReverseRun_drivers_out,List.range_succ]
  cases st[2]?.getD default <;> rfl

private theorem brInputs_bit (n i T : ℕ) (hi : i<n) (st : RunState) :
    runInputs (bitReverseDrawing n) T st (3+i) = (do
      let x ← st[0]!
      pure [x[0]?.getD (Array.replicate (T+1) none)]) := by
  simp [runInputs,bitReverseRun_prim n _ _ _ (bitReverseRun_get_bit n i hi),Prim.arity,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bitReverseRun_drivers_bit n i hi,List.range_succ]
  cases st[0]?.getD default <;> rfl

private theorem brMapM_congr {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.mapM_cons,List.mapM_cons,h a (by simp),ih (fun x hx => h x (by simp [hx]))]

private theorem brMapM_some {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ a ∈ xs, f a = some (g a)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [h a (by simp),ih (fun x hx => h x (by simp [hx]))]

private theorem brInputs_concat (n T : ℕ) (st : RunState) :
    runInputs (bitReverseDrawing n) T st 2 = (List.range n).mapM fun i =>
      st[3+i]!.map fun x => x[0]?.getD (Array.replicate (T+1) none) := by
  unfold runInputs
  rw [bitReverseRun_prim n 2 _ _ (bitReverseRun_get_concat n)]
  simp only [Prim.arity]
  apply brMapM_congr
  intro i hi
  have hi' : i<n := List.mem_range.mp hi
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bitReverseRun_drivers_concat,hi']

private theorem brEquations (n : ℕ) (ins : Array BRStream) (T : ℕ) :
    RunEquations (bitReverseDrawing n) ins T (brTable n ins T) := by
  intro i hi
  have hi' : i<3+n := by simpa using hi
  rcases bitReverseRun_index_cases n i hi' with rfl|rfl|rfl|⟨j,hj,rfl⟩
  · refine ⟨[],brInputs_in n T _,?_⟩
    rw [bitReverseRun_prim n 0 _ _ (bitReverseRun_get_in n)]
    have h := brTable_get n 0 _ _ (bitReverseRun_get_in n) ins T
    simpa [brNode,runBlockStreams,brRunInput] using (Array.getElem?_eq_some_iff.mp h).choose_spec
  · refine ⟨[brRunAt (brRunConcat n ins T) T 0],?_,?_⟩
    · rw [brInputs_out]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,brTable_get n 2 _ _ (bitReverseRun_get_concat n),brNode,brRunAt]
    · rw [bitReverseRun_prim n 1 _ _ (bitReverseRun_get_out n)]
      have h := brTable_get n 1 _ _ (bitReverseRun_get_out n) ins T
      simpa [brNode,runBlockStreams] using (Array.getElem?_eq_some_iff.mp h).choose_spec
  · refine ⟨(List.range n).map (fun j => brRunAt (brRunBit j ins T) T 0),?_,?_⟩
    · rw [brInputs_concat]
      apply brMapM_some
      intro j hj
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
        brTable_get n (3+j) _ _ (bitReverseRun_get_bit n j (List.mem_range.mp hj)),brNode,brRunAt]
    · rw [bitReverseRun_prim n 2 _ _ (bitReverseRun_get_concat n)]
      have h := brTable_get n 2 _ _ (bitReverseRun_get_concat n) ins T
      simpa [brNode,brRunConcat] using (Array.getElem?_eq_some_iff.mp h).choose_spec
  · refine ⟨[brRunInput ins T],?_,?_⟩
    · rw [brInputs_bit n j T hj]
      have h0 := (Array.getElem?_eq_some_iff.mp (brTable_get n 0 _ _ (bitReverseRun_get_in n) ins T)).choose_spec
      simp only [brNode] at h0
      simp [h0]
    · rw [bitReverseRun_prim n (3+j) _ _ (bitReverseRun_get_bit n j hj)]
      have h := brTable_get n (3+j) _ _ (bitReverseRun_get_bit n j hj) ins T
      simpa [brNode,brRunBit] using (Array.getElem?_eq_some_iff.mp h).choose_spec


private def brRank (i : ℕ) : ℕ := if i=1 then 2 else if i=2 then 1 else 0

private theorem brReady (n : ℕ) (ins : Array BRStream) (T pass i : ℕ)
    (hi : i < (brTable n ins T).size) (hr : brRank i = pass) :
    runInputs (bitReverseDrawing n) T (corMask (brTable n ins T) brRank pass i) i =
      runInputs (bitReverseDrawing n) T ((brTable n ins T).map some) i := by
  have hi' : i<3+n := by simpa using hi
  rcases bitReverseRun_index_cases n i hi' with rfl|rfl|rfl|⟨j,hj,rfl⟩
  · rw [brInputs_in,brInputs_in]
  · have hp : pass=2 := by simpa [brRank] using hr.symm
    subst pass
    rw [brInputs_out,brInputs_out,corMask_get]
    simp [corReady,brRank,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      brTable_get n 2 _ _ (bitReverseRun_get_concat n),brNode]
  · have hp : pass=1 := by simpa [brRank] using hr.symm
    subst pass
    rw [brInputs_concat,brInputs_concat]
    apply brMapM_congr
    intro j hj
    have hj' : j<n := List.mem_range.mp hj
    rw [corMask_get]
    simp [corReady,brRank,show 3+j ≠ 1 by omega,show 3+j ≠ 2 by omega,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,brTable_get n (3+j) _ _ (bitReverseRun_get_bit n j hj'),brNode]
  · have he : brRank (3+j)=0 := by simp [brRank,show 3+j ≠ 1 by omega,show 3+j ≠ 2 by omega]
    rw [he] at hr
    subst pass
    rw [brInputs_bit n j T hj,brInputs_bit n j T hj,corMask_get]
    simp [corReady,brRank]

private theorem brMapM_none {α β : Type} (xs : List α) (f : α → Option β)
    (x : α) (hx : x ∈ xs) (hf : f x = none) : xs.mapM f = none := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · simp [hf]
    · simp [ih hx]

private theorem brBlocked (n : ℕ) (hn : 2≤n) (ins : Array BRStream) (T pass i : ℕ)
    (hi : i < (brTable n ins T).size) (hr : pass < brRank i) :
    runInputs (bitReverseDrawing n) T (corMask (brTable n ins T) brRank pass i) i = none := by
  have hi' : i<3+n := by simpa using hi
  rcases bitReverseRun_index_cases n i hi' with rfl|rfl|rfl|⟨j,hj,rfl⟩
  · simp [brRank] at hr
  · have hp : pass=0 ∨ pass=1 := by simp [brRank] at hr; omega
    rcases hp with rfl|rfl <;>
      simp [brInputs_out,corMask_get,corReady,brRank]
  · have hp : pass=0 := by simp [brRank] at hr; omega
    subst pass
    rw [brInputs_concat]
    apply brMapM_none _ _ 0 (by simp; omega)
    simp [corMask_get,corReady,brRank]
  · simp [brRank,show 3+j ≠ 1 by omega,show 3+j ≠ 2 by omega] at hr

private theorem brComplete (n : ℕ) (ins : Array BRStream) (T : ℕ) :
    corMask (brTable n ins T) brRank 3 0 = (brTable n ins T).map some := by
  apply Array.ext
  · simp
  · intro i hi hj
    have hr : brRank i < 3 := by unfold brRank; split_ifs <;> omega
    simp [corMask,corReady,hr]

private theorem brChanged (n : ℕ) (ins : Array BRStream) (T pass : ℕ) (hp : pass<3) :
    corChanged brRank pass (brTable n ins T).size = true := by
  apply decide_eq_true
  interval_cases pass
  · exact ⟨0,by simp,by simp [brRank]⟩
  · exact ⟨2,by simp; omega,by simp [brRank]⟩
  · exact ⟨1,by simp; omega,by simp [brRank]⟩

private theorem brSchedule (n : ℕ) (hn : 2≤n) (ins : Array BRStream) (T : ℕ) :
    runSchedule (bitReverseDrawing n) ins T = (brTable n ins T).map some := by
  let table := brTable n ins T
  let states := fun pass => corMask table brRank pass 0
  have hs : table.size = (bitReverseDrawing n).blocks.length := by simp [table]
  have h := runSchedule_of_scans (bitReverseDrawing n) ins T 3 states (by simp; omega)
    (by simp [states,corMask_zero,hs])
    (by
      intro pass hp
      have h := corScan (bitReverseDrawing n) ins T table brRank pass hs
        (brEquations n ins T) (brReady n ins T pass) (brBlocked n hn ins T pass)
      rw [brChanged n ins T pass hp] at h
      exact h)
    (by simp [states,hs])
    (by
      intro i hi
      have hit : i<table.size := by omega
      change ((corMask table brRank 3 0)[i]!).isSome=true
      rw [brComplete]
      change ((table.map some)[i]!).isSome=true
      rw [getElem!_pos _ i (by simpa using hit)]
      simp)
  simpa [states,table,brComplete] using h

/-- Exact three-scan execution of the generated bit-reversal drawing. -/
theorem bitReverseDrawing_run (n : ℕ) (hn : 2≤n) (ins : Array BRStream) (T : ℕ) :
    (bitReverseDrawing n).run ins T = bitReverseRunStreams n ins T := by
  rw [run_eq_schedule,brSchedule n hn]
  have hz (k : ℕ) : (List.replicate k (0 : ℕ)).foldl max 1 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,ih]
  have hf : (List.range n).findIdx? (fun _ => false) = none := by simp [List.findIdx?_eq_none_iff]
  simp [runCollect,bitReverseDrawing,brTable,brNode,bitReverseRunStreams,brRunAt,List.findIdx?_cons,
    List.map_map,Function.comp_def,hz,hf]


/-- The generated library uses the actual three-scan runner. -/
theorem bitReverse_sem (n : ℕ) (hn : 2≤n) (fuel T : ℕ) (ins : Array BRStream) :
    Netlist.sem fuel (bitReverse (n : ℤ)) ins T = bitReverseRunStreams n ins T := by
  rw [bitReverse_eq n hn]
  exact bitReverseDrawing_run n hn ins T

private theorem brBit_value (n i : ℕ) (hi : i<n) (ins : Array BRStream) (T t : ℕ)
    (v : TV) (ht : t≤T) (hv : n≤v.ty.w)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    (brRunAt (brRunBit i ins T) T 0)[t]?.getD none =
      some ⟨{w:=1},v.bits / 2^i % 2⟩ := by
  rw [brRunAt,run_sample_default]
  simp [brRunBit,runBlockStreams,Prim.stateful,Prim.latency,brRunInput,
    Prim.evalComb,Prim.sliceTy,show t<T+1 by omega,show i<v.ty.w by omega,hx]

/-- At any present cycle with enough input bits, the real generated hierarchy
reverses the low n bits. Input signedness, binary point and excess bits may vary. -/
theorem bitReverse_sem_value (n : ℕ) (hn : 2≤n) (fuel T t : ℕ)
    (ins : Array BRStream) (v : TV) (ht : t≤T) (hv : n≤v.ty.w)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ((Netlist.sem fuel (bitReverse (n : ℤ)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=n},reverseBits n v.bits⟩ := by
  rw [bitReverse_sem n hn]
  change (brRunAt (brRunConcat n ins T) T 0)[t]?.getD none = _
  rw [brRunAt,run_sample_default]
  have hbits : (List.range n).mapM (fun i => (brRunAt (brRunBit i ins T) T 0)[t]?.getD none) =
      some ((List.range n).map fun i => (⟨{w:=1},v.bits / 2^i % 2⟩ : TV)) := by
    exact brMapM_some (List.range n)
      (fun i => (brRunAt (brRunBit i ins T) T 0)[t]?.getD none)
      (fun i => (⟨{w:=1},v.bits / 2^i % 2⟩ : TV))
      (fun i hi => brBit_value n i (List.mem_range.mp hi) ins T t v ht hv hx)
  simp [brRunConcat,runBlockStreams,Prim.stateful,Prim.latency,show t<T+1 by omega,
    List.map_map,Function.comp_def,hbits,Prim.evalComb,Prim.concatOk,hn,reverseBits,
    List.foldl_map,Nat.mul_comm]


def bitReverseSmallName : BRev → String
  | .inp => "in" | .out => "out" | .concat => "concat" | .bit i => s!"bit{i}"

def bitReverseSmallDrawing : Netlist BRev :=
  ⟨[(.inp,.inport 1),(.out,.outport 1)],[⟨.inp,1,.out,1⟩],bitReverseSmallName⟩

private theorem brSmall_clean : bitReverseSmallDrawing.clean = bitReverseSmallDrawing := by
  apply Netlist.clean_eq_self
  · intro b prim hb j hj
    simp [bitReverseSmallDrawing] at hb
    rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp [Prim.arity] at hj
    · have hj0 : j=0 := by simp [Prim.arity] at hj; omega
      subst j
      simp [bitReverseSmallDrawing,Netlist.driver]
  · intro b prim hb
    simp [bitReverseSmallDrawing] at hb
    rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [bitReverseSmallDrawing]

/-- For integer widths at most one, the source draws a direct typed bypass. -/
theorem bitReverse_small_generate (n : ℤ) (hn : n≤1) :
    bitReverse n = .ok bitReverseSmallDrawing := by
  have h : bitReverse n = .ok bitReverseSmallDrawing.clean := by
    simp [bitReverse,hn,bitReverseSmallDrawing]
    rfl
  rw [h,brSmall_clean]

private theorem brSmall_run (ins : Array BRStream) (T : ℕ) :
    bitReverseSmallDrawing.run ins T = #[brRunInput ins T] := by
  have hf : ∀ (i : ℕ) (h : i<2), [false,false][i] = false := by
    intro i hi
    interval_cases i <;> rfl
  simp (maxSteps := 1000000) [hf,Netlist.run,bitReverseSmallDrawing,Netlist.driver,Prim.arity,Prim.outPorts,
    Prim.stateful,Prim.latency,List.range_succ,List.findIdx?_cons,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,brRunInput]

/-- Exact optional/type-varying stream of the source's n≤1 bypass. -/
theorem bitReverse_small_sem (n : ℤ) (hn : n≤1) (fuel T : ℕ) (ins : Array BRStream) :
    Netlist.sem fuel (bitReverse n) ins T = #[brRunInput ins T] := by
  rw [bitReverse_small_generate n hn]
  exact brSmall_run ins T

/-- The small-width bypass preserves the entire present or missing input. -/
theorem bitReverse_small_sem_value (n : ℤ) (hn : n≤1) (fuel T t : ℕ)
    (ins : Array BRStream) (ht : t≤T) :
    ((Netlist.sem fuel (bitReverse n) ins T)[0]?.bind (·[t]?)).getD none =
      (ins[0]?.bind (·[t]?)).getD none := by
  rw [bitReverse_small_sem n hn]
  simp [brRunInput,show t<T+1 by omega]


private theorem brBit_missing (i : ℕ) (ins : Array BRStream) (T t : ℕ) (ht : t≤T)
    (hx : (ins[0]?.bind (·[t]?)).getD none = none) :
    (brRunAt (brRunBit i ins T) T 0)[t]?.getD none = none := by
  rw [brRunAt,run_sample_default]
  simp [brRunBit,runBlockStreams,Prim.stateful,Prim.latency,brRunInput,show t<T+1 by omega,hx]

private theorem brBit_short (i : ℕ) (ins : Array BRStream) (T t : ℕ) (v : TV) (ht : t≤T)
    (hi : v.ty.w ≤ i) (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    (brRunAt (brRunBit i ins T) T 0)[t]?.getD none = none := by
  rw [brRunAt,run_sample_default]
  simp [brRunBit,runBlockStreams,Prim.stateful,Prim.latency,brRunInput,Prim.evalComb,
    show t<T+1 by omega,show ¬i<v.ty.w by omega,hx]

/-- Missing input propagates through every generated bit slice and concat. -/
theorem bitReverse_sem_missing (n : ℕ) (hn : 2≤n) (fuel T t : ℕ)
    (ins : Array BRStream) (ht : t≤T) (hx : (ins[0]?.bind (·[t]?)).getD none = none) :
    ((Netlist.sem fuel (bitReverse (n : ℤ)) ins T)[0]?.bind (·[t]?)).getD none = none := by
  rw [bitReverse_sem n hn]
  change (brRunAt (brRunConcat n ins T) T 0)[t]?.getD none = none
  rw [brRunAt,run_sample_default]
  have hnone : (List.range n).mapM (fun i => (brRunAt (brRunBit i ins T) T 0)[t]?.getD none) = none := by
    apply brMapM_none _ _ 0 (by simp; omega)
    exact brBit_missing 0 ins T t ht hx
  simp [brRunConcat,runBlockStreams,Prim.stateful,Prim.latency,show t<T+1 by omega,
    List.map_map,Function.comp_def,hnone]

/-- A present word narrower than n causes an actual slice/concat failure. -/
theorem bitReverse_sem_short (n : ℕ) (hn : 2≤n) (fuel T t : ℕ)
    (ins : Array BRStream) (v : TV) (ht : t≤T) (hv : v.ty.w<n)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ((Netlist.sem fuel (bitReverse (n : ℤ)) ins T)[0]?.bind (·[t]?)).getD none = none := by
  rw [bitReverse_sem n hn]
  change (brRunAt (brRunConcat n ins T) T 0)[t]?.getD none = none
  rw [brRunAt,run_sample_default]
  have hnone : (List.range n).mapM (fun i => (brRunAt (brRunBit i ins T) T 0)[t]?.getD none) = none := by
    apply brMapM_none _ _ v.ty.w (by simpa using hv)
    exact brBit_short v.ty.w ins T t v ht (Nat.le_refl _) hx
  simp [brRunConcat,runBlockStreams,Prim.stateful,Prim.latency,show t<T+1 by omega,
    List.map_map,Function.comp_def,hnone]

/-- Complete per-cycle behavior: reverse valid words and preserve actual failure cases. -/
theorem bitReverse_sem_sample (n : ℕ) (hn : 2≤n) (fuel T t : ℕ)
    (ins : Array BRStream) (ht : t≤T) :
    ((Netlist.sem fuel (bitReverse (n : ℤ)) ins T)[0]?.bind (·[t]?)).getD none =
      match (ins[0]?.bind (·[t]?)).getD none with
      | none => none
      | some v => if n≤v.ty.w then some ⟨{w:=n},reverseBits n v.bits⟩ else none := by
  cases hx : (ins[0]?.bind (·[t]?)).getD none with
  | none => exact bitReverse_sem_missing n hn fuel T t ins ht hx
  | some v =>
    by_cases hv : n≤v.ty.w
    · simp only [hv,↓reduceIte]
      exact bitReverse_sem_value n hn fuel T t ins v ht hv hx
    · simp only [hv,↓reduceIte]
      exact bitReverse_sem_short n hn fuel T t ins v ht (by omega) hx


/-- Unified positive-width result for the unsigned slice output used by coeff_gen.
The width-one bypass agrees with reversal because the supplied bit fits. -/
theorem bitReverse_sem_unsigned (n : ℕ) (hn : 0<n) (fuel T t : ℕ)
    (ins : Array BRStream) (x : ℕ) (ht : t≤T) (hfit : x<2^n)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some ⟨{w:=n},x⟩) :
    ((Netlist.sem fuel (bitReverse (n : ℤ)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=n},reverseBits n x⟩ := by
  by_cases h2 : 2≤n
  · exact bitReverse_sem_value n h2 fuel T t ins ⟨{w:=n},x⟩ ht (by simp) hx
  · have h1 : n=1 := by omega
    subst n
    change ((Netlist.sem fuel (bitReverse (1 : ℤ)) ins T)[0]?.bind (·[t]?)).getD none = _
    rw [bitReverse_small_sem_value 1 (by omega) fuel T t ins ht,hx]
    have hxmod : x % 2 = x := Nat.mod_eq_of_lt (by simpa using hfit)
    simp [reverseBits,hxmod]

end Casper.Blocks
