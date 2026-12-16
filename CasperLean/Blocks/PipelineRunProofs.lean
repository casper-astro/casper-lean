/- Actual optimized runner for the generated register-chain pipeline. -/
import CasperLean.Blocks.PipelineProofs
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- One drawn Register observes its current input before selecting the previous
cycle, so a missing current input also makes its output absent. -/
def pipelineRegisterSample (x : ℕ → Option TV) (t : ℕ) : Option TV := do
  let now ← x t
  if t = 0 then some {now with bits := 0} else x (t-1)

/-- Per-cycle behavior of the actual chain, preserving optional values and
types at every stage. -/
def pipelineSamples (ins : Array (Array (Option TV))) : ℕ → ℕ → Option TV
  | 0 => fun t => (ins[0]?.bind (·[t]?)).getD none
  | n+1 => pipelineRegisterSample (pipelineSamples ins n)

/-- Complete finite prefix of a generated pipeline's output stream. -/
def pipelineRunStream (L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map (pipelineSamples ins L)

@[simp] private theorem pipeStream_size (L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    (pipelineRunStream L ins T).size = T+1 := by simp [pipelineRunStream]

private theorem pipeStream_value (L : ℕ) (ins : Array (Array (Option TV))) (T t : ℕ)
    (ht : t ≤ T) : (pipelineRunStream L ins T)[t]?.getD none = pipelineSamples ins L t := by
  simp [pipelineRunStream,show t < T+1 by omega]

private theorem pipeBlock_in (T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.runBlockStreams ins T (.inport 1) [] = #[pipelineRunStream 0 ins T] := by
  rfl

private theorem pipeBlock_reg (n T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.runBlockStreams ins T .register [pipelineRunStream n ins T] =
      #[pipelineRunStream (n+1) ins T] := by
  simp only [Netlist.runBlockStreams,Prim.stateful,Bool.false_eq_true,↓reduceIte,Prim.latency,
    pipelineRunStream,pipelineSamples]
  congr 1
  congr 1
  apply Array.ext
  · simp
  · intro t ht1 ht2
    simp only [Array.size_map,List.size_toArray,List.length_range] at ht1
    by_cases hz : t = 0
    · subst t
      cases hs : pipelineSamples ins n 0 <;>
        simp [hs,Prim.evalComb,pipelineRegisterSample,show 0 < T+1 by omega]
    · have ht : t ≤ T := by omega
      have hprev : t-1 < T+1 := by omega
      cases hs : pipelineSamples ins n t <;>
        cases hp : pipelineSamples ins n (t-1) <;>
        simp [hs,hp,Prim.evalComb,pipelineRegisterSample,show t < T+1 by omega,
          hprev,hz,show 1 ≤ t by omega]

private theorem pipeBlock_out (L T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.runBlockStreams ins T (.outport 1) [pipelineRunStream L ins T] =
      #[pipelineRunStream L ins T] := by rfl


private abbrev PipeOutputs := Array (Array (Option TV))

/-- First-pass table prefix, leaving the early output block unresolved. -/
private def pipePartial (table : Array PipeOutputs) (k : ℕ) : RunState :=
  (List.range table.size).toArray.map fun i => if i ≠ 1 ∧ i < k then table[i]? else none

@[simp] private theorem pipePartial_size (table : Array PipeOutputs) (k : ℕ) :
    (pipePartial table k).size = table.size := by simp [pipePartial]

@[simp] private theorem pipePartial_get (table : Array PipeOutputs) (k i : ℕ) :
    (pipePartial table k)[i]! = if i ≠ 1 ∧ i < k then table[i]? else none := by
  by_cases hi : i < table.size
  · simp [pipePartial, hi]
  · simp [pipePartial, hi]
    rfl

private theorem pipePartial_zero (table : Array PipeOutputs) :
    pipePartial table 0 = Array.replicate table.size none := by
  apply Array.ext
  · simp
  · intro i hi hj
    simp [pipePartial]

private theorem pipePartial_skip (table : Array PipeOutputs) :
    pipePartial table 1 = pipePartial table 2 := by
  apply Array.ext_getElem?
  intro i
  by_cases hi : i < table.size
  · rw [Array.getElem?_eq_some_getElem! _ i (by simpa using hi),
      Array.getElem?_eq_some_getElem! _ i (by simpa using hi)]
    simp only [pipePartial_get]
    by_cases h0 : i = 0
    · subst i; simp
    · by_cases h1 : i = 1
      · subst i; simp
      · have hn : ¬ i ≤ 1 := by omega
        simp [h0,h1,hn]
  · rw [Array.getElem?_eq_none (by simpa using Nat.le_of_not_gt hi),
      Array.getElem?_eq_none (by simpa using Nat.le_of_not_gt hi)]

private theorem pipePartial_set (table : Array PipeOutputs) (i : ℕ)
    (hne : i ≠ 1) (hi : i < table.size) :
    (pipePartial table i).set! i (some table[i]) = pipePartial table (i+1) := by
  apply Array.ext_getElem?
  intro j
  by_cases hj : j < table.size
  · rw [Array.getElem?_eq_some_getElem! _ j (by simpa using hj),
      Array.getElem?_eq_some_getElem! _ j (by simpa using hj)]
    apply congrArg some
    by_cases hji : j = i
    · subst j
      rw [Array.getElem!_set!_self _ _ _ (by simpa using hi)]
      have hget : table[i]! = table[i] := getElem!_pos table i hi
      simp [pipePartial_get,hne,Array.getElem?_eq_some_getElem! _ _ hi,hget]
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hji)]
      simp only [pipePartial_get]
      have hlt : j < i+1 ↔ j < i := by omega
      simp only [hlt]
  · rw [Array.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj),
      Array.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj)]

private theorem pipePartial_complete (table : Array PipeOutputs) (h : 1 < table.size) :
    (pipePartial table table.size).set! 1 (some table[1]) = table.map some := by
  apply Array.ext_getElem?
  intro j
  by_cases hj : j < table.size
  · rw [Array.getElem?_eq_some_getElem! _ j (by simpa using hj),
      Array.getElem?_eq_some_getElem! _ j (by simpa using hj)]
    apply congrArg some
    by_cases heq : j = 1
    · subst j
      rw [Array.getElem!_set!_self _ _ _ (by simpa using h)]
      simp [h]
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm heq)]
      rw [pipePartial_get]
      simp [heq,hj]
  · rw [Array.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj),
      Array.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj)]

private theorem pipeFirstScan {ι : Type} [DecidableEq ι]
    (nl : Netlist ι) (ins : Array (Array (Option TV))) (T : ℕ) (table : Array PipeOutputs)
    (hsize : table.size = nl.blocks.length) (hn : 2 < nl.blocks.length)
    (heq : RunEquations nl ins T table)
    (hskip : runInputs nl T (pipePartial table 1) 1 = none)
    (htop : ∀ i < nl.blocks.length, i ≠ 1 → ∀ j < (runPrim nl i).arity, ∀ s q,
      ((runDrivers nl)[i]!)[j]?.getD none = some (s,q) → s ≠ 1 ∧ s < i) :
    runScan nl ins T (Array.replicate nl.blocks.length none) = (pipePartial table table.size,true) := by
  let states := fun i => (pipePartial table i, decide (0 < i))
  have h0 : states 0 = (Array.replicate nl.blocks.length none,false) := by
    simp [states,pipePartial_zero,hsize]
  have hstep : ∀ i < nl.blocks.length, runStep nl ins T (states i) i = states (i+1) := by
    intro i hi
    by_cases hi1 : i = 1
    · subst i
      change runStep nl ins T (pipePartial table 1,true) 1 = (pipePartial table 2,true)
      have hskip' : runInputs nl T (pipePartial table 2) 1 = none := by
        rw [← pipePartial_skip]
        exact hskip
      simp [runStep,pipePartial_get,hskip',pipePartial_skip]
    · have hit : i < table.size := by omega
      have hin : runInputs nl T (pipePartial table i) i = runInputs nl T (table.map some) i := by
        apply runInputs_congr
        intro j hj s q hd
        have ⟨hsne,hsi⟩ := htop i hi hi1 j hj s q hd
        have hs : s < table.size := by omega
        rw [pipePartial_get]
        simp [hsne,hsi,hs]
      obtain ⟨srcs,hsrc,hval⟩ := heq i hit
      change runStep nl ins T (pipePartial table i,decide (0 < i)) i =
        (pipePartial table (i+1),decide (0 < i+1))
      simp only [runStep,pipePartial_get,Nat.lt_irrefl,and_false,↓reduceIte,
        Option.isSome_none,Bool.false_eq_true,hin,hsrc]
      rw [← hval,pipePartial_set table i hi1 hit]
      simp
  have h := runScan_of_steps nl ins T (Array.replicate nl.blocks.length none) states h0 hstep
  have hn0 : 0 < nl.blocks.length := by omega
  simpa [states,hsize,hn0] using h


private theorem pipeSecondScan {ι : Type} [DecidableEq ι]
    (nl : Netlist ι) (ins : Array (Array (Option TV))) (T : ℕ) (table : Array PipeOutputs)
    (hsize : table.size = nl.blocks.length) (hn : 2 < nl.blocks.length)
    (heq : RunEquations nl ins T table)
    (hdeps : ∀ j < (runPrim nl 1).arity, ∀ s q,
      ((runDrivers nl)[1]!)[j]?.getD none = some (s,q) → s ≠ 1 ∧ s < nl.blocks.length) :
    runScan nl ins T (pipePartial table table.size) = (table.map some,true) := by
  let initial := pipePartial table table.size
  let states : ℕ → RunState × Bool := fun i =>
    if i < 2 then (initial,false) else (table.map some,true)
  have h1 : 1 < table.size := by omega
  have h0 : states 0 = (initial,false) := by simp [states]
  have hs : ∀ i < 2, runStep nl ins T (states i) i = states (i+1) := by
    intro i hi
    have hc : i = 0 ∨ i = 1 := by omega
    rcases hc with rfl | rfl
    · have hp : (initial[0]!).isSome = true := by
        change ((pipePartial table table.size)[0]!).isSome = true
        rw [pipePartial_get]
        simp [show 0 < table.size by omega]
      simp [states,runStep,hp]
    · have hin : runInputs nl T initial 1 = runInputs nl T (table.map some) 1 := by
        apply runInputs_congr
        intro j hj src q hd
        have ⟨hne,hbound⟩ := hdeps j hj src q hd
        have hs : src < table.size := by omega
        change (pipePartial table table.size)[src]! = (table.map some)[src]!
        rw [pipePartial_get]
        simp [hne,hs]
      obtain ⟨srcs,hsrc,hval⟩ := heq 1 h1
      change runStep nl ins T (initial,false) 1 = (table.map some,true)
      simp only [runStep,initial,pipePartial_get,ne_eq,not_true_eq_false,false_and,
        ↓reduceIte,Option.isSome_none,Bool.false_eq_true,hin,hsrc]
      rw [← hval,pipePartial_complete table h1]
  have htail : ∀ i, 2 ≤ i → i < nl.blocks.length → ((states 2).1[i]!).isSome = true := by
    intro i hlo hi
    have hit : i < table.size := by omega
    simp [states,hit]
  have h := runScan_of_prefix nl ins T initial 2 states (by omega) h0 hs htail
  simpa [states] using h


private theorem pr_prim_d (L : ℕ) : (pipelineDrawing L).prim .d = some (.inport 1) := by
  simp [pipelineDrawing, Netlist.prim]

private theorem pr_prim_q (L : ℕ) : (pipelineDrawing L).prim .q = some (.outport 1) := by
  simp [pipelineDrawing, Netlist.prim]

private theorem pr_prim_reg (L i : ℕ) (hi : i < L) :
    (pipelineDrawing L).prim (.reg i) = some .register := by
  apply (pipelineDrawing L).prim_of_unique (.reg i) .register
  · simp [pipelineDrawing, hi]
  · rintro ⟨b, p⟩ hb he
    simp only [pipelineDrawing, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hb
    rcases hb with (h | h) | ⟨z, hz, h⟩
    · cases h; cases he
    · cases h; cases he
    · cases h; rfl

private theorem pr_driver_reg_zero (L : ℕ) (hL : 0 < L) :
    (pipelineDrawing L).driver (.reg 0) 1 = some (.d, 1) := by
  apply (pipelineDrawing L).driver_of_unique (.reg 0) 1 .d 1
  · simp [pipelineDrawing, show L ≠ 0 by omega]
  · intro w hw hd hp
    simp only [pipelineDrawing, show L ≠ 0 by omega, ↓reduceIte, List.mem_append,
      List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨z, hz, rfl⟩ | (rfl | rfl)
    · simp at hd
    · rfl
    · cases hd

private theorem pr_driver_reg_succ (L i : ℕ) (hi : i + 1 < L) :
    (pipelineDrawing L).driver (.reg (i + 1)) 1 = some (.reg i, 1) := by
  apply (pipelineDrawing L).driver_of_unique (.reg (i + 1)) 1 (.reg i) 1
  · simp [pipelineDrawing, show L ≠ 0 by omega, show i < L - 1 by omega]
  · intro w hw hd hp
    simp only [pipelineDrawing, show L ≠ 0 by omega, ↓reduceIte, List.mem_append,
      List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨z, hz, rfl⟩ | (rfl | rfl)
    · simp at hd
      subst z
      rfl
    · simp at hd
    · cases hd

private theorem pr_driver_q_zero :
    (pipelineDrawing 0).driver .q 1 = some (.d, 1) := by
  simp [pipelineDrawing, Netlist.driver]

private theorem pr_driver_q_pos (L : ℕ) (hL : 0 < L) :
    (pipelineDrawing L).driver .q 1 = some (.reg (L - 1), 1) := by
  apply (pipelineDrawing L).driver_of_unique .q 1 (.reg (L - 1)) 1
  · simp [pipelineDrawing, show L ≠ 0 by omega]
  · intro w hw hd hp
    simp only [pipelineDrawing, show L ≠ 0 by omega, ↓reduceIte, List.mem_append,
      List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨z, hz, rfl⟩ | (rfl | rfl)
    · cases hd
    · cases hd
    · rfl



@[simp] private theorem pipeBlocks_length (L : ℕ) : (pipelineDrawing L).blocks.length = L+2 := by
  simp [pipelineDrawing]

private theorem pipeBlocks_get_d (L : ℕ) :
    (pipelineDrawing L).blocks[0]? = some (.d,.inport 1) := by simp [pipelineDrawing]
private theorem pipeBlocks_get_q (L : ℕ) :
    (pipelineDrawing L).blocks[1]? = some (.q,.outport 1) := by simp [pipelineDrawing]
private theorem pipeBlocks_get_reg (L i : ℕ) (hi : i < L) :
    (pipelineDrawing L).blocks[i+2]? = some (.reg i,.register) := by
  simp [pipelineDrawing,hi]

private theorem pipeBlocks_find_d (L : ℕ) :
    (pipelineDrawing L).blocks.toArray.findIdx? (fun b => b.1 = .d) = some 0 := by
  simp [pipelineDrawing,List.findIdx?_cons]

private theorem pipeBlocks_find_reg (L i : ℕ) (hi : i < L) :
    (pipelineDrawing L).blocks.toArray.findIdx? (fun b => b.1 = .reg i) = some (i+2) := by
  have h : (List.range L).findIdx? (fun j => j = i) = some i := by
    apply List.findIdx?_eq_some_iff_getElem.mpr
    refine ⟨by simpa using hi, ?_, ?_⟩
    · simp
    · intro j hj
      simp
      omega
  simp [pipelineDrawing,List.findIdx?_cons,List.findIdx?_map,Function.comp_def,h]


private def pipeNode (L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) : PipeV → PipeOutputs
  | .d => #[pipelineRunStream 0 ins T]
  | .q => #[pipelineRunStream L ins T]
  | .reg i => #[pipelineRunStream (i+1) ins T]

private def pipeTable (L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) : Array PipeOutputs :=
  (pipelineDrawing L).blocks.toArray.map fun b => pipeNode L ins T b.1

@[simp] private theorem pipeTable_size (L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    (pipeTable L ins T).size = L+2 := by simp [pipeTable]

private theorem pipeTable_d (L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    (pipeTable L ins T)[0]? = some #[pipelineRunStream 0 ins T] := by
  simp [pipeTable,pipeNode,pipelineDrawing]
private theorem pipeTable_q (L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    (pipeTable L ins T)[1]? = some #[pipelineRunStream L ins T] := by
  simp [pipeTable,pipeNode,pipelineDrawing]
private theorem pipeTable_reg (L i : ℕ) (hi : i < L) (ins : Array (Array (Option TV))) (T : ℕ) :
    (pipeTable L ins T)[i+2]? = some #[pipelineRunStream (i+1) ins T] := by
  simp [pipeTable,pipeNode,pipeBlocks_get_reg L i hi]

private theorem pipePrim_d (L : ℕ) : runPrim (pipelineDrawing L) 0 = .inport 1 := by
  simp [runPrim,pipelineDrawing]
private theorem pipePrim_q (L : ℕ) : runPrim (pipelineDrawing L) 1 = .outport 1 := by
  simp [runPrim,pipelineDrawing]
private theorem pipePrim_reg (L i : ℕ) (hi : i < L) :
    runPrim (pipelineDrawing L) (i+2) = .register := by
  simp [runPrim,pipeBlocks_get_reg L i hi]

private theorem pipeDrivers_d (L : ℕ) : (runDrivers (pipelineDrawing L))[0]? = some #[] := by
  simp [runDrivers,pipelineDrawing,Prim.arity]
private theorem pipeDrivers_q_pos (L : ℕ) (hL : 0 < L) :
    (runDrivers (pipelineDrawing L))[1]? = some #[some (L+1,1)] := by
  have hfind : (pipelineDrawing L).blocks.findIdx? (fun b => b.1 = .reg (L-1)) = some (L+1) := by
    have h := pipeBlocks_find_reg L (L-1) (by omega)
    simpa [show L-1+2 = L+1 by omega] using h
  have hblock : (pipelineDrawing L).blocks[1]'(by simp) = (.q,.outport 1) := by simp [pipelineDrawing]
  simp [runDrivers,hblock,Prim.arity,pr_driver_q_pos L hL,hfind,List.range_succ]

private theorem pipeDrivers_reg_zero (L : ℕ) (hL : 0 < L) :
    (runDrivers (pipelineDrawing L))[2]? = some #[some (0,1)] := by
  have hfind : (pipelineDrawing L).blocks.findIdx? (fun b => b.1 = .d) = some 0 := by
    simpa using pipeBlocks_find_d L
  simp [runDrivers,pipeBlocks_get_reg L 0 hL,Prim.arity,pr_driver_reg_zero L hL,
    hfind,List.range_succ]
private theorem pipeDrivers_reg_succ (L i : ℕ) (hi : i+1 < L) :
    (runDrivers (pipelineDrawing L))[i+3]? = some #[some (i+2,1)] := by
  have hget := pipeBlocks_get_reg L (i+1) hi
  have hidx : i+1+2 = i+3 := by omega
  rw [hidx] at hget
  have hfind : (pipelineDrawing L).blocks.findIdx? (fun b => b.1 = .reg i) = some (i+2) := by
    simpa using pipeBlocks_find_reg L i (by omega)
  simp [runDrivers,hget,Prim.arity,pr_driver_reg_succ L i hi,hfind,List.range_succ]

private theorem pipeInputs_d (L T : ℕ) (st : RunState) :
    runInputs (pipelineDrawing L) T st 0 = some [] := by
  simp [runInputs,pipePrim_d,Prim.arity]

private theorem pipeInputs_q (L T : ℕ) (hL : 0 < L) (st : RunState) :
    runInputs (pipelineDrawing L) T st 1 = (do
      let x ← st[L+1]!
      pure [x[0]?.getD (Array.replicate (T+1) none)]) := by
  simp [runInputs,pipePrim_q,Prim.arity,Array.getElem!_eq_getD,
    Array.getD_eq_getD_getElem?,pipeDrivers_q_pos L hL]
  cases st[L+1]?.getD default <;> rfl

private theorem pipeInputs_reg_zero (L T : ℕ) (hL : 0 < L) (st : RunState) :
    runInputs (pipelineDrawing L) T st 2 = (do
      let x ← st[0]!
      pure [x[0]?.getD (Array.replicate (T+1) none)]) := by
  simp [runInputs,pipePrim_reg L 0 hL,Prim.arity,Array.getElem!_eq_getD,
    Array.getD_eq_getD_getElem?,pipeDrivers_reg_zero L hL]
  cases st[0]?.getD default <;> rfl

private theorem pipeInputs_reg_succ (L T i : ℕ) (hi : i+1 < L) (st : RunState) :
    runInputs (pipelineDrawing L) T st (i+3) = (do
      let x ← st[i+2]!
      pure [x[0]?.getD (Array.replicate (T+1) none)]) := by
  have hp := pipePrim_reg L (i+1) hi
  have hidx : i+1+2 = i+3 := by omega
  rw [hidx] at hp
  simp [runInputs,hp,Prim.arity,Array.getElem!_eq_getD,
    Array.getD_eq_getD_getElem?,pipeDrivers_reg_succ L i hi]
  cases st[i+2]?.getD default <;> rfl

private theorem pipeEquations (L : ℕ) (hL : 0 < L) (ins : Array (Array (Option TV))) (T : ℕ) :
    RunEquations (pipelineDrawing L) ins T (pipeTable L ins T) := by
  intro i hi
  have hib : i < L+2 := by simpa using hi
  have hc : i = 0 ∨ i = 1 ∨ ∃ k, k < L ∧ i = k+2 := by
    by_cases h0 : i = 0
    · exact Or.inl h0
    · by_cases h1 : i = 1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨i-2,by omega,by omega⟩)
  rcases hc with rfl | rfl | ⟨k,hk,rfl⟩
  · refine ⟨[],pipeInputs_d L T _,?_⟩
    rw [pipePrim_d,pipeBlock_in]
    exact (Array.getElem?_eq_some_iff.mp (pipeTable_d L ins T)).choose_spec
  · refine ⟨[pipelineRunStream L ins T],?_,?_⟩
    · rw [pipeInputs_q L T hL]
      have hh := pipeTable_reg L (L-1) (by omega) ins T
      have h1 : L-1+2 = L+1 := by omega
      have h2 : L-1+1 = L := by omega
      rw [h1,h2] at hh
      have hv := (Array.getElem?_eq_some_iff.mp hh).choose_spec
      simp [hv]
    · rw [pipePrim_q,pipeBlock_out]
      exact (Array.getElem?_eq_some_iff.mp (pipeTable_q L ins T)).choose_spec
  · cases k with
    | zero =>
      refine ⟨[pipelineRunStream 0 ins T],?_,?_⟩
      · rw [pipeInputs_reg_zero L T hL]
        have hv := (Array.getElem?_eq_some_iff.mp (pipeTable_d L ins T)).choose_spec
        simp [hv]
      · rw [pipePrim_reg L 0 hL,pipeBlock_reg]
        exact (Array.getElem?_eq_some_iff.mp (pipeTable_reg L 0 hL ins T)).choose_spec
    | succ k =>
      have hki : k+1 < L := hk
      have hidx : k+1+2 = k+3 := by omega
      refine ⟨[pipelineRunStream (k+1) ins T],?_,?_⟩
      · rw [hidx,pipeInputs_reg_succ L T k hki]
        simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,pipeTable_reg L k (by omega)]
      · rw [pipePrim_reg L (k+1) hki,pipeBlock_reg]
        exact (Array.getElem?_eq_some_iff.mp (pipeTable_reg L (k+1) hki ins T)).choose_spec

private theorem pipeTop (L : ℕ) (hL : 0 < L) :
    ∀ i < (pipelineDrawing L).blocks.length, i ≠ 1 →
      ∀ j < (runPrim (pipelineDrawing L) i).arity, ∀ s q,
      ((runDrivers (pipelineDrawing L))[i]!)[j]?.getD none = some (s,q) → s ≠ 1 ∧ s < i := by
  intro i hi hne j hj s q hd
  have hc : i = 0 ∨ ∃ k, k < L ∧ i = k+2 := by
    simp at hi
    by_cases h0 : i = 0
    · exact Or.inl h0
    · exact Or.inr ⟨i-2,by omega,by omega⟩
  rcases hc with rfl | ⟨k,hk,rfl⟩
  · simp [pipePrim_d,Prim.arity] at hj
  · cases k with
    | zero =>
      have hj0 : j = 0 := by simp [pipePrim_reg L 0 hL,Prim.arity] at hj; omega
      subst j
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,pipeDrivers_reg_zero L hL] at hd
      obtain ⟨rfl,rfl⟩ := hd
      omega
    | succ k =>
      have hki : k+1 < L := hk
      have hp := pipePrim_reg L (k+1) hki
      have hidx : k+1+2 = k+3 := by omega
      rw [hidx] at hp
      have hj0 : j = 0 := by simp [hp,Prim.arity,hidx] at hj; omega
      subst j
      simp [hidx,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
        pipeDrivers_reg_succ L k hki] at hd
      obtain ⟨rfl,rfl⟩ := hd
      omega

private theorem pipeQDeps (L : ℕ) (hL : 0 < L) :
    ∀ j < (runPrim (pipelineDrawing L) 1).arity, ∀ s q,
      ((runDrivers (pipelineDrawing L))[1]!)[j]?.getD none = some (s,q) →
      s ≠ 1 ∧ s < (pipelineDrawing L).blocks.length := by
  intro j hj s q hd
  have hj0 : j = 0 := by simp [pipePrim_q,Prim.arity] at hj; omega
  subst j
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,pipeDrivers_q_pos L hL] at hd
  obtain ⟨rfl,rfl⟩ := hd
  simp
  omega

private theorem pipeSkip (L : ℕ) (hL : 0 < L) (ins : Array (Array (Option TV))) (T : ℕ) :
    runInputs (pipelineDrawing L) T (pipePartial (pipeTable L ins T) 1) 1 = none := by
  rw [pipeInputs_q L T hL, pipePartial_get]
  simp [show ¬ L+1 < 1 by omega]

private theorem pipeSchedule (L : ℕ) (hL : 0 < L) (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (pipelineDrawing L) ins T = (pipeTable L ins T).map some := by
  let table := pipeTable L ins T
  let states : ℕ → RunState := fun i => if i = 0 then Array.replicate (L+2) none
    else if i = 1 then pipePartial table table.size else table.map some
  have hs := runSchedule_of_scans (pipelineDrawing L) ins T 2 states
    (by simp) (by simp [states])
    (by
      intro i hi
      interval_cases i
      · simpa [states,table] using pipeFirstScan (pipelineDrawing L) ins T table
          (by simp [table]) (by simp; omega) (pipeEquations L hL ins T)
          (pipeSkip L hL ins T) (pipeTop L hL)
      · simpa [states,table] using pipeSecondScan (pipelineDrawing L) ins T table
          (by simp [table]) (by simp; omega) (pipeEquations L hL ins T) (pipeQDeps L hL))
    (by simp [states,table])
    (by
      intro i hi
      change ((table.map some)[i]!).isSome = true
      rw [getElem!_pos _ i (by simp [table]; simpa using hi)]
      simp)
  simpa [states,table] using hs

private theorem pipeFoldZeros (L : ℕ) : (List.replicate L (0:ℕ)).foldl max 1 = 1 := by
  induction L with
  | zero => rfl
  | succ L ih => simp [List.replicate_succ,ih]

private theorem pipeCollect (L T : ℕ) (st : RunState) :
    runCollect (pipelineDrawing L) T st = #[((st[1]!).bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  simp [runCollect,pipelineDrawing,List.map_map,Function.comp_def,List.findIdx?_cons,pipeFoldZeros]

private theorem pipeRun_pos (L : ℕ) (hL : 0 < L) (ins : Array (Array (Option TV))) (T : ℕ) :
    (pipelineDrawing L).run ins T = #[pipelineRunStream L ins T] := by
  rw [run_eq_schedule,pipeSchedule L hL ins T,pipeCollect]
  have hv := (Array.getElem?_eq_some_iff.mp (pipeTable_q L ins T)).choose_spec
  simp [hv]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem pipeRun_zero (ins : Array (Array (Option TV))) (T : ℕ) :
    (pipelineDrawing 0).run ins T = #[pipelineRunStream 0 ins T] := by
  have hf : ∀ (i : ℕ) (h : i < 2), [false,false][i] = false := by
    intro i hi
    interval_cases i <;> rfl
  simp (maxSteps := 1000000) [hf,Netlist.run,pipelineDrawing,Netlist.driver,Prim.arity,Prim.outPorts,
    Prim.stateful,Prim.latency,List.range_succ,List.findIdx?_cons,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,pipelineRunStream,pipelineSamples]

/-- The generated pipeline's actual optimized runner preserves the exact finite
stream, including absent samples and per-cycle type changes. -/
theorem pipeline_run (L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    (pipelineDrawing L).run ins T = #[pipelineRunStream L ins T] := by
  cases L with
  | zero => exact pipeRun_zero ins T
  | succ L => exact pipeRun_pos (L+1) (by omega) ins T

/-- The library semantics execute the original generated drawing for any latency. -/
theorem pipeline_sem (L fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (pipeline (L : ℤ)) ins T = #[pipelineRunStream L ins T] := by
  rw [pipeline_nat]
  exact pipeline_run L ins T

/-- Exact sample of the actual generated pipeline library, for every finite prefix. -/
theorem pipeline_sem_value (L fuel T t : ℕ) (ins : Array (Array (Option TV))) (ht : t ≤ T) :
    ((Netlist.sem fuel (pipeline (L : ℤ)) ins T)[0]?.bind (·[t]?)).getD none =
      pipelineSamples ins L t := by
  rw [pipeline_sem]
  simpa using pipeStream_value L ins T t ht

/-- A present input of fixed type yields the usual fixed-latency stream. -/
theorem pipelineSamples_fixed (L T : ℕ) (ins : Array (Array (Option TV)))
    (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ∀ t ≤ T, pipelineSamples ins L t = some ⟨ty,delayed L 0 x t⟩ := by
  induction L with
  | zero =>
    intro t ht
    simpa [pipelineSamples,delayed] using hx t ht
  | succ L ih =>
    intro t ht
    cases t with
    | zero =>
      have h := ih 0 (by omega)
      simp [pipelineSamples,pipelineRegisterSample,h,delayed]
    | succ t =>
      have hn := ih (t+1) (by omega)
      have hp := ih t (by omega)
      simp [pipelineSamples,pipelineRegisterSample,hn,hp,delayed]

/-- Fixed-type input samples produce a delay of exactly L cycles, initialized to zero. -/
theorem pipeline_sem_fixed (L fuel T t : ℕ) (ins : Array (Array (Option TV)))
    (ty : Ty) (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (pipeline (L : ℤ)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L 0 x t⟩ := by
  rw [pipeline_sem_value L fuel T t ins ht]
  exact pipelineSamples_fixed L T ins ty x hx t ht

/-- Input prefix constructed by `Netlist.out` for the pipeline's single inport. -/
def pipelineOutInputs (inp : ℕ → ℕ → Option TV) (T : ℕ) : Array (Array (Option TV)) :=
  #[(List.range (T+1)).toArray.map fun t => inp 1 t]

/-- `Netlist.out` has the same exact optional-sample behavior as the runner. -/
theorem pipeline_out (L fuel t : ℕ) (inp : ℕ → ℕ → Option TV) :
    (pipelineDrawing L).out inp fuel 1 t = pipelineSamples (pipelineOutInputs inp t) L t := by
  have h : (pipelineDrawing L).out inp fuel 1 t =
      (((pipelineDrawing L).run (pipelineOutInputs inp t) t)[0]?.bind (·[t]?)).getD none := by
    simp [Netlist.out,pipelineDrawing,List.filterMap_map,pipelineOutInputs]
  rw [h,pipeline_run]
  simpa using pipeStream_value L (pipelineOutInputs inp t) t t (le_refl t)

/-- Convenient output-port version for a present fixed-type input prefix. -/
theorem pipeline_out_fixed (L fuel t : ℕ) (inp : ℕ → ℕ → Option TV)
    (ty : Ty) (x : ℕ → ℕ) (hx : ∀ s ≤ t, inp 1 s = some ⟨ty,x s⟩) :
    (pipelineDrawing L).out inp fuel 1 t = some ⟨ty,delayed L 0 x t⟩ := by
  rw [pipeline_out]
  apply pipelineSamples_fixed L t (pipelineOutInputs inp t) ty x
  · intro s hs
    simpa [pipelineOutInputs,show s < t+1 by omega] using hx s hs
  · rfl

end Casper.Blocks
