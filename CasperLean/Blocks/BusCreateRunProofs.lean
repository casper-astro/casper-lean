import CasperLean.Blocks.BusCreateStructure
import CasperLean.Blocks.BusCreateValueLemmas
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private abbrev Stream := Array (Option TV)
private abbrev Outputs := Array Stream

private def bcInStream (ins : Array Stream) (T q : ℕ) : Stream :=
  (List.range (T+1)).toArray.map fun t => (ins[q]?.bind (·[t]?)).getD none

private def bcUnsignedStream (ins : Array Stream) (T q : ℕ) : Stream :=
  (List.range (T+1)).toArray.map fun t => do
    (Prim.reinterpret .unsigned 0).evalComb (← [(bcInStream ins T q)[t]?.getD none].mapM id)

private def bcPackedStream (N : ℕ) (ins : Array Stream) (T : ℕ) : Stream :=
  (List.range (T+1)).toArray.map fun t => do
    (Prim.concat N).evalComb (← ((List.range N).map fun q =>
      (bcUnsignedStream ins T q)[t]?.getD none).mapM id)

private def bcNode (N : ℕ) (ins : Array Stream) (T : ℕ) : BC → Outputs
  | .busOut | .concat => #[bcPackedStream N ins T]
  | .inp k => #[bcInStream ins T (k-1)]
  | .reint k => #[bcUnsignedStream ins T (k-1)]

private def bcTable (N : ℕ) (ins : Array Stream) (T : ℕ) : Array Outputs :=
  (bcBase N).blocks.toArray.map fun v => bcNode N ins T v.1

/-- During the first forward pass, slots zero and one await the input lanes. -/
private def bcPartial (table : Array Outputs) (k : ℕ) : RunState :=
  (List.range table.size).toArray.map fun i => if 2 ≤ i ∧ i < k then table[i]? else none

@[simp] private theorem bcPartial_size (table : Array Outputs) (k : ℕ) :
    (bcPartial table k).size = table.size := by simp [bcPartial]

@[simp] private theorem bcPartial_get (table : Array Outputs) (k i : ℕ) :
    (bcPartial table k)[i]! = if 2 ≤ i ∧ i < k then table[i]? else none := by
  by_cases hi : i < table.size
  · simp [bcPartial, hi]
  · simp [bcPartial, hi]
    rfl

private theorem bcPartial_empty (table : Array Outputs) (k : ℕ) (hk : k ≤ 2) :
    bcPartial table k = Array.replicate table.size none := by
  apply Array.ext
  · simp
  · intro i hi hj
    have h : ¬(2 ≤ i ∧ i < k) := by omega
    simp [bcPartial, h]

private theorem bcPartial_set (table : Array Outputs) (i : ℕ)
    (hlo : 2 ≤ i) (hi : i < table.size) :
    (bcPartial table i).set! i (some table[i]) = bcPartial table (i+1) := by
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
      simp [bcPartial_get, hlo, Array.getElem?_eq_some_getElem! _ _ hi, hget]
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hji)]
      simp only [bcPartial_get]
      have hlt : j < i+1 ↔ j < i := by omega
      simp only [hlt]
  · rw [Array.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj),
      Array.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj)]

private theorem bcFirstScan {ι : Type} [DecidableEq ι]
    (nl : Netlist ι) (ins : Array Stream) (T : ℕ) (table : Array Outputs)
    (hsize : table.size = nl.blocks.length) (hn : 2 < nl.blocks.length)
    (heq : RunEquations nl ins T table)
    (hzero : runInputs nl T (Array.replicate nl.blocks.length none) 0 = none)
    (hone : runInputs nl T (Array.replicate nl.blocks.length none) 1 = none)
    (htail : ∀ i, 2 ≤ i → i < nl.blocks.length → ∀ j < (runPrim nl i).arity, ∀ s q,
      ((runDrivers nl)[i]!)[j]?.getD none = some (s,q) → 2 ≤ s ∧ s < i) :
    runScan nl ins T (Array.replicate nl.blocks.length none) = (bcPartial table table.size,true) := by
  let states := fun i => (bcPartial table i, decide (2 < i))
  have hz : states 0 = (Array.replicate nl.blocks.length none,false) := by
    rw [show states 0 = (bcPartial table 0,false) by rfl,
      bcPartial_empty table 0 (by omega), hsize]
  have hstep : ∀ i < nl.blocks.length, runStep nl ins T (states i) i = states (i+1) := by
    intro i hi
    by_cases hlo : 2 ≤ i
    · have hit : i < table.size := by omega
      have hin : runInputs nl T (bcPartial table i) i = runInputs nl T (table.map some) i := by
        apply runInputs_congr
        intro j hj s q hd
        have ⟨hslo,hsi⟩ := htail i hlo hi j hj s q hd
        have hst : s < table.size := by omega
        rw [bcPartial_get]
        simp [hslo, hsi, hst]
      obtain ⟨srcs,hsrc,hval⟩ := heq i hit
      change runStep nl ins T (bcPartial table i, decide (2 < i)) i =
        (bcPartial table (i+1), decide (2 < i+1))
      simp only [runStep, bcPartial_get, Nat.lt_irrefl, and_false, ↓reduceIte,
        Option.isSome_none, Bool.false_eq_true, hin, hsrc]
      rw [← hval, bcPartial_set table i hlo hit]
      simp [show 2 < i+1 by omega]
    · have hic : i = 0 ∨ i = 1 := by omega
      rcases hic with rfl | rfl
      · simp [states, runStep, bcPartial_empty table 0 (by omega),
          bcPartial_empty table 1 (by omega), hsize, hzero]
      · simp [states, runStep, bcPartial_empty table 1 (by omega),
          bcPartial_empty table 2 (by omega), hsize, hone]
  have h := runScan_of_steps nl ins T (Array.replicate nl.blocks.length none) states hz hstep
  simpa [states, hsize, hn] using h

private theorem bcMapM_congr {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]

@[simp] private theorem bcTable_size (N : ℕ) (ins : Array Stream) (T : ℕ) :
    (bcTable N ins T).size = (bcBase N).blocks.length := by simp [bcTable]

private theorem bcTable_out (N : ℕ) (hN : 1 < N) (ins : Array Stream) (T : ℕ) :
    (bcTable N ins T)[0]? = some #[bcPackedStream N ins T] := by
  simp [bcTable, bcNode, bcBase_blocks_get_out N hN]

private theorem bcTable_concat (N : ℕ) (hN : 1 < N) (ins : Array Stream) (T : ℕ) :
    (bcTable N ins T)[1]? = some #[bcPackedStream N ins T] := by
  simp [bcTable, bcNode, bcBase_blocks_get_concat N hN]

private theorem bcTable_inp (N q : ℕ) (hN : 1 < N) (hq : q < N)
    (ins : Array Stream) (T : ℕ) :
    (bcTable N ins T)[2+2*q]? = some #[bcInStream ins T q] := by
  simp [bcTable, bcNode, bcBase_blocks_get_inp N q hN hq]

private theorem bcTable_reint (N q : ℕ) (hN : 1 < N) (hq : q < N)
    (ins : Array Stream) (T : ℕ) :
    (bcTable N ins T)[3+2*q]? = some #[bcUnsignedStream ins T q] := by
  simp [bcTable, bcNode, bcBase_blocks_get_reint N q hN hq]

private theorem bcInputs_out (N : ℕ) (hN : 1 < N) (T : ℕ) (st : RunState) :
    runInputs (bcBase N) T st 0 = (do
      let x ← st[1]!
      pure [x[0]?.getD (Array.replicate (T+1) none)]) := by
  simp [runInputs, bcBase_runPrim_out N hN, Prim.arity,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, bcBase_runDrivers_out N hN]
  cases st[1]?.getD default <;> rfl

private theorem bcInputs_inp (N q : ℕ) (hN : 1 < N) (hq : q < N) (T : ℕ) (st : RunState) :
    runInputs (bcBase N) T st (2+2*q) = some [] := by
  simp [runInputs, bcBase_runPrim_inp N q hN hq, Prim.arity]

private theorem bcInputs_reint (N q : ℕ) (hN : 1 < N) (hq : q < N) (T : ℕ) (st : RunState) :
    runInputs (bcBase N) T st (3+2*q) = (do
      let x ← st[2+2*q]!
      pure [x[0]?.getD (Array.replicate (T+1) none)]) := by
  simp [runInputs, bcBase_runPrim_reint N q hN hq, Prim.arity,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, bcBase_runDrivers_reint N q hN hq]
  cases st[2+2*q]?.getD default <;> rfl

private theorem bcInputs_concat (N : ℕ) (hN : 1 < N) (T : ℕ) (st : RunState) :
    runInputs (bcBase N) T st 1 = (List.range N).mapM fun q =>
      st[3+2*q]!.map fun x => x[0]?.getD (Array.replicate (T+1) none) := by
  unfold runInputs
  rw [bcBase_runPrim_concat N hN]
  simp only [Prim.arity]
  apply bcMapM_congr
  intro q hq
  have hq' := List.mem_range.mp hq
  simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, bcBase_runDrivers_concat N hN, hq']

private theorem bcUnsigned_block (ins : Array Stream) (T q : ℕ) :
    runBlockStreams ins T (.reinterpret .unsigned 0) [bcInStream ins T q] =
      #[bcUnsignedStream ins T q] := by
  simp [runBlockStreams, Prim.stateful, Prim.latency, bcUnsignedStream]

private theorem bcConcat_block (N : ℕ) (ins : Array Stream) (T : ℕ) :
    runBlockStreams ins T (.concat N) ((List.range N).map (bcUnsignedStream ins T)) =
      #[bcPackedStream N ins T] := by
  simp [runBlockStreams, Prim.stateful, Prim.latency, bcPackedStream, List.map_map,
    Function.comp_def]

private theorem bcEquations (N : ℕ) (hN : 1 < N) (ins : Array Stream) (T : ℕ) :
    RunEquations (bcBase N) ins T (bcTable N ins T) := by
  intro i hi
  have hi' : i < (bcBase N).blocks.length := by simpa using hi
  rcases bcBase_index_cases N i hN hi' with rfl | rfl | ⟨q,hq,rfl | rfl⟩
  · refine ⟨[bcPackedStream N ins T], ?_, ?_⟩
    · rw [bcInputs_out N hN]
      simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, bcTable_concat N hN]
    · rw [bcBase_runPrim_out N hN]
      have ht := bcTable_out N hN ins T
      exact (Array.getElem?_eq_some_iff.mp ht).choose_spec
  · refine ⟨(List.range N).map (bcUnsignedStream ins T), ?_, ?_⟩
    · rw [bcInputs_concat N hN]
      apply bc_mapM_some
      intro q hq
      simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
        bcTable_reint N q hN (List.mem_range.mp hq)]
    · rw [bcBase_runPrim_concat N hN, bcConcat_block]
      exact (Array.getElem?_eq_some_iff.mp (bcTable_concat N hN ins T)).choose_spec
  · refine ⟨[], bcInputs_inp N q hN hq T _, ?_⟩
    rw [bcBase_runPrim_inp N q hN hq]
    have ht := bcTable_inp N q hN hq ins T
    simpa [runBlockStreams, bcInStream] using (Array.getElem?_eq_some_iff.mp ht).choose_spec
  · refine ⟨[bcInStream ins T q], ?_, ?_⟩
    · rw [bcInputs_reint N q hN hq]
      simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, bcTable_inp N q hN hq]
    · rw [bcBase_runPrim_reint N q hN hq, bcUnsigned_block]
      exact (Array.getElem?_eq_some_iff.mp (bcTable_reint N q hN hq ins T)).choose_spec

private theorem bcTailOrder (N : ℕ) (hN : 1 < N) :
    ∀ i, 2 ≤ i → i < (bcBase N).blocks.length → ∀ j < (runPrim (bcBase N) i).arity,
      ∀ s q, ((runDrivers (bcBase N))[i]!)[j]?.getD none = some (s,q) → 2 ≤ s ∧ s < i := by
  intro i hlo hi j hj s port hd
  rcases bcBase_index_cases N i hN hi with rfl | rfl | ⟨q,hq,rfl | rfl⟩
  · omega
  · omega
  · simp [bcBase_runPrim_inp N q hN hq, Prim.arity] at hj
  · have hj0 : j = 0 := by simpa [bcBase_runPrim_reint N q hN hq, Prim.arity] using hj
    subst j
    simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, bcBase_runDrivers_reint N q hN hq] at hd
    rcases hd with ⟨rfl,rfl⟩
    omega

private theorem bcFirstScan_actual (N : ℕ) (hN : 1 < N) (ins : Array Stream) (T : ℕ) :
    runScan (bcBase N) ins T (Array.replicate (bcBase N).blocks.length none) =
      (bcPartial (bcTable N ins T) (bcTable N ins T).size,true) := by
  apply bcFirstScan (bcBase N) ins T (bcTable N ins T) (bcTable_size N ins T)
    (by rw [bcBase_blocks_length N hN]; omega) (bcEquations N hN ins T)
  · rw [bcInputs_out N hN]
    simp [bcBase_blocks_length N hN, show 1 < 2+2*N by omega]
  · rw [bcInputs_concat N hN]
    obtain ⟨n,rfl⟩ : ∃ n, N = n+1 := ⟨N-1, by omega⟩
    rw [List.range_succ_eq_map, List.mapM_cons]
    simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, bcBase_blocks_length (n+1) hN,
      show 3 < 2+2*(n+1) by omega]
  · exact bcTailOrder N hN

private def bcTail (N : ℕ) (ins : Array Stream) (T : ℕ) : RunState :=
  bcPartial (bcTable N ins T) (bcTable N ins T).size

private def bcJoined (N : ℕ) (ins : Array Stream) (T : ℕ) : RunState :=
  (bcTail N ins T).set! 1 (some #[bcPackedStream N ins T])

private def bcDone (N : ℕ) (ins : Array Stream) (T : ℕ) : RunState :=
  (bcJoined N ins T).set! 0 (some #[bcPackedStream N ins T])

@[simp] private theorem bcTail_size (N : ℕ) (ins : Array Stream) (T : ℕ) :
    (bcTail N ins T).size = (bcBase N).blocks.length := by simp [bcTail]

@[simp] private theorem bcJoined_size (N : ℕ) (ins : Array Stream) (T : ℕ) :
    (bcJoined N ins T).size = (bcBase N).blocks.length := by simp [bcJoined]

@[simp] private theorem bcDone_size (N : ℕ) (ins : Array Stream) (T : ℕ) :
    (bcDone N ins T).size = (bcBase N).blocks.length := by simp [bcDone]

private theorem bcTail_get (N : ℕ) (ins : Array Stream) (T i : ℕ) :
    (bcTail N ins T)[i]! =
      if 2 ≤ i ∧ i < (bcTable N ins T).size then (bcTable N ins T)[i]? else none :=
  bcPartial_get _ _ _

private theorem bcDone_get (N : ℕ) (hN : 1 < N) (ins : Array Stream) (T i : ℕ)
    (hi : i < (bcTable N ins T).size) :
    (bcDone N ins T)[i]! = (bcTable N ins T)[i]? := by
  have hn : 1 < (bcBase N).blocks.length := by rw [bcBase_blocks_length N hN]; omega
  by_cases h0 : i = 0
  · subst i
    rw [bcDone, Array.getElem!_set!_self _ _ _ (by simp; omega)]
    exact (bcTable_out N hN ins T).symm
  by_cases h1 : i = 1
  · subst i
    rw [bcDone, Array.getElem!_set!_ne _ _ _ _ (by omega), bcJoined,
      Array.getElem!_set!_self _ _ _ (by simpa using hn)]
    exact (bcTable_concat N hN ins T).symm
  rw [bcDone, Array.getElem!_set!_ne _ _ _ _ (Ne.symm h0), bcJoined,
    Array.getElem!_set!_ne _ _ _ _ (Ne.symm h1), bcTail_get]
  simp [show 2 ≤ i by omega]

private theorem bcDone_eq (N : ℕ) (hN : 1 < N) (ins : Array Stream) (T : ℕ) :
    bcDone N ins T = (bcTable N ins T).map some := by
  apply Array.ext
  · simp
  · intro i hi hj
    have hit : i < (bcTable N ins T).size := by simpa using hi
    rw [← getElem!_pos (bcDone N ins T) i hi, bcDone_get N hN ins T i hit]
    simp

private theorem bcSecondScan (N : ℕ) (hN : 1 < N) (ins : Array Stream) (T : ℕ) :
    runScan (bcBase N) ins T (bcTail N ins T) = (bcJoined N ins T,true) := by
  have hn : 2 < (bcBase N).blocks.length := by rw [bcBase_blocks_length N hN]; omega
  have hstep0 : runStep (bcBase N) ins T (bcTail N ins T,false) 0 = (bcTail N ins T,false) := by
    simp [runStep, bcTail_get, bcInputs_out N hN]
  have hin : runInputs (bcBase N) T (bcTail N ins T) 1 =
      some ((List.range N).map (bcUnsignedStream ins T)) := by
    rw [bcInputs_concat N hN]
    apply bc_mapM_some
    intro q hq
    have hq' := List.mem_range.mp hq
    have hqt : 3+2*q < (bcTable N ins T).size := by
      rw [bcTable_size, bcBase_blocks_length N hN]; omega
    rw [bcTail_get, ite_eq_left ⟨by omega, hqt⟩, bcTable_reint N q hN hq']
    rfl
  have hstep1 : runStep (bcBase N) ins T (bcTail N ins T,false) 1 = (bcJoined N ins T,true) := by
    simp [runStep, bcTail_get, hin, bcBase_runPrim_concat N hN, bcConcat_block, bcJoined]
  let states := fun i => if i ≤ 1 then (bcTail N ins T,false) else (bcJoined N ins T,true)
  have hs := runScan_of_prefix (bcBase N) ins T (bcTail N ins T) 2 states (by omega)
    (by simp [states])
    (by
      intro i hi
      have hc : i = 0 ∨ i = 1 := by omega
      rcases hc with rfl | rfl
      · simpa [states] using hstep0
      · simpa [states] using hstep1)
    (by
      intro i hlo hi
      change ((bcJoined N ins T)[i]!).isSome = true
      rw [bcJoined, Array.getElem!_set!_ne _ _ _ _ (by omega), bcTail_get]
      simp [hlo, hi])
  simpa [states] using hs

private theorem bcThirdScan (N : ℕ) (hN : 1 < N) (ins : Array Stream) (T : ℕ) :
    runScan (bcBase N) ins T (bcJoined N ins T) = ((bcTable N ins T).map some,true) := by
  have hn : 1 < (bcBase N).blocks.length := by rw [bcBase_blocks_length N hN]; omega
  have hzero : (bcJoined N ins T)[0]! = none := by
    rw [bcJoined, Array.getElem!_set!_ne _ _ _ _ (by omega), bcTail_get]
    simp
  have hone : (bcJoined N ins T)[1]! = some #[bcPackedStream N ins T] := by
    rw [bcJoined, Array.getElem!_set!_self _ _ _ (by simpa using hn)]
  have hstep0 : runStep (bcBase N) ins T (bcJoined N ins T,false) 0 = (bcDone N ins T,true) := by
    simp [runStep, hzero, bcInputs_out N hN, hone, bcBase_runPrim_out N hN, runBlockStreams, bcDone]
  let states := fun i => if i = 0 then (bcJoined N ins T,false) else (bcDone N ins T,true)
  have hs := runScan_of_prefix (bcBase N) ins T (bcJoined N ins T) 1 states (by omega)
    (by simp [states])
    (by
      intro i hi
      have : i = 0 := by omega
      subst i
      simpa [states] using hstep0)
    (by
      intro i hlo hi
      change ((bcDone N ins T)[i]!).isSome = true
      rw [bcDone_eq N hN]
      rw [getElem!_pos _ i (by simpa using hi)]
      simp)
  simpa [states, bcDone_eq N hN] using hs

private theorem bcSchedule (N : ℕ) (hN : 1 < N) (ins : Array Stream) (T : ℕ) :
    runSchedule (bcBase N) ins T = (bcTable N ins T).map some := by
  let states := fun i => if i = 0 then Array.replicate (bcBase N).blocks.length none
    else if i = 1 then bcTail N ins T
    else if i = 2 then bcJoined N ins T else (bcTable N ins T).map some
  have hs := runSchedule_of_scans (bcBase N) ins T 3 states
    (by rw [bcBase_blocks_length N hN]; omega) (by simp [states])
    (by
      intro i hi
      interval_cases i
      · simpa [states, bcTail] using bcFirstScan_actual N hN ins T
      · simpa [states] using bcSecondScan N hN ins T
      · simpa [states] using bcThirdScan N hN ins T)
    (by simp [states])
    (by
      intro i hi
      change (((bcTable N ins T).map some)[i]!).isSome = true
      rw [getElem!_pos _ i (by simpa using hi)]
      simp)
  simpa [states] using hs

private theorem bcRun_many (N : ℕ) (hN : 1 < N) (ins : Array Stream) (T : ℕ) :
    (bcBase N).run ins T = #[bcPackedStream N ins T] := by
  rw [run_eq_schedule, bcSchedule N hN ins T, bcBase_runCollect N hN]
  simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, bcTable_out N hN]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem bcRun_one (ins : Array Stream) (T : ℕ) :
    (bcBase 1).run ins T = #[bcUnsignedStream ins T 0] := by
  have hf : ∀ (i : ℕ) (h : i < 3), [false,false,false][i] = false := by
    intro i hi
    interval_cases i <;> rfl
  simp (maxSteps := 1000000) [hf, Netlist.run, bcBase, Netlist.driver, Prim.arity, Prim.outPorts,
    Prim.stateful, Prim.latency, List.range_succ, List.findIdx?_cons,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, bcUnsignedStream, bcInStream]

/-- Output streams of general bus_create: reinterpret every input as raw unsigned
bits, and concatenate MSB first. Missing input samples are preserved by the
Option computations. The one-input drawing bypasses the concatenator. -/
def busCreateRunStreams (N : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Option TV)) :=
  if N = 1 then #[bcUnsignedStream ins T 0] else #[bcPackedStream N ins T]

/-- Exact optimized runner output for every generated positive-count bus_create. -/
theorem busCreate_run (N : ℕ) (hN : 1 ≤ N) (nl : Netlist BC)
    (hgen : busCreate (N : ℤ) = .ok nl) (ins : Array (Array (Option TV))) (T : ℕ) :
    nl.run ins T = busCreateRunStreams N ins T := by
  have hg : busCreate (N : ℤ) = .ok (bcBase N) := by
    rw [busCreate_eq, bc_clean N hN]
  have he : nl = bcBase N := Except.ok.inj (hgen.symm.trans hg)
  subst nl
  by_cases h1 : N = 1
  · subst N
    simpa [busCreateRunStreams] using bcRun_one ins T
  · simpa [busCreateRunStreams, h1] using bcRun_many N (by omega) ins T

/-- Actual hierarchical library semantics, with no runner/evaluator assumption. -/
theorem busCreate_sem (N : ℕ) (hN : 1 ≤ N) (fuel T : ℕ)
    (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busCreate (N : ℤ)) ins T = busCreateRunStreams N ins T := by
  have hg : busCreate (N : ℤ) = .ok (bcBase N) := by rw [busCreate_eq, bc_clean N hN]
  rw [hg]
  exact busCreate_run N hN (bcBase N) hg ins T

private theorem bcUnsignedStream_value (ins : Array Stream) (T t q : ℕ) (v : TV)
    (ht : t ≤ T) (hv : (ins[q]?.bind (·[t]?)).getD none = some v) :
    (bcUnsignedStream ins T q)[t]?.getD none = some (bcUnsigned v) := by
  simp [bcUnsignedStream, bcInStream, show t < T+1 by omega, hv, Prim.evalComb, bcUnsigned]

private theorem bcPackedStream_value (N T t : ℕ) (hN : 1 < N)
    (ins : Array Stream) (v : ℕ → TV) (ht : t ≤ T)
    (hv : ∀ q < N, (ins[q]?.bind (·[t]?)).getD none = some (v q)) :
    (bcPackedStream N ins T)[t]?.getD none =
      some ⟨{w := ((List.range N).map fun q => (v q).ty.w).sum},
        Casper.concat ((List.range N).map fun q => ((v q).bits,(v q).ty.w))⟩ := by
  have h := bc_runBlockStreams_concat_value N T t (by omega) ins (bcUnsignedStream ins T) v ht
    (fun q hq => bcUnsignedStream_value ins T t q (v q) ht (hv q hq))
  rw [bcConcat_block] at h
  simpa using h

/-- For arbitrary positive input count and arbitrary typed streams, each present
cycle is packed in MSB-first order. No bit-fit, signedness, or binary-point
hypothesis is required: the generated reinterprets erase the input tags. -/
theorem busCreate_sem_value (N : ℕ) (hN : 1 ≤ N) (fuel T t : ℕ)
    (ins : Array (Array (Option TV))) (v : ℕ → TV) (ht : t ≤ T)
    (hv : ∀ q < N, (ins[q]?.bind (·[t]?)).getD none = some (v q)) :
    ((Netlist.sem fuel (busCreate (N : ℤ)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := ((List.range N).map fun q => (v q).ty.w).sum},
        Casper.concat ((List.range N).map fun q => ((v q).bits,(v q).ty.w))⟩ := by
  rw [busCreate_sem N hN fuel T ins]
  by_cases h1 : N = 1
  · subst N
    simp only [busCreateRunStreams, ↓reduceIte]
    simpa [bcUnsigned, Casper.concat] using bcUnsignedStream_value ins T t 0 (v 0) ht (hv 0 (by omega))
  · simp only [busCreateRunStreams, h1, ↓reduceIte]
    simpa using bcPackedStream_value N T t (by omega) ins v ht hv

end Casper.Blocks
