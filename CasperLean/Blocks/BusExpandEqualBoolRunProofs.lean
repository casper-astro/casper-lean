/- Actual optimized runner correctness for equal-width Boolean bus expansion. -/
import CasperLean.Blocks.BusExpandEqualProofs
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW

private def bebRunBlocks (N : ℕ) (q : ℕ) : List (BE × Prim) :=
  let k := N - q
  [(.slice k, .sliceU 1 (-(q : ℤ)) true),
   (.out k, .outport (q+1))]

private def bebRunWires (N : ℕ) (q : ℕ) : List (Wire BE) :=
  let k := N-q
  [⟨.busIn,1,.slice k,1⟩, ⟨.slice k,1,.out k,1⟩]

private theorem beb_run_blocks (N : ℕ) :
    (busExpandEqualBoolDrawing N).blocks =
      [(.busIn, .inport 1)] ++ (List.range N).flatMap (bebRunBlocks N) := by rfl

private theorem beb_run_wires (N : ℕ) :
    (busExpandEqualBoolDrawing N).wires =
      (List.range N).flatMap (bebRunWires N) := by rfl

private theorem beb_run_block_mem (N : ℕ) (v : BE × Prim) :
    v ∈ (busExpandEqualBoolDrawing N).blocks ↔ v = (.busIn,.inport 1) ∨
      ∃ q < N,
        v = (.slice (N-q), .sliceU 1 (-(q : ℤ)) true) ∨
        v = (.out (N-q), .outport (q+1)) := by
  simp [beb_run_blocks, bebRunBlocks, List.mem_flatMap, List.mem_range]

private theorem beb_run_wire_mem (N : ℕ) (w : Wire BE) :
    w ∈ (busExpandEqualBoolDrawing N).wires ↔ ∃ q < N,
      w = ⟨.busIn,1,.slice (N-q),1⟩ ∨
      w = ⟨.slice (N-q),1,.out (N-q),1⟩ := by
  simp [beb_run_wires, bebRunWires, List.mem_flatMap, List.mem_range]

/-- The per-cycle slice operation of a generated Boolean lane,
including missing input values and invalid input widths. -/
def busExpandEqualBoolCycle (_N q : ℕ) (input : Option TV) : Option TV := do
  let v ← input
  (Prim.sliceU 1 (-(q : ℤ)) true).evalComb [v]

/-- Candidate output arrays, in physical port order, obtained by applying the
actual Boolean slice primitive to each observed input cycle. -/
def busExpandEqualBoolStreams (N : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  (List.range N).toArray.map fun q =>
    (List.range (T+1)).toArray.map fun t =>
      busExpandEqualBoolCycle N q ((ins[0]?.bind (·[t]?)).getD none)

private def bebRunNodes (n q : ℕ) : List BE :=
  [.slice (n-q), .out (n-q)]

private theorem bebRunNodes_nodup (n : ℕ) :
    ((List.range n).flatMap (bebRunNodes n)).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro q hq
    simp [bebRunNodes]
  · apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj hij
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    apply List.disjoint_left.mpr
    intro k hki hkj
    simp only [bebRunNodes, List.mem_cons] at hki hkj
    rcases hki with hki | hki <;> rcases hkj with hkj | hkj <;>
      simp_all <;> omega

/-- Every generated block identifier is unique, regardless of lane count. -/
theorem busExpandEqualBoolDrawing_nodup (N : ℕ) :
    ((busExpandEqualBoolDrawing N).blocks.map Prod.fst).Nodup := by
  rw [beb_run_blocks]
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_flatMap]
  change (.busIn :: (List.range N).flatMap (bebRunNodes N)).Nodup
  apply List.nodup_cons.mpr
  constructor
  · simp [List.mem_flatMap, bebRunNodes]
  · exact bebRunNodes_nodup N

private def bebInputPrefix (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[0]?.bind (·[t]?)).getD none

private def bebUnaryPrefix (p : Prim) (input : Array (Option TV)) (T : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => do
    let x ← input[t]?.getD none
    p.evalComb [x]

private def bebSlicePrefix (_N : ℕ) (q : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  bebUnaryPrefix (.sliceU 1 (-(q : ℤ)) true) (bebInputPrefix ins T) T

/-- The lane prefix really is the pointwise primitive pipeline, including absent
input and primitive type/width failures. -/
private theorem bebSlicePrefix_eq (N : ℕ) (q T : ℕ)
    (ins : Array (Array (Option TV))) :
    bebSlicePrefix N q ins T =
      (List.range (T+1)).toArray.map fun t =>
        busExpandEqualBoolCycle N q ((ins[0]?.bind (·[t]?)).getD none) := by
  unfold bebSlicePrefix bebUnaryPrefix
  apply Array.map_congr_left
  intro t ht
  have ht' : t < T+1 := by simpa using ht
  simp [bebInputPrefix, ht', busExpandEqualBoolCycle]

/-- Candidate block streams for the scheduler: every real block has one output
stream and each wire reads port one. -/
private def bebNodePrefix (N : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) : BE → Array (Array (Option TV))
  | .busIn => #[bebInputPrefix ins T]
  | .reint _ => #[]
  | .slice k => #[bebSlicePrefix N (N-k) ins T]
  | .out k => #[bebSlicePrefix N (N-k) ins T]

private theorem bebNodePrefix_slice (N : ℕ) (q : ℕ) (hq : q < N)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    bebNodePrefix N ins T (.slice (N-q)) = #[bebSlicePrefix N q ins T] := by
  simp [bebNodePrefix, show N-(N-q) = q by omega]

private theorem bebNodePrefix_out (N : ℕ) (q : ℕ) (hq : q < N)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    bebNodePrefix N ins T (.out (N-q)) = #[bebSlicePrefix N q ins T] := by
  simp [bebNodePrefix, show N-(N-q) = q by omega]

private theorem bebFlat_length (N : ℕ) (n : ℕ) :
    ((List.range n).flatMap (bebRunBlocks N)).length = 2*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, bebRunBlocks, List.length_cons,
      List.length_nil] at *
    omega

private theorem bebFlat_get (N : ℕ) (n q j : ℕ) (hq : q < n) (hj : j < 2) :
    ((List.range n).flatMap (bebRunBlocks N))[2*q+j]? = (bebRunBlocks N q)[j]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases hqn : q < n
    · rw [List.getElem?_append_left (by rw [bebFlat_length]; omega)]
      exact ih hqn
    · have hqeq : q = n := by omega
      subst q
      rw [List.getElem?_append_right (by rw [bebFlat_length]; omega), bebFlat_length]
      congr 1
      omega

private theorem bebBlocks_get (N : ℕ) (q j : ℕ)
    (hq : q < N) (hj : j < 2) :
    (busExpandEqualBoolDrawing N).blocks[1+2*q+j]? = (bebRunBlocks N q)[j]? := by
  rw [beb_run_blocks]
  have he : 1+2*q+j = (2*q+j)+1 := by omega
  rw [he]
  simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ]
  exact bebFlat_get N N q j hq hj

private theorem bebBlocks_find (N : ℕ) (i : ℕ) (v : BE × Prim)
    (hget : (busExpandEqualBoolDrawing N).blocks[i]? = some v) :
    (busExpandEqualBoolDrawing N).blocks.toArray.findIdx? (fun b => b.1 = v.1) = some i := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi, ?_, ?_⟩
  · simp [List.getElem_toArray, he]
  · intro j hj hjmatch
    have hj' : j < (busExpandEqualBoolDrawing N).blocks.length := by omega
    have hjEq : ((busExpandEqualBoolDrawing N).blocks[j]'hj').1 = v.1 := by
      simpa [List.getElem_toArray] using hjmatch
    have hids : (((busExpandEqualBoolDrawing N).blocks.map Prod.fst)[j]'(by simpa using hj')) =
        (((busExpandEqualBoolDrawing N).blocks.map Prod.fst)[i]'(by simpa using hi)) := by
      simpa [List.getElem_map, he] using hjEq
    have : j = i := (busExpandEqualBoolDrawing_nodup N).getElem_inj_iff.mp hids
    omega

private theorem bebBlocks_get_in (N : ℕ) :
    (busExpandEqualBoolDrawing N).blocks[0]? = some (.busIn, .inport 1) := by
  simp [beb_run_blocks]

private theorem bebBlocks_get_slice (N : ℕ) (q : ℕ) (hq : q < N) :
    (busExpandEqualBoolDrawing N).blocks[1+2*q]? = some
      (.slice (N-q), .sliceU 1 (-(q : ℤ)) true) := by
  simpa [bebRunBlocks] using bebBlocks_get N q 0 hq (by decide)

private theorem bebBlocks_get_out (N : ℕ) (q : ℕ) (hq : q < N) :
    (busExpandEqualBoolDrawing N).blocks[2+2*q]? = some
      (.out (N-q), .outport (q+1)) := by
  have he : 2+2*q = 1+2*q+1 := by omega
  rw [he]
  simpa [bebRunBlocks] using bebBlocks_get N q 1 hq (by decide)

private theorem bebDriver_slice (N : ℕ) (q : ℕ) (hq : q < N) :
    (busExpandEqualBoolDrawing N).driver (.slice (N-q)) 1 = some (.busIn,1) := by
  apply Netlist.driver_of_unique
  · exact (beb_run_wire_mem N _).mpr ⟨q,hq,Or.inl rfl⟩
  · intro w hw hdst hdp
    rcases (beb_run_wire_mem N w).mp hw with ⟨i,hi,h|h⟩
    · cases h; rfl
    · cases h; cases hdst

private theorem bebDriver_out (N : ℕ) (q : ℕ) (hq : q < N) :
    (busExpandEqualBoolDrawing N).driver (.out (N-q)) 1 = some (.slice (N-q),1) := by
  apply Netlist.driver_of_unique
  · exact (beb_run_wire_mem N _).mpr ⟨q,hq,Or.inr rfl⟩
  · intro w hw hdst hdp
    rcases (beb_run_wire_mem N w).mp hw with ⟨i,hi,h|h⟩
    · cases h; cases hdst
    · cases h
      simp at hdst
      have : i = q := by omega
      subst i
      rfl

private theorem bebFind_in (N : ℕ) :
    (busExpandEqualBoolDrawing N).blocks.toArray.findIdx? (fun b => b.1 = .busIn) = some 0 := by
  exact bebBlocks_find N 0 _ (bebBlocks_get_in N)

private theorem bebFind_slice (N : ℕ) (q : ℕ) (hq : q < N) :
    (busExpandEqualBoolDrawing N).blocks.toArray.findIdx?
      (fun b => b.1 = .slice (N-q)) = some (1+2*q) := by
  exact bebBlocks_find N _ _ (bebBlocks_get_slice N q hq)

private theorem bebFind_out (N : ℕ) (q : ℕ) (hq : q < N) :
    (busExpandEqualBoolDrawing N).blocks.toArray.findIdx?
      (fun b => b.1 = .out (N-q)) = some (2+2*q) := by
  exact bebBlocks_find N _ _ (bebBlocks_get_out N q hq)

private def bebCandidate (N : ℕ) (ins : Array (Array (Option TV)))
    (T : ℕ) : Array (Array (Array (Option TV))) :=
  (busExpandEqualBoolDrawing N).blocks.toArray.map fun b => bebNodePrefix N ins T b.1

private theorem bebCandidate_size (N : ℕ) (ins : Array (Array (Option TV)))
    (T : ℕ) : (bebCandidate N ins T).size = (busExpandEqualBoolDrawing N).blocks.length := by
  simp [bebCandidate]

private theorem bebCandidate_in (N : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    (bebCandidate N ins T)[0]? = some #[bebInputPrefix ins T] := by
  simp [bebCandidate, bebBlocks_get_in, bebNodePrefix]

private theorem bebCandidate_slice (N : ℕ) (q : ℕ) (hq : q < N)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (bebCandidate N ins T)[1+2*q]? = some #[bebSlicePrefix N q ins T] := by
  simp [bebCandidate, bebBlocks_get_slice N q hq, bebNodePrefix_slice N q hq]

private theorem bebCandidate_out (N : ℕ) (q : ℕ) (hq : q < N)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (bebCandidate N ins T)[2+2*q]? = some #[bebSlicePrefix N q ins T] := by
  simp [bebCandidate, bebBlocks_get_out N q hq, bebNodePrefix_out N q hq]

private theorem bebBlocks_length (N : ℕ) :
    (busExpandEqualBoolDrawing N).blocks.length = 1+2*N := by
  rw [beb_run_blocks, List.length_append, bebFlat_length]
  simp

private theorem bebBlocks_index_cases (N : ℕ) (i : ℕ)
    (hi : i < (busExpandEqualBoolDrawing N).blocks.length) :
    i = 0 ∨ ∃ q < N, i = 1+2*q ∨ i = 2+2*q := by
  rw [bebBlocks_length] at hi
  by_cases h0 : i = 0
  · exact Or.inl h0
  · refine Or.inr ⟨(i-1)/2, ?_, ?_⟩ <;> omega

private theorem le_foldl_max_seed (xs : List ℕ) (z : ℕ) : z ≤ xs.foldl max z := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact le_trans (Nat.le_max_left _ _) (ih _)

private theorem le_foldl_max_of_mem (xs : List ℕ) (z x : ℕ) (hx : x ∈ xs) :
    x ≤ xs.foldl max z := by
  induction xs generalizing z with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldl_cons]
    rcases hx with rfl | hx
    · exact le_trans (Nat.le_max_right _ _) (le_foldl_max_seed ys _)
    · exact ih _ hx

private def bebIsOutput (q : ℕ) : Prim → Bool
  | .outport k => k = q+1
  | _ => false

private theorem bebOutput_match (N : ℕ) (q : ℕ) (hq : q < N)
    (v : BE × Prim) (hv : v ∈ (busExpandEqualBoolDrawing N).blocks) :
    bebIsOutput q v.2 = true ↔ v.1 = .out (N-q) := by
  rcases (beb_run_block_mem N v).mp hv with h | ⟨i,hi,h|h⟩
  · cases h; simp [bebIsOutput]
  · cases h; simp [bebIsOutput]
  · cases h
    simp only [bebIsOutput, decide_eq_true_eq, BE.out.injEq]
    omega

private theorem bebRunPrim_in (N : ℕ) :
    (busExpandEqualBoolDrawing N).runPrim 0 = .inport 1 := by
  simp [Netlist.runPrim, bebBlocks_get_in]

private theorem bebRunPrim_slice (N : ℕ) (q : ℕ) (hq : q < N) :
    (busExpandEqualBoolDrawing N).runPrim (1+2*q) =
      .sliceU 1 (-(q : ℤ)) true := by
  simp [Netlist.runPrim, bebBlocks_get_slice N q hq]

private theorem bebRunPrim_out (N : ℕ) (q : ℕ) (hq : q < N) :
    (busExpandEqualBoolDrawing N).runPrim (2+2*q) = .outport (q+1) := by
  simp [Netlist.runPrim, bebBlocks_get_out N q hq]

private theorem bebRunDrivers_in (N : ℕ) :
    ((busExpandEqualBoolDrawing N).runDrivers)[0]! = #[] := by
  simp [Netlist.runDrivers, bebBlocks_get_in, Prim.arity, Array.getElem!_eq_getD,
    Array.getD_eq_getD_getElem?]

private theorem bebRunDrivers_slice (N : ℕ) (q : ℕ) (hq : q < N) :
    ((busExpandEqualBoolDrawing N).runDrivers)[1+2*q]! = #[some (0,1)] := by
  have hf : (busExpandEqualBoolDrawing N).blocks.findIdx? (fun b => b.1 = .busIn) = some 0 := by
    simpa using bebFind_in N
  simp [Netlist.runDrivers, bebBlocks_get_slice N q hq, bebDriver_slice N q hq,
    hf, Prim.arity, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, List.range_succ]

private theorem bebRunDrivers_out (N : ℕ) (q : ℕ) (hq : q < N) :
    ((busExpandEqualBoolDrawing N).runDrivers)[2+2*q]! = #[some (1+2*q,1)] := by
  have hf : (busExpandEqualBoolDrawing N).blocks.findIdx?
      (fun b => b.1 = .slice (N-q)) = some (1+2*q) := by
    simpa using bebFind_slice N q hq
  simp [Netlist.runDrivers, bebBlocks_get_out N q hq, bebDriver_out N q hq,
    hf, Prim.arity, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, List.range_succ]

private def bebState (N : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.RunState := (bebCandidate N ins T).map some

private theorem bebRunInputs_in (N : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    (busExpandEqualBoolDrawing N).runInputs T (bebState N ins T) 0 = some [] := by
  simp [Netlist.runInputs, bebRunPrim_in, Prim.arity]

private theorem bebRunInputs_slice (N : ℕ) (q : ℕ) (hq : q < N)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (busExpandEqualBoolDrawing N).runInputs T (bebState N ins T) (1+2*q) =
      some [bebInputPrefix ins T] := by
  simp [Netlist.runInputs, bebRunPrim_slice N q hq, Prim.arity,
    bebRunDrivers_slice N q hq, bebState, bebCandidate_in,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, List.range_succ]

private theorem bebRunInputs_out (N : ℕ) (q : ℕ) (hq : q < N)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (busExpandEqualBoolDrawing N).runInputs T (bebState N ins T) (2+2*q) =
      some [bebSlicePrefix N q ins T] := by
  simp [Netlist.runInputs, bebRunPrim_out N q hq, Prim.arity,
    bebRunDrivers_out N q hq, bebState, bebCandidate_slice N q hq,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, List.range_succ]

private theorem bebBlock_in (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runBlockStreams ins T (.inport 1) [] = #[bebInputPrefix ins T] := by
  rfl

private theorem bebBlock_slice (N : ℕ) (q : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runBlockStreams ins T
      (.sliceU 1 (-(q : ℤ)) true)
      [bebInputPrefix ins T] = #[bebSlicePrefix N q ins T] := by
  simp [Netlist.runBlockStreams, Prim.stateful, Prim.latency, bebSlicePrefix, bebUnaryPrefix,
    List.range_succ, Option.bind_assoc]

private theorem bebBlock_out (N : ℕ) (q : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runBlockStreams ins T (.outport (q+1)) [bebSlicePrefix N q ins T] =
      #[bebSlicePrefix N q ins T] := by rfl

private theorem bebCandidate_equations (N : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    ∀ i < (busExpandEqualBoolDrawing N).blocks.length,
      ∃ srcs, (busExpandEqualBoolDrawing N).runInputs T (bebState N ins T) i = some srcs ∧
        (bebCandidate N ins T)[i]? = some
          (Netlist.runBlockStreams ins T ((busExpandEqualBoolDrawing N).runPrim i) srcs) := by
  intro i hi
  rcases bebBlocks_index_cases N i hi with h0 | ⟨q,hq,hs|ho⟩
  · subst i
    refine ⟨[], bebRunInputs_in N ins T, ?_⟩
    rw [bebRunPrim_in, bebBlock_in]
    exact bebCandidate_in N ins T
  · subst i
    refine ⟨[bebInputPrefix ins T], bebRunInputs_slice N q hq ins T, ?_⟩
    rw [bebRunPrim_slice N q hq, bebBlock_slice]
    exact bebCandidate_slice N q hq ins T
  · subst i
    refine ⟨[bebSlicePrefix N q ins T], bebRunInputs_out N q hq ins T, ?_⟩
    rw [bebRunPrim_out N q hq, bebBlock_out]
    exact bebCandidate_out N q hq ins T

private theorem bebDrivers_topological (N : ℕ) :
    ∀ i < (busExpandEqualBoolDrawing N).blocks.length, ∀ (j s port : ℕ),
      (((busExpandEqualBoolDrawing N).runDrivers)[i]!)[j]? = some (some (s,port)) → s < i := by
  intro i hi j s port hd
  rcases bebBlocks_index_cases N i hi with h0 | ⟨q,hq,hs|ho⟩
  · subst i
    rw [bebRunDrivers_in] at hd
    simp at hd
  · subst i
    rw [bebRunDrivers_slice N q hq] at hd
    cases j with
    | zero => simp at hd; rcases hd with ⟨rfl,rfl⟩; omega
    | succ j => simp at hd
  · subst i
    rw [bebRunDrivers_out N q hq] at hd
    cases j with
    | zero => simp at hd; rcases hd with ⟨rfl,rfl⟩; omega
    | succ j => simp at hd

private theorem bebFind_outputport (N : ℕ) (q : ℕ) (hq : q < N) :
    ((busExpandEqualBoolDrawing N).blocks.toArray.map Prod.snd).findIdx? (bebIsOutput q) = some (2+2*q) := by
  have hget := bebBlocks_get_out N q hq
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi, ?_, ?_⟩
  · simp [bebIsOutput, List.getElem_toArray, he]
  · intro j hj hmatch
    have hj' : j < (busExpandEqualBoolDrawing N).blocks.length := by omega
    have hmembebr : (busExpandEqualBoolDrawing N).blocks[j]'hj' ∈ (busExpandEqualBoolDrawing N).blocks :=
      List.getElem_mem _
    have hmatch' : bebIsOutput q ((busExpandEqualBoolDrawing N).blocks[j]'hj').2 = true := by
      simpa [List.getElem_toArray] using hmatch
    have hid := (bebOutput_match N q hq _ hmembebr).mp hmatch'
    have hids : (((busExpandEqualBoolDrawing N).blocks.map Prod.fst)[j]'(by simpa using hj')) =
        (((busExpandEqualBoolDrawing N).blocks.map Prod.fst)[2+2*q]'(by simpa using hi)) := by
      simpa [List.getElem_map, he] using hid
    have : j = 2+2*q := (busExpandEqualBoolDrawing_nodup N).getElem_inj_iff.mp hids
    omega

private def bebOutNum : Prim → ℕ
  | .outport k => k
  | .tap b _ _ nin _ => b+nin-1
  | _ => 0

private theorem bebOutput_count_gt (N : ℕ) (q : ℕ) (hq : q < N) :
    q < (((busExpandEqualBoolDrawing N).blocks.toArray.map Prod.snd).toList.map bebOutNum).foldl max 0 := by
  have hget := bebBlocks_get_out N q hq
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
  have hb : (.out (N-q), .outport (q+1)) ∈ (busExpandEqualBoolDrawing N).blocks := by
    rw [← he]
    exact List.getElem_mem _
  have hm : q+1 ∈ (((busExpandEqualBoolDrawing N).blocks.toArray.map Prod.snd).toList.map bebOutNum) := by
    simp only [Array.toList_map]
    apply List.mem_map.mpr
    refine ⟨.outport (q+1), ?_, rfl⟩
    exact List.mem_map.mpr ⟨(.out (N-q), .outport (q+1)), hb, rfl⟩
  have := le_foldl_max_of_mem _ 0 _ hm
  omega

private theorem bebRunCollect_lane (N : ℕ) (q T : ℕ) (hq : q < N)
    (ins : Array (Array (Option TV))) :
    ((Netlist.runCollect (busExpandEqualBoolDrawing N) T (bebState N ins T))[q]?) =
      some (bebSlicePrefix N q ins T) := by
  have hf : ((busExpandEqualBoolDrawing N).blocks.toArray.map Prod.snd).findIdx?
      (bebIsOutput q) = some (2+2*q) := bebFind_outputport N q hq
  have hn := bebOutput_count_gt N q hq
  unfold Netlist.runCollect
  simp only [Array.getElem?_map, List.getElem?_toArray]
  change Option.map _ ((List.range ((((busExpandEqualBoolDrawing N).blocks.toArray.map Prod.snd).toList.map bebOutNum).foldl max 0))[q]?) = _
  rw [List.getElem?_range hn]
  simp only [Option.map_some]
  change some (match ((busExpandEqualBoolDrawing N).blocks.toArray.map Prod.snd).findIdx? (bebIsOutput q) with
    | some i => ((bebState N ins T)[i]!.bind (·[0]?)).getD (Array.replicate (T+1) none)
    | none => _) = _
  rw [hf]
  simp [bebState, bebCandidate_out N q hq, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]

private theorem bebState_complete (N : ℕ) (ins : Array (Array (Option TV)))
    (T : ℕ) : (bebState N ins T).size = (busExpandEqualBoolDrawing N).blocks.length ∧
      ∀ i < (busExpandEqualBoolDrawing N).blocks.length, ((bebState N ins T)[i]!).isSome = true := by
  constructor
  · simp [bebState, bebCandidate_size]
  · intro i hi
    have hi' : i < (bebCandidate N ins T).size := by rw [bebCandidate_size]; exact hi
    simp [bebState, hi']

private theorem foldl_max_le (xs : List ℕ) (z B : ℕ) (hz : z ≤ B)
    (hx : ∀ x ∈ xs, x ≤ B) : xs.foldl max z ≤ B := by
  induction xs generalizing z with
  | nil => simpa using hz
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (max z x) (max_le hz (hx x (by simp)))
      (fun a ha => hx a (by simp [ha]))

private theorem bebOutput_count_le (N : ℕ) :
    (((busExpandEqualBoolDrawing N).blocks.toArray.map Prod.snd).toList.map bebOutNum).foldl max 0 ≤
      N := by
  apply foldl_max_le _ _ _ (by omega)
  intro x hx
  simp only [Array.toList_map] at hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
  rcases (beb_run_block_mem N v).mp hv with h | ⟨q,hq,h|h⟩
  · cases h; simp [bebOutNum]
  · cases h; simp [bebOutNum]
  · cases h; simp [bebOutNum]; omega

private theorem bebOutput_count_eq (N : ℕ) :
    (((busExpandEqualBoolDrawing N).blocks.toArray.map Prod.snd).toList.map bebOutNum).foldl max 0 =
      N := by
  have hle := bebOutput_count_le N
  by_cases hn : N = 0
  · omega
  · have hq : N-1 < N := by omega
    have hge := bebOutput_count_gt N (N-1) hq
    omega

private theorem bebRunCollect_size (N : ℕ) (ins : Array (Array (Option TV)))
    (T : ℕ) : (Netlist.runCollect (busExpandEqualBoolDrawing N) T (bebState N ins T)).size = N := by
  unfold Netlist.runCollect
  change ((List.range ((((busExpandEqualBoolDrawing N).blocks.toArray.map Prod.snd).toList.map bebOutNum).foldl max 0)).toArray.map _).size = _
  simp only [Array.size_map, List.size_toArray, List.length_range]
  exact bebOutput_count_eq N

private theorem bebRunCollect_eq (N : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runCollect (busExpandEqualBoolDrawing N) T (bebState N ins T) = busExpandEqualBoolStreams N ins T := by
  apply Array.ext
  · simp [bebRunCollect_size, busExpandEqualBoolStreams]
  · intro q hq hq'
    have hql : q < N := by simpa [bebRunCollect_size] using hq
    have h1 := bebRunCollect_lane N q T hql ins
    have h2 : (busExpandEqualBoolStreams N ins T)[q]? = some (bebSlicePrefix N q ins T) := by
      simp [busExpandEqualBoolStreams, hql, bebSlicePrefix_eq N q T ins]
    have := h1.trans h2.symm
    simpa [Array.getElem?_eq_getElem hq, Array.getElem?_eq_getElem hq'] using this

private theorem bebTopology (N : ℕ) : (busExpandEqualBoolDrawing N).RunTopological := by
  intro i hi j hj s q hd
  have hidx : (((busExpandEqualBoolDrawing N).runDrivers)[i]!)[j]? = some (some (s,q)) := by
    cases h : (((busExpandEqualBoolDrawing N).runDrivers)[i]!)[j]? with
    | none => simp [h] at hd
    | some v =>
      cases v with
      | none => simp [h] at hd
      | some sq =>
        simp only [h, Option.getD_some] at hd
        have hs : sq = (s,q) := Option.some.inj hd
        simp [hs]
  exact bebDrivers_topological N i hi j s q hidx

private theorem bebEquations (N : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    (busExpandEqualBoolDrawing N).RunEquations ins T (bebCandidate N ins T) := by
  intro i hi
  have hi' : i < (busExpandEqualBoolDrawing N).blocks.length := by rwa [bebCandidate_size] at hi
  obtain ⟨srcs, hs, hv⟩ := bebCandidate_equations N ins T i hi'
  refine ⟨srcs, hs, ?_⟩
  rw [Array.getElem?_eq_getElem hi] at hv
  exact Option.some.inj hv

private theorem bebSchedule (N : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    (busExpandEqualBoolDrawing N).runSchedule ins T = bebState N ins T := by
  let nl := busExpandEqualBoolDrawing N
  let initial : Netlist.RunState := Array.replicate nl.blocks.length none
  let states : ℕ → Netlist.RunState := fun k => if k = 0 then initial else bebState N ins T
  have hn : 0 < nl.blocks.length := by simp [nl, bebBlocks_length]
  have hscan : nl.runScan ins T initial = (bebState N ins T,true) := by
    exact Netlist.runScan_of_topological nl ins T (bebCandidate N ins T)
      (bebCandidate_size N ins T) (bebTopology N) (bebEquations N ins T) hn
  have h := Netlist.runSchedule_of_scans nl ins T 1 states (by omega)
    (by simp [states, initial])
    (by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simpa [states] using hscan)
    (by simpa [states] using (bebState_complete N ins T).1)
    (by simpa [states] using (bebState_complete N ins T).2)
  simpa [states] using h

/-- The actual optimized runner of the equal-width Boolean drawing
produces the complete array of physical output streams. Inputs may be missing,
have different types at different cycles, or fail a slice's width checks. -/
theorem busExpandEqualBoolDrawing_run (N : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (busExpandEqualBoolDrawing N).run ins T = busExpandEqualBoolStreams N ins T := by
  rw [Netlist.run_eq_schedule, bebSchedule, bebRunCollect_eq]

/-- The Boolean slice selects one MSB-first bit, without requiring fitted raw bits. -/
theorem busExpandEqualBool_slice_comb (N q : ℕ) (hq : q < N)
    (v : TV) (hw : v.ty.w = N) :
    (Prim.sliceU 1 (-(q : ℤ)) true).evalComb [v] =
      some ⟨{w := 1, bool := true}, v.bits / 2^(N-1-q) % 2⟩ := by
  have hlo : ((v.ty.w : ℤ) + -(q:ℤ) - 1) = ((N-1-q:ℕ):ℤ) := by
    rw [hw]
    omega
  simp [Prim.evalComb, Prim.sliceTy]
  constructor
  · omega
  · have hnat : ((v.ty.w : ℤ) + -(q:ℤ)).toNat - 1 = N-1-q := by omega
    rw [hnat]

/-- The complete output array has one stream per generated Boolean lane. -/
theorem busExpandEqualBoolStreams_size (N T : ℕ) (ins : Array (Array (Option TV))) :
    (busExpandEqualBoolStreams N ins T).size = N := by
  simp [busExpandEqualBoolStreams]

/-- Exact cycle behavior, including missing inputs and primitive slice failures. -/
theorem busExpandEqualBoolStreams_cycle (N q T t : ℕ) (hq : q < N) (ht : t ≤ T)
    (ins : Array (Array (Option TV))) :
    ((busExpandEqualBoolStreams N ins T)[q]?.bind (·[t]?)).getD none =
      busExpandEqualBoolCycle N q ((ins[0]?.bind (·[t]?)).getD none) := by
  simp [busExpandEqualBoolStreams, hq, show t < T+1 by omega]

theorem busExpandEqualBoolStreams_value (N q T t : ℕ) (hq : q < N) (ht : t ≤ T)
    (ins : Array (Array (Option TV))) (v : TV) (hw : v.ty.w = N)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ((busExpandEqualBoolStreams N ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨{w := 1, bool := true}, v.bits / 2^(N-1-q) % 2⟩ := by
  rw [busExpandEqualBoolStreams_cycle N q T t hq ht ins, hx]
  exact busExpandEqualBool_slice_comb N q hq v hw

/-- Actual equal-mode generation and the complete optimized runner result. -/
theorem busExpandEqualBool_run (N : ℕ) (hN : 1 ≤ N)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    ∃ nl, busExpand ⟨true,N,[1],[0],[2]⟩ = .ok nl ∧
      nl.run ins T = busExpandEqualBoolStreams N ins T :=
  ⟨busExpandEqualBoolDrawing N, busExpandEqualBool_eq N hN,
    busExpandEqualBoolDrawing_run N ins T⟩

/-- Nested library semantics is the actual Boolean splitter runner for every fuel. -/
theorem busExpandEqualBool_sem (N : ℕ) (hN : 1 ≤ N) (fuel T : ℕ)
    (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busExpand ⟨true,N,[1],[0],[2]⟩) ins T =
      busExpandEqualBoolStreams N ins T := by
  rw [busExpandEqualBool_eq N hN]
  exact busExpandEqualBoolDrawing_run N ins T

/-- Physical output `q+1` is the Boolean MSB-first bit of the current input. -/
theorem busExpandEqualBool_sem_value (N : ℕ) (hN : 1 ≤ N) (q fuel T t : ℕ)
    (hq : q < N) (ht : t ≤ T) (ins : Array (Array (Option TV))) (v : TV)
    (hw : v.ty.w = N) (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ((Netlist.sem fuel (busExpand ⟨true,N,[1],[0],[2]⟩) ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨{w := 1, bool := true}, v.bits / 2^(N-1-q) % 2⟩ := by
  rw [busExpandEqualBool_sem N hN fuel T ins]
  exact busExpandEqualBoolStreams_value N q T t hq ht ins v hw hx

/-- A missing current input remains missing at every generated Boolean output. -/
theorem busExpandEqualBool_sem_missing (N : ℕ) (hN : 1 ≤ N) (q fuel T t : ℕ)
    (hq : q < N) (ht : t ≤ T) (ins : Array (Array (Option TV)))
    (hx : (ins[0]?.bind (·[t]?)).getD none = none) :
    ((Netlist.sem fuel (busExpand ⟨true,N,[1],[0],[2]⟩) ins T)[q]?.bind (·[t]?)).getD none = none := by
  rw [busExpandEqualBool_sem N hN fuel T ins,
    busExpandEqualBoolStreams_cycle N q T t hq ht ins, hx]
  rfl

private theorem bebInport_count (N : ℕ) :
    ((busExpandEqualBoolDrawing N).blocks.filterMap fun v =>
      match v.2 with | .inport n => some n | _ => none).foldl max 0 = 1 := by
  have hz (xs : List ℕ) : xs.flatMap (fun _ => ([] : List ℕ)) = [] := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp [beb_run_blocks, List.filterMap_flatMap, bebRunBlocks, hz]

/-- The optimized public `out` interface selects the same current Boolean bit. -/
theorem busExpandEqualBool_out_value (N q : ℕ) (hq : q < N)
    (inp : ℕ → ℕ → Option TV) (v : TV) (t fuel : ℕ)
    (hw : v.ty.w = N) (hx : inp 1 t = some v) :
    (busExpandEqualBoolDrawing N).out inp fuel (q+1) t =
      some ⟨{w := 1, bool := true}, v.bits / 2^(N-1-q) % 2⟩ := by
  unfold Netlist.out
  dsimp only
  simp only [Nat.add_sub_cancel]
  change (((busExpandEqualBoolDrawing N).run
    ((List.range (((busExpandEqualBoolDrawing N).blocks.filterMap (fun v =>
      match v.2 with | .inport n => some n | _ => none)).foldl max 0)).toArray.map
        (fun k => (List.range (t+1)).toArray.map (fun s => inp (k+1) s))) t)[q]?.bind
          (·[t]?)).getD none = _
  rw [bebInport_count, busExpandEqualBoolDrawing_run]
  apply busExpandEqualBoolStreams_value N q t t hq (Nat.le_refl t) _ v hw
  simpa using hx

/-- A present input is rejected exactly when this requested bit is outside its width. -/
theorem busExpandEqualBoolCycle_some (N q : ℕ) (v : TV) :
    busExpandEqualBoolCycle N q (some v) =
      if q < v.ty.w then
        some ⟨{w := 1, bool := true}, v.bits / 2^(v.ty.w-1-q) % 2⟩
      else none := by
  by_cases hq : q < v.ty.w
  · rw [ite_eq_left hq]
    exact busExpandEqualBool_slice_comb v.ty.w q hq v rfl
  · simp [busExpandEqualBoolCycle, Prim.evalComb, hq]
    omega

/-- Every physical output stream has `T+1` entries, including missing cycles. -/
theorem busExpandEqualBoolStreams_lane_size (N q T : ℕ) (hq : q < N)
    (ins : Array (Array (Option TV))) :
    ((busExpandEqualBoolStreams N ins T)[q]!).size = T+1 := by
  simp [busExpandEqualBoolStreams, hq]

/-- Out-of-width requested bits produce `none` in the actual nested runner. -/
theorem busExpandEqualBool_sem_slice_failure (N : ℕ) (hN : 1 ≤ N) (q fuel T t : ℕ)
    (hq : q < N) (ht : t ≤ T) (ins : Array (Array (Option TV))) (v : TV)
    (hw : v.ty.w ≤ q) (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ((Netlist.sem fuel (busExpand ⟨true,N,[1],[0],[2]⟩) ins T)[q]?.bind (·[t]?)).getD none = none := by
  rw [busExpandEqualBool_sem N hN fuel T ins,
    busExpandEqualBoolStreams_cycle N q T t hq ht ins, hx,
    busExpandEqualBoolCycle_some, ite_eq_right (by omega)]

end Casper.Blocks
