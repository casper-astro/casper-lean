/- Indexed structure of the actual generated bus_create drawing. -/
import CasperLean.Blocks.BusCreateProofs
import CasperLean.Core.AcyclicRunLemmas

namespace Casper.Blocks
open Casper.HW

private def bcPairs (N : ℕ) : List (BC × Prim) :=
  (List.range N).flatMap fun q =>
    [(.inp (q+1), .inport (q+1)), (.reint (q+1), .reinterpret .unsigned 0)]

private theorem bcPairs_succ (N : ℕ) :
    bcPairs (N+1) = bcPairs N ++
      [(.inp (N+1), .inport (N+1)), (.reint (N+1), .reinterpret .unsigned 0)] := by
  simp [bcPairs, List.range_succ, List.flatMap_append]

private theorem bcPairs_length (N : ℕ) : (bcPairs N).length = 2*N := by
  induction N with
  | zero => simp [bcPairs]
  | succ N ih => rw [bcPairs_succ]; simp [ih]; omega

theorem bcBase_blocks_many (N : ℕ) (hN : 1 < N) :
    (bcBase N).blocks = [(.busOut, .outport 1), (.concat, .concat N)] ++ bcPairs N := by
  simp [bcBase, bcPairs, hN]

theorem bcBase_blocks_length (N : ℕ) (hN : 1 < N) :
    (bcBase N).blocks.length = 2 + 2*N := by
  rw [bcBase_blocks_many N hN]
  simp [bcPairs_length]
  omega

private theorem bcPairs_get_inp (N q : ℕ) (hq : q < N) :
    (bcPairs N)[2*q]? = some (.inp (q+1), .inport (q+1)) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [bcPairs_succ]
    by_cases h : q < N
    · rw [List.getElem?_append_left (by rw [bcPairs_length]; omega)]
      exact ih h
    · have hqN : q = N := by omega
      subst q
      rw [List.getElem?_append_right (by simp [bcPairs_length])]
      simp [bcPairs_length]

private theorem bcPairs_get_reint (N q : ℕ) (hq : q < N) :
    (bcPairs N)[2*q+1]? = some (.reint (q+1), .reinterpret .unsigned 0) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [bcPairs_succ]
    by_cases h : q < N
    · rw [List.getElem?_append_left (by rw [bcPairs_length]; omega)]
      exact ih h
    · have hqN : q = N := by omega
      subst q
      rw [List.getElem?_append_right (by simp [bcPairs_length])]
      simp [bcPairs_length]

theorem bcBase_blocks_get_out (N : ℕ) (hN : 1 < N) :
    (bcBase N).blocks[0]? = some (.busOut, .outport 1) := by
  simp [bcBase_blocks_many N hN]

theorem bcBase_blocks_get_concat (N : ℕ) (hN : 1 < N) :
    (bcBase N).blocks[1]? = some (.concat, .concat N) := by
  simp [bcBase_blocks_many N hN]

theorem bcBase_blocks_get_inp (N q : ℕ) (hN : 1 < N) (hq : q < N) :
    (bcBase N).blocks[2+2*q]? = some (.inp (q+1), .inport (q+1)) := by
  rw [bcBase_blocks_many N hN, List.getElem?_append_right (by simp)]
  simpa using bcPairs_get_inp N q hq

theorem bcBase_blocks_get_reint (N q : ℕ) (hN : 1 < N) (hq : q < N) :
    (bcBase N).blocks[3+2*q]? = some (.reint (q+1), .reinterpret .unsigned 0) := by
  rw [bcBase_blocks_many N hN, List.getElem?_append_right (by simp; omega)]
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using bcPairs_get_reint N q hq

theorem bcBase_index_cases (N i : ℕ) (hN : 1 < N) (hi : i < (bcBase N).blocks.length) :
    i = 0 ∨ i = 1 ∨ ∃ q < N, i = 2+2*q ∨ i = 3+2*q := by
  rw [bcBase_blocks_length N hN] at hi
  by_cases h0 : i = 0
  · exact Or.inl h0
  by_cases h1 : i = 1
  · exact Or.inr (Or.inl h1)
  have h2 : 2 ≤ i := by omega
  let q := (i-2)/2
  have hq : q < N := by dsimp [q]; omega
  refine Or.inr (Or.inr ⟨q, hq, ?_⟩)
  dsimp [q]
  omega

private theorem bcPairs_mem_id (N : ℕ) (a : BC)
    (ha : a ∈ (bcPairs N).map Prod.fst) :
    ∃ q < N, a = .inp (q+1) ∨ a = .reint (q+1) := by
  simpa [bcPairs, List.map_flatMap, List.mem_flatMap] using ha

private theorem bcPairs_ids_nodup (N : ℕ) : ((bcPairs N).map Prod.fst).Nodup := by
  induction N with
  | zero => simp [bcPairs]
  | succ N ih =>
    rw [bcPairs_succ, List.map_append, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    have ha' := bcPairs_mem_id N a ha
    rcases ha' with ⟨q, hq, rfl | rfl⟩ <;>
      simp at hb <;> rcases hb with rfl | rfl <;> simp_all <;> omega

theorem bcBase_ids_nodup (N : ℕ) (hN : 1 < N) :
    ((bcBase N).blocks.map Prod.fst).Nodup := by
  rw [bcBase_blocks_many N hN, List.map_append, List.nodup_append]
  refine ⟨by simp, bcPairs_ids_nodup N, ?_⟩
  intro a ha b hb
  simp at ha
  rcases ha with rfl | rfl
  · have hb' := bcPairs_mem_id N b hb
    rcases hb' with ⟨q, _, rfl | rfl⟩ <;> simp
  · have hb' := bcPairs_mem_id N b hb
    rcases hb' with ⟨q, _, rfl | rfl⟩ <;> simp

private theorem bcBase_findIdx_of_key (N i : ℕ) (hN : 1 < N) (key : BC)
    (hkey : ((bcBase N).blocks.map Prod.fst)[i]? = some key) :
    (bcBase N).blocks.toArray.findIdx? (·.1 = key) = some i := by
  let ids := (bcBase N).blocks.map Prod.fst
  have hlen : i < ids.length := (List.getElem?_eq_some_iff.mp hkey).choose
  have hkeyi : ids[i] = key := (List.getElem?_eq_some_iff.mp hkey).choose_spec
  have hfind : ids.toArray.findIdx? (· = key) = some i := by
    apply Array.findIdx?_eq_some_iff_getElem.mpr
    refine ⟨by simpa using hlen, ?_, ?_⟩
    · simpa [ids, List.getElem_toArray] using hkeyi
    · intro j hj
      have hjlen : j < ids.length := by omega
      have hne : ids[j] ≠ ids[i] := by
        intro heq
        have he := (List.Nodup.getElem_inj_iff (bcBase_ids_nodup N hN)).mp heq
        omega
      intro heq
      apply hne
      have hjkey : ids[j] = key := by simpa [List.getElem_toArray] using heq
      rw [hjkey, hkeyi]
  simpa [ids, List.map_toArray, Array.findIdx?_map, Function.comp_def] using hfind

theorem bcBase_findIdx_out (N : ℕ) (hN : 1 < N) :
    (bcBase N).blocks.toArray.findIdx? (·.1 = .busOut) = some 0 := by
  apply bcBase_findIdx_of_key N 0 hN .busOut
  simp [List.getElem?_map, bcBase_blocks_get_out N hN]

theorem bcBase_findIdx_concat (N : ℕ) (hN : 1 < N) :
    (bcBase N).blocks.toArray.findIdx? (·.1 = .concat) = some 1 := by
  apply bcBase_findIdx_of_key N 1 hN .concat
  simp [List.getElem?_map, bcBase_blocks_get_concat N hN]

theorem bcBase_findIdx_inp (N q : ℕ) (hN : 1 < N) (hq : q < N) :
    (bcBase N).blocks.toArray.findIdx? (·.1 = .inp (q+1)) = some (2+2*q) := by
  apply bcBase_findIdx_of_key N (2+2*q) hN (.inp (q+1))
  simp [List.getElem?_map, bcBase_blocks_get_inp N q hN hq]

theorem bcBase_findIdx_reint (N q : ℕ) (hN : 1 < N) (hq : q < N) :
    (bcBase N).blocks.toArray.findIdx? (·.1 = .reint (q+1)) = some (3+2*q) := by
  apply bcBase_findIdx_of_key N (3+2*q) hN (.reint (q+1))
  simp [List.getElem?_map, bcBase_blocks_get_reint N q hN hq]

private theorem bcBase_findIdx_concat_list (N : ℕ) (hN : 1 < N) :
    (bcBase N).blocks.findIdx? (·.1 = .concat) = some 1 := by
  simpa using bcBase_findIdx_concat N hN

private theorem bcBase_findIdx_inp_list (N q : ℕ) (hN : 1 < N) (hq : q < N) :
    (bcBase N).blocks.findIdx? (·.1 = .inp (q+1)) = some (2+2*q) := by
  simpa using bcBase_findIdx_inp N q hN hq

private theorem bcBase_findIdx_reint_list (N q : ℕ) (hN : 1 < N) (hq : q < N) :
    (bcBase N).blocks.findIdx? (·.1 = .reint (q+1)) = some (3+2*q) := by
  simpa using bcBase_findIdx_reint N q hN hq

theorem bcBase_runPrim_out (N : ℕ) (hN : 1 < N) :
    Netlist.runPrim (bcBase N) 0 = .outport 1 := by
  simp [Netlist.runPrim, List.map_toArray, List.getElem?_map,
    bcBase_blocks_get_out N hN]

theorem bcBase_runPrim_concat (N : ℕ) (hN : 1 < N) :
    Netlist.runPrim (bcBase N) 1 = .concat N := by
  simp [Netlist.runPrim, List.map_toArray, List.getElem?_map,
    bcBase_blocks_get_concat N hN]

theorem bcBase_runPrim_inp (N q : ℕ) (hN : 1 < N) (hq : q < N) :
    Netlist.runPrim (bcBase N) (2+2*q) = .inport (q+1) := by
  simp [Netlist.runPrim, List.map_toArray, List.getElem?_map,
    bcBase_blocks_get_inp N q hN hq]

theorem bcBase_runPrim_reint (N q : ℕ) (hN : 1 < N) (hq : q < N) :
    Netlist.runPrim (bcBase N) (3+2*q) = .reinterpret .unsigned 0 := by
  simp [Netlist.runPrim, List.map_toArray, List.getElem?_map,
    bcBase_blocks_get_reint N q hN hq]

theorem bcBase_runDrivers_out (N : ℕ) (hN : 1 < N) :
    (Netlist.runDrivers (bcBase N))[0]? = some #[some (1, 1)] := by
  simp [Netlist.runDrivers, Prim.arity, bcBase_blocks_get_out N hN,
    bc_driver_out_many N hN, bcBase_findIdx_concat_list N hN]

theorem bcBase_runDrivers_concat (N : ℕ) (hN : 1 < N) :
    (Netlist.runDrivers (bcBase N))[1]? =
      some ((List.range N).toArray.map fun q => some (3+2*q, 1)) := by
  have hmap : ((List.range N).map (fun q => do
      let (s,p) ← (bcBase N).driver .concat (q+1)
      let k ← (bcBase N).blocks.toArray.findIdx? (·.1 = s)
      pure (k,p))).toArray =
      ((List.range N).map fun q => some (3+2*q,1)).toArray := by
    congr 1
    apply List.map_congr_left
    intro q hq
    simp [bc_driver_concat N q hN (List.mem_range.mp hq),
      bcBase_findIdx_reint_list N q hN (List.mem_range.mp hq)]
  have hget : (bcBase N).blocks.toArray[1]? = some (.concat, .concat N) := by
    simpa using bcBase_blocks_get_concat N hN
  unfold Netlist.runDrivers
  rw [Array.getElem?_map, hget]
  simp only [Option.map_some, Prim.arity]
  simpa only [List.map_toArray] using congrArg some hmap

theorem bcBase_runDrivers_inp (N q : ℕ) (hN : 1 < N) (hq : q < N) :
    (Netlist.runDrivers (bcBase N))[2+2*q]? = some #[] := by
  simp [Netlist.runDrivers, Prim.arity, bcBase_blocks_get_inp N q hN hq]

theorem bcBase_runDrivers_reint (N q : ℕ) (hN : 1 < N) (hq : q < N) :
    (Netlist.runDrivers (bcBase N))[3+2*q]? = some #[some (2+2*q, 1)] := by
  simp [Netlist.runDrivers, Prim.arity, bcBase_blocks_get_reint N q hN hq,
    bc_driver_reint N q hq, bcBase_findIdx_inp_list N q hN hq]

private theorem bcPairs_outNums (N : ℕ) :
    ((bcPairs N).map fun x => match x.2 with
      | .outport k => k
      | .tap b _ _ nin _ => b + nin - 1
      | _ => 0) = List.replicate (2*N) 0 := by
  induction N with
  | zero => simp [bcPairs]
  | succ N ih =>
      rw [bcPairs_succ, List.map_append, ih]
      simp [show 2*(N+1) = 2*N+2 by omega, List.replicate_add]

theorem bcBase_runCollect (N : ℕ) (hN : 1 < N) (T : ℕ) (st : Netlist.RunState) :
    Netlist.runCollect (bcBase N) T st =
      #[(st[0]!.bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  have hz : (List.map ((fun p : Prim => match p with
      | .outport k => k
      | .tap b _ _ nin _ => b + nin - 1
      | _ => 0) ∘ (fun x : BC × Prim => x.2)) (bcPairs N)) =
      List.replicate (2*N) 0 := by
    simpa [Function.comp_def] using bcPairs_outNums N
  simp only [Function.comp_def] at hz
  have hrepl : ∀ k : ℕ, (List.replicate k 0).foldl max 1 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  have hfold := congrArg (List.foldl max 1) hz
  rw [hrepl] at hfold
  simp [Netlist.runCollect, bcBase_blocks_many N hN, Function.comp_def]
  refine ⟨0, ?_, ?_⟩
  · exact (congrArg Array.range hfold).trans (by decide)
  · rfl

end Casper.Blocks
