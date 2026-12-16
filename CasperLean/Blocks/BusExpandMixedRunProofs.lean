/- Actual scheduler bridge for mixed arbitrary-size bus_expand drawings. -/
import CasperLean.Blocks.BusExpandMixedCleanProofs
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Actual per-division primitive computation; discarded divisions have no output. -/
def busExpandMixedCycle (lanes : List BusExpandMixedLane) (q : ℕ) (input : Option TV) : Option TV := do
  let l := busExpandMixedLane lanes q
  if !l.kind.kept then none else do
    let v ← input
    let z ← (Prim.sliceU l.width (-(busExpandMixedOffset lanes q : ℤ)) (l.kind = .boolean)).evalComb [v]
    if l.kind = .boolean then some z else
      (Prim.reinterpret (if l.kind = .signed then .signed else .unsigned) l.bp).evalComb [z]

/-- Physical output streams are the retained divisions in original MSB-first order. -/
def busExpandMixedStreams (lanes : List BusExpandMixedLane)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  ((List.range lanes.length).filter (fun q => (busExpandMixedLane lanes q).kind.kept)).toArray.map fun q =>
    (List.range (T+1)).toArray.map fun t =>
      busExpandMixedCycle lanes q ((ins[0]?.bind (·[t]?)).getD none)

private def bmxPrefixLen {α : Type} (f : ℕ → List α) (n : ℕ) : ℕ :=
  ((List.range n).flatMap f).length

private theorem bmxPrefixLen_succ {α : Type} (f : ℕ → List α) (n : ℕ) :
    bmxPrefixLen f (n+1) = bmxPrefixLen f n + (f n).length := by
  simp [bmxPrefixLen,List.range_succ,List.flatMap_append]

private theorem bmxPrefixLen_mono {α : Type} (f : ℕ → List α) : Monotone (bmxPrefixLen f) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [bmxPrefixLen_succ]
  omega

private theorem bmxFlat_get {α : Type} (f : ℕ → List α) (n q j : ℕ) (hq : q<n) (hj : j < (f q).length) :
    ((List.range n).flatMap f)[bmxPrefixLen f q+j]? = (f q)[j]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    by_cases hqn : q<n
    · rw [List.getElem?_append_left (by
        have hp := bmxPrefixLen_mono f (show q+1 ≤ n by omega)
        rw [bmxPrefixLen_succ] at hp
        change bmxPrefixLen f q + j < bmxPrefixLen f n
        omega)]
      exact ih hqn
    · have heq : q=n := by omega
      subst q
      rw [List.getElem?_append_right (by change bmxPrefixLen f n ≤ _; omega)]
      change (f n)[bmxPrefixLen f n+j - bmxPrefixLen f n]? = _
      simp

private def bmxStart (lanes : List BusExpandMixedLane) (q : ℕ) : ℕ :=
  1 + bmxPrefixLen (busExpandMixedBlocks lanes) q

private theorem bmxBlocks_get (lanes : List BusExpandMixedLane) (q j : ℕ)
    (hq : q < lanes.length) (hj : j < (busExpandMixedBlocks lanes q).length) :
    (busExpandMixedDrawing lanes).blocks[bmxStart lanes q+j]? =
      (busExpandMixedBlocks lanes q)[j]? := by
  have he : bmxStart lanes q+j = (bmxPrefixLen (busExpandMixedBlocks lanes) q+j)+1 := by
    simp [bmxStart]; omega
  rw [he]
  simp only [busExpandMixedDrawing,List.cons_append,List.nil_append,List.getElem?_cons_succ]
  exact bmxFlat_get (busExpandMixedBlocks lanes) lanes.length q j hq hj

private def bmxNodes (lanes : List BusExpandMixedLane) (q : ℕ) : List BE :=
  (busExpandMixedBlocks lanes q).map Prod.fst

private theorem bmxNodes_subset (lanes : List BusExpandMixedLane) (q : ℕ) (v : BE)
    (h : v ∈ bmxNodes lanes q) :
    v = .slice (lanes.length-q) ∨ v = .reint (lanes.length-q) ∨ v = .out (lanes.length-q) := by
  cases hk : (busExpandMixedLane lanes q).kind <;>
    simp [bmxNodes,busExpandMixedBlocks,BusExpandMixedKind.kept,hk] at h ⊢ <;> aesop

private theorem bmxNodes_nodup (lanes : List BusExpandMixedLane) (q : ℕ) : (bmxNodes lanes q).Nodup := by
  cases hk : (busExpandMixedLane lanes q).kind <;>
    simp [bmxNodes,busExpandMixedBlocks,BusExpandMixedKind.kept,hk]

private theorem bmxAllNodes_nodup (lanes : List BusExpandMixedLane) :
    ((List.range lanes.length).flatMap (bmxNodes lanes)).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro q hq; exact bmxNodes_nodup lanes q
  · apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj hij
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    apply List.disjoint_left.mpr
    intro v hvi hvj
    rcases bmxNodes_subset lanes i v hvi with h1|h1|h1 <;>
      rcases bmxNodes_subset lanes j v hvj with h2|h2|h2 <;>
      simp_all <;> omega

private theorem bmxDrawing_nodup (lanes : List BusExpandMixedLane) :
    ((busExpandMixedDrawing lanes).blocks.map Prod.fst).Nodup := by
  simp only [busExpandMixedDrawing,List.map_append,List.map_cons,List.map_nil,List.map_flatMap]
  change (.busIn :: (List.range lanes.length).flatMap (bmxNodes lanes)).Nodup
  apply List.nodup_cons.mpr
  constructor
  · simp only [List.mem_flatMap,not_exists]
    intro q hq
    rcases bmxNodes_subset lanes q .busIn hq.2 with h|h|h <;> cases h
  · exact bmxAllNodes_nodup lanes

private theorem bmxBlocks_find (lanes : List BusExpandMixedLane) (i : ℕ) (v : BE × Prim)
    (hget : (busExpandMixedDrawing lanes).blocks[i]? = some v) :
    (busExpandMixedDrawing lanes).blocks.toArray.findIdx? (fun b => b.1 = v.1) = some i := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hget
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi, ?_, ?_⟩
  · simp [List.getElem_toArray,he]
  · intro j hj hjmatch
    have hj' : j < (busExpandMixedDrawing lanes).blocks.length := by omega
    have hjEq : ((busExpandMixedDrawing lanes).blocks[j]'hj').1 = v.1 := by
      simpa [List.getElem_toArray] using hjmatch
    have hids : (((busExpandMixedDrawing lanes).blocks.map Prod.fst)[j]'(by simpa using hj')) =
        (((busExpandMixedDrawing lanes).blocks.map Prod.fst)[i]'(by simpa using hi)) := by
      simpa [List.getElem_map,he] using hjEq
    have : j = i := (bmxDrawing_nodup lanes).getElem_inj_iff.mp hids
    omega

private theorem bmx_get_in (lanes : List BusExpandMixedLane) :
    (busExpandMixedDrawing lanes).blocks[0]? = some (.busIn,.inport 1) := by
  simp [busExpandMixedDrawing]

private theorem bmx_get_slice (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true) :
    (busExpandMixedDrawing lanes).blocks[bmxStart lanes q]? = some
      (.slice (lanes.length-q), .sliceU (busExpandMixedLane lanes q).width
        (-(busExpandMixedOffset lanes q : ℤ)) ((busExpandMixedLane lanes q).kind = .boolean)) := by
  have hj : 0 < (busExpandMixedBlocks lanes q).length := by
    cases hkind : (busExpandMixedLane lanes q).kind <;>
      simp [busExpandMixedBlocks,BusExpandMixedKind.kept,hkind] at hk ⊢
  have h := bmxBlocks_get lanes q 0 hq hj
  cases hkind : (busExpandMixedLane lanes q).kind <;>
    simp [busExpandMixedBlocks,BusExpandMixedKind.kept,hkind] at hk h ⊢ <;> exact h

private theorem bmx_get_reint (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true)
    (hb : (busExpandMixedLane lanes q).kind ≠ .boolean) :
    (busExpandMixedDrawing lanes).blocks[bmxStart lanes q+1]? = some
      (.reint (lanes.length-q), .reinterpret
        (if (busExpandMixedLane lanes q).kind = .signed then .signed else .unsigned)
        (busExpandMixedLane lanes q).bp) := by
  have hj : 1 < (busExpandMixedBlocks lanes q).length := by
    cases hkind : (busExpandMixedLane lanes q).kind <;>
      simp [busExpandMixedBlocks,BusExpandMixedKind.kept,hkind] at hk hb ⊢
  have h := bmxBlocks_get lanes q 1 hq hj
  cases hkind : (busExpandMixedLane lanes q).kind <;>
    simp [busExpandMixedBlocks,BusExpandMixedKind.kept,hkind] at hk hb h ⊢ <;> exact h

private def bmxOutIdx (lanes : List BusExpandMixedLane) (q : ℕ) : ℕ :=
  bmxStart lanes q + (if (busExpandMixedLane lanes q).kind = .boolean then 1 else 2)

private theorem bmx_get_out (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true) :
    (busExpandMixedDrawing lanes).blocks[bmxOutIdx lanes q]? = some
      (.out (lanes.length-q),.outport (busExpandMixedPort lanes q)) := by
  cases hkind : (busExpandMixedLane lanes q).kind <;>
    simp [BusExpandMixedKind.kept,hkind] at hk
  all_goals
    have hj : (if (busExpandMixedLane lanes q).kind = .boolean then 1 else 2) <
        (busExpandMixedBlocks lanes q).length := by
      simp [busExpandMixedBlocks,BusExpandMixedKind.kept,hkind]
    have h := bmxBlocks_get lanes q _ hq hj
    simpa [bmxOutIdx,busExpandMixedBlocks,BusExpandMixedKind.kept,hkind] using h

private theorem bmx_find_in (lanes : List BusExpandMixedLane) :
    (busExpandMixedDrawing lanes).blocks.toArray.findIdx? (fun b => b.1 = .busIn) = some 0 := by
  exact bmxBlocks_find lanes 0 _ (bmx_get_in lanes)
private theorem bmx_find_slice (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true) :
    (busExpandMixedDrawing lanes).blocks.toArray.findIdx? (fun b => b.1 = .slice (lanes.length-q)) =
      some (bmxStart lanes q) := by
  exact bmxBlocks_find lanes _ _ (bmx_get_slice lanes q hq hk)
private theorem bmx_find_reint (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true)
    (hb : (busExpandMixedLane lanes q).kind ≠ .boolean) :
    (busExpandMixedDrawing lanes).blocks.toArray.findIdx? (fun b => b.1 = .reint (lanes.length-q)) =
      some (bmxStart lanes q+1) := by
  exact bmxBlocks_find lanes _ _ (bmx_get_reint lanes q hq hk hb)
private theorem bmx_find_out (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true) :
    (busExpandMixedDrawing lanes).blocks.toArray.findIdx? (fun b => b.1 = .out (lanes.length-q)) =
      some (bmxOutIdx lanes q) := by
  exact bmxBlocks_find lanes _ _ (bmx_get_out lanes q hq hk)

private theorem bmxRunPrim_in (lanes : List BusExpandMixedLane) :
    runPrim (busExpandMixedDrawing lanes) 0 = .inport 1 := by
  simp [runPrim,busExpandMixedDrawing]
private theorem bmxRunPrim_slice (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true) :
    runPrim (busExpandMixedDrawing lanes) (bmxStart lanes q) =
      .sliceU (busExpandMixedLane lanes q).width (-(busExpandMixedOffset lanes q : ℤ))
        ((busExpandMixedLane lanes q).kind = .boolean) := by
  simp [runPrim,bmx_get_slice lanes q hq hk]
private theorem bmxRunPrim_reint (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true)
    (hb : (busExpandMixedLane lanes q).kind ≠ .boolean) :
    runPrim (busExpandMixedDrawing lanes) (bmxStart lanes q+1) =
      .reinterpret (if (busExpandMixedLane lanes q).kind = .signed then .signed else .unsigned)
        (busExpandMixedLane lanes q).bp := by
  simp [runPrim,bmx_get_reint lanes q hq hk hb]
private theorem bmxRunPrim_out (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true) :
    runPrim (busExpandMixedDrawing lanes) (bmxOutIdx lanes q) =
      .outport (busExpandMixedPort lanes q) := by
  simp [runPrim,bmx_get_out lanes q hq hk]

private theorem bmxDrivers_in (lanes : List BusExpandMixedLane) :
    (runDrivers (busExpandMixedDrawing lanes))[0]! = #[] := by
  simp [runDrivers,busExpandMixedDrawing,Prim.arity]
private theorem bmxDrivers_slice (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true) :
    (runDrivers (busExpandMixedDrawing lanes))[bmxStart lanes q]! = #[some (0,1)] := by
  have hf : (busExpandMixedDrawing lanes).blocks.findIdx? (fun b => b.1 = .busIn) = some 0 := by
    simpa using bmx_find_in lanes
  simp [runDrivers,bmx_get_slice lanes q hq hk,bmx_driver_slice lanes q hq hk,
    hf,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bmxDrivers_reint (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true)
    (hb : (busExpandMixedLane lanes q).kind ≠ .boolean) :
    (runDrivers (busExpandMixedDrawing lanes))[bmxStart lanes q+1]! = #[some (bmxStart lanes q,1)] := by
  have hf : (busExpandMixedDrawing lanes).blocks.findIdx? (fun b => b.1 = .slice (lanes.length-q)) =
      some (bmxStart lanes q) := by simpa using bmx_find_slice lanes q hq hk
  simp [runDrivers,bmx_get_reint lanes q hq hk hb,bmx_driver_reint lanes q hq hk hb,
    hf,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bmxDrivers_out (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true) :
    (runDrivers (busExpandMixedDrawing lanes))[bmxOutIdx lanes q]! =
      #[some (if (busExpandMixedLane lanes q).kind = .boolean then bmxStart lanes q
        else bmxStart lanes q+1,1)] := by
  by_cases hb : (busExpandMixedLane lanes q).kind = .boolean
  · have hf : (busExpandMixedDrawing lanes).blocks.findIdx? (fun b => b.1 = .slice (lanes.length-q)) =
        some (bmxStart lanes q) := by simpa using bmx_find_slice lanes q hq hk
    simp [runDrivers,bmx_get_out lanes q hq hk,bmx_driver_out lanes q hq hk,hb,
      hf,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
  · have hf : (busExpandMixedDrawing lanes).blocks.findIdx? (fun b => b.1 = .reint (lanes.length-q)) =
        some (bmxStart lanes q+1) := by simpa using bmx_find_reint lanes q hq hk hb
    simp [runDrivers,bmx_get_out lanes q hq hk,bmx_driver_out lanes q hq hk,hb,
      hf,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]

private theorem bmxIndexCases (lanes : List BusExpandMixedLane) (i : ℕ)
    (hi : i < (busExpandMixedDrawing lanes).blocks.length) :
    i = 0 ∨ ∃ q < lanes.length, (busExpandMixedLane lanes q).kind.kept = true ∧
      (i = bmxStart lanes q ∨ ((busExpandMixedLane lanes q).kind ≠ .boolean ∧
        i = bmxStart lanes q+1) ∨ i = bmxOutIdx lanes q) := by
  let v := (busExpandMixedDrawing lanes).blocks[i]
  have hget : (busExpandMixedDrawing lanes).blocks[i]? = some v := by simp [v,hi]
  have hfind := bmxBlocks_find lanes i v hget
  have hmem : v ∈ (busExpandMixedDrawing lanes).blocks := by simp [v]
  rcases (bmx_blocks_mem lanes v).mp hmem with h | ⟨q,hq,hk,h|⟨hb,h⟩|h⟩
  · rw [h] at hfind
    rw [bmx_find_in] at hfind
    exact Or.inl (Option.some.inj hfind).symm
  · rw [h] at hfind
    rw [bmx_find_slice lanes q hq hk] at hfind
    exact Or.inr ⟨q,hq,hk,Or.inl (Option.some.inj hfind).symm⟩
  · rw [h] at hfind
    rw [bmx_find_reint lanes q hq hk hb] at hfind
    exact Or.inr ⟨q,hq,hk,Or.inr (Or.inl ⟨hb,(Option.some.inj hfind).symm⟩)⟩
  · rw [h] at hfind
    rw [bmx_find_out lanes q hq hk] at hfind
    exact Or.inr ⟨q,hq,hk,Or.inr (Or.inr (Option.some.inj hfind).symm)⟩

private theorem bmxTopological (lanes : List BusExpandMixedLane) :
    RunTopological (busExpandMixedDrawing lanes) := by
  intro i hi j hj src port hd
  rcases bmxIndexCases lanes i hi with h | ⟨q,hq,hk,h | ⟨hb,h⟩ | h⟩
  · subst i; simp [bmxRunPrim_in,Prim.arity] at hj
  · subst i
    rw [bmxDrivers_slice lanes q hq hk] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; simp [bmxStart]
    | succ j => simp at hd
  · subst i
    rw [bmxDrivers_reint lanes q hq hk hb] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; omega
    | succ j => simp at hd
  · subst i
    rw [bmxDrivers_out lanes q hq hk] at hd
    cases j with
    | zero =>
      simp at hd
      obtain ⟨rfl,rfl⟩ := hd
      unfold bmxOutIdx
      split_ifs <;> omega
    | succ j => simp at hd

private def bmxInputPrefix (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[0]?.bind (·[t]?)).getD none
private def bmxUnaryPrefix (p : Prim) (input : Array (Option TV)) (T : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => do
    let x ← input[t]?.getD none
    p.evalComb [x]
private def bmxSlicePrefix (lanes : List BusExpandMixedLane) (q : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  let l := busExpandMixedLane lanes q
  bmxUnaryPrefix (.sliceU l.width (-(busExpandMixedOffset lanes q : ℤ)) (l.kind = .boolean))
    (bmxInputPrefix ins T) T
private def bmxLanePrefix (lanes : List BusExpandMixedLane) (q : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  let l := busExpandMixedLane lanes q
  if l.kind = .boolean then bmxSlicePrefix lanes q ins T
  else bmxUnaryPrefix (.reinterpret (if l.kind = .signed then .signed else .unsigned) l.bp)
    (bmxSlicePrefix lanes q ins T) T

private theorem bmxLanePrefix_eq (lanes : List BusExpandMixedLane) (q T : ℕ)
    (ins : Array (Array (Option TV))) (hk : (busExpandMixedLane lanes q).kind.kept = true) :
    bmxLanePrefix lanes q ins T =
      (List.range (T+1)).toArray.map fun t =>
        busExpandMixedCycle lanes q ((ins[0]?.bind (·[t]?)).getD none) := by
  unfold bmxLanePrefix
  by_cases hb : (busExpandMixedLane lanes q).kind = .boolean
  · simp only [hb,ite_true]
    unfold bmxSlicePrefix bmxUnaryPrefix
    apply Array.map_congr_left
    intro t ht
    have ht' : t < T+1 := by simpa using ht
    simp [bmxInputPrefix,ht',busExpandMixedCycle,hb,BusExpandMixedKind.kept]
  · simp only [hb,ite_false]
    unfold bmxUnaryPrefix
    apply Array.map_congr_left
    intro t ht
    have ht' : t < T+1 := by simpa using ht
    simp [bmxSlicePrefix,bmxUnaryPrefix,bmxInputPrefix,ht',busExpandMixedCycle,hk,hb,
      Option.bind_assoc]

private def bmxNodePrefix (lanes : List BusExpandMixedLane)
    (ins : Array (Array (Option TV))) (T : ℕ) : BE → Array (Array (Option TV))
  | .busIn => #[bmxInputPrefix ins T]
  | .slice k => #[bmxSlicePrefix lanes (lanes.length-k) ins T]
  | .reint k | .out k => #[bmxLanePrefix lanes (lanes.length-k) ins T]

private def bmxCandidate (lanes : List BusExpandMixedLane)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Array (Option TV))) :=
  (busExpandMixedDrawing lanes).blocks.toArray.map fun b => bmxNodePrefix lanes ins T b.1

@[simp] private theorem bmxCandidate_size (lanes : List BusExpandMixedLane)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (bmxCandidate lanes ins T).size = (busExpandMixedDrawing lanes).blocks.length := by
  simp [bmxCandidate]
private theorem bmxCandidate_in (lanes : List BusExpandMixedLane) (ins : Array (Array (Option TV))) (T : ℕ) :
    (bmxCandidate lanes ins T)[0]? = some #[bmxInputPrefix ins T] := by
  simp [bmxCandidate,bmxNodePrefix,busExpandMixedDrawing]
private theorem bmxCandidate_slice (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (bmxCandidate lanes ins T)[bmxStart lanes q]? = some #[bmxSlicePrefix lanes q ins T] := by
  simp [bmxCandidate,bmxNodePrefix,bmx_get_slice lanes q hq hk,
    show lanes.length-(lanes.length-q) = q by omega]
private theorem bmxCandidate_reint (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true)
    (hb : (busExpandMixedLane lanes q).kind ≠ .boolean)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (bmxCandidate lanes ins T)[bmxStart lanes q+1]? = some #[bmxLanePrefix lanes q ins T] := by
  simp [bmxCandidate,bmxNodePrefix,bmx_get_reint lanes q hq hk hb,
    show lanes.length-(lanes.length-q) = q by omega]
private theorem bmxCandidate_out (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (bmxCandidate lanes ins T)[bmxOutIdx lanes q]? = some #[bmxLanePrefix lanes q ins T] := by
  simp [bmxCandidate,bmxNodePrefix,bmx_get_out lanes q hq hk,
    show lanes.length-(lanes.length-q) = q by omega]

private def bmxState (lanes : List BusExpandMixedLane)
    (ins : Array (Array (Option TV))) (T : ℕ) : RunState := (bmxCandidate lanes ins T).map some

private theorem bmxInputs_in (lanes : List BusExpandMixedLane) (ins : Array (Array (Option TV))) (T : ℕ) :
    runInputs (busExpandMixedDrawing lanes) T (bmxState lanes ins T) 0 = some [] := by
  simp [runInputs,bmxRunPrim_in,Prim.arity]
private theorem bmxInputs_slice (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runInputs (busExpandMixedDrawing lanes) T (bmxState lanes ins T) (bmxStart lanes q) =
      some [bmxInputPrefix ins T] := by
  simp [runInputs,bmxRunPrim_slice lanes q hq hk,Prim.arity,bmxDrivers_slice lanes q hq hk,
    bmxState,bmxCandidate_in,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
private theorem bmxInputs_reint (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true)
    (hb : (busExpandMixedLane lanes q).kind ≠ .boolean)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runInputs (busExpandMixedDrawing lanes) T (bmxState lanes ins T) (bmxStart lanes q+1) =
      some [bmxSlicePrefix lanes q ins T] := by
  simp [runInputs,bmxRunPrim_reint lanes q hq hk hb,Prim.arity,bmxDrivers_reint lanes q hq hk hb,
    bmxState,bmxCandidate_slice lanes q hq hk,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
private theorem bmxInputs_out (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runInputs (busExpandMixedDrawing lanes) T (bmxState lanes ins T) (bmxOutIdx lanes q) =
      some [bmxLanePrefix lanes q ins T] := by
  by_cases hb : (busExpandMixedLane lanes q).kind = .boolean
  · simp [runInputs,bmxRunPrim_out lanes q hq hk,Prim.arity,bmxDrivers_out lanes q hq hk,
      hb,bmxState,bmxCandidate_slice lanes q hq hk,bmxLanePrefix,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
  · simp [runInputs,bmxRunPrim_out lanes q hq hk,Prim.arity,bmxDrivers_out lanes q hq hk,
      hb,bmxState,bmxCandidate_reint lanes q hq hk hb,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

private theorem bmxBlock_in (ins : Array (Array (Option TV))) (T : ℕ) :
    runBlockStreams ins T (.inport 1) [] = #[bmxInputPrefix ins T] := by rfl
private theorem bmxBlock_slice (lanes : List BusExpandMixedLane) (q : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runBlockStreams ins T (.sliceU (busExpandMixedLane lanes q).width
      (-(busExpandMixedOffset lanes q : ℤ)) ((busExpandMixedLane lanes q).kind = .boolean))
      [bmxInputPrefix ins T] = #[bmxSlicePrefix lanes q ins T] := by
  simp [runBlockStreams,Prim.stateful,Prim.latency,bmxSlicePrefix,bmxUnaryPrefix,Option.bind_assoc]
private theorem bmxBlock_reint (lanes : List BusExpandMixedLane) (q : ℕ)
    (hb : (busExpandMixedLane lanes q).kind ≠ .boolean)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runBlockStreams ins T (.reinterpret (if (busExpandMixedLane lanes q).kind = .signed then .signed else .unsigned)
      (busExpandMixedLane lanes q).bp) [bmxSlicePrefix lanes q ins T] = #[bmxLanePrefix lanes q ins T] := by
  simp [runBlockStreams,Prim.stateful,Prim.latency,bmxLanePrefix,bmxUnaryPrefix,hb,Option.bind_assoc]

private theorem bmxEquations (lanes : List BusExpandMixedLane)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    RunEquations (busExpandMixedDrawing lanes) ins T (bmxCandidate lanes ins T) := by
  intro i hi
  have hi' : i < (busExpandMixedDrawing lanes).blocks.length := by simpa using hi
  rcases bmxIndexCases lanes i hi' with h | ⟨q,hq,hk,h | ⟨hb,h⟩ | h⟩
  · subst i
    refine ⟨[],bmxInputs_in lanes ins T,?_⟩
    rw [bmxRunPrim_in,bmxBlock_in]
    exact (Array.getElem?_eq_some_iff.mp (bmxCandidate_in lanes ins T)).choose_spec
  · subst i
    refine ⟨[bmxInputPrefix ins T],bmxInputs_slice lanes q hq hk ins T,?_⟩
    rw [bmxRunPrim_slice lanes q hq hk,bmxBlock_slice]
    exact (Array.getElem?_eq_some_iff.mp (bmxCandidate_slice lanes q hq hk ins T)).choose_spec
  · subst i
    refine ⟨[bmxSlicePrefix lanes q ins T],bmxInputs_reint lanes q hq hk hb ins T,?_⟩
    rw [bmxRunPrim_reint lanes q hq hk hb,bmxBlock_reint lanes q hb]
    exact (Array.getElem?_eq_some_iff.mp (bmxCandidate_reint lanes q hq hk hb ins T)).choose_spec
  · subst i
    refine ⟨[bmxLanePrefix lanes q ins T],bmxInputs_out lanes q hq hk ins T,?_⟩
    rw [bmxRunPrim_out lanes q hq hk]
    exact (Array.getElem?_eq_some_iff.mp (bmxCandidate_out lanes q hq hk ins T)).choose_spec

private theorem bmxSchedule (lanes : List BusExpandMixedLane)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (busExpandMixedDrawing lanes) ins T = bmxState lanes ins T := by
  let nl := busExpandMixedDrawing lanes
  let initial : RunState := Array.replicate nl.blocks.length none
  let states : ℕ → RunState := fun k => if k = 0 then initial else bmxState lanes ins T
  have hn : 0 < nl.blocks.length := by simp [nl,busExpandMixedDrawing]
  have hscan : runScan nl ins T initial = (bmxState lanes ins T,true) := by
    exact runScan_of_topological nl ins T (bmxCandidate lanes ins T)
      (bmxCandidate_size lanes ins T) (bmxTopological lanes) (bmxEquations lanes ins T) hn
  have h := runSchedule_of_scans nl ins T 1 states (by omega)
    (by simp [states,initial])
    (by
      intro i hi
      have hz : i=0 := by omega
      subst i
      simpa [states] using hscan)
    (by simp [states,bmxState,nl])
    (by
      intro i hi
      have hi' : i < (bmxCandidate lanes ins T).size := by simpa [nl] using hi
      change ((bmxCandidate lanes ins T).map some)[i]!.isSome = true
      rw [getElem!_pos _ i (by simpa using hi')]
      simp)
  simpa [states] using h

/-- Original division indices retained in physical output-port order. -/
def busExpandMixedRetained (lanes : List BusExpandMixedLane) : List ℕ :=
  (List.range lanes.length).filter fun q => (busExpandMixedLane lanes q).kind.kept

private theorem bmxRetainedPrefix (lanes : List BusExpandMixedLane) (q : ℕ) (hq : q ≤ lanes.length) :
    ((lanes.take q).filter (fun l => l.kind.kept)).length =
      ((List.range q).filter (fun i => (busExpandMixedLane lanes i).kind.kept)).length := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hq' : q < lanes.length := by omega
    rw [List.take_succ_eq_append_getElem hq',List.range_succ,List.filter_append,List.filter_append,
      List.length_append,List.length_append,ih (by omega)]
    simp only [List.filter_cons,List.filter_nil,busExpandMixedLane]
    rw [List.getD_eq_getElem _ _ hq']
    split_ifs <;> simp

private theorem bmxRetainedRank (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true) :
    (busExpandMixedRetained lanes)[busExpandMixedPort lanes q-1]? = some q := by
  have hp := bmxRetainedPrefix lanes q (by omega)
  have hrange : List.range lanes.length = List.range (q+1) ++
      (List.range (lanes.length-(q+1))).map (fun j => q+1+j) := by
    conv_lhs => rw [show lanes.length = q+1+(lanes.length-(q+1)) by omega]
    rw [List.range_add]
  unfold busExpandMixedRetained
  rw [hrange,List.filter_append,List.range_succ,List.filter_append]
  simp only [List.filter_cons,hk,ite_true,List.filter_nil]
  rw [List.append_assoc]
  have he : busExpandMixedPort lanes q-1 =
      ((List.range q).filter (fun i => (busExpandMixedLane lanes i).kind.kept)).length := by
    simp [busExpandMixedPort,hp]
  rw [he,List.getElem?_append_right (by simp)]
  simp

private theorem bmxRetained_mem (lanes : List BusExpandMixedLane) (q : ℕ) :
    q ∈ busExpandMixedRetained lanes ↔ q < lanes.length ∧ (busExpandMixedLane lanes q).kind.kept = true := by
  simp [busExpandMixedRetained]

private theorem bmxPort_bound (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true) :
    busExpandMixedPort lanes q ≤ (busExpandMixedRetained lanes).length := by
  have h := bmxRetainedRank lanes q hq hk
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp h
  have hp : 0 < busExpandMixedPort lanes q := by simp [busExpandMixedPort]
  omega

private theorem bmxPort_inj (lanes : List BusExpandMixedLane) (i j : ℕ)
    (hi : i < lanes.length) (hj : j < lanes.length)
    (hki : (busExpandMixedLane lanes i).kind.kept = true)
    (hkj : (busExpandMixedLane lanes j).kind.kept = true)
    (hp : busExpandMixedPort lanes i = busExpandMixedPort lanes j) : i=j := by
  have h1 := bmxRetainedRank lanes i hi hki
  have h2 := bmxRetainedRank lanes j hj hkj
  rw [hp] at h1
  exact Option.some.inj (h1.symm.trans h2)

private def bmxIsOutput (port : ℕ) : Prim → Bool
  | .outport k => k = port
  | _ => false

private theorem bmxOutput_match (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true)
    (v : BE × Prim) (hv : v ∈ (busExpandMixedDrawing lanes).blocks) :
    bmxIsOutput (busExpandMixedPort lanes q) v.2 = true ↔ v.1 = .out (lanes.length-q) := by
  rcases (bmx_blocks_mem lanes v).mp hv with h | ⟨i,hi,hki,h|⟨hb,h⟩|h⟩
  · cases h; simp [bmxIsOutput]
  · cases h; simp [bmxIsOutput]
  · cases h; simp [bmxIsOutput]
  · cases h
    simp only [bmxIsOutput,decide_eq_true_eq,BE.out.injEq]
    constructor
    · intro hp
      have heq := bmxPort_inj lanes i q hi hq hki hk hp
      subst i
      rfl
    · intro heq
      have : i=q := by omega
      subst i
      rfl

private theorem bmxFind_outputport (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true) :
    ((busExpandMixedDrawing lanes).blocks.toArray.map Prod.snd).findIdx?
      (bmxIsOutput (busExpandMixedPort lanes q)) = some (bmxOutIdx lanes q) := by
  have hget := bmx_get_out lanes q hq hk
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hget
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi, ?_, ?_⟩
  · simp [bmxIsOutput,List.getElem_toArray,he]
  · intro j hj hmatch
    have hj' : j < (busExpandMixedDrawing lanes).blocks.length := by omega
    have hmember : (busExpandMixedDrawing lanes).blocks[j]'hj' ∈ (busExpandMixedDrawing lanes).blocks :=
      List.getElem_mem _
    have hmatch' : bmxIsOutput (busExpandMixedPort lanes q)
        ((busExpandMixedDrawing lanes).blocks[j]'hj').2 = true := by
      simpa [List.getElem_toArray] using hmatch
    have hid := (bmxOutput_match lanes q hq hk _ hmember).mp hmatch'
    have hids : (((busExpandMixedDrawing lanes).blocks.map Prod.fst)[j]'(by simpa using hj')) =
        (((busExpandMixedDrawing lanes).blocks.map Prod.fst)[bmxOutIdx lanes q]'(by simpa using hi)) := by
      simpa [List.getElem_map,he] using hid
    have : j = bmxOutIdx lanes q := (bmxDrawing_nodup lanes).getElem_inj_iff.mp hids
    omega

private def bmxOutNum : Prim → ℕ
  | .outport k => k
  | .tap b _ _ nin _ => b+nin-1
  | _ => 0

private theorem bmx_fold_max_seed (xs : List ℕ) (z : ℕ) : z ≤ xs.foldl max z := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact le_trans (Nat.le_max_left _ _) (ih _)
private theorem bmx_fold_max_mem (xs : List ℕ) (z x : ℕ) (hx : x ∈ xs) :
    x ≤ xs.foldl max z := by
  induction xs generalizing z with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldl_cons]
    rcases hx with rfl | hx
    · exact le_trans (Nat.le_max_right _ _) (bmx_fold_max_seed ys _)
    · exact ih _ hx
private theorem bmx_fold_max_le (xs : List ℕ) (z B : ℕ) (hz : z ≤ B)
    (hx : ∀ x ∈ xs, x ≤ B) : xs.foldl max z ≤ B := by
  induction xs generalizing z with
  | nil => simpa using hz
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (max z x) (max_le hz (hx x (by simp)))
      (fun a ha => hx a (by simp [ha]))

private theorem bmxOutput_count_gt (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true) :
    busExpandMixedPort lanes q-1 <
      (((busExpandMixedDrawing lanes).blocks.toArray.map Prod.snd).toList.map bmxOutNum).foldl max 0 := by
  have hget := bmx_get_out lanes q hq hk
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hget
  have hb : (.out (lanes.length-q),.outport (busExpandMixedPort lanes q)) ∈
      (busExpandMixedDrawing lanes).blocks := by rw [← he]; exact List.getElem_mem _
  have hm : busExpandMixedPort lanes q ∈
      (((busExpandMixedDrawing lanes).blocks.toArray.map Prod.snd).toList.map bmxOutNum) := by
    simp only [Array.toList_map]
    apply List.mem_map.mpr
    refine ⟨.outport (busExpandMixedPort lanes q),?_,rfl⟩
    exact List.mem_map.mpr ⟨(.out (lanes.length-q),.outport (busExpandMixedPort lanes q)),hb,rfl⟩
  have hh := bmx_fold_max_mem _ 0 _ hm
  have hp : 0 < busExpandMixedPort lanes q := by simp [busExpandMixedPort]
  omega

private theorem bmxOutput_count_le (lanes : List BusExpandMixedLane) :
    (((busExpandMixedDrawing lanes).blocks.toArray.map Prod.snd).toList.map bmxOutNum).foldl max 0 ≤
      (busExpandMixedRetained lanes).length := by
  apply bmx_fold_max_le _ _ _ (by omega)
  intro x hx
  simp only [Array.toList_map] at hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
  rcases (bmx_blocks_mem lanes v).mp hv with h | ⟨q,hq,hk,h|⟨hb,h⟩|h⟩
  · cases h; simp [bmxOutNum]
  · cases h; simp [bmxOutNum]
  · cases h; simp [bmxOutNum]
  · cases h; exact bmxPort_bound lanes q hq hk

private theorem bmxRetainedAt (lanes : List BusExpandMixedLane) (r : ℕ)
    (hr : r < (busExpandMixedRetained lanes).length) :
    let q := (busExpandMixedRetained lanes)[r]
    q < lanes.length ∧ (busExpandMixedLane lanes q).kind.kept = true ∧
      busExpandMixedPort lanes q-1 = r := by
  let q := (busExpandMixedRetained lanes)[r]
  have hm : q ∈ busExpandMixedRetained lanes := by simp [q]
  obtain ⟨hq,hk⟩ := (bmxRetained_mem lanes q).mp hm
  have hn : (busExpandMixedRetained lanes).Nodup := by
    exact List.Nodup.filter _ List.nodup_range
  have he := bmxRetainedRank lanes q hq hk
  obtain ⟨hidx,hval⟩ := List.getElem?_eq_some_iff.mp he
  have hidxeq : busExpandMixedPort lanes q-1 = r := by
    apply hn.getElem_inj_iff.mp
    exact hval
  exact ⟨hq,hk,hidxeq⟩

private theorem bmxOutput_count_eq (lanes : List BusExpandMixedLane) :
    (((busExpandMixedDrawing lanes).blocks.toArray.map Prod.snd).toList.map bmxOutNum).foldl max 0 =
      (busExpandMixedRetained lanes).length := by
  have hle := bmxOutput_count_le lanes
  by_cases hn : (busExpandMixedRetained lanes).length = 0
  · omega
  · have hr : (busExpandMixedRetained lanes).length-1 < (busExpandMixedRetained lanes).length := by omega
    obtain ⟨hq,hk,hpos⟩ := bmxRetainedAt lanes _ hr
    have hge := bmxOutput_count_gt lanes _ hq hk
    rw [hpos] at hge
    omega

private theorem bmxRunCollect_lane (lanes : List BusExpandMixedLane) (q T : ℕ)
    (hq : q < lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept = true)
    (ins : Array (Array (Option TV))) :
    (runCollect (busExpandMixedDrawing lanes) T (bmxState lanes ins T))[busExpandMixedPort lanes q-1]? =
      some (bmxLanePrefix lanes q ins T) := by
  have hf := bmxFind_outputport lanes q hq hk
  have hn := bmxOutput_count_gt lanes q hq hk
  have hp : busExpandMixedPort lanes q-1+1 = busExpandMixedPort lanes q := by
    have : 0 < busExpandMixedPort lanes q := by simp [busExpandMixedPort]
    omega
  unfold runCollect
  simp only [Array.getElem?_map,List.getElem?_toArray]
  change Option.map _ ((List.range ((((busExpandMixedDrawing lanes).blocks.toArray.map Prod.snd).toList.map bmxOutNum).foldl max 0))[busExpandMixedPort lanes q-1]?) = _
  rw [List.getElem?_range hn]
  simp only [Option.map_some]
  change some (match ((busExpandMixedDrawing lanes).blocks.toArray.map Prod.snd).findIdx?
    (bmxIsOutput (busExpandMixedPort lanes q)) with
    | some i => ((bmxState lanes ins T)[i]!.bind (·[0]?)).getD (Array.replicate (T+1) none)
    | none => _) = _
  rw [hf]
  simp [bmxState,bmxCandidate_out lanes q hq hk,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

private theorem bmxRunCollect_size (lanes : List BusExpandMixedLane)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (runCollect (busExpandMixedDrawing lanes) T (bmxState lanes ins T)).size =
      (busExpandMixedRetained lanes).length := by
  unfold runCollect
  change ((List.range ((((busExpandMixedDrawing lanes).blocks.toArray.map Prod.snd).toList.map bmxOutNum).foldl max 0)).toArray.map _).size = _
  simp only [Array.size_map,List.size_toArray,List.length_range]
  exact bmxOutput_count_eq lanes

private theorem bmxRunCollect_eq (lanes : List BusExpandMixedLane)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runCollect (busExpandMixedDrawing lanes) T (bmxState lanes ins T) = busExpandMixedStreams lanes ins T := by
  apply Array.ext
  · simp [bmxRunCollect_size,busExpandMixedStreams,busExpandMixedRetained]
  · intro r hr hr'
    have hr0 : r < (busExpandMixedRetained lanes).length := by simpa [bmxRunCollect_size] using hr
    let q := (busExpandMixedRetained lanes)[r]
    obtain ⟨hq,hk,hpos⟩ := bmxRetainedAt lanes r hr0
    have h1 := bmxRunCollect_lane lanes q T hq hk ins
    rw [hpos] at h1
    have h2 : (busExpandMixedStreams lanes ins T)[r]? = some (bmxLanePrefix lanes q ins T) := by
      change ((busExpandMixedRetained lanes).toArray.map fun i =>
        (List.range (T+1)).toArray.map fun t =>
          busExpandMixedCycle lanes i ((ins[0]?.bind (·[t]?)).getD none))[r]? = _
      rw [bmxLanePrefix_eq lanes q T ins hk]
      simp [hr0,q]
    have h := h1.trans h2.symm
    simpa [Array.getElem?_eq_getElem hr,Array.getElem?_eq_getElem hr'] using h

/-- Exact actual runner streams in compact physical port order. Inputs may be
missing, vary in type, or fail the drawn slice's checks. -/
theorem busExpandMixedDrawing_run (lanes : List BusExpandMixedLane)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (busExpandMixedDrawing lanes).run ins T = busExpandMixedStreams lanes ins T := by
  rw [run_eq_schedule,bmxSchedule,bmxRunCollect_eq]

/-- Actual generated mixed library runner for every legal vector with at least one retained division. -/
theorem busExpandMixed_sem (lanes : List BusExpandMixedLane)
    (hv : ∀ l ∈ lanes, l.Valid)
    (hn : ∃ q < lanes.length, (busExpandMixedLane lanes q).kind.kept = true)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busExpand (busExpandMixedParams lanes)) ins T = busExpandMixedStreams lanes ins T := by
  rw [busExpandMixed_generate lanes hv hn]
  exact busExpandMixedDrawing_run lanes ins T

private theorem bmxOffset_width_le (lanes : List BusExpandMixedLane) (q : ℕ) (hq : q < lanes.length) :
    busExpandMixedOffset lanes q + (busExpandMixedLane lanes q).width ≤ (busExpandMixedWidths lanes).sum := by
  let ws := busExpandMixedWidths lanes
  have hq' : q < ws.length := by simpa [ws,busExpandMixedWidths] using hq
  have hsum := congrArg List.sum (List.take_append_drop (q+1) ws)
  rw [List.sum_append,List.sum_take_succ ws q hq'] at hsum
  have hwidth : ws[q]'hq' = (busExpandMixedLane lanes q).width := by
    simp [ws,busExpandMixedWidths,busExpandMixedLane,List.getElem?_eq_getElem hq]
  rw [hwidth] at hsum
  change (ws.take q).sum + (busExpandMixedLane lanes q).width ≤ ws.sum
  omega

private theorem bmxSlice_comb (lanes : List BusExpandMixedLane) (q : ℕ) (hq : q < lanes.length)
    (hv : ∀ l ∈ lanes, l.Valid) (v : TV) (hw : v.ty.w = (busExpandMixedWidths lanes).sum) :
    (Prim.sliceU (busExpandMixedLane lanes q).width (-(busExpandMixedOffset lanes q : ℤ))
      ((busExpandMixedLane lanes q).kind = .boolean)).evalComb [v] =
        some ⟨Prim.sliceTy (busExpandMixedLane lanes q).width
          ((busExpandMixedLane lanes q).kind = .boolean),
          Casper.field (busExpandMixedWidths lanes) v.bits q⟩ := by
  have hl : (busExpandMixedLane lanes q).Valid := by
    apply hv
    simp [busExpandMixedLane,List.getElem?_eq_getElem hq]
  have hle := bmxOffset_width_le lanes q hq
  have hneg : -(busExpandMixedOffset lanes q : ℤ) ≤ 0 := by omega
  have hlo : 0 ≤ ((busExpandMixedWidths lanes).sum : ℤ) + -(busExpandMixedOffset lanes q : ℤ) -
      ((busExpandMixedLane lanes q).width : ℤ) := by omega
  have hnat : (((busExpandMixedWidths lanes).sum : ℤ) + -(busExpandMixedOffset lanes q : ℤ) -
      ((busExpandMixedLane lanes q).width : ℤ)).toNat =
        (busExpandMixedWidths lanes).sum - busExpandMixedOffset lanes q - (busExpandMixedLane lanes q).width := by omega
  have hb : (¬ decide ((busExpandMixedLane lanes q).kind = .boolean) ∨
      (busExpandMixedLane lanes q).width = 1) := by
    by_cases hkind : (busExpandMixedLane lanes q).kind = .boolean
    · exact Or.inr (hl.2.2 hkind).1
    · simp [hkind]
  simp only [Prim.evalComb,hw]
  rw [ite_eq_left ⟨hneg,hlo,hb⟩,hnat,← Casper.sliceMSB_eq_field]
  simp [Casper.sliceMSB,busExpandMixedOffset,busExpandMixedWidths,busExpandMixedLane,
    List.getElem?_eq_getElem hq]

/-- A retained division's actual primitive chain yields its declared type and
MSB-first field on any present width-correct input, even if raw bits overflow. -/
theorem busExpandMixedCycle_value (lanes : List BusExpandMixedLane) (q : ℕ) (hq : q < lanes.length)
    (hk : (busExpandMixedLane lanes q).kind.kept = true) (hv : ∀ l ∈ lanes, l.Valid)
    (v : TV) (hw : v.ty.w = (busExpandMixedWidths lanes).sum) :
    busExpandMixedCycle lanes q (some v) =
      some ⟨(busExpandMixedLane lanes q).ty, Casper.field (busExpandMixedWidths lanes) v.bits q⟩ := by
  unfold busExpandMixedCycle
  simp only [hk,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  change ((Prim.sliceU (busExpandMixedLane lanes q).width (-(busExpandMixedOffset lanes q : ℤ))
    ((busExpandMixedLane lanes q).kind = .boolean)).evalComb [v]).bind (fun z =>
      if (busExpandMixedLane lanes q).kind = .boolean then some z else
        (Prim.reinterpret (if (busExpandMixedLane lanes q).kind = .signed then .signed else .unsigned)
          (busExpandMixedLane lanes q).bp).evalComb [z]) = _
  rw [bmxSlice_comb lanes q hq hv v hw]
  cases hkind : (busExpandMixedLane lanes q).kind <;>
    simp [BusExpandMixedLane.ty,Prim.sliceTy,Prim.evalComb,BusExpandMixedKind.kept,hkind] at hk ⊢

/-- Every retained division appears at the source's compact 1-based physical
port, selecting its original MSB-first field with its arithmetic or Boolean type. -/
theorem busExpandMixed_sem_value (lanes : List BusExpandMixedLane)
    (hv : ∀ l ∈ lanes, l.Valid) (q : ℕ) (hq : q < lanes.length)
    (hk : (busExpandMixedLane lanes q).kind.kept = true)
    (fuel T t : ℕ) (ht : t ≤ T) (ins : Array (Array (Option TV))) (v : TV)
    (hw : v.ty.w = (busExpandMixedWidths lanes).sum)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ((Netlist.sem fuel (busExpand (busExpandMixedParams lanes)) ins T)[busExpandMixedPort lanes q-1]?.bind (·[t]?)).getD none =
        some ⟨(busExpandMixedLane lanes q).ty, Casper.field (busExpandMixedWidths lanes) v.bits q⟩ := by
  rw [busExpandMixed_sem lanes hv ⟨q,hq,hk⟩ fuel T ins]
  have hqrank := bmxRetainedRank lanes q hq hk
  change (((busExpandMixedRetained lanes).toArray.map fun i =>
    (List.range (T+1)).toArray.map fun t =>
      busExpandMixedCycle lanes i ((ins[0]?.bind (·[t]?)).getD none))[busExpandMixedPort lanes q-1]?.bind (·[t]?)).getD none = _
  simp [List.getElem?_toArray,hqrank,show t < T+1 by omega,hx,
    busExpandMixedCycle_value lanes q hq hk hv v hw]

end Casper.Blocks
