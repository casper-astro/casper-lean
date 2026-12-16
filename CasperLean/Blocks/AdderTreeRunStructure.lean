/- Source-order structure for the actual staged adder_tree runner. -/
import CasperLean.Blocks.AdderTreeStructure
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Each source of an actual stage wire is one of that stage's preceding
operands. The source access is in bounds on both paired and odd-tail paths. -/
theorem adderStageWires_source (prev : List AddV) (cnt q : ℕ) (w : Wire AddV)
    (hq : q < adderStageCount prev.length)
    (hw : w ∈ adderStageWires prev cnt q) :
    ∃ i < prev.length, w.src = prev[i]! := by
  by_cases ha : q < prev.length / 2
  · have h0 : 2 * q < prev.length := adderStage_source_bound _ _ hq
    have h1 : 2 * q + 1 < prev.length := adderStage_second_source_bound _ _ ha
    simp [adderStageWires, ha] at hw
    rcases hw with rfl | rfl
    · exact ⟨2 * q, h0, by simp [getElem!_pos prev (2 * q) h0, List.getElem?_eq_getElem h0]⟩
    · exact ⟨2 * q + 1, h1, by simp [getElem!_pos prev (2 * q + 1) h1,
        List.getElem?_eq_getElem h1]⟩
  · have h0 : 2 * q < prev.length := adderStage_source_bound _ _ hq
    simp [adderStageWires, ha] at hw
    subst w
    exact ⟨2 * q, h0, by simp [getElem!_pos prev (2 * q) h0, List.getElem?_eq_getElem h0]⟩

/-- The newly allocated arithmetic and delay IDs have no duplicates within
one source stage, regardless of the first-stage implementation choice. -/
theorem adderStage_blocks_nodup (lat : ℕ) (beh : Bool) (hw : String)
    (prev : List AddV) (cnt : ℕ) :
    ((adderStage lat beh hw prev cnt).1.map Prod.fst).Nodup := by
  simp only [adderStage_eq, List.map_map, Function.comp_def]
  exact List.Nodup.map (adderStageId_injective prev cnt) List.nodup_range

/-- Every newly emitted stage wire reads an ID from `prev` and targets an
ID with rank above the old allocation counter. -/
theorem adderStage_wires_source_rank (lat : ℕ) (beh : Bool) (hw : String)
    (prev : List AddV) (cnt : ℕ)
    (hprev : ∀ b ∈ prev, adderTreeRank b ≤ cnt)
    (w : Wire AddV) (hw' : w ∈ (adderStage lat beh hw prev cnt).2.1) :
    adderTreeRank w.src ≤ cnt ∧ cnt < adderTreeRank w.dst := by
  simp only [adderStage_eq, List.mem_flatMap, List.mem_range] at hw'
  obtain ⟨q, hq, hqw⟩ := hw'
  obtain ⟨i, hi, hsrc⟩ := adderStageWires_source prev cnt q w hq hqw
  have hmem : prev[i]! ∈ prev := by
    rw [getElem!_pos prev i hi]
    exact List.getElem_mem hi
  have hdst := adderStageWires_destination prev cnt q w hqw
  rw [hsrc, hdst, adderStageId_rank]
  exact ⟨hprev _ hmem, by omega⟩

/-- The source-order facts carried through the actual graph-building loop. -/
structure AdderTreeRunInvariant (s : AdderTreeState) : Prop where
  basic : AdderTreeInvariant s
  ids_nodup : (s.1.map Prod.fst).Nodup
  prev_mem : ∀ b ∈ s.2.2.1, b ∈ s.1.map Prod.fst
  prev_ne_dout : ∀ b ∈ s.2.2.1, b ≠ .dout
  wire_src_mem : ∀ w ∈ s.2.1, w.src ∈ s.1.map Prod.fst
  wire_dst_mem : ∀ w ∈ s.2.1, w.dst ∈ s.1.map Prod.fst
  wire_src_ne_dout : ∀ w ∈ s.2.1, w.src ≠ .dout
  wire_order : ∀ w ∈ s.2.1,
    (s.1.map Prod.fst).idxOf w.src < (s.1.map Prod.fst).idxOf w.dst

private theorem adderTreeInitial_ids_nodup (N L : ℕ) :
    ((adderTreeInitial N L).1.map Prod.fst).Nodup := by
  have hd : ((List.range N).map (fun i => AddV.din (i+1))).Nodup :=
    List.Nodup.map (by intro i j h; injection h with hij; omega) List.nodup_range
  simpa [adderTreeInitial, List.nodup_append, Function.comp_def] using hd

/-- The actual initial list has its two sync edges in source order. -/
theorem adderTreeInitial_run_invariant (N L : ℕ) :
    AdderTreeRunInvariant (adderTreeInitial N L) := by
  refine ⟨adderTreeInitial_invariant N L, adderTreeInitial_ids_nodup N L,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    simp [adderTreeInitial] at hb ⊢
    exact Or.inr (Or.inr (Or.inr (Or.inl hb)))
  · intro b hb
    simp [adderTreeInitial] at hb
    rcases hb with ⟨i, hi, rfl⟩
    simp
  · intro w hw
    simp [adderTreeInitial] at hw
    rcases hw with rfl | rfl <;> simp [adderTreeInitial]
  · intro w hw
    simp [adderTreeInitial] at hw
    rcases hw with rfl | rfl <;> simp [adderTreeInitial]
  · intro w hw
    simp [adderTreeInitial] at hw
    rcases hw with rfl | rfl <;> decide
  · intro w hw
    simp [adderTreeInitial] at hw
    rcases hw with rfl | rfl <;> simp [adderTreeInitial]

/-- Appending the actual arithmetic stage preserves unique source IDs and
the forward dependency order of every non-output wire. -/
theorem adderTreeAdvance_run_invariant (lat : ℕ) (first beh : Bool) (hw : String)
    (s : AdderTreeState) (hs : AdderTreeRunInvariant s) :
    AdderTreeRunInvariant (adderTreeAdvance lat first beh hw s) := by
  let flag := if s.2.2.2.2+1 = 1 then first else beh
  let r := adderStage lat flag hw s.2.2.1 s.2.2.2.1
  let old := s.1.map Prod.fst
  let fresh := r.1.map Prod.fst
  have hnew_rank (b : AddV) (hb : b ∈ fresh) :
      s.2.2.2.1 < adderTreeRank b := by
    simp only [fresh, r, adderStage_eq, List.map_map, Function.comp_def,
      List.mem_map, List.mem_range] at hb
    obtain ⟨q, hq, rfl⟩ := hb
    simp [adderStageId_rank]
  have hnew_not_old (b : AddV) (hb : b ∈ fresh) : b ∉ old := by
    intro hold
    obtain ⟨v, hv, he⟩ := List.mem_map.mp hold
    have hr := hnew_rank b hb
    have ho := hs.basic.block_bound v hv
    simpa [old] using (show False by rw [← he] at hr; omega)
  have hnewsrc (w : Wire AddV) (hw' : w ∈ r.2.1) : w.src ∈ old := by
    simp only [r, adderStage_eq, List.mem_flatMap, List.mem_range] at hw'
    obtain ⟨q, hq, hqw⟩ := hw'
    obtain ⟨i, hi, he⟩ := adderStageWires_source s.2.2.1 s.2.2.2.1 q w hq hqw
    rw [he]
    exact hs.prev_mem _ (by rw [getElem!_pos s.2.2.1 i hi]; exact List.getElem_mem hi)
  have hnewdst (w : Wire AddV) (hw' : w ∈ r.2.1) : w.dst ∈ fresh := by
    simp only [r, adderStage_eq, List.mem_flatMap, List.mem_range] at hw'
    obtain ⟨q, hq, hqw⟩ := hw'
    rw [adderStageWires_destination _ _ _ _ hqw]
    simp only [fresh, r, adderStage_eq, List.map_map, Function.comp_def,
      List.mem_map, List.mem_range]
    exact ⟨q, hq, rfl⟩
  have hnew_ne_dout (w : Wire AddV) (hw' : w ∈ r.2.1) : w.src ≠ .dout := by
    intro he
    simp only [r, adderStage_eq, List.mem_flatMap, List.mem_range] at hw'
    obtain ⟨q, hq, hqw⟩ := hw'
    obtain ⟨i, hi, hsrc⟩ := adderStageWires_source s.2.2.1 s.2.2.2.1 q w hq hqw
    exact hs.prev_ne_dout _
      (by rw [getElem!_pos s.2.2.1 i hi]; exact List.getElem_mem hi) (hsrc ▸ he)
  change AdderTreeRunInvariant
    (s.1 ++ r.1, s.2.1 ++ r.2.1, r.2.2.1, r.2.2.2, s.2.2.2.2+1)
  refine ⟨adderTreeAdvance_invariant lat first beh hw s hs.basic,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [List.map_append, old, fresh, List.nodup_append] using
      (show old.Nodup ∧ fresh.Nodup ∧ ∀ a ∈ old, ∀ b ∈ fresh, a ≠ b from
        ⟨hs.ids_nodup, adderStage_blocks_nodup lat flag hw s.2.2.1 s.2.2.2.1,
          by intro a ha b hb he; exact hnew_not_old b hb (he ▸ ha)⟩)
  · intro b hb
    simp only [r, adderStage_eq, List.mem_map, List.mem_range] at hb
    obtain ⟨q, hq, rfl⟩ := hb
    simp only [List.map_append, r, adderStage_eq, List.map_map, Function.comp_def,
      List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨q, hq, rfl⟩
  · intro b hb
    simp only [r, adderStage_eq, List.mem_map, List.mem_range] at hb
    obtain ⟨q, hq, rfl⟩ := hb
    intro he
    have hr := adderStageId_rank s.2.2.1 s.2.2.2.1 q
    rw [he] at hr
    simp [adderTreeRank] at hr
  · intro w hw'
    simp only [List.map_append]
    rcases List.mem_append.mp hw' with hw' | hw'
    · exact List.mem_append_left _ (hs.wire_src_mem w hw')
    · exact List.mem_append_left _ (hnewsrc w hw')
  · intro w hw'
    simp only [List.map_append]
    rcases List.mem_append.mp hw' with hw' | hw'
    · exact List.mem_append_left _ (hs.wire_dst_mem w hw')
    · exact List.mem_append_right _ (hnewdst w hw')
  · intro w hw'
    rcases List.mem_append.mp hw' with hw' | hw'
    · exact hs.wire_src_ne_dout w hw'
    · exact hnew_ne_dout w hw'
  · intro w hw'
    simp only [List.map_append]
    rcases List.mem_append.mp hw' with hw' | hw'
    · rw [List.idxOf_append, List.idxOf_append]
      simp [hs.wire_src_mem w hw', hs.wire_dst_mem w hw']
      exact hs.wire_order w hw'
    · rw [List.idxOf_append, List.idxOf_append]
      rw [ite_eq_left (hnewsrc w hw'),
        ite_eq_right (hnew_not_old w.dst (hnewdst w hw'))]
      have hi := List.idxOf_lt_length_of_mem (hnewsrc w hw')
      dsimp only [old] at hi
      omega

/-- The exact terminating source loop retains the dependency-order facts. -/
theorem adderTreeLoop_run_invariant (lat : ℕ) (first beh : Bool) (hw : String)
    (s : AdderTreeState) (hs : AdderTreeRunInvariant s) :
    AdderTreeRunInvariant (adderTreeLoop lat first beh hw s) := by
  rw [adderTreeLoop]
  split_ifs with h
  · exact adderTreeLoop_run_invariant lat first beh hw
      (adderTreeAdvance lat first beh hw s)
      (adderTreeAdvance_run_invariant lat first beh hw s hs)
  · exact hs
termination_by s.2.2.1.length
decreasing_by
  rw [adderTreeAdvance_length]
  exact adderStageCount_lt _ h

private theorem adderTreeAdvance_prev_rank_pos (lat : ℕ) (first beh : Bool)
    (hw : String) (s : AdderTreeState) (b : AddV)
    (hb : b ∈ (adderTreeAdvance lat first beh hw s).2.2.1) :
    0 < adderTreeRank b := by
  simp only [adderTreeAdvance, adderStage_eq, List.mem_map, List.mem_range] at hb
  obtain ⟨q, hq, rfl⟩ := hb
  simp [adderStageId_rank]

private theorem adderTreeLoop_prev_rank_pos (lat : ℕ) (first beh : Bool)
    (hw : String) (s : AdderTreeState)
    (hs : ∀ b ∈ s.2.2.1, 0 < adderTreeRank b) :
    ∀ b ∈ (adderTreeLoop lat first beh hw s).2.2.1, 0 < adderTreeRank b := by
  rw [adderTreeLoop]
  split_ifs with h
  · exact adderTreeLoop_prev_rank_pos lat first beh hw
      (adderTreeAdvance lat first beh hw s)
      (adderTreeAdvance_prev_rank_pos lat first beh hw s)
  · exact hs
termination_by s.2.2.1.length
decreasing_by
  rw [adderTreeAdvance_length]
  exact adderStageCount_lt _ h

private def adderTreeFinalState (N L : ℕ) (first : Bool) (impl : String) :
    AdderTreeState :=
  adderTreeLoop L (if impl = "on" then true else first) (impl = "Behavioral")
    (if impl = "Behavioral" then "Fabric" else impl) (adderTreeInitial N L)

private theorem adderTreeFinalState_inv (N L : ℕ) (first : Bool) (impl : String) :
    AdderTreeRunInvariant (adderTreeFinalState N L first impl) :=
  adderTreeLoop_run_invariant _ _ _ _ _ (adderTreeInitial_run_invariant N L)

private theorem adderTreeFinalState_one (N L : ℕ) (first : Bool) (impl : String)
    (hN : 0 < N) : (adderTreeFinalState N L first impl).2.2.1.length = 1 := by
  apply adderTreeLoop_output_length
  simpa [adderTreeInitial] using hN

private theorem adderTreeFinalState_prev_rank_pos (N L : ℕ) (first : Bool)
    (impl : String) (hN : 1 < N) :
    ∀ b ∈ (adderTreeFinalState N L first impl).2.2.1,
      0 < adderTreeRank b := by
  unfold adderTreeFinalState
  rw [adderTreeLoop]
  have h : 1 < (adderTreeInitial N L).2.2.1.length := by simpa [adderTreeInitial] using hN
  simp only [h, ↓reduceDIte]
  exact adderTreeLoop_prev_rank_pos _ _ _ _ _
    (adderTreeAdvance_prev_rank_pos _ _ _ _ _)

/-- Every actual wire source, including the late connection to the early
`dout` block, names a block in the exact drawing. -/
theorem adderTreeDrawing_wire_source_mem (N L : ℕ) (first : Bool) (impl : String)
    (hN : 0 < N) (w : Wire AddV) (hw : w ∈ (adderTreeDrawing N L first impl).wires) :
    w.src ∈ (adderTreeDrawing N L first impl).blocks.map Prod.fst := by
  let s := adderTreeFinalState N L first impl
  have hs := adderTreeFinalState_inv N L first impl
  have hone := adderTreeFinalState_one N L first impl hN
  change s.2.2.1.length = 1 at hone
  change w ∈ s.2.1 ++ [⟨s.2.2.1[0]!,1,.dout,1⟩] at hw
  change w.src ∈ s.1.map Prod.fst
  rcases List.mem_append.mp hw with hw | hw
  · exact hs.wire_src_mem w hw
  · simp only [List.mem_singleton] at hw
    subst w
    have h0 : 0 < s.2.2.1.length := by omega
    apply hs.prev_mem
    rw [getElem!_pos s.2.2.1 0 h0]
    exact List.getElem_mem h0

/-- No generated wire reads the output port, even though its block appears
before the arithmetic stages in source order. -/
theorem adderTreeDrawing_wire_source_ne_dout (N L : ℕ) (first : Bool) (impl : String)
    (hN : 0 < N) (w : Wire AddV) (hw : w ∈ (adderTreeDrawing N L first impl).wires) :
    w.src ≠ .dout := by
  let s := adderTreeFinalState N L first impl
  have hs := adderTreeFinalState_inv N L first impl
  have hone := adderTreeFinalState_one N L first impl hN
  change s.2.2.1.length = 1 at hone
  change w ∈ s.2.1 ++ [⟨s.2.2.1[0]!,1,.dout,1⟩] at hw
  rcases List.mem_append.mp hw with hw | hw
  · exact hs.wire_src_ne_dout w hw
  · simp only [List.mem_singleton] at hw
    subst w
    have h0 : 0 < s.2.2.1.length := by omega
    apply hs.prev_ne_dout
    rw [getElem!_pos s.2.2.1 0 h0]
    exact List.getElem_mem h0

/-- The exact drawing has unique node identities; source stages never
reallocate a prior ID. -/
theorem adderTreeDrawing_ids_nodup (N L : ℕ) (first : Bool) (impl : String) :
    ((adderTreeDrawing N L first impl).blocks.map Prod.fst).Nodup :=
  (adderTreeFinalState_inv N L first impl).ids_nodup

/-- The source generator places `dout` immediately after the N data inputs,
before every arithmetic stage. -/
theorem adderTreeDrawing_dout_index (N L : ℕ) (first : Bool) (impl : String) :
    ((adderTreeDrawing N L first impl).blocks.map Prod.fst).idxOf .dout = N+3 := by
  have hinit : ((adderTreeInitial N L).1.map Prod.fst).idxOf .dout = N+3 := by
    have hn : AddV.dout ∉ (List.range N).map (fun i => AddV.din (i+1)) := by simp
    simp [adderTreeInitial, List.idxOf_append, Function.comp_def, hn]
  obtain ⟨extra, he⟩ := adderTreeLoop_blocks L
    (if impl = "on" then true else first) (impl = "Behavioral")
    (if impl = "Behavioral" then "Fabric" else impl) (adderTreeInitial N L)
  change (adderTreeFinalState N L first impl).1 = (adderTreeInitial N L).1 ++ extra at he
  change ((adderTreeFinalState N L first impl).1.map Prod.fst).idxOf .dout = N+3
  rw [he, List.map_append, List.idxOf_append]
  rw [ite_eq_left (by simp [adderTreeInitial])]
  exact hinit

/-- All generated edges except the deliberately late `dout` connection
point from an earlier block to a later block in the actual source list. -/
theorem adderTreeDrawing_wire_order (N L : ℕ) (first : Bool) (impl : String)
    (w : Wire AddV) (hw : w ∈ (adderTreeDrawing N L first impl).wires)
    (hd : w.dst ≠ .dout) :
    ((adderTreeDrawing N L first impl).blocks.map Prod.fst).idxOf w.src <
      ((adderTreeDrawing N L first impl).blocks.map Prod.fst).idxOf w.dst := by
  let s := adderTreeFinalState N L first impl
  have hs := adderTreeFinalState_inv N L first impl
  change w ∈ s.2.1 ++ [⟨s.2.2.1[0]!,1,.dout,1⟩] at hw
  rcases List.mem_append.mp hw with hw | hw
  · exact hs.wire_order w hw
  · simp only [List.mem_singleton] at hw
    subst w
    exact False.elim (hd rfl)

private theorem adderTreeInitial_id_rank_zero (N L : ℕ) (b : AddV)
    (hb : b ∈ (adderTreeInitial N L).1.map Prod.fst) :
    adderTreeRank b = 0 := by
  simp [adderTreeInitial, List.mem_map] at hb
  rcases hb with rfl | rfl | rfl | ⟨i, hi, rfl⟩ | rfl <;>
    simp [adderTreeRank]

/-- Once N>1, the final arithmetic source is allocated after the early
`dout` block, requiring the source-preserving second scheduler scan. -/
private theorem adderTreeDrawing_final_source_after (N L : ℕ) (first : Bool) (impl : String)
    (hN : 1 < N) :
    N+3 < ((adderTreeDrawing N L first impl).blocks.map Prod.fst).idxOf
      ((adderTreeFinalState N L first impl).2.2.1[0]!) := by
  let s := adderTreeFinalState N L first impl
  have hone := adderTreeFinalState_one N L first impl (by omega)
  change s.2.2.1.length = 1 at hone
  have h0 : 0 < s.2.2.1.length := by omega
  have hmem : s.2.2.1[0]! ∈ s.2.2.1 := by
    rw [getElem!_pos s.2.2.1 0 h0]
    exact List.getElem_mem h0
  have hr := adderTreeFinalState_prev_rank_pos N L first impl hN _ hmem
  have hnot : s.2.2.1[0]! ∉ (adderTreeInitial N L).1.map Prod.fst := by
    intro hm
    have hz := adderTreeInitial_id_rank_zero N L _ hm
    omega
  obtain ⟨extra, he⟩ := adderTreeLoop_blocks L
    (if impl = "on" then true else first) (impl = "Behavioral")
    (if impl = "Behavioral" then "Fabric" else impl) (adderTreeInitial N L)
  change s.1 = (adderTreeInitial N L).1 ++ extra at he
  change N+3 < (s.1.map Prod.fst).idxOf s.2.2.1[0]!
  rw [he, List.map_append, List.idxOf_append,
    ite_eq_right hnot]
  have hlen : ((adderTreeInitial N L).1.map Prod.fst).length = N+4 := by
    simp [adderTreeInitial]
  omega

theorem adderTreeDrawing_dout_source_after (N L : ℕ) (first : Bool) (impl : String)
    (hN : 1 < N) (w : Wire AddV)
    (hw : w ∈ (adderTreeDrawing N L first impl).wires) (hd : w.dst = .dout) :
    N+3 < ((adderTreeDrawing N L first impl).blocks.map Prod.fst).idxOf w.src := by
  let s := adderTreeFinalState N L first impl
  have hs := adderTreeFinalState_inv N L first impl
  change w ∈ s.2.1 ++ [⟨s.2.2.1[0]!,1,.dout,1⟩] at hw
  rcases List.mem_append.mp hw with hw | hw
  · exact False.elim (hs.basic.no_dout_wire w hw hd)
  · simp only [List.mem_singleton] at hw
    subst w
    exact adderTreeDrawing_final_source_after N L first impl hN

private def adderTreeInPort? (v : AddV × Prim) : Option ℕ :=
  match v.2 with | .inport m => some m | _ => none

private def adderTreeOutPort? (v : AddV × Prim) : Option ℕ :=
  match v.2 with | .outport m => some m | _ => none

private theorem adderStage_ports_empty (lat : ℕ) (beh : Bool) (hw : String)
    (prev : List AddV) (cnt : ℕ) :
    ((adderStage lat beh hw prev cnt).1.filterMap adderTreeInPort? = []) ∧
    ((adderStage lat beh hw prev cnt).1.filterMap adderTreeOutPort? = []) := by
  simp [adderStage_eq, adderTreeInPort?, adderTreeOutPort?,
    List.filterMap_map, adderStageBlock]
  constructor <;> intro a ha <;> split_ifs <;> rfl

private theorem adderTreeAdvance_ports (lat : ℕ) (first beh : Bool) (hw : String)
    (s : AdderTreeState) :
    (adderTreeAdvance lat first beh hw s).1.filterMap adderTreeInPort? =
      s.1.filterMap adderTreeInPort? ∧
    (adderTreeAdvance lat first beh hw s).1.filterMap adderTreeOutPort? =
      s.1.filterMap adderTreeOutPort? := by
  simp [adderTreeAdvance, List.filterMap_append, adderStage_ports_empty]

private theorem adderTreeLoop_ports (lat : ℕ) (first beh : Bool) (hw : String)
    (s : AdderTreeState) :
    (adderTreeLoop lat first beh hw s).1.filterMap adderTreeInPort? =
      s.1.filterMap adderTreeInPort? ∧
    (adderTreeLoop lat first beh hw s).1.filterMap adderTreeOutPort? =
      s.1.filterMap adderTreeOutPort? := by
  rw [adderTreeLoop]
  split_ifs with h
  · obtain ⟨hi, ho⟩ := adderTreeLoop_ports lat first beh hw
      (adderTreeAdvance lat first beh hw s)
    obtain ⟨hai, hao⟩ := adderTreeAdvance_ports lat first beh hw s
    exact ⟨hi.trans hai, ho.trans hao⟩
  · exact ⟨rfl, rfl⟩
termination_by s.2.2.1.length
decreasing_by
  rw [adderTreeAdvance_length]
  exact adderStageCount_lt _ h

/-- The unchanged initial port list is the exact source-order input list. -/
theorem adderTreeDrawing_input_ports (N L : ℕ) (first : Bool) (impl : String) :
    (adderTreeDrawing N L first impl).blocks.filterMap adderTreeInPort? =
      1 :: (List.range N).map (fun i => i+2) := by
  change (adderTreeFinalState N L first impl).1.filterMap adderTreeInPort? = _
  unfold adderTreeFinalState
  rw [(adderTreeLoop_ports L (if impl = "on" then true else first)
    (impl = "Behavioral") (if impl = "Behavioral" then "Fabric" else impl)
    (adderTreeInitial N L)).1]
  simp only [adderTreeInitial, List.filterMap_append]
  simp [adderTreeInPort?, List.filterMap_map, List.filterMap_cons, Function.comp_def]

/-- Only the two initial output blocks are physical outports. -/
theorem adderTreeDrawing_output_ports (N L : ℕ) (first : Bool) (impl : String) :
    (adderTreeDrawing N L first impl).blocks.filterMap adderTreeOutPort? = [1,2] := by
  change (adderTreeFinalState N L first impl).1.filterMap adderTreeOutPort? = _
  unfold adderTreeFinalState
  rw [(adderTreeLoop_ports L (if impl = "on" then true else first)
    (impl = "Behavioral") (if impl = "Behavioral" then "Fabric" else impl)
    (adderTreeInitial N L)).2]
  simp only [adderTreeInitial, List.filterMap_append]
  simp [adderTreeOutPort?, List.filterMap_map, List.filterMap_cons, Function.comp_def]

private theorem adderTreeInputPort_fold (N : ℕ) :
    ((List.range N).map (fun i => i+2)).foldl max 1 = N+1 := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append]
    simp [ih]

/-- Exact physical input extent used by `Netlist.out` for the original
generated adder tree, including its sync input. -/
theorem adderTreeDrawing_input_max (N L : ℕ) (first : Bool) (impl : String) :
    ((adderTreeDrawing N L first impl).blocks.filterMap
      (fun x => match x.2 with | .inport m => some m | _ => none)).foldl max 0 =
      N+1 := by
  change ((adderTreeDrawing N L first impl).blocks.filterMap adderTreeInPort?).foldl max 0 = _
  rw [adderTreeDrawing_input_ports]
  simpa [List.foldl_cons] using adderTreeInputPort_fold N

end Casper.Blocks
