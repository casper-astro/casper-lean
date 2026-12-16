/- Structural invariants of the actual staged adder tree. -/
import CasperLean.Blocks.AdderTreeLoopProofs
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks
open Casper.HW

/-- Numbered arithmetic vertices are allocated monotonically; ports have rank zero. -/
def adderTreeRank : AddV → ℕ
  | .addr k | .dly k => k
  | _ => 0

@[simp] theorem adderStageId_rank (prev : List AddV) (cnt q : ℕ) :
    adderTreeRank (adderStageId prev cnt q) = cnt+q+1 := by
  simp only [adderStageId]
  split <;> rfl

theorem adderStageId_injective (prev : List AddV) (cnt : ℕ) :
    Function.Injective (adderStageId prev cnt) := by
  intro q r h
  have := congrArg adderTreeRank h
  simp only [adderStageId_rank] at this
  omega

@[simp] theorem adderStageBlock_id (lat : ℕ) (beh : Bool) (hw : String)
    (prev : List AddV) (cnt q : ℕ) :
    (adderStageBlock lat beh hw prev cnt q).1 = adderStageId prev cnt q := rfl

/-- A stage never reads beyond its input list, including its odd final operand. -/
theorem adderStage_source_bound (n q : ℕ) (hq : q < adderStageCount n) : 2*q < n := by
  simp only [adderStageCount] at hq
  omega

theorem adderStage_second_source_bound (n q : ℕ) (hq : q < n/2) : 2*q+1 < n := by omega

/-- The non-adder branch is exactly the final unpaired operand. -/
theorem adderStage_odd (n q : ℕ) (hq : q < adderStageCount n) (ha : ¬ q < n/2) :
    q = n/2 ∧ n%2 = 1 ∧ 2*q = n-1 := by
  simp only [adderStageCount] at hq
  omega

theorem adderStageWires_destination (prev : List AddV) (cnt q : ℕ) (w : Wire AddV)
    (hw : w ∈ adderStageWires prev cnt q) : w.dst = adderStageId prev cnt q := by
  unfold adderStageWires at hw
  split at hw <;> rename_i h
  · simp at hw
    rcases hw with rfl | rfl <;> simp [adderStageId,h]
  · simp only [List.mem_singleton] at hw
    subst w
    simp [adderStageId,h]

/-- Every primitive input drawn in this stage has its actual stage wire. -/
theorem adderStageWires_driven (lat : ℕ) (beh : Bool) (hw : String)
    (prev : List AddV) (cnt q j : ℕ)
    (hj : j < (adderStageBlock lat beh hw prev cnt q).2.arity) :
    ∃ w ∈ adderStageWires prev cnt q,
      w.dst = adderStageId prev cnt q ∧ w.dp = j+1 := by
  by_cases ha : q < prev.length/2
  · have hj' : j = 0 ∨ j = 1 := by
      simp [adderStageBlock,ha,Prim.arity] at hj
      omega
    rcases hj' with rfl | rfl
    · exact ⟨⟨prev[2*q]!,1,.addr (cnt+q+1),1⟩,
        by simp [adderStageWires,ha],by simp [adderStageId,ha]⟩
    · exact ⟨⟨prev[2*q+1]!,1,.addr (cnt+q+1),2⟩,
        by simp [adderStageWires,ha],by simp [adderStageId,ha]⟩
  · have hj' : j = 0 := by simpa [adderStageBlock,ha,Prim.arity] using hj
    subst j
    exact ⟨⟨prev[2*q]!,1,.dly (cnt+q+1),1⟩,
      by simp [adderStageWires,ha],by simp [adderStageId,ha]⟩

/-- Every input operand, including an odd tail, is consumed by an actual stage wire. -/
theorem adderStage_consumes (prev : List AddV) (cnt i : ℕ) (hi : i < prev.length) :
    ∃ q < adderStageCount prev.length, ∃ w ∈ adderStageWires prev cnt q, w.src = prev[i] := by
  have hq : i/2 < adderStageCount prev.length := by simp [adderStageCount]; omega
  refine ⟨i/2,hq,?_⟩
  by_cases he : i%2 = 0
  · have heq : 2*(i/2) = i := by omega
    by_cases ha : i/2 < prev.length/2
    · refine ⟨⟨prev[i],1,.addr (cnt+i/2+1),1⟩,?_,rfl⟩
      simp [adderStageWires,ha,heq,getElem!_pos prev i hi]
    · refine ⟨⟨prev[i],1,.dly (cnt+i/2+1),1⟩,?_,rfl⟩
      simp [adderStageWires,ha,heq,getElem!_pos prev i hi]
  · have heq : 2*(i/2)+1 = i := by omega
    have ha : i/2 < prev.length/2 := by omega
    refine ⟨⟨prev[i],1,.addr (cnt+i/2+1),2⟩,?_,rfl⟩
    simp [adderStageWires,ha,heq,getElem!_pos prev i hi]


/-- Distinct input pins of a stage node have the unique generated source. -/
theorem adderStageWires_unique (prev : List AddV) (cnt q : ℕ) (a b : Wire AddV)
    (ha : a ∈ adderStageWires prev cnt q) (hb : b ∈ adderStageWires prev cnt q)
    (hd : a.dp = b.dp) : (a.src,a.sp) = (b.src,b.sp) := by
  by_cases h : q < prev.length/2
  · simp [adderStageWires,h] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
  · simp [adderStageWires,h] at ha hb
    subst a; subst b; rfl

/-- Invariants accumulated by the actual graph-building loop. The only pending
sink connection is `dout`; current operands may still need their next consumer. -/
structure AdderTreeInvariant (s : AdderTreeState) : Prop where
  block_bound : ∀ v ∈ s.1, adderTreeRank v.1 ≤ s.2.2.2.1
  wire_bound : ∀ w ∈ s.2.1, adderTreeRank w.dst ≤ s.2.2.2.1
  prim_unique : ∀ a ∈ s.1, ∀ b ∈ s.1, a.1 = b.1 → a.2 = b.2
  wire_unique : ∀ a ∈ s.2.1, ∀ b ∈ s.2.1, a.dst = b.dst → a.dp = b.dp →
    (a.src,a.sp) = (b.src,b.sp)
  driven : ∀ b p, (b,p) ∈ s.1 → b ≠ .dout → ∀ j < p.arity,
    ∃ w ∈ s.2.1, w.dst = b ∧ w.dp = j+1
  connected : ∀ b p, (b,p) ∈ s.1 →
    (∃ w ∈ s.2.1, w.src = b ∨ w.dst = b) ∨ b ∈ s.2.2.1 ∨ b = .dout
  dout_prim : ∀ p, (.dout,p) ∈ s.1 → p = .outport 2
  no_dout_wire : ∀ w ∈ s.2.1, w.dst ≠ .dout

private theorem atStage_mem_blocks (lat : ℕ) (beh : Bool) (hw : String) (prev : List AddV)
    (cnt : ℕ) (v : AddV × Prim) :
    v ∈ (adderStage lat beh hw prev cnt).1 ↔
      ∃ q < adderStageCount prev.length, v = adderStageBlock lat beh hw prev cnt q := by
  simp [adderStage_eq,List.mem_map,List.mem_range,eq_comm]

private theorem atStage_mem_wires (lat : ℕ) (beh : Bool) (hw : String) (prev : List AddV)
    (cnt : ℕ) (w : Wire AddV) :
    w ∈ (adderStage lat beh hw prev cnt).2.1 ↔
      ∃ q < adderStageCount prev.length, w ∈ adderStageWires prev cnt q := by
  simp [adderStage_eq,List.mem_flatMap,List.mem_range]

/-- Appending an actual stage preserves the drawing invariants, for any flags. -/
theorem adderTreeAdvance_invariant (lat : ℕ) (first beh : Bool) (hw : String)
    (s : AdderTreeState) (hs : AdderTreeInvariant s) :
    AdderTreeInvariant (adderTreeAdvance lat first beh hw s) := by
  let flag := if s.2.2.2.2+1 = 1 then first else beh
  let r := adderStage lat flag hw s.2.2.1 s.2.2.2.1
  have hcnt : r.2.2.2 = s.2.2.2.1 + adderStageCount s.2.2.1.length := by
    simp [r,adderStage_eq]
  have hnewb (v : AddV × Prim) (hv : v ∈ r.1) :
      s.2.2.2.1 < adderTreeRank v.1 ∧ adderTreeRank v.1 ≤ r.2.2.2 := by
    obtain ⟨q,hq,rfl⟩ := (atStage_mem_blocks lat flag hw s.2.2.1 s.2.2.2.1 v).mp hv
    simp only [adderStageBlock_id,adderStageId_rank,hcnt]
    omega
  have hneww (w : Wire AddV) (hw' : w ∈ r.2.1) :
      s.2.2.2.1 < adderTreeRank w.dst ∧ adderTreeRank w.dst ≤ r.2.2.2 := by
    obtain ⟨q,hq,hqmem⟩ := (atStage_mem_wires lat flag hw s.2.2.1 s.2.2.2.1 w).mp hw'
    rw [adderStageWires_destination _ _ _ _ hqmem,adderStageId_rank,hcnt]
    omega
  have hle : s.2.2.2.1 ≤ r.2.2.2 := by rw [hcnt]; omega
  change AdderTreeInvariant (s.1++r.1,s.2.1++r.2.1,r.2.2.1,r.2.2.2,s.2.2.2.2+1)
  constructor
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact (hs.block_bound v hv).trans hle
    · exact (hnewb v hv).2
  · intro w hw'
    rcases List.mem_append.mp hw' with hw' | hw'
    · exact (hs.wire_bound w hw').trans hle
    · exact (hneww w hw').2
  · intro a ha b hb he
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
    · exact hs.prim_unique a ha b hb he
    · have h₁ := hs.block_bound a ha; have h₂ := (hnewb b hb).1
      rw [he] at h₁; omega
    · have h₁ := (hnewb a ha).1; have h₂ := hs.block_bound b hb
      rw [he] at h₁; omega
    · obtain ⟨q,hq,rfl⟩ := (atStage_mem_blocks lat flag hw s.2.2.1 s.2.2.2.1 a).mp ha
      obtain ⟨k,hk,rfl⟩ := (atStage_mem_blocks lat flag hw s.2.2.1 s.2.2.2.1 b).mp hb
      have := adderStageId_injective s.2.2.1 s.2.2.2.1 he
      subst k; rfl
  · intro a ha b hb he hd
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
    · exact hs.wire_unique a ha b hb he hd
    · have h₁ := hs.wire_bound a ha; have h₂ := (hneww b hb).1
      rw [he] at h₁; omega
    · have h₁ := (hneww a ha).1; have h₂ := hs.wire_bound b hb
      rw [he] at h₁; omega
    · obtain ⟨q,hq,hqa⟩ := (atStage_mem_wires lat flag hw s.2.2.1 s.2.2.2.1 a).mp ha
      obtain ⟨k,hk,hkb⟩ := (atStage_mem_wires lat flag hw s.2.2.1 s.2.2.2.1 b).mp hb
      rw [adderStageWires_destination _ _ _ _ hqa,adderStageWires_destination _ _ _ _ hkb] at he
      have := adderStageId_injective s.2.2.1 s.2.2.2.1 he
      subst k
      exact adderStageWires_unique _ _ _ _ _ hqa hkb hd
  · intro b p hb hbd j hj
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨w,hw',hd,hp⟩ := hs.driven b p hb hbd j hj
      exact ⟨w,List.mem_append_left _ hw',hd,hp⟩
    · obtain ⟨q,hq,he⟩ := (atStage_mem_blocks lat flag hw s.2.2.1 s.2.2.2.1 (b,p)).mp hb
      have hj' : j < (adderStageBlock lat flag hw s.2.2.1 s.2.2.2.1 q).2.arity := by rw [← he]; exact hj
      obtain ⟨w,hw',hd,hp⟩ := adderStageWires_driven lat flag hw s.2.2.1 s.2.2.2.1 q j hj'
      refine ⟨w,List.mem_append_right _ ((atStage_mem_wires lat flag hw s.2.2.1 s.2.2.2.1 w).mpr ⟨q,hq,hw'⟩),?_,hp⟩
      simpa only [← adderStageBlock_id lat flag hw,← he] using hd
  · intro b p hb
    rcases List.mem_append.mp hb with hb | hb
    · rcases hs.connected b p hb with ⟨w,hw',hc⟩ | hp | hd
      · exact Or.inl ⟨w,List.mem_append_left _ hw',hc⟩
      · obtain ⟨i,hi,he⟩ := List.getElem_of_mem hp
        obtain ⟨q,hq,w,hw',hc⟩ := adderStage_consumes s.2.2.1 s.2.2.2.1 i hi
        exact Or.inl ⟨w,List.mem_append_right _ ((atStage_mem_wires lat flag hw s.2.2.1 s.2.2.2.1 w).mpr ⟨q,hq,hw'⟩),Or.inl (hc.trans he)⟩
      · exact Or.inr (Or.inr hd)
    · obtain ⟨q,hq,he⟩ := (atStage_mem_blocks lat flag hw s.2.2.1 s.2.2.2.1 (b,p)).mp hb
      have hj : 0 < (adderStageBlock lat flag hw s.2.2.1 s.2.2.2.1 q).2.arity := by
        simp only [adderStageBlock]; split <;> simp [Prim.arity]
      obtain ⟨w,hw',hd,_⟩ := adderStageWires_driven lat flag hw s.2.2.1 s.2.2.2.1 q 0 hj
      refine Or.inl ⟨w,List.mem_append_right _ ((atStage_mem_wires lat flag hw s.2.2.1 s.2.2.2.1 w).mpr ⟨q,hq,hw'⟩),Or.inr ?_⟩
      simpa only [← adderStageBlock_id lat flag hw,← he] using hd
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hs.dout_prim p hp
    · have h := (hnewb (.dout,p) hp).1
      simp [adderTreeRank] at h
  · intro w hw' hd
    rcases List.mem_append.mp hw' with hw' | hw'
    · exact hs.no_dout_wire w hw' hd
    · have h := (hneww w hw').1
      rw [hd] at h
      simp [adderTreeRank] at h


private theorem atInitial_mem (N L : ℕ) (v : AddV × Prim) :
    v ∈ (adderTreeInitial N L).1 ↔
      v = (.sync,.inport 1) ∨ v = (.syncDelay,.delay (ceilLog2 N*L) true) ∨
      v = (.syncOut,.outport 1) ∨
      (∃ i < N, v = (.din (i+1),.inport (i+2))) ∨ v = (.dout,.outport 2) := by
  simp [adderTreeInitial,List.mem_map,List.mem_range]
  aesop

/-- The graph before its first stage satisfies all pending-operand invariants. -/
theorem adderTreeInitial_invariant (N L : ℕ) : AdderTreeInvariant (adderTreeInitial N L) := by
  constructor
  · intro v hv
    rcases (atInitial_mem N L v).mp hv with rfl | rfl | rfl | ⟨i,_,rfl⟩ | rfl <;> simp [adderTreeRank,adderTreeInitial]
  · intro w hw
    simp [adderTreeInitial] at hw
    rcases hw with rfl | rfl <;> simp [adderTreeRank,adderTreeInitial]
  · intro a ha b hb he
    rcases (atInitial_mem N L a).mp ha with rfl | rfl | rfl | ⟨i,_,rfl⟩ | rfl <;>
      rcases (atInitial_mem N L b).mp hb with rfl | rfl | rfl | ⟨j,_,rfl⟩ | rfl <;> simp_all
  · intro a ha b hb he hd
    simp [adderTreeInitial] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
  · intro b p hb hbd j hj
    rcases (atInitial_mem N L (b,p)).mp hb with he | he | he | ⟨i,hi,he⟩ | he <;> cases he
    · simp [Prim.arity] at hj
    · have : j = 0 := by simpa [Prim.arity] using hj
      subst j
      exact ⟨⟨.sync,1,.syncDelay,1⟩,by simp [adderTreeInitial],rfl,rfl⟩
    · have : j = 0 := by simpa [Prim.arity] using hj
      subst j
      exact ⟨⟨.syncDelay,1,.syncOut,1⟩,by simp [adderTreeInitial],rfl,rfl⟩
    · simp [Prim.arity] at hj
    · exact False.elim (hbd rfl)
  · intro b p hb
    rcases (atInitial_mem N L (b,p)).mp hb with he | he | he | ⟨i,hi,he⟩ | he <;> cases he
    · exact Or.inl ⟨⟨.sync,1,.syncDelay,1⟩,by simp [adderTreeInitial],Or.inl rfl⟩
    · exact Or.inl ⟨⟨.sync,1,.syncDelay,1⟩,by simp [adderTreeInitial],Or.inr rfl⟩
    · exact Or.inl ⟨⟨.syncDelay,1,.syncOut,1⟩,by simp [adderTreeInitial],Or.inr rfl⟩
    · exact Or.inr (Or.inl (by simp [adderTreeInitial,List.mem_map,hi]))
    · exact Or.inr (Or.inr rfl)
  · intro p hp
    simpa [adderTreeInitial,List.mem_map] using hp
  · intro w hw
    simp [adderTreeInitial] at hw
    rcases hw with rfl | rfl <;> decide

/-- Every state of the exact terminating loop retains its graph invariants. -/
theorem adderTreeLoop_invariant (lat : ℕ) (first beh : Bool) (hw : String)
    (s : AdderTreeState) (hs : AdderTreeInvariant s) :
    AdderTreeInvariant (adderTreeLoop lat first beh hw s) := by
  rw [adderTreeLoop]
  split_ifs with h
  · exact adderTreeLoop_invariant lat first beh hw (adderTreeAdvance lat first beh hw s)
      (adderTreeAdvance_invariant lat first beh hw s hs)
  · exact hs
termination_by s.2.2.1.length
decreasing_by
  rw [adderTreeAdvance_length]
  exact adderStageCount_lt _ h

/-- Adding the final output wire has a unique driver at every drawn input pin. -/
theorem adderTree_final_wires_unique (s : AdderTreeState) (hs : AdderTreeInvariant s)
    (a b : Wire AddV)
    (ha : a ∈ s.2.1 ++ [⟨s.2.2.1[0]!,1,.dout,1⟩])
    (hb : b ∈ s.2.1 ++ [⟨s.2.2.1[0]!,1,.dout,1⟩])
    (he : a.dst = b.dst) (hd : a.dp = b.dp) : (a.src,a.sp) = (b.src,b.sp) := by
  simp only [List.mem_append,List.mem_singleton] at ha hb
  rcases ha with ha | rfl <;> rcases hb with hb | rfl
  · exact hs.wire_unique a ha b hb he hd
  · exact False.elim (hs.no_dout_wire a ha he)
  · exact False.elim (hs.no_dout_wire b hb he.symm)
  · rfl

/-- The entire arbitrary-size generated drawing survives the original cleanup. -/
theorem adderTreeDrawing_clean (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N) :
    (adderTreeDrawing N L first impl).clean = adderTreeDrawing N L first impl := by
  let s := adderTreeLoop L (if impl = "on" then true else first) (impl = "Behavioral")
    (if impl = "Behavioral" then "Fabric" else impl) (adderTreeInitial N L)
  have hs : AdderTreeInvariant s := adderTreeLoop_invariant _ _ _ _ _ (adderTreeInitial_invariant N L)
  have hlen : s.2.2.1.length = 1 := adderTreeLoop_output_length _ _ _ _ _ (by simp [adderTreeInitial,hN])
  have hd (w : Wire AddV) (hw : w ∈ (adderTreeDrawing N L first impl).wires) :
      (adderTreeDrawing N L first impl).driver w.dst w.dp = some (w.src,w.sp) := by
    apply Netlist.driver_of_unique _ _ _ _ _ hw
    intro v hv he hp
    exact adderTree_final_wires_unique s hs v w hv hw he hp
  apply Netlist.clean_eq_self
  · intro b p hb j hj
    change (b,p) ∈ s.1 at hb
    by_cases hbd : b = .dout
    · subst b
      have hp := hs.dout_prim p hb
      subst p
      have hj0 : j = 0 := by simpa [Prim.arity] using hj
      subst j
      rw [hd ⟨s.2.2.1[0]!,1,.dout,1⟩ (by simp [adderTreeDrawing,s])]
      rfl
    · obtain ⟨w,hw,he,hp⟩ := hs.driven b p hb hbd j hj
      have hm : w ∈ (adderTreeDrawing N L first impl).wires := List.mem_append_left _ hw
      have h := hd w hm
      rw [he,hp] at h
      rw [h]
      rfl
  · intro b p hb
    change (b,p) ∈ s.1 at hb
    rcases hs.connected b p hb with ⟨w,hw,hc⟩ | hb | hb
    · exact ⟨w,List.mem_append_left _ hw,hc⟩
    · obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp hlen
      have he : s.2.2.1[0]! = b := by rw [ha] at hb ⊢; simpa using (List.mem_singleton.mp hb).symm
      exact ⟨⟨s.2.2.1[0]!,1,.dout,1⟩,by simp [adderTreeDrawing,s],Or.inl he⟩
    · subst b
      exact ⟨⟨s.2.2.1[0]!,1,.dout,1⟩,by simp [adderTreeDrawing,s],Or.inr rfl⟩

/-- Exact successful generator result after the original cleanup pass. -/
theorem adderTree_generate (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N) :
    adderTree (adderTreeParams N L first impl) = .ok (adderTreeDrawing N L first impl) := by
  rw [adderTree_generate_clean N L first impl hN,adderTreeDrawing_clean N L first impl hN]


/-- Every actual block member has its declared primitive in the final drawing. -/
theorem adderTreeDrawing_prim (N L : ℕ) (first : Bool) (impl : String)
    (b : AddV) (p : Prim) (hb : (b,p) ∈ (adderTreeDrawing N L first impl).blocks) :
    (adderTreeDrawing N L first impl).prim b = some p := by
  have hs := adderTreeLoop_invariant L (if impl = "on" then true else first)
    (impl = "Behavioral") (if impl = "Behavioral" then "Fabric" else impl)
    (adderTreeInitial N L) (adderTreeInitial_invariant N L)
  apply Netlist.prim_of_unique _ _ _ hb
  intro v hv he
  exact hs.prim_unique v hv (b,p) hb he

/-- Every actual final wire supplies its declared unique driver. -/
theorem adderTreeDrawing_driver (N L : ℕ) (first : Bool) (impl : String)
    (w : Wire AddV) (hw : w ∈ (adderTreeDrawing N L first impl).wires) :
    (adderTreeDrawing N L first impl).driver w.dst w.dp = some (w.src,w.sp) := by
  have hs := adderTreeLoop_invariant L (if impl = "on" then true else first)
    (impl = "Behavioral") (if impl = "Behavioral" then "Fabric" else impl)
    (adderTreeInitial N L) (adderTreeInitial_invariant N L)
  apply Netlist.driver_of_unique _ _ _ _ _ hw
  intro v hv he hp
  exact adderTree_final_wires_unique _ hs v w hv hw he hp

theorem adderTreeDrawing_initial_block (N L : ℕ) (first : Bool) (impl : String)
    (v : AddV × Prim) (hv : v ∈ (adderTreeInitial N L).1) :
    v ∈ (adderTreeDrawing N L first impl).blocks := by
  obtain ⟨extra,he⟩ := adderTreeLoop_blocks L (if impl = "on" then true else first)
    (impl = "Behavioral") (if impl = "Behavioral" then "Fabric" else impl) (adderTreeInitial N L)
  change v ∈ (adderTreeLoop L _ _ _ (adderTreeInitial N L)).1
  rw [he]
  exact List.mem_append_left _ hv

theorem adderTreeDrawing_initial_wire (N L : ℕ) (first : Bool) (impl : String)
    (w : Wire AddV) (hw : w ∈ (adderTreeInitial N L).2.1) :
    w ∈ (adderTreeDrawing N L first impl).wires := by
  obtain ⟨extra,he⟩ := adderTreeLoop_wires L (if impl = "on" then true else first)
    (impl = "Behavioral") (if impl = "Behavioral" then "Fabric" else impl) (adderTreeInitial N L)
  apply List.mem_append_left
  rw [he]
  exact List.mem_append_left _ hw

end Casper.Blocks
