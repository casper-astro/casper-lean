import CasperLean.Blocks.BiplexCoreSourceProofs
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks
open Casper.HW

theorem biplexCore_bound_stages_length (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) :
    (biplexCoreBoundStages p children).length = p.FFTSize := by
  simp [biplexCoreBoundStages]

/-- The list order is the source's stage creation order, numbered from one. -/
theorem biplexCore_bound_stage_mem (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) (k : ℕ) (hk : 1 ≤ k) (hN : k ≤ p.FFTSize) :
    (BiplexNode.stage k,
      .lib "casper_library_ffts/fft_stage_n" (biplexCoreStageMask p k)
        (if p.async then 6 else 5) (if p.async then 5 else 4)
        (fun ins T => (children k).run ins T)) ∈
      biplexCoreBoundStages p children := by
  simp only [biplexCoreBoundStages, List.mem_map]
  refine ⟨k-1, List.mem_range.mpr (by omega), ?_⟩
  simp [Nat.sub_add_cancel hk]

private theorem biplexCore_driver_of_wire (nl : Netlist BiplexNode)
    (w : Wire BiplexNode) (hw : w ∈ nl.wires) :
    (nl.driver w.dst w.dp).isSome = true := by
  unfold Netlist.driver
  cases hf : nl.wires.find? (fun v => v.dst = w.dst ∧ v.dp = w.dp) with
  | none =>
    have hn := List.find?_eq_none.mp hf w hw
    simp at hn
  | some v => simp

private theorem biplexCore_stage_wire_mem (p : BiplexCoreP)
    (k : ℕ) (hk : 1 ≤ k) (hN : k ≤ p.FFTSize)
    (w : Wire BiplexNode) (hw : w ∈ biplexCoreStageWires p k) :
    w ∈ biplexCoreWires p := by
  simp only [biplexCoreWires, List.mem_append]
  left; left; left
  apply List.mem_flatMap.mpr
  refine ⟨k-1, List.mem_range.mpr (by omega), ?_⟩
  simpa [Nat.sub_add_cancel hk] using hw

private theorem biplexCore_initial_wire_mem (p : BiplexCoreP)
    (w : Wire BiplexNode)
    (hw : w ∈ ([⟨.pol1,1,.stage 1,1⟩,⟨.pol2,1,.stage 1,2⟩,
      ⟨.constant,1,.stage 1,3⟩,⟨.sync,1,.stage 1,4⟩,
      ⟨.shift,1,.stage 1,5⟩] : List (Wire BiplexNode))) :
    w ∈ biplexCoreWires p := by
  simp only [biplexCoreWires, List.mem_append]
  exact Or.inl (Or.inl (Or.inr hw))

private theorem biplexCore_output_wire_mem (p : BiplexCoreP)
    (w : Wire BiplexNode)
    (hw : w ∈ ([⟨.stage p.FFTSize,1,.out1,1⟩,
      ⟨.stage p.FFTSize,2,.out2,1⟩,
      ⟨.stage p.FFTSize,3,.ofOut,1⟩,
      ⟨.stage p.FFTSize,4,.syncOut,1⟩] : List (Wire BiplexNode))) :
    w ∈ biplexCoreWires p := by
  simp only [biplexCoreWires, List.mem_append]
  exact Or.inl (Or.inr hw)

private theorem biplexCore_async_wire_mem (p : BiplexCoreP) (ha : p.async = true)
    (w : Wire BiplexNode)
    (hw : w ∈ ([⟨.en,1,.stage 1,6⟩,
      ⟨.stage p.FFTSize,5,.dvalid,1⟩] : List (Wire BiplexNode))) :
    w ∈ biplexCoreWires p := by
  simp only [biplexCoreWires, List.mem_append]
  right
  simpa [ha] using hw

private theorem biplexCore_stage_input_wire (p : BiplexCoreP)
    (k q : ℕ) (hk : 1 ≤ k) (hN : k ≤ p.FFTSize)
    (hq : 1 ≤ q ∧ q ≤ (if p.async then 6 else 5)) :
    ∃ w ∈ biplexCoreWires p, w.dst = .stage k ∧ w.dp = q := by
  have hcases : q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=6 := by
    cases ha : p.async <;> simp [ha] at hq <;> omega
  by_cases hfirst : k = 1
  · subst k
    rcases hcases with h | h | h | h | h | h <;> subst q
    · exact ⟨⟨.pol1,1,.stage 1,1⟩, biplexCore_initial_wire_mem p _ (by simp), rfl, rfl⟩
    · exact ⟨⟨.pol2,1,.stage 1,2⟩, biplexCore_initial_wire_mem p _ (by simp), rfl, rfl⟩
    · exact ⟨⟨.constant,1,.stage 1,3⟩, biplexCore_initial_wire_mem p _ (by simp), rfl, rfl⟩
    · exact ⟨⟨.sync,1,.stage 1,4⟩, biplexCore_initial_wire_mem p _ (by simp), rfl, rfl⟩
    · exact ⟨⟨.shift,1,.stage 1,5⟩, biplexCore_initial_wire_mem p _ (by simp), rfl, rfl⟩
    · have ha : p.async = true := by cases hp : p.async <;> simp [hp] at hq ⊢
      exact ⟨⟨.en,1,.stage 1,6⟩, biplexCore_async_wire_mem p ha _ (by simp), rfl, rfl⟩
  · have hk2 : ¬ k ≤ 1 := by omega
    rcases hcases with h | h | h | h | h | h <;> subst q
    · exact ⟨⟨.stage (k-1),1,.stage k,1⟩, biplexCore_stage_wire_mem p k hk hN _
        (by simp [biplexCoreStageWires,hk2]), rfl, rfl⟩
    · exact ⟨⟨.stage (k-1),2,.stage k,2⟩, biplexCore_stage_wire_mem p k hk hN _
        (by simp [biplexCoreStageWires,hk2]), rfl, rfl⟩
    · exact ⟨⟨.stage (k-1),3,.stage k,3⟩, biplexCore_stage_wire_mem p k hk hN _
        (by simp [biplexCoreStageWires,hk2]), rfl, rfl⟩
    · exact ⟨⟨.stage (k-1),4,.stage k,4⟩, biplexCore_stage_wire_mem p k hk hN _
        (by simp [biplexCoreStageWires,hk2]), rfl, rfl⟩
    · exact ⟨⟨.shift,1,.stage k,5⟩, biplexCore_stage_wire_mem p k hk hN _
        (by simp [biplexCoreStageWires,hk2]), rfl, rfl⟩
    · have ha : p.async = true := by cases hp : p.async <;> simp [hp] at hq ⊢
      exact ⟨⟨.stage (k-1),5,.stage k,6⟩, biplexCore_stage_wire_mem p k hk hN _
        (by simp [biplexCoreStageWires,hk2,ha]), rfl, rfl⟩

theorem biplexCore_stage_driver (p : BiplexCoreP)
    (stages : List (BiplexNode × Prim)) (k q : ℕ)
    (hk : 1 ≤ k) (hN : k ≤ p.FFTSize)
    (hq : 1 ≤ q ∧ q ≤ (if p.async then 6 else 5)) :
    ((biplexCoreRaw p stages).driver (.stage k) q).isSome = true := by
  obtain ⟨w,hw,hwd,hwp⟩ := biplexCore_stage_input_wire p k q hk hN hq
  have hd := biplexCore_driver_of_wire (biplexCoreRaw p stages) w
    (by simpa [biplexCoreRaw] using hw)
  simpa [hwd,hwp] using hd

private theorem biplexCore_bound_stage_cases (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) (v : BiplexNode × Prim)
    (hv : v ∈ biplexCoreBoundStages p children) :
    ∃ k, 1 ≤ k ∧ k ≤ p.FFTSize ∧
      v = (BiplexNode.stage k,
        .lib "casper_library_ffts/fft_stage_n" (biplexCoreStageMask p k)
          (if p.async then 6 else 5) (if p.async then 5 else 4)
          (fun ins T => (children k).run ins T)) := by
  simp only [biplexCoreBoundStages, List.mem_map] at hv
  obtain ⟨j,hj,rfl⟩ := hv
  exact ⟨j+1,by omega,by simpa using List.mem_range.mp hj,rfl⟩

private theorem biplexCore_bound_driven (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) (b : BiplexNode) (pr : Prim)
    (hv : (b,pr) ∈ (biplexCoreRaw p (biplexCoreBoundStages p children)).blocks)
    (j : ℕ) (hj : j < pr.arity) :
    ((biplexCoreRaw p (biplexCoreBoundStages p children)).driver b (j+1)).isSome = true := by
  simp only [biplexCoreRaw, biplexCoreNodes, List.mem_append] at hv
  rcases hv with ((((hfront | hen) | hconst) | hstage) | hout) | hvalid
  · simp [Prod.mk.injEq] at hfront
    rcases hfront with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [Prim.arity] at hj
  · cases ha : p.async
    · simp [ha] at hen
    · simp [ha, Prod.mk.injEq] at hen
      rcases hen with ⟨rfl,rfl⟩
      simp [Prim.arity] at hj
  · simp [Prod.mk.injEq] at hconst
    rcases hconst with ⟨rfl,rfl⟩
    simp [Prim.arity] at hj
  · obtain ⟨k,hk,hN,heq⟩ := biplexCore_bound_stage_cases p children _ hstage
    cases heq
    have hq : 1 ≤ j+1 ∧ j+1 ≤ (if p.async then 6 else 5) := by
      constructor
      · omega
      · simpa [Prim.arity] using Nat.succ_le_of_lt hj
    exact biplexCore_stage_driver p _ k (j+1) hk hN hq
  · simp [Prod.mk.injEq] at hout
    rcases hout with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals have hj0 : j=0 := by simpa [Prim.arity] using hj
    all_goals subst j
    · exact biplexCore_driver_of_wire _ ⟨.stage p.FFTSize,1,.out1,1⟩
        (by simpa [biplexCoreRaw] using
          biplexCore_output_wire_mem p _ (by simp))
    · exact biplexCore_driver_of_wire _ ⟨.stage p.FFTSize,2,.out2,1⟩
        (by simpa [biplexCoreRaw] using
          biplexCore_output_wire_mem p _ (by simp))
    · exact biplexCore_driver_of_wire _ ⟨.stage p.FFTSize,3,.ofOut,1⟩
        (by simpa [biplexCoreRaw] using
          biplexCore_output_wire_mem p _ (by simp))
    · exact biplexCore_driver_of_wire _ ⟨.stage p.FFTSize,4,.syncOut,1⟩
        (by simpa [biplexCoreRaw] using
          biplexCore_output_wire_mem p _ (by simp))
  · cases ha : p.async
    · simp [ha] at hvalid
    · simp [ha, Prod.mk.injEq] at hvalid
      rcases hvalid with ⟨rfl,rfl⟩
      have hj0 : j=0 := by simpa [Prim.arity] using hj
      subst j
      exact biplexCore_driver_of_wire _ ⟨.stage p.FFTSize,5,.dvalid,1⟩
        (by simpa [biplexCoreRaw] using
          biplexCore_async_wire_mem p ha _ (by simp))

private theorem biplexCore_connected_of_driver (nl : Netlist BiplexNode)
    (b : BiplexNode) (h : (nl.driver b 1).isSome = true) :
    ∃ w ∈ nl.wires, w.src = b ∨ w.dst = b := by
  unfold Netlist.driver at h
  cases hf : nl.wires.find? (fun w => w.dst = b ∧ w.dp = 1) with
  | none =>
    simp only [hf, Option.map_none, Option.isSome_none] at h
    cases h
  | some w =>
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    exact ⟨w,hm,Or.inr (of_decide_eq_true hp).1⟩

private theorem biplexCore_bound_connected (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) (b : BiplexNode) (pr : Prim)
    (hv : (b,pr) ∈ (biplexCoreRaw p (biplexCoreBoundStages p children)).blocks) :
    ∃ w ∈ (biplexCoreRaw p (biplexCoreBoundStages p children)).wires,
      w.src = b ∨ w.dst = b := by
  by_cases hp : 0 < pr.arity
  · exact biplexCore_connected_of_driver _ b
      (biplexCore_bound_driven p children b pr hv 0 hp)
  simp only [biplexCoreRaw, biplexCoreNodes, List.mem_append] at hv
  rcases hv with ((((hfront | hen) | hconst) | hstage) | hout) | hvalid
  · simp [Prod.mk.injEq] at hfront
    rcases hfront with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨⟨.sync,1,.stage 1,4⟩, ?_, Or.inl rfl⟩
      simpa [biplexCoreRaw] using biplexCore_initial_wire_mem p _ (by simp)
    · refine ⟨⟨.shift,1,.stage 1,5⟩, ?_, Or.inl rfl⟩
      simpa [biplexCoreRaw] using biplexCore_initial_wire_mem p _ (by simp)
    · refine ⟨⟨.pol1,1,.stage 1,1⟩, ?_, Or.inl rfl⟩
      simpa [biplexCoreRaw] using biplexCore_initial_wire_mem p _ (by simp)
    · refine ⟨⟨.pol2,1,.stage 1,2⟩, ?_, Or.inl rfl⟩
      simpa [biplexCoreRaw] using biplexCore_initial_wire_mem p _ (by simp)
  · cases ha : p.async
    · simp [ha] at hen
    · simp [ha, Prod.mk.injEq] at hen
      rcases hen with ⟨rfl,rfl⟩
      refine ⟨⟨.en,1,.stage 1,6⟩, ?_, Or.inl rfl⟩
      simpa [biplexCoreRaw] using biplexCore_async_wire_mem p ha _ (by simp)
  · simp [Prod.mk.injEq] at hconst
    rcases hconst with ⟨rfl,rfl⟩
    refine ⟨⟨.constant,1,.stage 1,3⟩, ?_, Or.inl rfl⟩
    simpa [biplexCoreRaw] using biplexCore_initial_wire_mem p _ (by simp)
  · obtain ⟨k,hk,hN,heq⟩ := biplexCore_bound_stage_cases p children _ hstage
    cases heq
    have hpos : 0 < (Prim.lib "casper_library_ffts/fft_stage_n"
      (biplexCoreStageMask p k) (if p.async then 6 else 5)
      (if p.async then 5 else 4) (fun ins T => (children k).run ins T)).arity := by
      cases p.async <;> simp [Prim.arity]
    exact False.elim (by omega)
  · simp [Prod.mk.injEq] at hout
    rcases hout with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [Prim.arity] at hp
  · cases ha : p.async
    · simp [ha] at hvalid
    · simp [ha, Prod.mk.injEq] at hvalid
      rcases hvalid with ⟨rfl,rfl⟩
      simp [Prim.arity] at hp

/-- `clean_blocks` preserves every source node and wire of the legal bound graph. -/
theorem biplexCore_bound_clean (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) :
    (biplexCoreRaw p (biplexCoreBoundStages p children)).clean =
      biplexCoreRaw p (biplexCoreBoundStages p children) := by
  apply Netlist.clean_eq_self
  · exact biplexCore_bound_driven p children
  · exact biplexCore_bound_connected p children

/-- The actual initializer succeeds with exactly the source graph whenever all
generated stage children are in their supported model domains. -/
theorem biplexCore_generate_clean (p : BiplexCoreP)
    (children : ℕ → Netlist FSN)
    (hn : 0 < p.nInputs) (hf : 2 ≤ p.FFTSize)
    (hshift : (p.hardcodeShifts && p.shiftSchedule.length < p.FFTSize) = false)
    (hmult : (List.range p.FFTSize).all
      (fun j => biplexCoreMultCode p (j+1) ≤ 2) = true)
    (hbram : biplexCoreBramTextValid p = true)
    (hchild : ∀ j, j < p.FFTSize →
      fftStageN (biplexCoreStageParams p (j+1)) = .ok (children (j+1))) :
    biplexCore p = .ok (biplexCoreRaw p (biplexCoreBoundStages p children)) := by
  rw [biplexCore_generate p children hn hf hshift hmult hbram hchild,
    biplexCore_bound_clean]

end Casper.Blocks
