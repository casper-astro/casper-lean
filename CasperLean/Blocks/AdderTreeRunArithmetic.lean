/- Pairwise arithmetic induction for streams from the actual adder-tree graph. -/
import CasperLean.Blocks.AdderTreeRunSignalValues
import CasperLean.Blocks.AdderTreeRunStageValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Local stream equations for the two actual primitive kinds in tree stages.
These are intermediate proof obligations; the generated-runner theorem supplies
them from the original scheduler and the graph's compiled driver table. -/
structure AdderTreeNodeRunLaws (nl : Netlist AddV)
    (ins : Array (Array (Option TV))) (T : ℕ) (node : AddV → Array (Option TV)) : Prop where
  add : ∀ b a c L beh hw,
    nl.prim b = some (.addTree L beh hw) →
    nl.driver b 1 = some (a,1) → nl.driver b 2 = some (c,1) →
    ∀ t ≤ T, (node b)[t]?.getD none =
      ((runBlockStreams ins T (.addTree L beh hw) [node a,node c])[0]?.bind (·[t]?)).getD none
  delay : ∀ b a L reg,
    nl.prim b = some (.delay L reg) → nl.driver b 1 = some (a,1) →
    ∀ t ≤ T, (node b)[t]?.getD none =
      ((runBlockStreams ins T (.delay L reg) [node a])[0]?.bind (·[t]?)).getD none

/-- One actual stage produces the full-precision paired signals. -/
theorem adderTreeRun_stage_value (nl : Netlist AddV) (ins : Array (Array (Option TV)))
    (T L : ℕ) (beh : Bool) (hw : String) (prev : List AddV) (cnt : ℕ)
    (node : AddV → Array (Option TV)) (hnode : AdderTreeNodeRunLaws nl ins T node)
    {bp : ℤ} (xs : List (AdderTreeSignal bp)) (hlen : xs.length = prev.length)
    (hp : ∀ b p, (b,p) ∈ (adderStage L beh hw prev cnt).1 → nl.prim b = some p)
    (hd : ∀ w ∈ (adderStage L beh hw prev cnt).2.1, nl.driver w.dst w.dp = some (w.src,w.sp))
    (hx : ∀ i < prev.length, ∀ t ≤ T, (node prev[i]!)[t]?.getD none = some ((xs[i]!).value t))
    (q t : ℕ) (hq : q < adderStageCount prev.length) (ht : t ≤ T) :
    (node (adderStageId prev cnt q))[t]?.getD none =
      some ((adderTreeStageSignal L xs q).value t) := by
  have hpq : nl.prim (adderStageId prev cnt q) = some (adderStageBlock L beh hw prev cnt q).2 := by
    apply hp
    simp only [adderStage_eq,List.mem_map,List.mem_range]
    exact ⟨q,hq,rfl⟩
  have hdq (w : Wire AddV) (hw' : w ∈ adderStageWires prev cnt q) :
      nl.driver w.dst w.dp = some (w.src,w.sp) := by
    apply hd
    simp only [adderStage_eq,List.mem_flatMap,List.mem_range]
    exact ⟨q,hq,hw'⟩
  have hleft := adderStage_source_bound prev.length q hq
  by_cases ha : q < prev.length/2
  · have hright := adderStage_second_source_bound prev.length q ha
    have hda := hdq ⟨prev[2*q]!,1,.addr (cnt+q+1),1⟩ (by simp [adderStageWires,ha])
    have hdb := hdq ⟨prev[2*q+1]!,1,.addr (cnt+q+1),2⟩ (by simp [adderStageWires,ha])
    simp only [adderStageBlock,adderStageId,ha,↓reduceIte] at hpq ⊢
    rw [hnode.add _ _ _ _ _ _ hpq hda hdb t ht]
    have h := adderTreeRun_add_value ins T L beh hw (node prev[2*q]!) (node prev[2*q+1]!)
      (xs[2*q]!) (xs[2*q+1]!) (hx _ hleft) (hx _ hright) t ht
    simpa [adderTreeStageSignal,hlen,ha] using h
  · have hda := hdq ⟨prev[2*q]!,1,.dly (cnt+q+1),1⟩ (by simp [adderStageWires,ha])
    simp only [adderStageBlock,adderStageId,ha,↓reduceIte] at hpq ⊢
    rw [hnode.delay _ _ _ _ hpq hda t ht]
    have h := adderTreeRun_delay_value ins T L true (node prev[2*q]!) (xs[2*q]!) (hx _ hleft) t ht
    simpa [adderTreeStageSignal,hlen,ha] using h

/-- Induction over the very while-loop stages of the generated drawing. -/
theorem adderTreeRun_loop_value (nl : Netlist AddV) (ins : Array (Array (Option TV)))
    (T L : ℕ) (first beh : Bool) (hw : String) (s : AdderTreeState)
    (hs : 0 < s.2.2.1.length) (node : AddV → Array (Option TV))
    (hnode : AdderTreeNodeRunLaws nl ins T node)
    {bp : ℤ} (xs : List (AdderTreeSignal bp)) (hlen : xs.length = s.2.2.1.length)
    (hp : ∀ b p, (b,p) ∈ (adderTreeLoop L first beh hw s).1 → nl.prim b = some p)
    (hd : ∀ w ∈ (adderTreeLoop L first beh hw s).2.1, nl.driver w.dst w.dp = some (w.src,w.sp))
    (hx : ∀ i < s.2.2.1.length, ∀ t ≤ T,
      (node s.2.2.1[i]!)[t]?.getD none = some ((xs[i]!).value t))
    (t : ℕ) (ht : t ≤ T) :
    (node (adderTreeLoop L first beh hw s).2.2.1[0]!)[t]?.getD none =
      some ((adderTreeSignalFinish L xs).value t) := by
  by_cases hn : 1 < s.2.2.1.length
  · let next := adderTreeAdvance L first beh hw s
    have hloop : adderTreeLoop L first beh hw s = adderTreeLoop L first beh hw next := by
      rw [adderTreeLoop]
      simp only [hn,↓reduceDIte]
      rfl
    have hnext : next.2.2.1.length = adderStageCount s.2.2.1.length := adderTreeAdvance_length _ _ _ _ _
    have hpos : 0 < next.2.2.1.length := by rw [hnext]; exact adderStageCount_pos _ hs
    let ys := adderTreeStageSignals L xs
    have hlen' : ys.length = next.2.2.1.length := by simp [ys,hlen,hnext]
    have hp' := hp
    have hd' := hd
    rw [hloop] at hp' hd'
    have hsource : ∀ i < next.2.2.1.length, ∀ t ≤ T,
        (node next.2.2.1[i]!)[t]?.getD none = some ((ys[i]!).value t) := by
      intro i hi t ht
      have hi' : i < adderStageCount s.2.2.1.length := by simpa [hnext] using hi
      have hbmem (b : AddV) (p : Prim)
          (hb : (b,p) ∈ (adderStage L (if s.2.2.2.2+1 = 1 then first else beh) hw s.2.2.1 s.2.2.2.1).1) :
          (b,p) ∈ (adderTreeLoop L first beh hw next).1 := by
        obtain ⟨extra,he⟩ := adderTreeLoop_blocks L first beh hw next
        rw [he]
        exact List.mem_append_left _ (List.mem_append_right _ hb)
      have hwmem (w : Wire AddV)
          (hw' : w ∈ (adderStage L (if s.2.2.2.2+1 = 1 then first else beh) hw s.2.2.1 s.2.2.2.1).2.1) :
          w ∈ (adderTreeLoop L first beh hw next).2.1 := by
        obtain ⟨extra,he⟩ := adderTreeLoop_wires L first beh hw next
        rw [he]
        exact List.mem_append_left _ (List.mem_append_right _ hw')
      have h := adderTreeRun_stage_value nl ins T L (if s.2.2.2.2+1 = 1 then first else beh) hw
        s.2.2.1 s.2.2.2.1 node hnode xs hlen
        (fun b p hb => hp' b p (hbmem b p hb))
        (fun w hw' => hd' w (hwmem w hw')) hx i t hi' ht
      simpa [next,adderTreeAdvance,adderStage_eq,ys,adderTreeStageSignals,
        List.getElem?_range,hi',hlen] using h
    have h := adderTreeRun_loop_value nl ins T L first beh hw next hpos node hnode ys hlen' hp' hd' hsource t ht
    rw [hloop]
    have hfinish : adderTreeSignalFinish L xs = adderTreeSignalFinish L ys := by
      rw [adderTreeSignalFinish]
      simp [hlen,hn,ys]
    simpa only [hfinish] using h
  · have hone : s.2.2.1.length = 1 := by omega
    have hxone : xs.length = 1 := hlen.trans hone
    have h := hx 0 (by omega) t ht
    rw [adderTreeLoop]
    simp only [hn,↓reduceDIte]
    simpa [adderTreeSignalFinish,hxone] using h
termination_by s.2.2.1.length
decreasing_by
  rw [adderTreeAdvance_length]
  exact adderStageCount_lt _ hn

end Casper.Blocks
