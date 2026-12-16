/- Compose the actual generated adder stages into exact registered sums. -/
import CasperLean.Blocks.AdderTreeStructure
import CasperLean.Blocks.AdderTreeValueLemmas

namespace Casper.Blocks
open Casper.HW

/-- An actual stage, evaluated through its actual primitive and wire lookups,
produces the full-precision signal at every output, including odd delays. -/
theorem adderStage_eval (nl : Netlist AddV) (inp : ℕ → ℕ → Option TV)
    (L : ℕ) (beh : Bool) (hw : String) (prev : List AddV) (cnt : ℕ)
    {bp : ℤ} (xs : List (AdderTreeSignal bp)) (hlen : xs.length = prev.length)
    (hp : ∀ b p, (b,p) ∈ (adderStage L beh hw prev cnt).1 → nl.prim b = some p)
    (hd : ∀ w ∈ (adderStage L beh hw prev cnt).2.1, nl.driver w.dst w.dp = some (w.src,w.sp))
    (f : ℕ) (hx : ∀ i < prev.length, ∀ t, nl.eval inp f t prev[i]! 1 = some ((xs[i]!).value t))
    (q t : ℕ) (hq : q < adderStageCount prev.length) :
    nl.eval inp (f+1) t (adderStageId prev cnt q) 1 = some ((adderTreeStageSignal L xs q).value t) := by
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
    have h := nl.eval_binary_delayed inp hpq hda hdb rfl rfl rfl (by intro n h; cases h)
      f (fun s => (xs[2*q]!).value s) (fun s => (xs[2*q+1]!).value s)
      {w := max (xs[2*q]!).width (xs[2*q+1]!).width+1,arith := .signed,bp := bp}
      (fun s => Casper.Fixed.toBits (max (xs[2*q]!).width (xs[2*q+1]!).width+1)
        (((xs[2*q]!).value s).val+((xs[2*q+1]!).value s).val))
      (hx _ hleft) (hx _ hright)
      (AdderTreeSignal.evalComb_add L beh hw (xs[2*q]!) (xs[2*q+1]!)) t 1
    simpa [adderTreeStageSignal,hlen,ha,AdderTreeSignal.value,AdderTreeSignal.add,Prim.latency] using h
  · have hda := hdq ⟨prev[2*q]!,1,.dly (cnt+q+1),1⟩ (by simp [adderStageWires,ha])
    simp only [adderStageBlock,adderStageId,ha,↓reduceIte] at hpq ⊢
    have h := nl.eval_delay_delayed inp hpq hda f (hx _ hleft) t 1
    simpa [adderTreeStageSignal,hlen,ha,AdderTreeSignal.value,AdderTreeSignal.delay] using h

/-- Actual evaluation of all stages. Lookup hypotheses refer to every block and
wire of this very loop result, and are discharged for the generated drawing. -/
theorem adderTreeLoop_eval (nl : Netlist AddV) (inp : ℕ → ℕ → Option TV)
    (L : ℕ) (first beh : Bool) (hw : String) (s : AdderTreeState)
    (hs : 0 < s.2.2.1.length) {bp : ℤ} (xs : List (AdderTreeSignal bp))
    (hlen : xs.length = s.2.2.1.length)
    (hp : ∀ b p, (b,p) ∈ (adderTreeLoop L first beh hw s).1 → nl.prim b = some p)
    (hd : ∀ w ∈ (adderTreeLoop L first beh hw s).2.1, nl.driver w.dst w.dp = some (w.src,w.sp))
    (base : ℕ)
    (hx : ∀ i < s.2.2.1.length, ∀ g t, nl.eval inp (g+base) t s.2.2.1[i]! 1 = some ((xs[i]!).value t)) :
    ∃ z : AdderTreeSignal bp,
      (∀ g t, nl.eval inp (g+base+ceilLog2 s.2.2.1.length) t
        (adderTreeLoop L first beh hw s).2.2.1[0]! 1 = some (z.value t)) ∧
      (∀ t, (z.value t).val = delayed (ceilLog2 s.2.2.1.length*L) 0
        (fun t => (xs.map (fun x => (x.value t).val)).sum) t) ∧
      (∀ W, (xs[0]!).width = W → (∀ x ∈ xs, x.width ≤ W) →
        z.width = W+ceilLog2 s.2.2.1.length) := by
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
    have hsource : ∀ i < next.2.2.1.length, ∀ g t,
        nl.eval inp (g+(base+1)) t next.2.2.1[i]! 1 = some ((ys[i]!).value t) := by
      intro i hi g t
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
      have h := adderStage_eval nl inp L (if s.2.2.2.2+1 = 1 then first else beh) hw
        s.2.2.1 s.2.2.2.1 xs hlen (fun b p hb => hp' b p (hbmem b p hb))
        (fun w hw' => hd' w (hwmem w hw')) (g+base) (fun j hj t => hx j hj g t) i t hi'
      simpa [next,adderTreeAdvance,adderStage_eq,ys,adderTreeStageSignals,
        List.getElem?_range,hi',hlen,Nat.add_assoc] using h
    obtain ⟨z,hze,hzv,hzw⟩ := adderTreeLoop_eval nl inp L first beh hw next hpos ys hlen' hp' hd' (base+1) hsource
    refine ⟨z,?_,?_,?_⟩
    · intro g t
      rw [hloop,ceilLog2_half _ hn]
      have h := hze g t
      simpa [hnext,adderStageCount,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
    · intro t
      rw [hzv]
      have he (t : ℕ) : (ys.map (fun x => (x.value t).val)).sum =
          delayed L 0 (fun t => (xs.map (fun x => (x.value t).val)).sum) t := adderTreeStageSignals_sum L xs t
      simp only [he]
      rw [delayed_delayed,ceilLog2_half _ hn]
      simp [hnext,adderStageCount,Nat.add_mul]
    · intro W hf hb
      have he := hzw (W+1) (adderTreeStageSignals_first_width L xs W (by omega) hf hb)
        (adderTreeStageSignals_width_le L xs W hb)
      rw [ceilLog2_half _ hn]
      simpa [hnext,adderStageCount,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using he
  · have hone : s.2.2.1.length = 1 := by omega
    have hxone : xs.length = 1 := hlen.trans hone
    refine ⟨xs[0]!,?_,?_,?_⟩
    · intro g t
      rw [adderTreeLoop]
      simpa [hn,ceilLog2,hone] using hx 0 (by omega) g t
    · intro t
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hxone
      simp [ceilLog2,hone]
    · intro W hf _
      simpa [ceilLog2,hone] using hf
termination_by s.2.2.1.length
decreasing_by
  rw [adderTreeAdvance_length]
  exact adderStageCount_lt _ hn

end Casper.Blocks
