import CasperLean.Blocks.SyncDelayEnCompleteValues
import CasperLean.Blocks.SyncDelayComplete
import CasperLean.Blocks.DelayEnableLemmas
namespace Casper.Blocks
open Casper.HW

theorem enabledCount_mono (e : ℕ → Bool) : Monotone (enabledCount e) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [enabledCount]
  split_ifs <;> omega

/-- Independent event accounting: elapsed service counts enabled transitions
strictly after the most recent trigger. Trigger-cycle enable does not consume
its newly loaded delay, and a new trigger replaces the old event. -/
def SyncDelayEnCountSpec (D : ℕ) (s e : ℕ → Bool) (t : ℕ) : ℕ :=
  match syncLast s t with
  | none => 0
  | some u => D - (enabledCount e t - enabledCount e (u+1))

theorem syncCountEn_service (D : ℕ) (s e : ℕ → Bool) (t : ℕ) :
    SyncEn.syncCountEn D s e t = SyncDelayEnCountSpec D s e t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold SyncDelayEnCountSpec at ih ⊢
    rw [SyncEn.syncCountEn,syncLast]
    cases hs : s t
    · simp only [Bool.false_eq_true,↓reduceIte,ih]
      cases hl : syncLast s t with
      | none => simp
      | some u =>
        have hu := syncLast_bound s t u hl
        have hc := enabledCount_mono e (show u+1 ≤ t by omega)
        simp only [hl] at ih ⊢
        rw [show enabledCount e (t+1) = enabledCount e t + (if e t then 1 else 0) from rfl]
        cases he : e t <;> simp only [he,Bool.false_eq_true,↓reduceIte,Bool.false_and,
          Bool.true_and,Nat.add_zero] <;> split_ifs <;> simp_all only [decide_eq_true_eq] <;> omega
    · simp

/-- Output indicates the due service count. It remains high while enable is
low at count1, including when a new trigger arrives that same output clock. -/
def SyncDelayEnContract (D : ℕ) (s e : ℕ → Bool) (t : ℕ) : Bool :=
  if D=0 then s t else match syncLast s t with
    | none => false
    | some u => decide (enabledCount e t = enabledCount e (u+1) + (D-1))

theorem syncOutputEn_contract (D : ℕ) (s e : ℕ → Bool) (t : ℕ) :
    SyncEn.syncOutputEn D s e t = SyncDelayEnContract D s e t := by
  unfold SyncEn.syncOutputEn SyncDelayEnContract
  split_ifs with hD
  · rfl
  · rw [syncCountEn_service]
    unfold SyncDelayEnCountSpec
    cases hl : syncLast s t with
    | none => simp
    | some u =>
      have hu := syncLast_bound s t u hl
      have hc := enabledCount_mono e (show u+1 ≤ t by omega)
      simp only
      apply Bool.decide_congr
      omega

/-- Complete actual optimized execution on arbitrary Boolean control histories,
including D0, absent enable service, adjacent/repeated triggers and all priorities. -/
theorem syncDelayEn_complete (D fuel T t : ℕ) (s e : ℕ → Bool) (ht : t ≤ T) :
    (((Netlist.sem fuel (syncDelay "sync_delay_en" D)
      #[(List.range (T+1)).toArray.map (fun u => some (syncTV (s u))),
        (List.range (T+1)).toArray.map (fun u => some (syncTV (e u)))] T)[0]?.bind
      (·[t]?)).getD none) = some (syncTV (SyncDelayEnContract D s e t)) := by
  rw [syncDelayEnComplete_sem_value D fuel T t _ s e ht]
  · rw [syncOutputEn_contract]
  · intro u hu
    simp [show u<T+1 by omega]
  · intro u hu
    simp [show u<T+1 by omega]

/-- Unit service increments cannot skip an enabled-event index. A finite
input-side service bound supplies an exact delivery clock without output facts. -/
theorem enabledCount_reaches (e : ℕ → Bool) (n k t : ℕ) (hn : n ≤ t)
    (hc : enabledCount e n+k ≤ enabledCount e t) :
    ∃ u, n ≤ u ∧ u ≤ t ∧ enabledCount e u = enabledCount e n+k := by
  induction t with
  | zero =>
    have hn0 : n=0 := by omega
    subst n
    have hk : k=0 := by simpa [enabledCount] using hc
    subst k
    exact ⟨0,by omega,by omega,by omega⟩
  | succ t ih =>
    by_cases hnt : n ≤ t
    · by_cases hct : enabledCount e n+k ≤ enabledCount e t
      · obtain ⟨u,hu,hut,he⟩ := ih hnt hct
        exact ⟨u,hu,by omega,he⟩
      · have hs : enabledCount e (t+1) ≤ enabledCount e t+1 := by
          simp only [enabledCount]
          split_ifs <;> omega
        exact ⟨t+1,hn,by omega,by omega⟩
    · have he : n=t+1 := by omega
      subst n
      have hk : k=0 := by omega
      subst k
      exact ⟨t+1,by omega,by omega,by omega⟩

/-- Progress under finite service: no later retrigger and enough enabled
transitions eventually produce a due output. Earlier input/control history is
arbitrary; service may include stalls of any finite duration. -/
theorem syncDelayEn_progress (D : ℕ) (hD : 0 < D) (s e : ℕ → Bool) (n t : ℕ)
    (hs : s n = true) (hq : ∀ j, n < j → s j = false) (hnt : n+1 ≤ t)
    (hservice : enabledCount e (n+1)+(D-1) ≤ enabledCount e t) :
    ∃ u, n < u ∧ u ≤ t ∧ SyncDelayEnContract D s e u = true := by
  obtain ⟨u,hnu,hut,hcount⟩ := enabledCount_reaches e (n+1) (D-1) t hnt hservice
  have hu : n < u := by omega
  have hl : syncLast s u = some n := by
    have heq : n+(u-n-1)+1=u := by omega
    rw [← heq]
    apply syncLast_quiet s n (u-n-1) hs
    intro j hj _
    exact hq j hj
  exact ⟨u,hu,hut,by simp [SyncDelayEnContract,show D≠0 by omega,hl,hcount]⟩

/-- Actual public runner delivery follows from finite input-side service alone. -/
theorem syncDelayEn_public_progress (D fuel : ℕ) (hD : 0 < D)
    (s e : ℕ → Bool) (n T : ℕ) (hs : s n = true)
    (hq : ∀ j, n < j → s j = false) (hnt : n+1 ≤ T)
    (hservice : enabledCount e (n+1)+(D-1) ≤ enabledCount e T) :
    ∃ u, n < u ∧ u ≤ T ∧
      (((Netlist.sem fuel (syncDelay "sync_delay_en" D)
        #[(List.range (T+1)).toArray.map (fun j => some (syncTV (s j))),
          (List.range (T+1)).toArray.map (fun j => some (syncTV (e j)))] T)[0]?.bind
        (·[u]?)).getD none) = some (syncTV true) := by
  obtain ⟨u,hnu,hu,hout⟩ := syncDelayEn_progress D hD s e n T hs hq hnt hservice
  exact ⟨u,hnu,hu,(syncDelayEn_complete D fuel T u s e hu).trans (by rw [hout])⟩

theorem enabledCount_always (t : ℕ) : enabledCount (fun _ => true) t=t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [enabledCount,ih]

/-- Productive nonzero traces exist for every delay, not a selected instance. -/
theorem syncDelayEn_productive (D fuel : ℕ) :
    ∃ T u, u ≤ T ∧
      (((Netlist.sem fuel (syncDelay "sync_delay_en" D)
        #[(List.range (T+1)).toArray.map (fun j => some (syncTV (syncImpulse 0 j))),
          (List.range (T+1)).toArray.map (fun _ => some (syncTV true))] T)[0]?.bind
        (·[u]?)).getD none) = some (syncTV true) := by
  by_cases hD : D=0
  · subst D
    refine ⟨0,0,by omega,?_⟩
    rw [syncDelayEn_complete 0 fuel 0 0 (syncImpulse 0) (fun _ => true) (by omega)]
    rfl
  · obtain ⟨u,_,hu,hout⟩ := syncDelayEn_public_progress D fuel (by omega)
      (syncImpulse 0) (fun _ => true) 0 D (by decide)
      (by intro j hj; simp [syncImpulse,show j≠0 by omega]) (by omega)
      (by simp only [enabledCount_always]; omega)
    exact ⟨D,u,hu,hout⟩

/-- Load overrides a low enable; otherwise low enable holds even a due event. -/
theorem syncDelayEn_controls (D : ℕ) (s e : ℕ → Bool) (t : ℕ) :
    (s t = true → SyncEn.syncCountEn D s e (t+1) = D) ∧
    (s t = false → e t = false →
      SyncEn.syncCountEn D s e (t+1) = SyncEn.syncCountEn D s e t) :=
  ⟨SyncEn.syncCountEn_load D s e t,SyncEn.syncCountEn_stall D s e t⟩

/-- A stalled due output is a level, not one isolated wall-clock pulse. -/
theorem syncDelayEn_stalled_due :
    SyncDelayEnContract 1 (syncImpulse 0) (fun _ => false) 1 = true ∧
    SyncDelayEnContract 1 (syncImpulse 0) (fun _ => false) 2 = true ∧
    SyncDelayEnContract 1 (syncImpulse 0) (fun _ => false) 0 = false := by
  decide

end Casper.Blocks
