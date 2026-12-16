/- Source-event identity and progress for the programmable sync countdown. -/
import CasperLean.Blocks.SyncDelayProgRunCorrectness
import CasperLean.Blocks.SyncDelayComplete

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- A last trigger is exactly a true input event with no newer trigger before
this clock. The current clock is excluded: the output uses pre-update state. -/
theorem syncProg_last_iff (s : ℕ → Bool) (t u : ℕ) :
    syncLast s t = some u ↔
      u < t ∧ s u = true ∧ ∀ v, u < v → v < t → s v = false := by
  induction t with
  | zero => simp [syncLast]
  | succ t ih =>
    by_cases hs : s t = true
    · simp only [syncLast,hs,↓reduceIte,Option.some.injEq]
      constructor
      · intro h
        subst u
        exact ⟨by omega,hs,by intros; omega⟩
      · rintro ⟨hu,hsu,hquiet⟩
        by_contra h
        have hfalse := hquiet t (by omega) (by omega)
        simp [hs] at hfalse
    · have hf : s t = false := by cases h : s t <;> simp_all
      simp only [syncLast,hf,Bool.false_eq_true,↓reduceIte,ih]
      constructor
      · rintro ⟨hu,hsu,hquiet⟩
        refine ⟨by omega,hsu,?_⟩
        intro v huv hvt
        by_cases hv : v = t
        · simpa [hv] using hf
        · exact hquiet v huv (by omega)
      · rintro ⟨hu,hsu,hquiet⟩
        have hut : u < t := by
          by_contra h
          have he : u = t := by omega
          subst u
          simp [hf] at hsu
        exact ⟨hut,hsu,by intro v huv hvt; exact hquiet v huv (by omega)⟩

/-- All-history arithmetic state, indexed by the identity of the most recent
sync event and the programming word sampled at that event alone. -/
theorem syncProgCount_last (w : ℕ) (s : ℕ → Bool) (d : ℕ → TV) (t : ℕ) :
    syncProgCount w s d t = match syncLast s t with
      | none => 0
      | some u => syncProgLoad w (d u) - (t-u-1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [syncProgCount,syncLast]
    cases hs : s t
    · simp only [Bool.false_eq_true,↓reduceIte,ih]
      cases hl : syncLast s t with
      | none => simp
      | some u =>
        have hu := syncLast_bound s t u hl
        simp only
        split_ifs <;> omega
    · simp

/-- Independent event-time contract. Runtime programming is sampled only at
sync; a newer sync cancels the earlier pending event. Zero loads never emit. -/
def SyncDelayProgContract (w : ℕ) (s : ℕ → Bool) (d : ℕ → TV) (t : ℕ) : Bool :=
  match syncLast s t with
  | none => false
  | some u => decide (t = u + syncProgLoad w (d u))

theorem syncProgOutput_contract (w : ℕ) (s : ℕ → Bool) (d : ℕ → TV) (t : ℕ) :
    syncProgOutput w s d t = SyncDelayProgContract w s d t := by
  unfold syncProgOutput SyncDelayProgContract
  rw [syncProgCount_last]
  cases hl : syncLast s t with
  | none => rfl
  | some u =>
    have hu := syncLast_bound s t u hl
    simp only
    apply Bool.decide_congr
    omega

/-- The contributing sync event is explicit even when programming words are
identical. No pulse can be credited to a cancelled, future or zero-load event. -/
theorem syncDelayProg_event_identity (w : ℕ) (s : ℕ → Bool) (d : ℕ → TV) (t : ℕ) :
    SyncDelayProgContract w s d t = true ↔
      ∃ u, u < t ∧ s u = true ∧
        (∀ v, u < v → v < t → s v = false) ∧
        0 < syncProgLoad w (d u) ∧ t = u + syncProgLoad w (d u) := by
  unfold SyncDelayProgContract
  cases hl : syncLast s t with
  | none =>
    simp only [Bool.false_eq_true,false_iff,not_exists]
    intro u h
    have he := (syncProg_last_iff s t u).mpr ⟨h.1,h.2.1,h.2.2.1⟩
    rw [hl] at he
    cases he
  | some u =>
    simp only [decide_eq_true_eq]
    constructor
    · intro ht
      obtain ⟨hu,hs,hquiet⟩ := (syncProg_last_iff s t u).mp hl
      exact ⟨u,hu,hs,hquiet,by omega,ht⟩
    · rintro ⟨v,hv,hs,hquiet,hload,ht⟩
      have he := (syncProg_last_iff s t v).mpr ⟨hv,hs,hquiet⟩
      rw [hl] at he
      cases Option.some.inj he
      exact ht

/-- Every finite prefix of the actual runner obeys the independent event
contract on present canonical Boolean controls and integer programming words. -/
theorem syncDelayProg_complete_present (w : ℕ) (hw : 0 < w)
    (ins : Array SDRStream) (fuel T : ℕ) (s : ℕ → Bool) (d : ℕ → TV)
    (hs : ∀ u ≤ T, (ins[0]?.bind (·[u]?)).getD none = some (syncTV (s u)))
    (hd : ∀ u ≤ T, (ins[1]?.bind (·[u]?)).getD none = some (d u))
    (hbp : ∀ u ≤ T, (d u).ty.bp = 0) (t : ℕ) (ht : t ≤ T) :
    ((Netlist.sem fuel (syncDelay "sync_delay_prog" w) ins T)[0]?.bind
      (·[t]?)).getD none = some (syncTV (SyncDelayProgContract w s d t)) := by
  rw [syncDelayProg_sem_value w hw ins fuel T s d hs hd hbp t ht,
    syncProgOutput_contract]

/-- Public physical-output entry point, with arbitrary fuel: the generated
runner, not an unproved identification with recursive eval, realizes the contract. -/
theorem syncDelayProg_out_event_contract (w : ℕ) (hw : 0 < w)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (s : ℕ → Bool) (d : ℕ → TV)
    (hs : ∀ u ≤ t, inp 1 u = some (syncTV (s u)))
    (hd : ∀ u ≤ t, inp 2 u = some (d u))
    (hbp : ∀ u ≤ t, (d u).ty.bp = 0) :
    (syncDelayProgDrawing w).out inp fuel 1 t =
      some (syncTV (SyncDelayProgContract w s d t)) := by
  rw [syncDelayProg_out_value w hw inp fuel t s d hs hd hbp _ (syncDelayProg_eq w),
    syncProgOutput_contract]

/-- A surviving positive programmed event is delivered under an explicit
input-side service condition. Earlier history and sync at the due clock are free. -/
theorem syncDelayProg_delivery (w : ℕ) (s : ℕ → Bool) (d : ℕ → TV) (u : ℕ)
    (hs : s u = true) (hload : 0 < syncProgLoad w (d u))
    (hquiet : ∀ v, u < v → v < u + syncProgLoad w (d u) → s v = false) :
    SyncDelayProgContract w s d (u + syncProgLoad w (d u)) = true := by
  apply (syncDelayProg_event_identity w s d _).mpr
  exact ⟨u,by omega,hs,hquiet,hload,rfl⟩

/-- An event identity can be delivered at most once; payload equality does not
weaken this claim. -/
theorem syncDelayProg_no_duplicate (w : ℕ) (s : ℕ → Bool) (d : ℕ → TV)
    (u t₁ t₂ : ℕ) (hl₁ : syncLast s t₁ = some u) (hl₂ : syncLast s t₂ = some u)
    (ho₁ : SyncDelayProgContract w s d t₁ = true)
    (ho₂ : SyncDelayProgContract w s d t₂ = true) : t₁ = t₂ := by
  have h₁ : t₁ = u + syncProgLoad w (d u) := by
    simpa [SyncDelayProgContract,hl₁] using ho₁
  have h₂ : t₂ = u + syncProgLoad w (d u) := by
    simpa [SyncDelayProgContract,hl₂] using ho₂
  exact h₁.trans h₂.symm

/-- Delivered identities strictly increase with output time. Cancellation is
allowed, duplication and reordering are not. -/
theorem syncDelayProg_order (w : ℕ) (s : ℕ → Bool) (d : ℕ → TV)
    (u₁ u₂ t₁ t₂ : ℕ) (ht : t₁ < t₂)
    (hl₁ : syncLast s t₁ = some u₁) (hl₂ : syncLast s t₂ = some u₂)
    (ho₁ : SyncDelayProgContract w s d t₁ = true)
    (ho₂ : SyncDelayProgContract w s d t₂ = true) : u₁ < u₂ := by
  obtain ⟨hu₁,hs₁,hq₁⟩ := (syncProg_last_iff s t₁ u₁).mp hl₁
  obtain ⟨hu₂,hs₂,hq₂⟩ := (syncProg_last_iff s t₂ u₂).mp hl₂
  have hne : u₁ ≠ u₂ := by
    intro he
    subst u₂
    have := syncDelayProg_no_duplicate w s d u₁ t₁ t₂ hl₁ hl₂ ho₁ ho₂
    omega
  by_contra h
  have hf := hq₂ u₁ (by omega) (by omega)
  simp [hs₁] at hf

/-- Only the latest sampled word matters. Even earlier syncs may have
loaded different counts. This covers the entire remaining state as well
as the event predicate, including zero loads and same-clock reloads. -/
theorem syncDelayProg_latest_sample (w : ℕ) (s : ℕ → Bool)
    (a b : ℕ → TV) (t : ℕ)
    (same : ∀ u, syncLast s t = some u → syncProgLoad w (a u) = syncProgLoad w (b u)) :
    syncProgCount w s a t = syncProgCount w s b t ∧
    SyncDelayProgContract w s a t = SyncDelayProgContract w s b t := by
  rw [syncProgCount_last, syncProgCount_last]
  unfold SyncDelayProgContract
  cases hl : syncLast s t with
  | none => exact ⟨rfl, rfl⟩
  | some u => simp only [same u hl, and_self]

/-- Every positive counter width and every positive fitting load have an
explicit productive runner witness, at arbitrary event timestamp. -/
theorem syncDelayProg_productive (w : ℕ) (hw : 0 < w) (D u fuel : ℕ)
    (hD : 0 < D) (hfit : D < 2^w) :
    (syncDelayProgDrawing w).out
      (fun p t => if p = 1 then some (syncTV (syncImpulse u t))
        else some (⟨{w := w},D⟩ : TV)) fuel 1 (u+D) = some (syncTV true) := by
  have h := syncDelayProg_out_impulse_unsigned w hw
    (fun p t => if p = 1 then some (syncTV (syncImpulse u t))
      else some (⟨{w := w},D⟩ : TV)) fuel u (u+D)
    D w (fun _ => (⟨{w := w},D⟩ : TV)) hD hfit rfl
    (by intros; simp) (by intros; simp) (by intros; rfl)
    (syncDelayProgDrawing w) (syncDelayProg_eq w)
  simpa using h

end Casper.Blocks
