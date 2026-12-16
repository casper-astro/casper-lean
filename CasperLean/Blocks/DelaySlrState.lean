/-
Operational register-stage state and payload-independent event provenance for
the resolved delay_slr model. Stages below are the actual partial folds used by
delayEnLSem, on the exact port prefixes passed by Netlist.run. Event labels are
ghost input-clock indices, never inferred by comparing payloads.
-/
import CasperLean.Blocks.DelaySlrProperties

namespace Casper.Blocks
open Casper.HW

/-- Output of the first `k` registers in the actual enabled child's fold.
Stage zero is its normalized input stream. This is not a reference recurrence. -/
def delaySlrStage (k : ℕ) (ins : Array (Array (Option TV))) (T t : ℕ) : Option TV :=
  delayEnInput (delayEnLSem k
    #[delaySlrPortPrefix ins T 0, delaySlrPortPrefix ins T 1] T) 0 t

/-- All D operational register states, nearest input first. -/
def delaySlrState (D : ℕ) (ins : Array (Array (Option TV))) (T t : ℕ) :
    Array (Option TV) :=
  (List.range D).toArray.map (fun k => delaySlrStage (k+1) ins T t)

/-- Every partial operational fold equals an independently indexed admission
history, including initialized stages and admitted missing words. -/
theorem delaySlrStage_history (k : ℕ) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ht : t ≤ T) :
    delaySlrStage k ins T t =
      servicedOutput k (some ⟨optionalBootTy (delayEnInput ins 0 0),0⟩)
        (delayEnInput ins 0) (delayEnEnabled ins) t := by
  unfold delaySlrStage
  rw [delayEnLSem_serviced k _ T t ht,
    delaySlr_normalize_data ins T 0 (by omega)]
  apply servicedOutput_congr
  · intro s hs
    exact delaySlr_normalize_data ins T s (by omega)
  · intro s hs
    exact delaySlr_normalize_enable ins T s (by omega)

theorem delaySlrStage_input (ins : Array (Array (Option TV)))
    (T t : ℕ) (ht : t ≤ T) :
    delaySlrStage 0 ins T t = delayEnInput ins 0 t := by
  rw [delaySlrStage_history 0 ins T t ht]
  rfl

/-- The simultaneous enabled transition of every actual register: load the
preceding stage, or hold the complete optional state. -/
theorem delaySlrStage_step (k : ℕ) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ht : t+1 ≤ T) :
    delaySlrStage (k+1) ins T (t+1) =
      if delayEnEnabled ins t then delaySlrStage k ins T t
      else delaySlrStage (k+1) ins T t := by
  rw [delaySlrStage_history (k+1) ins T (t+1) ht,
    delaySlrStage_history k ins T t (by omega),
    delaySlrStage_history (k+1) ins T t (by omega),servicedOutput_succ_time]

theorem delaySlrState_shape (D : ℕ) (ins : Array (Array (Option TV))) (T t : ℕ) :
    (delaySlrState D ins T t).size = D := by
  simp [delaySlrState]

theorem delaySlrState_stage (D k : ℕ) (hk : k < D)
    (ins : Array (Array (Option TV))) (T t : ℕ) :
    (delaySlrState D ins T t).getD k none = delaySlrStage (k+1) ins T t := by
  simp [delaySlrState,hk]

/-- Every register initially contains the same present typed zero, including
the explicit one-bit fallback when the first data sample is absent. -/
theorem delaySlrState_initial (D : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    (delaySlrState D ins T 0).size = D ∧
      ∀ k < D, (delaySlrState D ins T 0).getD k none =
        some ⟨optionalBootTy (delayEnInput ins 0 0),0⟩ := by
  refine ⟨delaySlrState_shape D ins T 0,?_⟩
  intro k hk
  rw [delaySlrState_stage D k hk,delaySlrStage_history (k+1) ins T 0 (by omega)]
  simp [servicedOutput,admittedHistory]

/-- Complete vector state transition, for every finite legal history. The
input and every preceding stage are sampled before the same enabled edge. -/
theorem delaySlrState_step (D : ℕ) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ht : t+1 ≤ T) (k : ℕ) (hk : k < D) :
    (delaySlrState D ins T (t+1)).getD k none =
      if delayEnEnabled ins t then
        if k = 0 then delayEnInput ins 0 t
        else (delaySlrState D ins T t).getD (k-1) none
      else (delaySlrState D ins T t).getD k none := by
  rw [delaySlrState_stage D k hk,delaySlrStage_step k ins T t ht,
    delaySlrState_stage D k hk]
  by_cases hz : k = 0
  · subst k
    simp [delaySlrStage_input ins T t (by omega)]
  · rw [ite_eq_right hz,delaySlrState_stage D (k-1) (by omega)]
    have h : k-1+1 = k := by omega
    rw [h]

/-- The public enabled output is the terminal operational register state.
No hidden state-correctness assumption is used. -/
theorem delaySlrFull_state_output (D : ℕ) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    delayEnInput ((delaySlrFull D true).run ins T) 0 t =
      (delaySlrState D ins T t).getD (D-1) none := by
  rw [delaySlrState_stage D (D-1) (by omega)]
  have hd : D-1+1 = D := by omega
  rw [hd,delaySlrStage_history D ins T t ht,
    delaySlrFull_sample D true ins T t ht]
  simp [delaySlrSpec,show D ≠ 0 by omega]

private theorem slrHistory_map {α : Type} (data : ℕ → α) (en : ℕ → Bool) (t : ℕ) :
    admittedHistory data en t = (admittedHistory id en t).map data := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [admittedHistory]
    split_ifs <;> simp [ih]

private theorem slrEventCount_mono (en : ℕ → Bool) : Monotone (enabledCount en) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [enabledCount]
  split_ifs <;> omega

private theorem slrHistory_length (en : ℕ → Bool) (t : ℕ) :
    (admittedHistory id en t).length = enabledCount en t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [admittedHistory,enabledCount]
    split_ifs <;> simp [ih]

/-- Exact inversion of the event-index list: each slot contains precisely the
admitted clock at that rank. Neither direction inspects data payloads. -/
private theorem slrHistory_origin_iff (en : ℕ → Bool) (t j n : ℕ) :
    (admittedHistory id en t)[j]? = some n ↔
      n < t ∧ en n = true ∧ enabledCount en t = enabledCount en (n+1)+j := by
  induction t generalizing j with
  | zero => simp [admittedHistory]
  | succ t ih =>
    cases he : en t with
    | false =>
      have hc : enabledCount en (t+1) = enabledCount en t := by
        simp [enabledCount,he]
      simp only [admittedHistory,he,Bool.false_eq_true,↓reduceIte]
      rw [ih,hc]
      constructor
      · rintro ⟨hn,hen,hcount⟩
        exact ⟨by omega,hen,hcount⟩
      · rintro ⟨hn,hen,hcount⟩
        have hne : n ≠ t := by intro h; subst n; simp [he] at hen
        exact ⟨by omega,hen,hcount⟩
    | true =>
      cases j with
      | zero =>
        simp only [admittedHistory,he,↓reduceIte,List.getElem?_cons_zero,
          Option.some.injEq,id_eq,Nat.add_zero]
        constructor
        · intro hn
          subst n
          exact ⟨by omega,he,rfl⟩
        · rintro ⟨hn,hen,hcount⟩
          have hc : enabledCount en (t+1) = enabledCount en t+1 := by
            simp [enabledCount,he]
          have hnt : n = t := by
            by_contra h
            have hm := slrEventCount_mono en (show n+1 ≤ t by omega)
            omega
          exact hnt.symm
      | succ j =>
        simp only [admittedHistory,he,↓reduceIte,List.getElem?_cons_succ]
        rw [ih]
        have hc : enabledCount en (t+1) = enabledCount en t+1 := by
          simp [enabledCount,he]
        constructor
        · rintro ⟨hn,hen,hcount⟩
          exact ⟨by omega,hen,by omega⟩
        · rintro ⟨hn,hen,hcount⟩
          have hnt : n ≠ t := by
            intro h
            subst n
            omega
          exact ⟨by omega,hen,by omega⟩

/-- Ghost label of the contributing input event. `none` means unfilled/empty;
it is distinct from the optional payload of an admitted event. In ordinary
mode the label is the delayed clock; the current-presence gate still applies. -/
def delaySlrOrigin (D : ℕ) (async : Bool) (ins : Array (Array (Option TV)))
    (t : ℕ) : Option ℕ :=
  if D = 0 then none
  else if async then (admittedHistory id (delayEnEnabled ins) t)[D-1]?
  else if D ≤ t then some (t-D) else none

/-- Values in the actual public run are obtained by substituting the exact
input word at the ghost origin. The origin is independent of payload equality. -/
theorem delaySlrFull_origin (D : ℕ) (async : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    delayEnInput ((delaySlrFull D async).run ins T) 0 t =
      if D = 0 then none
      else if async then
        ((delaySlrOrigin D async ins t).map (delayEnInput ins 0)).getD
          (some ⟨optionalBootTy (delayEnInput ins 0 0),0⟩)
      else (do
        let now ← delayEnInput ins 0 t
        match delaySlrOrigin D async ins t with
        | some n => delayEnInput ins 0 n
        | none => some {now with bits := 0}) := by
  rw [delaySlrFull_sample D async ins T t ht]
  by_cases hD : D = 0
  · simp [delaySlrSpec,hD]
  · cases async with
    | true =>
      simp only [delaySlrSpec,delaySlrOrigin,hD,↓reduceIte,servicedOutput]
      rw [slrHistory_map (delayEnInput ins 0) (delayEnEnabled ins) t]
      simp
    | false =>
      simp only [delaySlrSpec,delaySlrOrigin,hD,Bool.false_eq_true,↓reduceIte]
      split_ifs <;> rfl

/-- Exact clock, service and event-identity characterization of every enabled
output origin; covers arbitrary missing data and arbitrary stall histories. -/
theorem delaySlrOrigin_async_iff (D : ℕ) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (t n : ℕ) :
    delaySlrOrigin D true ins t = some n ↔
      n < t ∧ delayEnEnabled ins n = true ∧
        enabledCount (delayEnEnabled ins) t =
          enabledCount (delayEnEnabled ins) (n+1)+(D-1) := by
  simp only [delaySlrOrigin,show D ≠ 0 by omega,↓reduceIte]
  exact slrHistory_origin_iff (delayEnEnabled ins) t (D-1) n

theorem delaySlrOrigin_async_startup (D : ℕ) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (t : ℕ) :
    delaySlrOrigin D true ins t = none ↔ enabledCount (delayEnEnabled ins) t < D := by
  simp only [delaySlrOrigin,show D ≠ 0 by omega,↓reduceIte,
    List.getElem?_eq_none_iff,slrHistory_length]
  omega

/-- A label cannot be duplicated at two distinct service counts. Repeated
observations during a stall retain the same count and are permitted. -/
theorem delaySlrOrigin_no_service_duplication (D : ℕ) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (u v n : ℕ)
    (hu : delaySlrOrigin D true ins u = some n)
    (hv : delaySlrOrigin D true ins v = some n) :
    enabledCount (delayEnEnabled ins) u = enabledCount (delayEnEnabled ins) v := by
  have a := (delaySlrOrigin_async_iff D hD ins u n).mp hu
  have b := (delaySlrOrigin_async_iff D hD ins v n).mp hv
  omega

/-- Distinct output labels have the order of their original admissions,
regardless of whether the payloads are equal or absent. -/
theorem delaySlrOrigin_order (D : ℕ) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (a b u v : ℕ) (hab : a < b)
    (hu : delaySlrOrigin D true ins u = some a)
    (hv : delaySlrOrigin D true ins v = some b) : u < v := by
  have ha := (delaySlrOrigin_async_iff D hD ins u a).mp hu
  have hb := (delaySlrOrigin_async_iff D hD ins v b).mp hv
  have hc := slrEventCount_mono (delayEnEnabled ins) (show a+1 ≤ b by omega)
  have hs : enabledCount (delayEnEnabled ins) (b+1) =
      enabledCount (delayEnEnabled ins) b+1 := by simp [enabledCount,hb.2.1]
  by_contra hn
  have hm := slrEventCount_mono (delayEnEnabled ins) (show v ≤ u by omega)
  omega

private theorem slrEventCount_reaches (en : ℕ → Bool) (n k t : ℕ) (hn : n ≤ t)
    (hc : enabledCount en n+k ≤ enabledCount en t) :
    ∃ u, n ≤ u ∧ u ≤ t ∧ enabledCount en u = enabledCount en n+k := by
  induction t with
  | zero =>
    have hn0 : n=0 := by omega
    subst n
    have hk : k=0 := by simpa [enabledCount] using hc
    subst k
    exact ⟨0,by omega,by omega,by omega⟩
  | succ t ih =>
    by_cases hnt : n ≤ t
    · by_cases hct : enabledCount en n+k ≤ enabledCount en t
      · obtain ⟨u,hu,hut,he⟩ := ih hnt hct
        exact ⟨u,hu,by omega,he⟩
      · have hs : enabledCount en (t+1) ≤ enabledCount en t+1 := by
          simp only [enabledCount]
          split_ifs <;> omega
        exact ⟨t+1,hn,by omega,by omega⟩
    · have he : n=t+1 := by omega
      subst n
      have hk : k=0 := by omega
      subst k
      exact ⟨t+1,by omega,by omega,by omega⟩

/-- Enough input-side service produces the specified event, together with its
exact optional payload in the public runner. No output premise or payload
inequality is assumed, so equal words cannot conceal loss or reordering. -/
theorem delaySlrFull_event_progress (D : ℕ) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (T n : ℕ) (hnT : n+1 ≤ T)
    (hen : delayEnEnabled ins n = true)
    (hservice : enabledCount (delayEnEnabled ins) (n+1)+(D-1) ≤
      enabledCount (delayEnEnabled ins) T) :
    ∃ u, n < u ∧ u ≤ T ∧ delaySlrOrigin D true ins u = some n ∧
      delayEnInput ((delaySlrFull D true).run ins T) 0 u = delayEnInput ins 0 n := by
  obtain ⟨u,hnu,hu,hcount⟩ := slrEventCount_reaches (delayEnEnabled ins)
    (n+1) (D-1) T hnT hservice
  exact ⟨u,by omega,hu,
    (delaySlrOrigin_async_iff D hD ins u n).mpr ⟨by omega,hen,hcount⟩,
    delaySlrFull_async_optional_delivery D hD ins T n u hu (by omega) hen hcount⟩

/-- Equal delivered words retain distinct origins; startup has no event label. -/
theorem delaySlrFull_equal_payload_origins :
    let ins : Array (Array (Option TV)) :=
      #[#[some ⟨{w:=4},7⟩,some ⟨{w:=4},7⟩,some ⟨{w:=4},7⟩,some ⟨{w:=4},7⟩],
        #[some ⟨{w:=1,bool:=true},1⟩,some ⟨{w:=1,bool:=true},1⟩,
          some ⟨{w:=1,bool:=true},1⟩,some ⟨{w:=1,bool:=true},1⟩]]
    delaySlrOrigin 2 true ins 1 = none ∧
      delaySlrOrigin 2 true ins 2 = some 0 ∧
      delaySlrOrigin 2 true ins 3 = some 1 ∧
      delayEnInput ((delaySlrFull 2 true).run ins 3) 0 2 = some ⟨{w:=4},7⟩ ∧
      delayEnInput ((delaySlrFull 2 true).run ins 3) 0 3 = some ⟨{w:=4},7⟩ := by
  dsimp only
  rw [delaySlrFull_sample 2 true _ 3 2 (by omega),
    delaySlrFull_sample 2 true _ 3 3 (by omega)]
  decide

end Casper.Blocks
