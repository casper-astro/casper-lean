import CasperLean.Mathlib
import CasperLean.Core.Netlist
import CasperLean.Core.EvalLemmas

/-!
# `adder_tree`: enabled-event histories and the exact meaning of `Prim.enSem`

The first part is a pure specification, with no reference to `Prim.enSem` or `Netlist.run`:
`eventTimes en t` lists the enabled clocks strictly before `t`, newest first, and an enabled
delay of latency `L` shows at clock `t` the input of the `L`-th newest such event (or a fill
value before `L` events have happened). An ordinary clock delay is the special case of a
constant-high enable.

The second part proves that the repository's executable `Casper.HW.Prim.enSem` refines this
specification exactly: whenever the enable bit is defined on every clock before `T`, every
output sample up to `T` equals `enabledDelaySpec`. A missing enable bit poisons the pipeline
until `L` later enabled clocks have flushed it.
-/

universe u

namespace Casper.Blocks.AdderTreeFamily

open Casper.HW

/-! ## Pure event-history specification -/

/-- Enabled clocks strictly before `t`, newest first. -/
def eventTimes (en : ℕ → Bool) (t : ℕ) : List ℕ := ((List.range t).filter en).reverse

/-- The input clock an enabled delay of latency `L` shows at clock `t` (`none`: still fill). -/
def enabledOriginStep (L : ℕ) (en : ℕ → Bool) (t : ℕ) : Option ℕ :=
  if L = 0 then some t else (eventTimes en t)[L - 1]?

/-- The input clock an ordinary clock delay of latency `L` shows at clock `t`. -/
def clockOriginStep (L : ℕ) (t : ℕ) : Option ℕ := if L ≤ t then some (t - L) else none

/-- Enabled delay specification with an explicit fill value. -/
def enabledDelaySpec {α : Type u} (L : ℕ) (fill : α) (en : ℕ → Bool) (x : ℕ → α) (t : ℕ) : α :=
  match enabledOriginStep L en t with
  | some s => x s
  | none => fill

/-- Ordinary clock delay specification with an explicit fill value. -/
def clockDelaySpec {α : Type u} (L : ℕ) (fill : α) (x : ℕ → α) (t : ℕ) : α :=
  match clockOriginStep L t with
  | some s => x s
  | none => fill

/-- The enable bit a wire value carries (its least significant bit). -/
def enBit (v : Option TV) : Option Bool := v.map (fun w => decide (w.bits % 2 = 1))

/-! ## Event-time algebra -/

@[simp] theorem eventTimes_zero (en : ℕ → Bool) : eventTimes en 0 = [] := rfl

theorem eventTimes_succ (en : ℕ → Bool) (t : ℕ) :
    eventTimes en (t + 1) = if en t then t :: eventTimes en t else eventTimes en t := by
  cases he : en t <;>
    simp [eventTimes, List.range_succ, List.filter_append, List.reverse_append, he]

theorem eventTimes_member (en : ℕ → Bool) (s t : ℕ) :
    s ∈ eventTimes en t ↔ s < t ∧ en s = true := by
  simp [eventTimes]

theorem eventTimes_pairwise_gt (en : ℕ → Bool) (t : ℕ) :
    (eventTimes en t).Pairwise (fun newer older => older < newer) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [eventTimes_succ]
    split
    · simp only [List.pairwise_cons]
      exact ⟨fun s hs => ((eventTimes_member en s t).mp hs).1, ih⟩
    · exact ih

theorem eventTimes_nodup (en : ℕ → Bool) (t : ℕ) : (eventTimes en t).Nodup :=
  (eventTimes_pairwise_gt en t).imp fun h => (Nat.ne_of_lt h).symm

theorem eventTimes_length_le (en : ℕ → Bool) (t : ℕ) : (eventTimes en t).length ≤ t := by
  simpa [eventTimes] using List.length_filter_le en (List.range t)

theorem eventTimes_all_true (t : ℕ) : eventTimes (fun _ => true) t = (List.range t).reverse := by
  simp [eventTimes]

theorem eventTimes_at_drop (en : ℕ → Bool) (t k u : ℕ) (h : (eventTimes en t)[k]? = some u) :
    eventTimes en u = (eventTimes en t).drop (k + 1) := by
  induction t generalizing k with
  | zero => simp at h
  | succ t ih =>
    rw [eventTimes_succ] at h ⊢
    split at h
    · rename_i het
      simp only [het, ↓reduceIte]
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        simp
      | succ k =>
        simp only [List.getElem?_cons_succ] at h
        simpa using ih k h
    · rename_i het
      simp only [het]
      exact ih k h

/-- An earlier history is a suffix of a later one. -/
theorem eventTimes_suffix (en : ℕ → Bool) {t1 t2 : ℕ} (h : t1 ≤ t2) :
    ∃ P, eventTimes en t2 = P ++ eventTimes en t1 := by
  induction t2, h using Nat.le_induction with
  | base => exact ⟨[], rfl⟩
  | succ n _ ih =>
    obtain ⟨P, hP⟩ := ih
    rw [eventTimes_succ]
    split
    · exact ⟨n :: P, by simp [hP]⟩
    · exact ⟨P, hP⟩

/-- Later positions in the history hold strictly older events. -/
theorem eventTimes_getElem?_lt (en : ℕ → Bool) (t : ℕ) {i j a b : ℕ} (hij : i < j)
    (hi : (eventTimes en t)[i]? = some a) (hj : (eventTimes en t)[j]? = some b) : b < a := by
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
  exact List.pairwise_iff_getElem.mp (eventTimes_pairwise_gt en t) i j hi' hj' hij

@[simp] theorem enabledOriginStep_zero (en : ℕ → Bool) (t : ℕ) :
    enabledOriginStep 0 en t = some t := rfl

theorem enabledOriginStep_pos {L : ℕ} (hL : 0 < L) (en : ℕ → Bool) (t : ℕ) :
    enabledOriginStep L en t = (eventTimes en t)[L - 1]? := by
  simp [enabledOriginStep, Nat.pos_iff_ne_zero.mp hL]

theorem enabledOriginStep_compose (L1 L2 : ℕ) (en : ℕ → Bool) (t : ℕ) :
    ((enabledOriginStep L1 en t).bind (enabledOriginStep L2 en)) =
      enabledOriginStep (L1 + L2) en t := by
  rcases Nat.eq_zero_or_pos L1 with rfl | h1
  · simp
  rw [enabledOriginStep_pos h1, enabledOriginStep_pos (by omega)]
  cases hu : (eventTimes en t)[L1 - 1]? with
  | none =>
    simp only [Option.bind_none]
    symm
    rw [List.getElem?_eq_none_iff] at hu ⊢
    omega
  | some u =>
    simp only [Option.bind_some]
    rcases Nat.eq_zero_or_pos L2 with rfl | h2
    · simpa using hu.symm
    rw [enabledOriginStep_pos h2, eventTimes_at_drop en t (L1 - 1) u hu, List.getElem?_drop]
    congr 1
    omega

theorem eventTimes_all_true_getElem? (t k : ℕ) :
    (eventTimes (fun _ => true) t)[k]? = if k < t then some (t - 1 - k) else none := by
  induction t generalizing k with
  | zero => simp
  | succ t ih =>
    rw [eventTimes_succ]
    cases k with
    | zero => simp
    | succ k =>
      simp only [↓reduceIte, List.getElem?_cons_succ, ih]
      by_cases hk : k < t
      · simp only [hk, ↓reduceIte, show k + 1 < t + 1 by omega, Option.some.injEq]
        omega
      · simp only [hk, ↓reduceIte, show ¬ k + 1 < t + 1 by omega]

theorem enabledOriginStep_all_true (L t : ℕ) :
    enabledOriginStep L (fun _ => true) t = clockOriginStep L t := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [clockOriginStep]
  rw [enabledOriginStep_pos hL, eventTimes_all_true_getElem?, clockOriginStep]
  by_cases h : L ≤ t
  · simp only [show L - 1 < t by omega, h, ↓reduceIte, Option.some.injEq]
    omega
  · simp only [show ¬ L - 1 < t by omega, h, ↓reduceIte]

theorem enabledOriginStep_stall_hold {L : ℕ} (hL : 0 < L) (en : ℕ → Bool) (t : ℕ)
    (he : en t = false) : enabledOriginStep L en (t + 1) = enabledOriginStep L en t := by
  simp [enabledOriginStep_pos hL, eventTimes_succ, he]

theorem enabledOriginStep_lt {L : ℕ} (hL : 0 < L) (en : ℕ → Bool) {t s : ℕ}
    (h : enabledOriginStep L en t = some s) : s < t ∧ en s = true := by
  rw [enabledOriginStep_pos hL] at h
  exact (eventTimes_member en s t).mp (List.mem_of_getElem? h)

theorem enabledOriginStep_monotone {L : ℕ} (en : ℕ → Bool) {t1 t2 s1 s2 : ℕ} (ht : t1 ≤ t2)
    (h1 : enabledOriginStep L en t1 = some s1) (h2 : enabledOriginStep L en t2 = some s2) :
    s1 ≤ s2 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp only [enabledOriginStep_zero, Option.some.injEq] at h1 h2
    omega
  rw [enabledOriginStep_pos hL] at h1 h2
  obtain ⟨P, hP⟩ := eventTimes_suffix en ht
  have h1' : (eventTimes en t2)[P.length + (L - 1)]? = some s1 := by
    rw [hP, List.getElem?_append_right (by omega)]
    simpa using h1
  rcases Nat.eq_zero_or_pos P.length with hz | hpos
  · rw [hz, Nat.zero_add, h2] at h1'
    exact (Option.some.inj h1').symm.le
  · exact (eventTimes_getElem?_lt en t2 (by omega) h2 h1').le

theorem enabledOriginStep_strict_on_advance {L : ℕ} (hL : 0 < L) (en : ℕ → Bool)
    {t1 t2 s1 s2 : ℕ}
    (h1 : enabledOriginStep L en t1 = some s1) (h2 : enabledOriginStep L en t2 = some s2)
    (hlen : (eventTimes en t1).length < (eventTimes en t2).length) : s1 < s2 := by
  have ht : t1 ≤ t2 := by
    by_contra hc
    obtain ⟨P, hP⟩ := eventTimes_suffix en (le_of_lt (not_le.mp hc))
    have := congrArg List.length hP
    simp only [List.length_append] at this
    omega
  rw [enabledOriginStep_pos hL] at h1 h2
  obtain ⟨P, hP⟩ := eventTimes_suffix en ht
  have hpos : 0 < P.length := by
    have := congrArg List.length hP
    simp only [List.length_append] at this
    omega
  have h1' : (eventTimes en t2)[P.length + (L - 1)]? = some s1 := by
    rw [hP, List.getElem?_append_right (by omega)]
    simpa using h1
  exact eventTimes_getElem?_lt en t2 (by omega) h2 h1'

/-! ### Progress -/

/-- Enabled clocks in `[s, t)`. -/
def countFrom (en : ℕ → Bool) (s t : ℕ) : ℕ :=
  ((List.range t).filter (fun u => decide (s ≤ u) && en u)).length

theorem countFrom_succ (en : ℕ → Bool) (s t : ℕ) :
    countFrom en s (t + 1) = countFrom en s t + if decide (s ≤ t) && en t then 1 else 0 := by
  unfold countFrom
  rw [List.range_succ, List.filter_append, List.length_append]
  split <;> simp_all

theorem countFrom_of_le (en : ℕ → Bool) {s t : ℕ} (h : t ≤ s) : countFrom en s t = 0 := by
  unfold countFrom
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro a ha
  simp only [List.mem_range] at ha
  simp [show ¬ s ≤ a by omega]

/-- Once `s` is an earlier enabled clock, it sits at position `countFrom en s t - 1`. -/
theorem eventTimes_countFrom (en : ℕ → Bool) {s : ℕ} (hs : en s = true) :
    ∀ t, s < t → 1 ≤ countFrom en s t ∧ (eventTimes en t)[countFrom en s t - 1]? = some s := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro hst
    rw [countFrom_succ, eventTimes_succ]
    rcases Nat.lt_or_ge s t with hlt | hge
    · obtain ⟨h1, h2⟩ := ih hlt
      cases het : en t with
      | false => simpa [het] using ⟨h1, h2⟩
      | true =>
        simp only [show s ≤ t by omega, decide_true, Bool.and_self, ↓reduceIte]
        refine ⟨by omega, ?_⟩
        rw [show countFrom en s t + 1 - 1 = (countFrom en s t - 1) + 1 by omega,
          List.getElem?_cons_succ]
        exact h2
    · have hts : t = s := by omega
      subst hts
      simp [hs, countFrom_of_le en (le_refl t)]

theorem countFrom_reaches (en : ℕ → Bool) (s : ℕ) {L : ℕ} (hL : 0 < L) :
    ∀ T, L ≤ countFrom en s T → ∃ t ≤ T, countFrom en s t = L := by
  intro T
  induction T with
  | zero => intro h; simp [countFrom] at h; omega
  | succ T ih =>
    intro h
    by_cases hT : L ≤ countFrom en s T
    · obtain ⟨t, ht, he⟩ := ih hT
      exact ⟨t, by omega, he⟩
    · refine ⟨T + 1, le_refl _, ?_⟩
      rw [countFrom_succ] at h ⊢
      split at h <;> simp_all <;> omega

theorem enabledOriginStep_progress {L : ℕ} (hL : 0 < L) (en : ℕ → Bool) {s : ℕ}
    (hs : en s = true) (T : ℕ)
    (hT : L ≤ ((List.range T).filter (fun u => decide (s ≤ u) && en u)).length) :
    ∃ t ≤ T, enabledOriginStep L en t = some s := by
  obtain ⟨t, htT, hc⟩ := countFrom_reaches en s hL T hT
  have hst : s < t := by
    by_contra h
    rw [countFrom_of_le en (by omega)] at hc
    omega
  refine ⟨t, htT, ?_⟩
  rw [enabledOriginStep_pos hL, ← hc]
  exact (eventTimes_countFrom en hs t hst).2

/-! ### Stall skew -/

/-- Position bound: the `i`-th newest event is at most `t - 1 - i`, one less again when a
disabled clock `u` lies between it and `t`. -/
theorem eventTimes_index_bound (en : ℕ → Bool) {u : ℕ} (hu : en u = false) :
    ∀ t i s, (eventTimes en t)[i]? = some s → s + i < t ∧ (s ≤ u → u < t → s + i + 1 < t) := by
  intro t
  induction t with
  | zero => intro i s h; simp at h
  | succ t ih =>
    intro i s h
    rw [eventTimes_succ] at h
    cases het : en t with
    | false =>
      simp only [het, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨h1, h2⟩ := ih i s h
      refine ⟨by omega, fun hsu hut => ?_⟩
      rcases Nat.lt_or_ge u t with hlt | hge
      · have := h2 hsu hlt
        omega
      · omega
    | true =>
      simp only [het, ↓reduceIte] at h
      have hne : u ≠ t := by rintro rfl; rw [hu] at het; exact Bool.false_ne_true het
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        omega
      | succ i =>
        simp only [List.getElem?_cons_succ] at h
        obtain ⟨h1, h2⟩ := ih i s h
        refine ⟨by omega, fun hsu hut => ?_⟩
        have := h2 hsu (by omega)
        omega

/-- A stall at a clock `u` no earlier than the origin `s` makes the enabled origin strictly
older than the clock-delay origin `t - L`. -/
theorem enabledOriginStep_lt_clockOriginStep_of_stall_after {L : ℕ} (hL : 0 < L)
    (en : ℕ → Bool) {u t s : ℕ} (hut : u < t) (hu : en u = false)
    (h : enabledOriginStep L en t = some s) (hsu : s ≤ u) : s < t - L ∧ L < t := by
  rw [enabledOriginStep_pos hL] at h
  have := (eventTimes_index_bound en hu t (L - 1) s h).2 hsu hut
  omega

/-- A stall inside the last `L` clocks (`t - L ≤ u < t`) makes the enabled origin strictly older
than the clock-delay origin `t - L`. The window hypothesis is needed: see
`enabledOriginStep_stall_outside_window`. -/
theorem enabledOriginStep_lt_clockOriginStep_of_stall {L : ℕ} (hL : 0 < L)
    (en : ℕ → Bool) {u t s : ℕ} (hut : u < t) (hwin : t - L ≤ u) (hu : en u = false)
    (h : enabledOriginStep L en t = some s) : s < t - L ∧ L < t := by
  have hb := eventTimes_index_bound en hu t (L - 1) s (by rwa [← enabledOriginStep_pos hL])
  have hsu : s ≤ u := by omega
  exact enabledOriginStep_lt_clockOriginStep_of_stall_after hL en hut hu h hsu

/-- A stall older than the last `L` clocks need not skew the origin: with only clock 0 disabled,
latency 1 at clock 5 shows clock 4, exactly the clock-delay origin. -/
theorem enabledOriginStep_stall_outside_window :
    enabledOriginStep 1 (fun k => decide (k ≠ 0)) 5 = some 4 ∧ clockOriginStep 1 5 = some 4 := by
  decide

/-! ## Exact refinement of `Prim.enSem` -/

/-- The combinational value of `p` at clock `t`. -/
def primAt (p : Prim) (ins : Array (Array (Option TV))) (t : ℕ) : Option TV :=
  ((List.range p.arity).mapM fun j => (ins[j]?.bind (·[t]?)).getD none).bind p.evalComb

/-- The enable bit of `p.enSem` at clock `t` (input `p.arity`). -/
def primEn (p : Prim) (ins : Array (Array (Option TV))) (t : ℕ) : Option Bool :=
  ((ins[p.arity]?.bind (·[t]?)).getD none).map fun v => decide (v.bits % 2 = 1)

/-- The power-up fill of `p.enSem`: the clock-0 value with zero bits. -/
def primFill (p : Prim) (ins : Array (Array (Option TV))) : Option TV :=
  (primAt p ins 0).map fun v => { v with bits := 0 }

/-- The pipeline at clock `t` before its output is taken (power-up initialization at clock 0). -/
def enPipe (p : Prim) (ins : Array (Array (Option TV))) (pipe : Array (Option TV)) (t : ℕ) :
    Array (Option TV) :=
  if t = 0 then Array.replicate p.latency (primFill p ins) else pipe

/-- The pipeline update at clock `t`. -/
def enNext (p : Prim) (ins : Array (Array (Option TV))) (pipe : Array (Option TV)) (t : ℕ) :
    Array (Option TV) :=
  match primEn p ins t with
  | some true => (pipe.extract 1 p.latency).push (primAt p ins t)
  | some false => pipe
  | none => Array.replicate p.latency none

/-- One iteration of the `Prim.enSem` loop on `(pipe, out)`. -/
def enStep (p : Prim) (ins : Array (Array (Option TV)))
    (st : Array (Option TV) × Array (Option TV)) (t : ℕ) :
    Array (Option TV) × Array (Option TV) :=
  if p.latency = 0 then (st.1, st.2.push (primAt p ins t))
  else (enNext p ins (enPipe p ins st.1 t) t, st.2.push ((enPipe p ins st.1 t)[0]?.getD none))

/-- The loop state after clocks `0..T-1`. -/
def enFold (p : Prim) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Option TV) × Array (Option TV) :=
  (List.range T).foldl (enStep p ins) (#[], #[])

theorem forIn_id_yield {σ : Type} (l : List ℕ) (init : σ) (f : ℕ → σ → Id (ForInStep σ))
    (g : σ → ℕ → σ) (h : ∀ t s, f t s = pure (.yield (g s t))) :
    forIn l init f = pure (l.foldl g init) := by
  have hf : f = fun t s => pure (.yield (g s t)) := funext fun t => funext fun s => h t s
  subst hf
  exact List.forIn_pure_yield_eq_foldl _ _

theorem enSem_eq_enFold (p : Prim) (ins : Array (Array (Option TV))) (T : ℕ) :
    p.enSem ins T = #[(enFold p ins (T + 1)).2] := by
  unfold Prim.enSem enFold
  simp only [Id.run]
  rw [forIn_id_yield _ _ _ (enStep p ins)]
  · rfl
  intro t s
  by_cases hL : p.latency = 0
  · simp only [hL, ↓reduceIte, enStep]
    rfl
  · by_cases ht : t = 0
    · subst ht
      simp only [hL, ↓reduceIte, enStep, enPipe, enNext, primEn]
      generalize Option.map (fun v => decide (v.bits % 2 = 1))
        ((ins[p.arity]?.bind fun x => x[0]?).getD none) = e
      rcases e with _ | _ | _ <;> rfl
    · simp only [hL, ht, ↓reduceIte, enStep, enPipe, enNext, primEn]
      generalize Option.map (fun v => decide (v.bits % 2 = 1))
        ((ins[p.arity]?.bind fun x => x[t]?).getD none) = e
      rcases e with _ | _ | _ <;> rfl

theorem enFold_succ (p : Prim) (ins : Array (Array (Option TV))) (T : ℕ) :
    enFold p ins (T + 1) = enStep p ins (enFold p ins T) T := by
  simp [enFold, List.range_succ, List.foldl_append]

/-- The output sample `p.enSem` emits at clock `t`. -/
def enOut (p : Prim) (ins : Array (Array (Option TV))) (t : ℕ) : Option TV :=
  if p.latency = 0 then primAt p ins t
  else (enPipe p ins (enFold p ins t).1 t)[0]?.getD none

theorem enStep_snd (p : Prim) (ins : Array (Array (Option TV))) (t : ℕ) :
    (enStep p ins (enFold p ins t) t).2 = (enFold p ins t).2.push (enOut p ins t) := by
  unfold enStep enOut
  split <;> rfl

theorem enFold_out_size (p : Prim) (ins : Array (Array (Option TV))) (T : ℕ) :
    (enFold p ins T).2.size = T := by
  induction T with
  | zero => rfl
  | succ T ih => rw [enFold_succ, enStep_snd, Array.size_push, ih]

theorem enFold_out (p : Prim) (ins : Array (Array (Option TV))) {t T : ℕ} (h : t < T) :
    (enFold p ins T).2[t]? = some (enOut p ins t) := by
  induction T with
  | zero => omega
  | succ T ih =>
    rw [enFold_succ, enStep_snd, Array.getElem?_push, enFold_out_size]
    by_cases htT : t = T
    · simp [htT]
    · simp only [htT, ↓reduceIte]
      exact ih (by omega)

theorem enSem_sample (p : Prim) (ins : Array (Array (Option TV))) {t T : ℕ} (h : t ≤ T) :
    ((p.enSem ins T)[0]?.bind (·[t]?)).getD none = enOut p ins t := by
  rw [enSem_eq_enFold]
  simp [enFold_out p ins (show t < T + 1 by omega)]

theorem prim_enSem_size (p : Prim) (ins : Array (Array (Option TV))) (T : ℕ) :
    (p.enSem ins T).size = 1 ∧ ((p.enSem ins T)[0]?.getD #[]).size = T + 1 := by
  rw [enSem_eq_enFold]
  simp [enFold_out_size]

theorem prim_enSem_zero_latency (p : Prim) (ins : Array (Array (Option TV))) {t T : ℕ}
    (hL : p.latency = 0) (h : t ≤ T) :
    ((p.enSem ins T)[0]?.bind (·[t]?)).getD none = primAt p ins t := by
  rw [enSem_sample p ins h, enOut]
  simp only [hL, ↓reduceIte]

/-- The pipeline in front of clock `t`'s output. -/
def pipeAt (p : Prim) (ins : Array (Array (Option TV))) (t : ℕ) : Array (Option TV) :=
  enPipe p ins (enFold p ins t).1 t

theorem pipeAt_succ (p : Prim) (ins : Array (Array (Option TV))) (hL : p.latency ≠ 0) (t : ℕ) :
    pipeAt p ins (t + 1) = enNext p ins (pipeAt p ins t) t := by
  unfold pipeAt
  rw [enFold_succ]
  simp only [enPipe, Nat.succ_ne_zero, ↓reduceIte, enStep, hL]

theorem pipeAt_size (p : Prim) (ins : Array (Array (Option TV))) (hL : p.latency ≠ 0) (t : ℕ) :
    (pipeAt p ins t).size = p.latency := by
  induction t with
  | zero => simp [pipeAt, enPipe]
  | succ t ih =>
    rw [pipeAt_succ p ins hL, enNext]
    split
    · simp only [Array.size_push, Array.size_extract, ih]
      omega
    · exact ih
    · simp

theorem enOut_pos (p : Prim) (ins : Array (Array (Option TV))) (hL : p.latency ≠ 0) (t : ℕ) :
    enOut p ins t = (pipeAt p ins t)[0]?.getD none := by
  simp only [enOut, hL, ↓reduceIte]
  rfl

theorem enabledDelaySpec_eq {α : Type u} (L : ℕ) (fill : α) (en : ℕ → Bool) (x : ℕ → α)
    (t : ℕ) : enabledDelaySpec L fill en x t = ((enabledOriginStep L en t).map x).getD fill := by
  unfold enabledDelaySpec
  split <;> simp_all

/-- With the enable defined before clock `t`, pipeline register `i` holds the input of the
`(L - 1 - i)`-th newest enabled event (or the fill). -/
theorem pipeAt_history (p : Prim) (ins : Array (Array (Option TV))) (hL : p.latency ≠ 0)
    (en : ℕ → Bool) (t : ℕ) (hen : ∀ u < t, primEn p ins u = some (en u)) :
    ∀ i < p.latency, (pipeAt p ins t)[i]? =
      some ((((eventTimes en t)[p.latency - 1 - i]?).map (primAt p ins)).getD (primFill p ins)) := by
  induction t with
  | zero =>
    intro i hi
    simp [pipeAt, enPipe, hi]
  | succ t ih =>
    intro i hi
    have ih' := ih (fun u hu => hen u (by omega))
    have hsz := pipeAt_size p ins hL t
    rw [pipeAt_succ p ins hL, enNext, hen t (by omega), eventTimes_succ]
    cases het : en t with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih' i hi
    | true =>
      simp only [↓reduceIte, Array.getElem?_push, Array.size_extract, hsz]
      by_cases hiL : i = p.latency - 1
      · simp only [show i = min p.latency p.latency - 1 by omega, ↓reduceIte,
          show p.latency - 1 - (min p.latency p.latency - 1) = 0 by omega,
          List.getElem?_cons_zero, Option.map_some, Option.getD_some]
      · simp only [show i ≠ min p.latency p.latency - 1 by omega, ↓reduceIte,
          Array.getElem?_extract, hsz, show i < min p.latency p.latency - 1 by omega]
        rw [ih' (1 + i) (by omega),
          show p.latency - 1 - i = (p.latency - 1 - (1 + i)) + 1 by omega,
          List.getElem?_cons_succ]

/-- Exact refinement: `p.enSem` is the enabled delay of `primAt`, whenever the enable bit is
defined on every clock before `T`. -/
theorem prim_enSem_eq_enabledDelaySpec (p : Prim) (ins : Array (Array (Option TV))) (T : ℕ)
    (en : ℕ → Bool) (hen : ∀ u < T, primEn p ins u = some (en u)) {t : ℕ} (ht : t ≤ T) :
    ((p.enSem ins T)[0]?.bind (·[t]?)).getD none =
      enabledDelaySpec p.latency ((primAt p ins 0).map fun v => { v with bits := 0 }) en
        (primAt p ins) t := by
  by_cases hL : p.latency = 0
  · rw [prim_enSem_zero_latency p ins hL ht, enabledDelaySpec_eq, hL]
    simp
  rw [enSem_sample p ins ht, enOut_pos p ins hL,
    pipeAt_history p ins hL en t (fun u hu => hen u (by omega)) 0 (Nat.pos_of_ne_zero hL),
    enabledDelaySpec_eq, enabledOriginStep_pos (Nat.pos_of_ne_zero hL)]
  simp [primFill]

/-- The `AddSub` value `adder_tree` draws, from its two input streams at clock `t`. -/
def addTreeAt (a b : Array (Option TV)) (t : ℕ) : Option TV := do
  let x ← (a[t]?).getD none
  let y ← (b[t]?).getD none
  pure (Prim.addFullEval false x y)

theorem addTree_primAt (L : ℕ) (beh : Bool) (hw : String) (a b e : Array (Option TV)) (t : ℕ) :
    primAt (Prim.addTree L beh hw) #[a, b, e] t = addTreeAt a b t := by
  unfold primAt addTreeAt
  rw [show (Prim.addTree L beh hw).arity = 2 from rfl, show List.range 2 = [0, 1] from rfl]
  simp only [List.mapM_cons, List.mapM_nil]
  have h0 : (#[a, b, e][0]?.bind fun x => x[t]?) = a[t]? := rfl
  have h1 : (#[a, b, e][1]?.bind fun x => x[t]?) = b[t]? := rfl
  rw [h0, h1]
  cases a[t]?.getD none <;> cases b[t]?.getD none <;> rfl

theorem addTree_primEn (L : ℕ) (beh : Bool) (hw : String) (a b e : Array (Option TV)) (t : ℕ) :
    primEn (Prim.addTree L beh hw) #[a, b, e] t = enBit ((e[t]?).getD none) := by
  simp [primEn, enBit, Prim.arity]

/-- `adder_tree`'s enabled `AddSub`: the enabled delay of latency `L` of the sum. -/
theorem addTree_enSem_eq_enabledDelaySpec (L : ℕ) (beh : Bool) (hw : String)
    (a b enStream : Array (Option TV)) (T : ℕ) (en : ℕ → Bool)
    (hen : ∀ u < T, enBit ((enStream[u]?).getD none) = some (en u)) {t : ℕ} (ht : t ≤ T) :
    (((Prim.addTree L beh hw).enSem #[a, b, enStream] T)[0]?.bind (·[t]?)).getD none =
      enabledDelaySpec L ((addTreeAt a b 0).map fun v => { v with bits := 0 }) en
        (addTreeAt a b) t := by
  have h := prim_enSem_eq_enabledDelaySpec (Prim.addTree L beh hw) #[a, b, enStream] T en
    (fun u hu => by rw [addTree_primEn]; exact hen u hu) ht
  have hx : primAt (Prim.addTree L beh hw) #[a, b, enStream] = addTreeAt a b :=
    funext (addTree_primAt L beh hw a b enStream)
  rw [hx] at h
  simpa [Prim.latency] using h

/-! ### A missing enable poisons the pipeline -/

/-- Defined-high enables strictly after `u` and before `t`. -/
def enCountAfter (p : Prim) (ins : Array (Array (Option TV))) (u t : ℕ) : ℕ :=
  ((List.range t).filter (fun k => decide (u < k) && (primEn p ins k == some true))).length

theorem enCountAfter_succ (p : Prim) (ins : Array (Array (Option TV))) (u t : ℕ) :
    enCountAfter p ins u (t + 1) = enCountAfter p ins u t +
      if decide (u < t) && (primEn p ins t == some true) then 1 else 0 := by
  unfold enCountAfter
  rw [List.range_succ, List.filter_append, List.length_append]
  split <;> simp_all

theorem enCountAfter_base (p : Prim) (ins : Array (Array (Option TV))) (u : ℕ) :
    enCountAfter p ins u (u + 1) = 0 := by
  unfold enCountAfter
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro a ha
  simp only [List.mem_range] at ha
  simp [show ¬ u < a by omega]

theorem pipeAt_poisoned (p : Prim) (ins : Array (Array (Option TV))) (hL : p.latency ≠ 0)
    {u : ℕ} (hu : primEn p ins u = none) :
    ∀ t, u < t → ∀ i, i + enCountAfter p ins u t < p.latency → (pipeAt p ins t)[i]? = some none := by
  intro t hut
  induction t, (show u + 1 ≤ t by omega) using Nat.le_induction with
  | base =>
    intro i hi
    rw [pipeAt_succ p ins hL, enNext, hu, Array.getElem?_replicate]
    simp [show i < p.latency by omega]
  | succ n hn ih =>
    intro i hi
    have ih' := ih (by omega)
    have hsz := pipeAt_size p ins hL n
    rw [enCountAfter_succ] at hi
    rw [pipeAt_succ p ins hL, enNext]
    split
    · rename_i hen
      simp only [hen, show u < n by omega, decide_true, beq_self_eq_true, Bool.and_self,
        ↓reduceIte] at hi
      rw [Array.getElem?_push, Array.size_extract, hsz]
      simp only [show i ≠ min p.latency p.latency - 1 by omega, ↓reduceIte]
      rw [Array.getElem?_extract, hsz]
      simp only [show i < min p.latency p.latency - 1 by omega, ↓reduceIte]
      exact ih' (1 + i) (by omega)
    · rename_i hen
      simp only [hen] at hi
      exact ih' i (by simpa using hi)
    · simp [show i < p.latency by omega]

theorem prim_enSem_missing_en_poisons (p : Prim) (ins : Array (Array (Option TV))) {u t T : ℕ}
    (hL : 0 < p.latency) (hut : u < t) (htT : t ≤ T) (hu : primEn p ins u = none)
    (hcount : ((List.range t).filter
      (fun k => decide (u < k) && (primEn p ins k == some true))).length < p.latency) :
    ((p.enSem ins T)[0]?.bind (·[t]?)).getD none = none := by
  have hL' : p.latency ≠ 0 := by omega
  rw [enSem_sample p ins htT, enOut_pos p ins hL',
    pipeAt_poisoned p ins hL' hu t hut 0 (by unfold enCountAfter; omega)]
  rfl

theorem prim_enSem_even_enable_false (v : TV) (h : v.bits % 2 = 0) : enBit (some v) = some false := by
  simp [enBit, h]

end Casper.Blocks.AdderTreeFamily
