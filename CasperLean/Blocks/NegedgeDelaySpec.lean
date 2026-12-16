/-
Independent input-history specification for the m2025a negedge_delay family.
The window predicate contains no circuit, interpreter, primitive or counter.
The count recurrence is an intermediate mathematical state description, proved
against event identity/age before it is connected to the executable drawing.
-/
import CasperLean.Blocks.NegedgeDelay
import Mathlib.Tactic.ByContra

namespace Casper.Blocks.NegedgeDelay

/-- Identity of the most recent event strictly before this output clock.
`none` is the startup anchor and does not claim an input event occurred. -/
def last (events : ℕ → Bool) : ℕ → Option ℕ
  | 0 => none
  | t+1 => if events t then some t else last events t

def age (events : ℕ → Bool) (t : ℕ) : ℕ :=
  match last events t with
  | none => t
  | some r => t - (r+1)

/-- An independently stated union of input-event intervals and the startup interval. -/
def EventWindow (D : ℕ) (events : ℕ → Bool) (t : ℕ) : Prop :=
  t < D ∨ ∃ r, r < t ∧ events r = true ∧ t ≤ r+D

/-- The public Boolean contract: each high input sample contributes precisely
its own inclusive interval [i,i+L], and initialization contributes [0,L-1).
Intervals combine by union; repeated highs are intentionally coalesced. -/
def Window (L : ℕ) (x : ℕ → Bool) (t : ℕ) : Prop :=
  t < L-1 ∨ ∃ i, i ≤ t ∧ x i = true ∧ t ≤ i+L

/-- Exact mathematical state recurrence for every resolved width and threshold. -/
def count (w K : ℕ) (events : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t+1 => if events t then 0 else
      if count w K events t ≤ K then (count w K events t + 1) % 2^w
      else count w K events t

def level (w K : ℕ) (x : ℕ → Bool) (t : ℕ) : Bool :=
  x t || previous x t || decide (count w K (falling x) t ≤ K)

theorem last_bound (events : ℕ → Bool) (t r : ℕ)
    (h : last events t = some r) : r < t := by
  induction t with
  | zero => simp [last] at h
  | succ t ih =>
    simp only [last] at h
    split_ifs at h with he
    · cases h; omega
    · exact lt_trans (ih h) (by omega)

theorem last_event (events : ℕ → Bool) (t r : ℕ)
    (h : last events t = some r) : events r = true := by
  induction t with
  | zero => simp [last] at h
  | succ t ih =>
    simp only [last] at h
    split_ifs at h with he
    · cases h; exact he
    · exact ih h

theorem last_latest (events : ℕ → Bool) (t r : ℕ)
    (h : last events t = some r) :
    ∀ u, r < u → u < t → events u = false := by
  induction t with
  | zero => simp [last] at h
  | succ t ih =>
    simp only [last] at h
    split_ifs at h with he
    · cases h; intro u hu ht; omega
    · intro u hu ht
      by_cases hut : u=t
      · subst u; simpa using he
      · exact ih h u hu (by omega)

theorem last_none (events : ℕ → Bool) (t : ℕ) :
    last events t = none ↔ ∀ r, r < t → events r = false := by
  induction t with
  | zero => simp [last]
  | succ t ih =>
    cases he : events t
    · simp only [last,he,Bool.false_eq_true,↓reduceIte,ih]
      constructor
      · intro h r hr
        by_cases heq : r=t
        · simpa [heq] using he
        · exact h r (by omega)
      · intro h r hr; exact h r (by omega)
    · simp only [last,he,↓reduceIte,Option.some_ne_none,false_iff]
      intro h
      have := h t (by omega)
      simp [he] at this

/-- The returned identity names an actual input event and excludes every later
event before the observation. This remains meaningful when payloads coincide. -/
theorem last_iff (events : ℕ → Bool) (t r : ℕ) :
    last events t = some r ↔
      r < t ∧ events r = true ∧ ∀ u, r < u → u < t → events u = false := by
  constructor
  · intro h
    exact ⟨last_bound events t r h,last_event events t r h,last_latest events t r h⟩
  · rintro ⟨hrt,her,hquiet⟩
    cases hl : last events t with
    | none =>
      have hf := (last_none events t).mp hl r hrt
      simp [her] at hf
    | some k =>
      have hkt := last_bound events t k hl
      have hek := last_event events t k hl
      have hqk := last_latest events t k hl
      have hkr : k=r := by
        by_contra h
        rcases lt_or_gt_of_ne h with hlt | hgt
        · have := hqk r hlt hrt; simp [her] at this
        · have := hquiet k hgt hkt; simp [hek] at this
      subst k
      rfl

theorem age_le (events : ℕ → Bool) (t : ℕ) : age events t ≤ t := by
  unfold age
  cases last events t <;> simp

theorem age_succ (events : ℕ → Bool) (t : ℕ) :
    age events (t+1) = if events t then 0 else age events t + 1 := by
  unfold age
  rw [last]
  cases he : events t
  · simp only [Bool.false_eq_true,↓reduceIte]
    cases hl : last events t with
    | none => rfl
    | some r =>
      have hr := last_bound events t r hl
      simp only
      omega
  · simp

theorem age_window_iff (D : ℕ) (events : ℕ → Bool) (t : ℕ) :
    age events t < D ↔ EventWindow D events t := by
  unfold EventWindow age
  cases hl : last events t with
  | none =>
    constructor
    · exact Or.inl
    · rintro (h | ⟨r,hr,he,_⟩)
      · exact h
      · have hf := (last_none events t).mp hl r hr
        simp [he] at hf
  | some r =>
    have hr := last_bound events t r hl
    have he := last_event events t r hl
    have hq := last_latest events t r hl
    simp only
    constructor
    · intro h; exact Or.inr ⟨r,hr,he,by omega⟩
    · rintro (h | ⟨s,hs,hse,hend⟩)
      · omega
      · have hsr : s ≤ r := by
          by_contra hn
          have := hq s (by omega) hs
          simp [hse] at this
        omega

theorem count_bound (w K : ℕ) (events : ℕ → Bool) (t : ℕ) :
    count w K events t < 2^w := by
  have hp : 0 < 2^w := Nat.two_pow_pos w
  induction t with
  | zero => simpa [count] using hp
  | succ t ih =>
    rw [count]
    split_ifs
    · exact hp
    · exact Nat.mod_lt _ hp
    · exact ih

/-- Below the wrap threshold, the actual enabled recurrence saturates exactly
one above K; every event resets it, even while it is held. -/
theorem count_nonwrapping (w K : ℕ) (events : ℕ → Bool) (t : ℕ)
    (hK : K+1 < 2^w) :
    count w K events t = min (age events t) (K+1) := by
  induction t with
  | zero => simp [count,age,last]
  | succ t ih =>
    rw [count,age_succ,ih]
    cases events t <;> simp only [Bool.false_eq_true,↓reduceIte,Nat.zero_min]
    split_ifs with hc
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · omega

/-- At the largest representable threshold, enable never falls and the
counter wraps. This includes the zero-width resolved model. -/
theorem count_wrapping (w : ℕ) (events : ℕ → Bool) (t : ℕ) :
    count w (2^w-1) events t = age events t % 2^w := by
  have hp : 0 < 2^w := Nat.two_pow_pos w
  induction t with
  | zero => simp [count,age,last]
  | succ t ih =>
    rw [count,age_succ,ih]
    cases events t <;> simp only [Bool.false_eq_true,↓reduceIte,Nat.zero_mod]
    have hb : age events t % 2^w ≤ 2^w-1 := by
      have := Nat.mod_lt (age events t) hp
      omega
    rw [if_pos hb]
    simp [Nat.add_mod]

/-- Exhaustive resolved-threshold partition. No finite-width state case is
excluded: below the top threshold it saturates, and at the top it wraps. -/
theorem count_closed (w K : ℕ) (events : ℕ → Bool) (t : ℕ) (hK : K < 2^w) :
    count w K events t =
      if K+1 < 2^w then min (age events t) (K+1) else age events t % 2^w := by
  split_ifs with h
  · exact count_nonwrapping w K events t h
  · have heq : K=2^w-1 := by omega
    subst K
    exact count_wrapping w events t

theorem count_zero_width (K : ℕ) (events : ℕ → Bool) (t : ℕ) :
    count 0 K events t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [count,ih]

theorem count_prefix (w K : ℕ) (a b : ℕ → Bool) (t : ℕ)
    (h : ∀ u, u < t → a u = b u) :
    count w K a t = count w K b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [count,count,h t (by omega),ih (by intro u hu; exact h u (by omega))]

/-- Reset wins even when the comparator has disabled counting. -/
theorem count_on_event (w K : ℕ) (events : ℕ → Bool) (t : ℕ)
    (h : events t = true) : count w K events (t+1) = 0 := by simp [count,h]

theorem count_disabled (w K : ℕ) (events : ℕ → Bool) (t : ℕ)
    (he : events t = false) (hc : K < count w K events t) :
    count w K events (t+1) = count w K events t := by
  simp [count,he,show ¬count w K events t ≤ K by omega]

/-- Finite prefixes agree whenever all visible input samples agree. Extending
a trace never changes a result already computed at an earlier clock. -/
theorem level_prefix (w K : ℕ) (a b : ℕ → Bool) (t : ℕ)
    (h : ∀ u, u ≤ t → a u = b u) : level w K a t = level w K b t := by
  have hp : previous a t = previous b t := by
    simp only [previous]
    rw [h (t-1) (by omega)]
  have he : ∀ u, u < t → falling a u = falling b u := by
    intro u hu
    simp only [falling,previous]
    rw [h u (by omega),h (u-1) (by omega)]
  unfold level
  rw [h t le_rfl,hp,count_prefix w K (falling a) (falling b) t he]

theorem level_eventWindow (w K : ℕ) (x : ℕ → Bool) (t : ℕ)
    (hK : K+1 < 2^w) :
    level w K x t = true ↔
      x t = true ∨ previous x t = true ∨ EventWindow (K+1) (falling x) t := by
  unfold level
  rw [count_nonwrapping w K (falling x) t hK]
  simp only [Bool.or_eq_true,decide_eq_true_eq,or_assoc]
  have h : min (age (falling x) t) (K+1) ≤ K ↔ age (falling x) t < K+1 := by omega
  rw [h,age_window_iff]

theorem falling_identity (x : ℕ → Bool) (r : ℕ)
    (h : falling x r = true) :
    0 < r ∧ x r = false ∧ x (r-1) = true := by
  have he := Bool.and_eq_true_iff.mp h
  have hr : 0 < r := by
    by_contra hn
    have hz : r=0 := by omega
    simp [previous,hz] at he
  refine ⟨hr,?_,?_⟩
  · simpa using he.1
  · simpa [previous,show r≠0 by omega] using he.2

/-- Every earlier high either persists to the observation or has an actual
falling transition between it and that observation. -/
theorem high_or_falling (x : ℕ → Bool) (i t : ℕ)
    (hi : x i = true) (hit : i ≤ t) :
    x t = true ∨ ∃ r, i < r ∧ r ≤ t ∧ falling x r = true := by
  induction t generalizing i with
  | zero =>
    have hiz : i=0 := by omega
    subst i
    exact Or.inl hi
  | succ t ih =>
    cases ht : x (t+1)
    · have hit' : i ≤ t := by
        by_contra hn
        have heq : i=t+1 := by omega
        subst i
        simp [ht] at hi
      rcases ih i hi hit' with hx | ⟨r,hir,hrt,hf⟩
      · exact Or.inr ⟨t+1,by omega,le_rfl,by simp [falling,previous,ht,hx]⟩
      · exact Or.inr ⟨r,hir,by omega,hf⟩
    · exact Or.inl rfl

theorem mixed_window_iff (L : ℕ) (x : ℕ → Bool) (t : ℕ) (hL : 1 ≤ L) :
    (x t = true ∨ previous x t = true ∨ EventWindow (L-1) (falling x) t) ↔
      Window L x t := by
  constructor
  · rintro (hn | hp | hs | ⟨r,hrt,hf,hend⟩)
    · exact Or.inr ⟨t,le_rfl,hn,by omega⟩
    · have ht : 0 < t := by
        by_contra hn
        have hz : t=0 := by omega
        simp [previous,hz] at hp
      exact Or.inr ⟨t-1,by omega,by simpa [previous,show t≠0 by omega] using hp,by omega⟩
    · exact Or.inl hs
    · obtain ⟨hr,hnow,hprev⟩ := falling_identity x r hf
      exact Or.inr ⟨r-1,by omega,hprev,by omega⟩
  · rintro (hs | ⟨i,hit,hi,hend⟩)
    · exact Or.inr (Or.inr (Or.inl hs))
    · by_cases hn : x t = true
      · exact Or.inl hn
      · by_cases hp : previous x t = true
        · exact Or.inr (Or.inl hp)
        · obtain hn' | ⟨r,hir,hrt,hf⟩ := high_or_falling x i t hi hit
          · exact False.elim (hn hn')
          · have hrt' : r < t := by
              by_contra h
              have heq : r=t := by omega
              subst r
              have := (Bool.and_eq_true_iff.mp hf).2
              exact hp this
            exact Or.inr (Or.inr (Or.inr ⟨r,hrt',hf,by omega⟩))

/-- Complete input-only history contract for every positive supported pulse
length, every compatible width, every clock, and every Boolean history. -/
theorem level_window (L w : ℕ) (x : ℕ → Bool) (t : ℕ)
    (hL : 3 ≤ L) (hw : L < 2^w) :
    level w (L-2) x t = true ↔ Window L x t := by
  rw [level_eventWindow w (L-2) x t (by omega)]
  rw [show L-2+1=L-1 by omega]
  exact mixed_window_iff L x t (by omega)

/-- Useful input-side progress: every high sample contributes every clock of
its full interval, with no fairness or output-presence hypothesis. -/
theorem level_delivery (L w : ℕ) (x : ℕ → Bool) (i t : ℕ)
    (hL : 3 ≤ L) (hw : L < 2^w) (hi : x i = true)
    (hit : i ≤ t) (hend : t ≤ i+L) : level w (L-2) x t = true :=
  (level_window L w x t hL hw).mpr (Or.inr ⟨i,hit,hi,hend⟩)

/-- Exact drain/absence condition, dual to unconditional interval delivery. -/
theorem level_false_iff (L w : ℕ) (x : ℕ → Bool) (t : ℕ)
    (hL : 3 ≤ L) (hw : L < 2^w) :
    level w (L-2) x t = false ↔
      L-1 ≤ t ∧ ∀ i, i ≤ t → x i = true → i+L < t := by
  constructor
  · intro hf
    have hn : ¬Window L x t := by
      intro hp
      have ht := (level_window L w x t hL hw).mpr hp
      simp [hf] at ht
    constructor
    · by_contra h
      exact hn (Or.inl (by omega))
    · intro i hit hi
      by_contra h
      exact hn (Or.inr ⟨i,hit,hi,by omega⟩)
  · rintro ⟨hs,hquiet⟩
    cases he : level w (L-2) x t
    · rfl
    · have hp := (level_window L w x t hL hw).mp he
      rcases hp with hp | ⟨i,hit,hi,hend⟩
      · omega
      · have := hquiet i hit hi
        omega

theorem level_high (w K : ℕ) (x : ℕ → Bool) (t : ℕ)
    (h : x t = true) : level w K x t = true := by simp [level,h]

theorem level_held_high (w K t : ℕ) :
    level w K (fun _ => true) t = true := level_high w K _ t rfl

theorem level_quiet (L w t : ℕ) (hL : 3 ≤ L) (hw : L < 2^w) :
    level w (L-2) (fun _ => false) t = true ↔ t < L-1 := by
  rw [level_window L w _ t hL hw]
  simp [Window]

theorem level_single (L w i t : ℕ) (hL : 3 ≤ L) (hw : L < 2^w) :
    level w (L-2) (fun u => decide (u=i)) t = true ↔
      t < L-1 ∨ (i ≤ t ∧ t ≤ i+L) := by
  rw [level_window L w _ t hL hw]
  simp only [Window,decide_eq_true_eq]
  constructor
  · rintro (hs | ⟨j,hjt,hji,hend⟩)
    · exact Or.inl hs
    · subst j; exact Or.inr ⟨hjt,hend⟩
  · rintro (hs | ⟨hit,hend⟩)
    · exact Or.inl hs
    · exact Or.inr ⟨i,hit,rfl,hend⟩

/-- The saturated-constant configuration never drops its output: its enabled
counter wraps below the comparator threshold. This is retained as actual
resolved-model behavior, not silently repaired into a finite delay. -/
theorem level_saturated (w : ℕ) (x : ℕ → Bool) (t : ℕ) :
    level w (2^w-1) x t = true := by
  have hc := count_bound w (2^w-1) (falling x) t
  have hk : count w (2^w-1) (falling x) t ≤ 2^w-1 := by omega
  simp [level,hk]

theorem level_zero_width (K : ℕ) (x : ℕ → Bool) (t : ℕ) :
    level 0 K x t = true := by simp [level,count_zero_width]

theorem last_falling_identity (x : ℕ → Bool) (t r : ℕ)
    (h : last (falling x) t = some r) :
    0 < r ∧ r < t ∧ x r = false ∧ x (r-1) = true ∧
      ∀ u, r < u → u < t → falling x u = false := by
  obtain ⟨hr,hx,hp⟩ := falling_identity x r (last_event (falling x) t r h)
  exact ⟨hr,last_bound (falling x) t r h,hx,hp,last_latest (falling x) t r h⟩

end Casper.Blocks.NegedgeDelay
