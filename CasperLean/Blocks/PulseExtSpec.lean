/- Independent event-window specification for pulse_ext.
`PulseExtWindow` contains no netlist, primitive, counter transition, or runner.
The event at r owns the half-open interval [r+1, r+L+1); power-on idle emits no
spurious startup pulse. Overlapping intervals coalesce on retrigger. -/
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.ByContra
import Lean.Elab.Tactic.Omega

namespace Casper.Blocks

def pulseExtRising (x : ℕ → Bool) (t : ℕ) : Bool :=
  x t && !(if t = 0 then false else x (t-1))

/-- The independent, input-side public contract: high iff within L clocks after a rising edge. -/
def PulseExtWindow (L : ℕ) (events : ℕ → Bool) (t : ℕ) : Prop :=
  ∃ r, r < t ∧ events r = true ∧ t ≤ r + L

/-- Identity of the most recent input event strictly before the output clock.
`none` denotes quiet idle startup prior to any rising event. -/
def pulseExtLast (events : ℕ → Bool) : ℕ → Option ℕ
  | 0 => none
  | t+1 => if events t then some t else pulseExtLast events t

def pulseExtAge (events : ℕ → Bool) (t : ℕ) : ℕ :=
  match pulseExtLast events t with
  | none => 0
  | some r => t - (r+1)

/-- A finite, executable decision of the window. -/
def pulseExtLevel (L : ℕ) (events : ℕ → Bool) (t : ℕ) : Bool :=
  (pulseExtLast events t).isSome && decide (pulseExtAge events t < L)

theorem pulseExtLast_bound (events : ℕ → Bool) (t r : ℕ)
    (h : pulseExtLast events t = some r) : r < t := by
  induction t with
  | zero => simp [pulseExtLast] at h
  | succ t ih =>
    simp only [pulseExtLast] at h
    split_ifs at h with he
    · cases h; omega
    · exact lt_trans (ih h) (by omega)

theorem pulseExtLast_event (events : ℕ → Bool) (t r : ℕ)
    (h : pulseExtLast events t = some r) : events r = true := by
  induction t with
  | zero => simp [pulseExtLast] at h
  | succ t ih =>
    simp only [pulseExtLast] at h
    split_ifs at h with he
    · cases h; exact he
    · exact ih h

theorem pulseExtLast_latest (events : ℕ → Bool) (t r : ℕ)
    (h : pulseExtLast events t = some r) :
    ∀ u, r < u → u < t → events u = false := by
  induction t with
  | zero => simp [pulseExtLast] at h
  | succ t ih =>
    simp only [pulseExtLast] at h
    split_ifs at h with he
    · cases h; intro u hu ht; omega
    · intro u hu ht
      by_cases hut : u = t
      · subst u; simpa using he
      · exact ih h u hu (by omega)

theorem pulseExtLast_none (events : ℕ → Bool) (t : ℕ) :
    pulseExtLast events t = none ↔ ∀ r, r < t → events r = false := by
  induction t with
  | zero => simp [pulseExtLast]
  | succ t ih =>
    cases he : events t
    · simp only [pulseExtLast,he,Bool.false_eq_true,↓reduceIte,ih]
      constructor
      · intro h r hr
        by_cases heq : r=t
        · simpa [heq] using he
        · exact h r (by omega)
      · intro h r hr; exact h r (by omega)
    · simp only [pulseExtLast,he,↓reduceIte,Option.some_ne_none,false_iff]
      intro h
      have := h t (by omega)
      simp [he] at this

/-- Exact input-event identity, including absence of any later event. -/
theorem pulseExtLast_iff (events : ℕ → Bool) (t r : ℕ) :
    pulseExtLast events t = some r ↔
      r < t ∧ events r = true ∧ ∀ u, r < u → u < t → events u = false := by
  constructor
  · intro h
    exact ⟨pulseExtLast_bound events t r h, pulseExtLast_event events t r h,
      pulseExtLast_latest events t r h⟩
  · rintro ⟨hrt,her,hquiet⟩
    cases hl : pulseExtLast events t with
    | none =>
      have hf := (pulseExtLast_none events t).mp hl r hrt
      simp [her] at hf
    | some k =>
      have hkt := pulseExtLast_bound events t k hl
      have hek := pulseExtLast_event events t k hl
      have hqk := pulseExtLast_latest events t k hl
      have hkr : k=r := by
        by_contra h
        rcases lt_or_gt_of_ne h with hlt | hgt
        · have := hqk r hlt hrt; simp [her] at this
        · have := hquiet k hgt hkt; simp [hek] at this
      subst k
      rfl

theorem pulseExtAge_le (events : ℕ → Bool) (t : ℕ) : pulseExtAge events t ≤ t := by
  unfold pulseExtAge
  cases pulseExtLast events t <;> simp

theorem pulseExtLast_isSome_succ (events : ℕ → Bool) (t : ℕ) :
    (pulseExtLast events (t+1)).isSome = ((pulseExtLast events t).isSome || events t) := by
  rw [pulseExtLast]
  cases events t <;> simp

theorem pulseExtAge_succ (events : ℕ → Bool) (t : ℕ) :
    pulseExtAge events (t+1) =
      if events t then 0
      else if (pulseExtLast events t).isSome then pulseExtAge events t + 1
      else 0 := by
  unfold pulseExtAge
  rw [pulseExtLast]
  cases he : events t
  · simp only [Bool.false_eq_true,↓reduceIte]
    cases hl : pulseExtLast events t with
    | none => simp
    | some r =>
      have hr := pulseExtLast_bound events t r hl
      simp only [Option.isSome_some, ↓reduceIte]
      omega
  · simp

/-- The executable decision is equivalent to the interval-union contract. -/
theorem pulseExtLevel_iff (L : ℕ) (events : ℕ → Bool) (t : ℕ) :
    pulseExtLevel L events t = true ↔ PulseExtWindow L events t := by
  unfold pulseExtLevel PulseExtWindow pulseExtAge
  cases hl : pulseExtLast events t with
  | none =>
    simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, false_iff]
    rintro ⟨r,hr,he,_⟩
    have hf := (pulseExtLast_none events t).mp hl r hr
    simp [he] at hf
  | some r =>
    have hr := pulseExtLast_bound events t r hl
    have he := pulseExtLast_event events t r hl
    have hq := pulseExtLast_latest events t r hl
    simp only [Option.isSome_some, Bool.true_and, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨r,hr,he,by omega⟩
    · rintro ⟨s,hs,hse,hend⟩
      have hsr : s ≤ r := by
        by_contra hn
        have := hq s (by omega) hs
        simp [hse] at this
      omega

/-- Every high level has a unique latest input-event owner. -/
theorem pulseExtLevel_origin (L : ℕ) (events : ℕ → Bool) (t : ℕ) :
    pulseExtLevel L events t = true ↔
      ∃ r, pulseExtLast events t = some r ∧ t ≤ r+L := by
  cases hl : pulseExtLast events t with
  | none => simp [pulseExtLevel,pulseExtAge,hl]
  | some r =>
    have hr := pulseExtLast_bound events t r hl
    simp [pulseExtLevel,pulseExtAge,hl]
    omega

def pulseExtArmed (events : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | t+1 => pulseExtArmed events t || events t

theorem pulseExtArmed_closed (events : ℕ → Bool) (t : ℕ) :
    pulseExtArmed events t = (pulseExtLast events t).isSome := by
  induction t with
  | zero => rfl
  | succ t ih => rw [pulseExtArmed, ih, pulseExtLast_isSome_succ]

/-- Mathematical counter recurrence bridging the primitive transition to history. -/
def pulseExtCount (L : ℕ) (events : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t+1 =>
    if events t then 0
    else if pulseExtArmed events t then min (pulseExtCount L events t + 1) L
    else 0

theorem pulseExtCount_closed (L : ℕ) (events : ℕ → Bool) (t : ℕ) :
    pulseExtCount L events t = min (pulseExtAge events t) L := by
  induction t with
  | zero => simp [pulseExtCount,pulseExtAge,pulseExtLast]
  | succ t ih =>
    rw [pulseExtCount, pulseExtArmed_closed, pulseExtAge_succ, ih]
    cases events t
    · cases (pulseExtLast events t).isSome <;> simp
      omega
    · simp

theorem pulseExtCount_bound (L : ℕ) (events : ℕ → Bool) (t : ℕ) :
    pulseExtCount L events t ≤ L := by rw [pulseExtCount_closed]; exact min_le_right _ _

theorem pulseExtCount_zero_when_unarmed (L : ℕ) (events : ℕ → Bool) (t : ℕ)
    (h : pulseExtArmed events t = false) : pulseExtCount L events t = 0 := by
  rw [pulseExtArmed_closed] at h
  rw [pulseExtCount_closed]
  cases hl : pulseExtLast events t with
  | none => simp [pulseExtAge, hl]
  | some _ => simp [hl] at h

theorem pulseExtCount_level (L : ℕ) (events : ℕ → Bool) (t : ℕ) :
    (pulseExtArmed events t && decide (pulseExtCount L events t ≠ L)) =
      pulseExtLevel L events t := by
  rw [pulseExtArmed_closed, pulseExtCount_closed]
  unfold pulseExtLevel
  cases (pulseExtLast events t).isSome
  · rfl
  · simp only [Bool.true_and]
    apply Bool.decide_congr
    omega

theorem pulseExtLevel_zero (events : ℕ → Bool) (t : ℕ) :
    pulseExtLevel 0 events t = false := by simp [pulseExtLevel]

theorem pulseExtLevel_startup (L : ℕ) (events : ℕ → Bool) :
    pulseExtLevel L events 0 = false := rfl

/-- Every rising event produces its complete L-clock interval unless intervals
coalesce. This unconditional input-side delivery theorem needs no fairness. -/
theorem pulseExtLevel_delivery (L : ℕ) (events : ℕ → Bool) (r t : ℕ)
    (he : events r = true) (hrt : r < t) (ht : t ≤ r + L) :
    pulseExtLevel L events t = true :=
  (pulseExtLevel_iff L events t).mpr ⟨r,hrt,he,ht⟩

/-- Exact pulse length after the latest event. Earlier history is arbitrary. -/
theorem pulseExtLevel_interval (L : ℕ) (events : ℕ → Bool) (r k : ℕ)
    (he : events r = true)
    (hq : ∀ u, r < u → u < r+1+k → events u = false) :
    pulseExtLevel L events (r+1+k) = decide (k < L) := by
  have hl : pulseExtLast events (r+1+k) = some r :=
    (pulseExtLast_iff events (r+1+k) r).mpr ⟨by omega,he,hq⟩
  simp [pulseExtLevel,pulseExtAge,hl]

theorem pulseExtLevel_quiet (L t : ℕ) :
    pulseExtLevel L (fun _ => false) t = false := by
  have hn := (pulseExtLast_none (fun _ => false) t).mpr (by simp)
  simp [pulseExtLevel,pulseExtAge,hn]

theorem pulseExtRising_quiet (t : ℕ) : pulseExtRising (fun _ => false) t = false := by
  simp [pulseExtRising]

theorem pulseExtRising_high (t : ℕ) :
    pulseExtRising (fun _ => true) t = decide (t = 0) := by
  by_cases h : t=0 <;> simp [pulseExtRising,h]

/-- Holding the input high does not keep retriggering. -/
theorem pulseExtLevel_held_high (L t : ℕ) :
    pulseExtLevel L (pulseExtRising (fun _ => true)) (t+1) = decide (t < L) := by
  simpa [Nat.add_comm] using pulseExtLevel_interval L (pulseExtRising (fun _ => true)) 0 t
    (by decide) (by intro u hu _; simp [pulseExtRising_high,show u≠0 by omega])

/-- A Boolean scalar cannot have rising edges on adjacent clocks. -/
theorem pulseExtRising_separated (x : ℕ → Bool) (t : ℕ)
    (h : pulseExtRising x t = true) : pulseExtRising x (t+1) = false := by
  have hx : x t = true := (Bool.and_eq_true_iff.mp h).1
  simp [pulseExtRising,hx]

theorem pulseExtLast_congr (a b : ℕ → Bool) (t : ℕ)
    (h : ∀ u, u < t → a u = b u) : pulseExtLast a t = pulseExtLast b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [pulseExtLast]
    rw [h t (by omega),ih (by intro u hu; exact h u (by omega))]

theorem pulseExtLevel_congr (L : ℕ) (a b : ℕ → Bool) (t : ℕ)
    (h : ∀ u, u < t → a u = b u) : pulseExtLevel L a t = pulseExtLevel L b t := by
  unfold pulseExtLevel pulseExtAge
  rw [pulseExtLast_congr a b t h]

def pulseExtImpulse (r t : ℕ) : Bool := decide (t=r)

theorem pulseExtRising_impulse (r : ℕ) : pulseExtRising (pulseExtImpulse r) = pulseExtImpulse r := by
  funext t
  by_cases htr : t=r
  · subst t
    by_cases hr : r=0
    · simp [pulseExtRising,pulseExtImpulse,hr]
    · simp [pulseExtRising,pulseExtImpulse,hr,show r-1≠r by omega]
  · simp [pulseExtRising,pulseExtImpulse,htr]

theorem pulseExtLevel_impulse_before (L r t : ℕ) (ht : t≤r) :
    pulseExtLevel L (pulseExtImpulse r) t = false := by
  have hn := (pulseExtLast_none (pulseExtImpulse r) t).mpr (by
    intro u hu; simp [pulseExtImpulse,show u≠r by omega])
  simp [pulseExtLevel,pulseExtAge,hn]

theorem pulseExtLevel_impulse_after (L r k : ℕ) :
    pulseExtLevel L (pulseExtImpulse r) (r+1+k) = decide (k<L) := by
  apply pulseExtLevel_interval
  · simp [pulseExtImpulse]
  · intro u hu _; simp [pulseExtImpulse,show u≠r by omega]

theorem pulseExtLevel_one (events : ℕ → Bool) (t : ℕ) :
    pulseExtLevel 1 events (t+1) = events t := by
  apply Bool.eq_iff_iff.mpr
  rw [pulseExtLevel_iff]
  unfold PulseExtWindow
  constructor
  · rintro ⟨r,hr,he,ht⟩
    have : r=t := by omega
    simpa [this] using he
  · intro h; exact ⟨t,by omega,h,by omega⟩

end Casper.Blocks
