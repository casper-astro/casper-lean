import Std

/-!
# Clocked read-before-write RAM for the pinned PFB `tap_async`

The redrawn SID 38 counter and RAM write share the `dvin` enable, while the current address is read before that write. The separate RAM
readout pipeline has the resolved latency B. Provenance is ghost metadata:
`none` decodes as initialized zero storage, not as the physical `dv_out` pin.
The independent `LatestWrite` predicate quantifies over input clocks and does
not execute the finite memory. All theorems include depth one.
-/

namespace CasperLean.TapAsync.Memory

universe u

/-- Positive resolved RAM depth; depth one retains the zero-address-width boundary. -/
structure Params where
  capacity : Nat
  capacity_pos : 0 < capacity
  bramLatency : Nat

/-- Clock index and payload; clock identity prevents equal values hiding stale reads. -/
abbrev Event (α : Type u) := Nat × α

namespace Pipeline

/-- A finite bank of simultaneous, every-clock registers. -/
abbrev Registers (n : Nat) (α : Type u) := Fin n → α

def initial (n : Nat) (zero : α) : Registers n α := fun _ => zero

def shift {n : Nat} (s : Registers n α) (x : α) : Registers n α := fun i =>
  if h : i.val = 0 then x else s ⟨i.val - 1, by have := i.isLt; omega⟩

def states (n : Nat) (zero : α) (input : Nat → α) : Nat → Registers n α
  | 0 => initial n zero
  | t + 1 => shift (states n zero input t) (input t)

/-- Exact content of every register, independently indexed by input clock. -/
theorem states_closed (n : Nat) (zero : α) (input : Nat → α) (t : Nat)
    (i : Fin n) : states n zero input t i =
      if i.val < t then input (t - 1 - i.val) else zero := by
  induction t generalizing i with
  | zero => simp [states, initial]
  | succ t ih =>
    change (if h : i.val = 0 then input t
      else states n zero input t ⟨i.val - 1, by have := i.isLt; omega⟩) = _
    by_cases hi : i.val = 0
    · simp [hi]
    · rw [dite_eq_right hi, ih]
      have hcmp : (i.val - 1 < t) ↔ (i.val < t + 1) := by omega
      have hindex : t - 1 - (i.val - 1) = t + 1 - 1 - i.val := by omega
      simp only [hcmp, hindex]

/-- Zero latency is an ordinary combinational bypass. -/
def read {n : Nat} (s : Registers n α) (current : α) : α :=
  if h : n = 0 then current else s ⟨n - 1, by omega⟩

theorem read_states (n : Nat) (zero : α) (input : Nat → α) (t : Nat) :
    read (states n zero input t) (input t) =
      if n ≤ t then input (t - n) else zero := by
  by_cases hn : n = 0
  · subst n
    simp [read]
  · unfold read
    rw [dite_eq_right hn, states_closed]
    have hcmp : (n - 1 < t) ↔ (n ≤ t) := by omega
    have hindex : t - 1 - (n - 1) = t - n := by omega
    simp only [hcmp, hindex]

def run (n : Nat) (zero : α) (input : Nat → α) (t : Nat) : α :=
  read (states n zero input t) (input t)

theorem run_contract (n : Nat) (zero : α) (input : Nat → α) (t : Nat) :
    run n zero input t = if n ≤ t then input (t - n) else zero :=
  read_states n zero input t

theorem delivery (n : Nat) (zero : α) (input : Nat → α) (k : Nat) :
    run n zero input (k + n) = input k := by
  rw [run_contract, ite_eq_left (by omega)]
  simp

theorem startup (n : Nat) (zero : α) (input : Nat → α) (t : Nat) (h : t < n) :
    run n zero input t = zero := by
  rw [run_contract, ite_eq_right (by omega)]

theorem states_prefix (n : Nat) (zero : α) (a b : Nat → α) (t : Nat)
    (h : ∀ k, k < t → a k = b k) : states n zero a t = states n zero b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [states, states, ih (fun k hk => h k (by omega)), h t (by omega)]

theorem run_prefix (n : Nat) (zero : α) (a b : Nat → α) (t : Nat)
    (h : ∀ k, k ≤ t → a k = b k) : run n zero a t = run n zero b t := by
  rw [run_contract, run_contract]
  by_cases hn : n ≤ t
  · simp only [ite_eq_left hn]
    exact h _ (by omega)
  · simp only [ite_eq_right hn]

end Pipeline

structure RingState (p : Params) (α : Type u) where
  address : Fin p.capacity
  cells : Fin p.capacity → Option (Event α)

def ringInitial (p : Params) : RingState p α :=
  ⟨⟨0, p.capacity_pos⟩, fun _ => none⟩

/-- The finite unsigned address counter wraps on accepted samples. -/
def advance (p : Params) (a : Fin p.capacity) : Fin p.capacity :=
  ⟨(a.val + 1) % p.capacity, Nat.mod_lt _ p.capacity_pos⟩

def ringStep (p : Params) (s : RingState p α) (enable : Bool)
    (event : Nat) (x : α) : RingState p α :=
  ⟨if enable then advance p s.address else s.address,
    fun i => if enable = true ∧ s.address = i then some (event, x) else s.cells i⟩

def ringStates (p : Params) (enable : Nat → Bool) (input : Nat → α) :
    Nat → RingState p α
  | 0 => ringInitial p
  | t + 1 => ringStep p (ringStates p enable input t) (enable t) t (input t)

def phase (p : Params) (t : Nat) : Nat := t % p.capacity

def phaseIndex (p : Params) (t : Nat) : Fin p.capacity :=
  ⟨phase p t, Nat.mod_lt t p.capacity_pos⟩

theorem phase_lt (p : Params) (t : Nat) : phase p t < p.capacity :=
  Nat.mod_lt t p.capacity_pos

theorem phase_le (p : Params) (t : Nat) : phase p t ≤ t := Nat.mod_le t p.capacity

theorem phase_small (p : Params) (t : Nat) (h : t < p.capacity) : phase p t = t :=
  Nat.mod_eq_of_lt h

theorem phase_add_capacity (p : Params) (t : Nat) :
    phase p (t + p.capacity) = phase p t := by simp [phase]

theorem phase_succ (p : Params) (t : Nat) :
    phase p (t + 1) =
      if phase p t + 1 < p.capacity then phase p t + 1 else 0 := by
  by_cases hcap : p.capacity = 1
  · simp [phase, hcap, Nat.mod_one]
  · have hone : 1 < p.capacity := by have := p.capacity_pos; omega
    calc
      phase p (t + 1) = (phase p t + 1) % p.capacity := by
        unfold phase
        rw [Nat.add_mod, Nat.mod_eq_of_lt hone]
      _ = if phase p t + 1 < p.capacity then phase p t + 1 else 0 := by
        by_cases h : phase p t + 1 < p.capacity
        · rw [ite_eq_left h, Nat.mod_eq_of_lt h]
        · have heq : phase p t + 1 = p.capacity := by have := phase_lt p t; omega
          rw [ite_eq_right h, heq, Nat.mod_self]

/-- Number of accepted inputs strictly before the given clock. -/
def accepted (e : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t+1 => if e t then accepted e t + 1 else accepted e t

theorem accepted_dense (t : Nat) : accepted (fun _ => true) t = t := by
  induction t <;> simp_all [accepted]

theorem accepted_mono (e : Nat → Bool) {i j : Nat} (h : i ≤ j) :
    accepted e i ≤ accepted e j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i; exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · exact he ▸ Nat.le_refl _
    have := ih (by omega)
    rw [accepted]; split <;> omega

theorem accepted_strict (e : Nat → Bool) {i j : Nat} (hi : e i = true) (h : i < j) :
    accepted e i < accepted e j := by
  have hm := accepted_mono e (show i+1 ≤ j from h)
  rw [accepted, ite_eq_left hi] at hm
  exact hm

theorem accepted_exists (e : Nat → Bool) (t r : Nat) (hr : r < accepted e t) :
    ∃ k, k < t ∧ e k = true ∧ accepted e k = r := by
  induction t with
  | zero => simp [accepted] at hr
  | succ t ih =>
    rw [accepted] at hr
    by_cases h : r < accepted e t
    · obtain ⟨k,hk,he,ha⟩ := ih h
      exact ⟨k,by omega,he,ha⟩
    split at hr
    · exact ⟨t,by omega,by assumption,by omega⟩
    · omega

theorem ring_address (p : Params) (enable : Nat → Bool) (input : Nat → α)
    (t : Nat) : (ringStates p enable input t).address.val = phase p (accepted enable t) := by
  induction t with
  | zero => simp [ringStates, ringInitial, phase, accepted]
  | succ t ih =>
    cases he : enable t <;> simp only [ringStates,ringStep,accepted,he,↓reduceIte,
      Bool.false_eq_true,advance,ih]
    simp [phase,Nat.add_mod]

theorem ring_address_index (p : Params) (enable : Nat → Bool) (input : Nat → α)
    (t : Nat) : (ringStates p enable input t).address = phaseIndex p (accepted enable t) :=
  Fin.ext (ring_address p enable input t)

def WriteAt (p : Params) (enable : Nat → Bool) (k : Nat) (i : Fin p.capacity) : Prop :=
  enable k = true ∧ phase p (accepted enable k) = i.val

instance (p : Params) (enable : Nat → Bool) (k : Nat) (i : Fin p.capacity) :
    Decidable (WriteAt p enable k i) :=
  inferInstanceAs (Decidable (enable k = true ∧ phase p (accepted enable k) = i.val))

def LatestWrite (p : Params) (enable : Nat → Bool) (t : Nat)
    (i : Fin p.capacity) (k : Nat) : Prop :=
  k < t ∧ WriteAt p enable k i ∧
    ∀ j, k < j → j < t → ¬ WriteAt p enable j i

theorem latest_write_succ (p : Params) (enable : Nat → Bool) (t k : Nat)
    (i : Fin p.capacity) :
    LatestWrite p enable (t + 1) i k ↔
      (k = t ∧ WriteAt p enable t i) ∨
        (LatestWrite p enable t i k ∧ ¬ WriteAt p enable t i) := by
  constructor
  · rintro ⟨hkt, hk, hlast⟩
    by_cases he : k = t
    · subst k
      exact Or.inl ⟨rfl, hk⟩
    · have hlt : k < t := by omega
      exact Or.inr ⟨⟨hlt, hk, fun j hkj hjt => hlast j hkj (by omega)⟩,
        hlast t hlt (by omega)⟩
  · rintro (⟨rfl, hw⟩ | ⟨⟨hkt, hk, hlast⟩, hnow⟩)
    · exact ⟨by omega, hw, by intro j htj hjt; omega⟩
    · refine ⟨by omega, hk, ?_⟩
      intro j hkj hjt
      by_cases he : j = t
      · simpa [he] using hnow
      · exact hlast j hkj (by omega)

theorem ring_cell_succ (p : Params) (enable : Nat → Bool) (input : Nat → α)
    (t : Nat) (i : Fin p.capacity) :
    (ringStates p enable input (t + 1)).cells i =
      if WriteAt p enable t i then some (t, input t)
      else (ringStates p enable input t).cells i := by
  have haddr : ((ringStates p enable input t).address = i) ↔ (phase p (accepted enable t) = i.val) := by
    constructor
    · intro h
      exact (ring_address p enable input t).symm.trans (congrArg Fin.val h)
    · intro h
      exact Fin.ext ((ring_address p enable input t).trans h)
  simp only [ringStates, ringStep, haddr, WriteAt]
  rfl

/-- Every stored event is exactly the last enabled write to that address. -/
theorem ring_cells_some_iff (p : Params) (enable : Nat → Bool) (input : Nat → α)
    (t : Nat) (i : Fin p.capacity) (k : Nat) (x : α) :
    (ringStates p enable input t).cells i = some (k, x) ↔
      LatestWrite p enable t i k ∧ x = input k := by
  induction t generalizing k x with
  | zero => simp [ringStates, ringInitial, LatestWrite]
  | succ t ih =>
    rw [ring_cell_succ, latest_write_succ]
    by_cases hw : WriteAt p enable t i
    · rw [ite_eq_left hw]
      simp only [hw, and_true, not_true_eq_false, and_false, or_false,
        Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨hk, hx⟩
        subst k
        exact ⟨rfl, hx.symm⟩
      · rintro ⟨hk, hx⟩
        subst k
        exact ⟨rfl, hx.symm⟩
    · rw [ite_eq_right hw, ih]
      simp [hw]

/-- Initialized zero provenance persists exactly when no enabled write occurred. -/
theorem ring_cells_none_iff (p : Params) (enable : Nat → Bool) (input : Nat → α)
    (t : Nat) (i : Fin p.capacity) :
    (ringStates p enable input t).cells i = none ↔
      ∀ k, k < t → ¬ WriteAt p enable k i := by
  induction t with
  | zero => simp [ringStates, ringInitial]
  | succ t ih =>
    rw [ring_cell_succ]
    by_cases hw : WriteAt p enable t i
    · rw [ite_eq_left hw]
      constructor
      · intro h
        cases h
      · intro h
        exact False.elim (h t (by omega) hw)
    · rw [ite_eq_right hw, ih]
      constructor
      · intro h k hkt
        by_cases he : k = t
        · simpa [he] using hw
        · exact h k (by omega)
      · intro h k hkt
        exact h k (by omega)

def preedgeRead (p : Params) (enable : Nat → Bool) (input : Nat → α)
    (t : Nat) : Option (Event α) :=
  (ringStates p enable input t).cells (ringStates p enable input t).address

/-- Read-before-write selects a strictly earlier event at the current clock phase. -/
theorem preedge_read_contract (p : Params) (enable : Nat → Bool) (input : Nat → α)
    (t k : Nat) (x : α) :
    preedgeRead p enable input t = some (k, x) ↔
      LatestWrite p enable t (phaseIndex p (accepted enable t)) k ∧ x = input k := by
  unfold preedgeRead
  rw [ring_address_index, ring_cells_some_iff]

theorem preedge_read_none (p : Params) (enable : Nat → Bool) (input : Nat → α)
    (t : Nat) : preedgeRead p enable input t = none ↔
      ∀ k, k < t → ¬ WriteAt p enable k (phaseIndex p (accepted enable t)) := by
  unfold preedgeRead
  rw [ring_address_index, ring_cells_none_iff]

theorem ringStates_prefix (p : Params) (ea eb : Nat → Bool) (a b : Nat → α)
    (t : Nat) (he : ∀ k, k < t → ea k = eb k) (hx : ∀ k, k < t → a k = b k) :
    ringStates p ea a t = ringStates p eb b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [ringStates, ringStates, ih (fun k hk => he k (by omega))
      (fun k hk => hx k (by omega)), he t (by omega), hx t (by omega)]

theorem preedge_prefix (p : Params) (ea eb : Nat → Bool) (a b : Nat → α)
    (t : Nat) (he : ∀ k, k < t → ea k = eb k) (hx : ∀ k, k < t → a k = b k) :
    preedgeRead p ea a t = preedgeRead p eb b t := by
  unfold preedgeRead
  rw [ringStates_prefix p ea eb a b t he hx]

structure State (p : Params) (α : Type u) where
  ram : RingState p α
  readout : Pipeline.Registers p.bramLatency (Option (Event α))

def initial (p : Params) : State p α :=
  ⟨ringInitial p, Pipeline.initial p.bramLatency none⟩

def transition (p : Params) (s : State p α) (enable : Bool)
    (event : Nat) (x : α) : State p α :=
  ⟨ringStep p s.ram enable event x,
    Pipeline.shift s.readout (s.ram.cells s.ram.address)⟩

def states (p : Params) (enable : Nat → Bool) (input : Nat → α) (t : Nat) : State p α :=
  ⟨ringStates p enable input t,
    Pipeline.states p.bramLatency none (preedgeRead p enable input) t⟩

theorem states_zero (p : Params) (enable : Nat → Bool) (input : Nat → α) :
    states p enable input 0 = initial p := rfl

theorem states_succ (p : Params) (enable : Nat → Bool) (input : Nat → α) (t : Nat) :
    states p enable input (t + 1) =
      transition p (states p enable input t) (enable t) t (input t) := rfl

/-- The public memory output ignores current write enable; a zero-latency read is old RAM. -/
def observe (p : Params) (s : State p α) : Option (Event α) :=
  Pipeline.read s.readout (s.ram.cells s.ram.address)

def run (p : Params) (enable : Nat → Bool) (input : Nat → α) (t : Nat) : Option (Event α) :=
  observe p (states p enable input t)

/-- Every individual readout register has its exact pre-edge read clock. -/
theorem readout_registers (p : Params) (enable : Nat → Bool) (input : Nat → α)
    (t : Nat) (i : Fin p.bramLatency) :
    (states p enable input t).readout i =
      if i.val < t then preedgeRead p enable input (t - 1 - i.val) else none :=
  Pipeline.states_closed p.bramLatency none (preedgeRead p enable input) t i

theorem run_readout (p : Params) (enable : Nat → Bool) (input : Nat → α) (t : Nat) :
    run p enable input t =
      if p.bramLatency ≤ t then preedgeRead p enable input (t - p.bramLatency) else none :=
  Pipeline.read_states p.bramLatency none (preedgeRead p enable input) t

/-- Principal arbitrary-history RAM result, with no child-correctness assumptions. -/
theorem run_contract (p : Params) (enable : Nat → Bool) (input : Nat → α)
    (t k : Nat) (x : α) :
    run p enable input t = some (k, x) ↔
      p.bramLatency ≤ t ∧
      LatestWrite p enable (t - p.bramLatency) (phaseIndex p (accepted enable (t - p.bramLatency))) k ∧
      x = input k := by
  rw [run_readout]
  by_cases hb : p.bramLatency ≤ t
  · rw [ite_eq_left hb, preedge_read_contract]
    simp [hb]
  · rw [ite_eq_right hb]
    simp [hb]

theorem run_none_contract (p : Params) (enable : Nat → Bool) (input : Nat → α)
    (t : Nat) : run p enable input t = none ↔
      p.bramLatency > t ∨
        (∀ k, k < t - p.bramLatency →
          ¬ WriteAt p enable k (phaseIndex p (accepted enable (t - p.bramLatency)))) := by
  rw [run_readout]
  by_cases hb : p.bramLatency ≤ t
  · rw [ite_eq_left hb, preedge_read_none]
    simp [Nat.not_lt.mpr hb]
  · rw [ite_eq_right hb]
    simp [Nat.lt_of_not_ge hb]

theorem no_spurious_event (p : Params) (enable : Nat → Bool) (input : Nat → α)
    (t k : Nat) (x : α) (h : run p enable input t = some (k, x)) :
    k < t - p.bramLatency ∧ enable k = true ∧ x = input k := by
  have hc := (run_contract p enable input t k x).mp h
  exact ⟨hc.2.1.1, hc.2.1.2.1.1, hc.2.2⟩

theorem same_clock_not_visible (p : Params) (enable : Nat → Bool) (input : Nat → α)
    (k : Nat) (x : α) : run p enable input (k + p.bramLatency) ≠ some (k, x) := by
  intro h
  have hc := no_spurious_event p enable input (k + p.bramLatency) k x h
  omega

/-- Absence of provenance decodes to the represented physical zero initial value. -/
def payload (zero : α) : Option (Event α) → α
  | none => zero
  | some (_, x) => x

theorem payload_some (zero : α) (k : Nat) (x : α) : payload zero (some (k, x)) = x := rfl

theorem payload_none (zero : α) : payload zero none = zero := rfl

theorem states_prefix (p : Params) (ea eb : Nat → Bool) (a b : Nat → α)
    (t : Nat) (he : ∀ k, k < t → ea k = eb k) (hx : ∀ k, k < t → a k = b k) :
    states p ea a t = states p eb b t := by
  have hr := ringStates_prefix p ea eb a b t he hx
  have hp : Pipeline.states p.bramLatency none (preedgeRead p ea a) t =
      Pipeline.states p.bramLatency none (preedgeRead p eb b) t := by
    apply Pipeline.states_prefix
    intro k hkt
    exact preedge_prefix p ea eb a b k (fun j hj => he j (by omega))
      (fun j hj => hx j (by omega))
  simp only [states, hr, hp]

theorem prefix_consistency (p : Params) (ea eb : Nat → Bool) (a b : Nat → α)
    (t : Nat) (he : ∀ k, k < t → ea k = eb k) (hx : ∀ k, k < t → a k = b k) :
    run p ea a t = run p eb b t := by
  unfold run
  rw [states_prefix p ea eb a b t he hx]

/-- Independent dense-write formula for every address, including initial fill. -/
def denseCell (p : Params) (input : Nat → α) (t : Nat) (i : Fin p.capacity) :
    Option (Event α) :=
  if i.val < phase p t then
    some (t - phase p t + i.val, input (t - phase p t + i.val))
  else if p.capacity ≤ t then
    some (t - phase p t - p.capacity + i.val,
      input (t - phase p t - p.capacity + i.val))
  else none

theorem dense_cells (p : Params) (input : Nat → α) (t : Nat) (i : Fin p.capacity) :
    (ringStates p (fun _ => true) input t).cells i = denseCell p input t i := by
  induction t with
  | zero => simp [ringStates, ringInitial, denseCell, phase, Nat.not_le.mpr p.capacity_pos]
  | succ t ih =>
    rw [ring_cell_succ]
    simp only [WriteAt, true_and,accepted_dense]
    have hphase := phase_lt p t
    have hle := phase_le p t
    have hiBound := i.isLt
    by_cases hi : i.val = phase p t
    · rw [ite_eq_left hi.symm]
      unfold denseCell
      rw [phase_succ]
      by_cases hn : phase p t + 1 < p.capacity
      · rw [ite_eq_left hn, ite_eq_left (by omega : i.val < phase p t + 1)]
        have hindex : t + 1 - (phase p t + 1) + i.val = t := by omega
        rw [hindex]
      · have hr : phase p t + 1 = p.capacity := by omega
        rw [ite_eq_right hn, ite_eq_right (by omega : ¬i.val < 0), ite_eq_left (by omega : p.capacity ≤ t + 1)]
        have hindex : t + 1 - 0 - p.capacity + i.val = t := by omega
        rw [hindex]
    · rw [ite_eq_right (Ne.symm hi), ih]
      unfold denseCell
      rw [phase_succ]
      by_cases hn : phase p t + 1 < p.capacity
      · rw [ite_eq_left hn]
        have hepoch : t + 1 - (phase p t + 1) = t - phase p t := by omega
        rw [hepoch]
        have hcmp : (i.val < phase p t + 1) ↔ (i.val < phase p t) := by omega
        simp only [hcmp]
        have hlate : (p.capacity ≤ t + 1) ↔ (p.capacity ≤ t) := by
          constructor
          · intro ht
            by_cases hnot : p.capacity ≤ t
            · exact hnot
            · have hsmall : t < p.capacity := by omega
              have hs := phase_small p t hsmall
              omega
          · intro ht
            omega
        simp only [hlate]
      · have hr : phase p t + 1 = p.capacity := by omega
        rw [ite_eq_right hn, ite_eq_right (by omega : ¬i.val < 0),
          ite_eq_left (by omega : p.capacity ≤ t + 1), ite_eq_left (by omega : i.val < phase p t)]
        have hindex : t + 1 - 0 - p.capacity + i.val =
            t - phase p t - 0 + i.val := by omega
        simp only [Nat.sub_zero] at hindex ⊢
        rw [hindex]

theorem dense_preedge (p : Params) (input : Nat → α) (t : Nat) :
    preedgeRead p (fun _ => true) input t =
      if p.capacity ≤ t then some (t - p.capacity, input (t - p.capacity)) else none := by
  unfold preedgeRead
  rw [dense_cells]
  unfold denseCell
  rw [ring_address,accepted_dense]
  simp only [Nat.lt_irrefl, ↓reduceIte]
  by_cases h : p.capacity ≤ t
  · simp only [ite_eq_left h]
    have hp := phase_le p (t - p.capacity)
    have ht : t - p.capacity + p.capacity = t := Nat.sub_add_cancel h
    rw [← phase_add_capacity p (t - p.capacity), ht] at hp
    have hindex : t - phase p t - p.capacity + phase p t = t - p.capacity := by omega
    rw [hindex]
  · simp only [ite_eq_right h]

def delay (p : Params) : Nat := p.capacity + p.bramLatency

/-- Dense service yields a true D+B clock delay with exact clock identities. -/
theorem dense_run (p : Params) (input : Nat → α) (t : Nat) :
    run p (fun _ => true) input t =
      if delay p ≤ t then some (t - delay p, input (t - delay p)) else none := by
  rw [run_readout]
  by_cases hb : p.bramLatency ≤ t
  · rw [ite_eq_left hb, dense_preedge]
    have hc : (p.capacity ≤ t - p.bramLatency) ↔ (delay p ≤ t) := by unfold delay; omega
    have hi : t - p.bramLatency - p.capacity = t - delay p := by unfold delay; omega
    simp only [hc, hi]
  · rw [ite_eq_right hb]
    rw [ite_eq_right (by unfold delay; omega)]

theorem dense_delivery (p : Params) (input : Nat → α) (n : Nat) :
    run p (fun _ => true) input (n + delay p) = some (n, input n) := by
  rw [dense_run, ite_eq_left (by omega)]
  simp

/-- Base fact derived from dense execution. No intermediate rank aliases
the address of rank r before rank r + capacity. -/
theorem no_alias (p : Params) (r j : Nat) (lo : r < j) (hi : j < r + p.capacity) :
    phase p j ≠ phase p r := by
  have h := (preedge_read_contract p (fun _ => true) id (r + p.capacity) r r).mp
    (by rw [dense_preedge,ite_eq_left (by omega)]; simp)
  intro he
  apply h.1.2.2 j lo hi
  simp [WriteAt,accepted_dense,phaseIndex,phase_add_capacity,he]

theorem rank_delivery (p : Params) (e : Nat → Bool) (x : Nat → α)
    (k t : Nat) (hk : e k = true) (hr : accepted e t = accepted e k + p.capacity) :
    preedgeRead p e x t = some (k,x k) := by
  have hp := p.capacity_pos
  have hkt : k < t := by
    apply Classical.byContradiction; intro h
    have := accepted_mono e (show t ≤ k by omega)
    omega
  apply (preedge_read_contract p e x t k (x k)).mpr
  refine ⟨⟨hkt,⟨hk,?_⟩,?_⟩,rfl⟩
  · simp [phaseIndex,hr,phase_add_capacity]
  intro j hkj hjt hj
  have lt := accepted_strict e hj.1 hjt
  have he := hj.2
  simp only [phaseIndex,hr,phase_add_capacity] at he
  exact no_alias p _ _ (accepted_strict e hk hkj) (by omega) he

theorem fill_iff (p : Params) (e : Nat → Bool) (x : Nat → α) (t : Nat) :
    preedgeRead p e x t = none ↔ accepted e t < p.capacity := by
  constructor
  · intro he
    apply Classical.byContradiction; intro h
    have hp := p.capacity_pos
    obtain ⟨k,_,hk,hr⟩ := accepted_exists e t (accepted e t - p.capacity) (by omega)
    rw [rank_delivery p e x k t hk (by omega)] at he
    contradiction
  intro h
  apply (preedge_read_none p e x t).mpr
  intro k hkt hw
  have lt := accepted_strict e hw.1 hkt
  have he := hw.2
  simp only [phaseIndex,phase_small p _ h,phase_small p _ (show accepted e k < p.capacity by omega)] at he
  omega

theorem rank_iff (p : Params) (e : Nat → Bool) (x : Nat → α) (t k : Nat) (v : α) :
    preedgeRead p e x t = some (k,v) ↔
      e k = true ∧ accepted e t = accepted e k + p.capacity ∧ v = x k := by
  constructor
  · intro he
    have h : ¬accepted e t < p.capacity := fun h => by
      rw [(fill_iff p e x t).mpr h] at he
      contradiction
    have hp := p.capacity_pos
    obtain ⟨j,_,hj,hr⟩ := accepted_exists e t (accepted e t - p.capacity) (by omega)
    rw [rank_delivery p e x j t hj (by omega)] at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
    exact ⟨hj,by omega,rfl⟩
  · rintro ⟨hk,hr,rfl⟩
    exact rank_delivery p e x k t hk hr

/-- Every accepted read drains after B clocks, including an infinite trailing gap.
The first D accepted reads return initialized zero, with validity still asserted. -/
theorem accepted_read_contract (p : Params) (e : Nat → Bool) (x : Nat → α)
    (t : Nat) (ht : e t = true) :
    Pipeline.run p.bramLatency false e (t+p.bramLatency) = true ∧
    (run p e x (t+p.bramLatency) = none ↔ accepted e t < p.capacity) ∧
    ∀ k v, run p e x (t+p.bramLatency) = some (k,v) ↔
      e k = true ∧ accepted e t = accepted e k + p.capacity ∧ v = x k := by
  rw [Pipeline.delivery,run_readout,ite_eq_left (by omega),Nat.add_sub_cancel]
  exact ⟨ht,fill_iff p e x t,rank_iff p e x t⟩

theorem enabled_delivery (p : Params) (e : Nat → Bool) (x : Nat → α)
    (k t : Nat) (hk : e k = true) (hr : accepted e t = accepted e k + p.capacity) :
    run p e x (t + p.bramLatency) = some (k,x k) := by
  rw [run_readout,ite_eq_left (by omega),Nat.add_sub_cancel]
  exact rank_delivery p e x k t hk hr

theorem enabled_first_deliveries_ordered (p : Params) (e : Nat → Bool)
    (x : Nat → α) (n m t u : Nat) (hn : e n = true) (hm : e m = true)
    (hnm : n < m) (ht : accepted e t = accepted e n + p.capacity)
    (hu : accepted e u = accepted e m + p.capacity) :
    run p e x (t+p.bramLatency) = some (n,x n) ∧
    run p e x (u+p.bramLatency) = some (m,x m) ∧ t+p.bramLatency < u+p.bramLatency := by
  refine ⟨enabled_delivery p e x n t hn ht,enabled_delivery p e x m u hm hu,?_⟩
  have := accepted_strict e hn hnm
  apply Classical.byContradiction; intro h
  have := accepted_mono e (show u ≤ t by omega)
  omega

theorem marked_no_duplication (p : Params) (e : Nat → Bool) (x : Nat → α)
    (t u k : Nat) (v w : α) (ht : e t = true) (hu : e u = true)
    (a : run p e x (t+p.bramLatency) = some (k,v))
    (b : run p e x (u+p.bramLatency) = some (k,w)) : t = u := by
  have ta := ((accepted_read_contract p e x t ht).2.2 k v).mp a
  have ub := ((accepted_read_contract p e x u hu).2.2 k w).mp b
  by_cases h : t < u
  · have := accepted_strict e ht h; omega
  by_cases g : u < t
  · have := accepted_strict e hu g; omega
  omega

theorem initial_fill (p : Params) (enable : Nat → Bool) (input : Nat → α)
    (t : Nat) (ht : t < delay p) : run p enable input t = none := by
  rw [run_readout]
  split
  · apply (fill_iff ..).mpr
    have bound (u : Nat) : accepted enable u ≤ u := by
      induction u with
      | zero => exact Nat.le_refl _
      | succ t ih => rw [accepted]; split <;> omega
    have := bound (t - p.bramLatency)
    unfold delay at ht
    omega
  · rfl

theorem dense_event_identity (p : Params) (input : Nat → α) (t n : Nat) :
    (run p (fun _ => true) input t).map Prod.fst = some n ↔ t = n + delay p := by
  rw [dense_run]
  by_cases h : delay p ≤ t
  · rw [ite_eq_left h]
    simp only [Option.map_some, Option.some.injEq]
    omega
  · rw [ite_eq_right h]
    constructor
    · intro hnone
      cases hnone
    · intro ht
      exact False.elim (h (by omega))

theorem dense_no_duplication (p : Params) (input : Nat → α) (t u n : Nat)
    (ht : (run p (fun _ => true) input t).map Prod.fst = some n)
    (hu : (run p (fun _ => true) input u).map Prod.fst = some n) : t = u := by
  have ht' := (dense_event_identity p input t n).mp ht
  have hu' := (dense_event_identity p input u n).mp hu
  omega

theorem dense_ordered_delivery (p : Params) (input : Nat → α) (n m : Nat) (h : n < m) :
    run p (fun _ => true) input (n + delay p) = some (n, input n) ∧
    run p (fun _ => true) input (m + delay p) = some (m, input m) ∧
    n + delay p < m + delay p :=
  ⟨dense_delivery p input n, dense_delivery p input m, by omega⟩

theorem productive_witness (depth latency : Nat) (hdepth : 0 < depth) (x : α) (n : Nat) :
    run ⟨depth, hdepth, latency⟩ (fun _ => true) (fun _ => x)
      (n + depth + latency) = some (n, x) := by
  simpa [delay, Nat.add_assoc] using dense_delivery ⟨depth, hdepth, latency⟩ (fun _ => x) n

theorem sparse_regressions :
    run ⟨2, by decide, 0⟩ (fun n => decide (n = 0)) (fun n => n + 7) 2 = none ∧
    run ⟨2, by decide, 0⟩ (fun n => decide (n = 0)) (fun n => n + 7) 4 = none ∧
    run ⟨2, by decide, 1⟩ (fun n => decide (n = 0 ∨ n = 4)) (fun n => n + 7) 5 = none ∧
    run ⟨2, by decide, 1⟩ (fun n => decide (n = 0 ∨ n = 4 ∨ n = 8)) (fun n => n + 7) 9 =
      some (0,7) := by decide

/-- Depth one still reads the previous clock, with explicit read-before-write priority. -/
theorem depth_one_witness (latency : Nat) (input : Nat → α) (n : Nat) :
    run ⟨1, by decide, latency⟩ (fun _ => true) input (n + 1 + latency) = some (n, input n) := by
  simpa [delay, Nat.add_assoc] using dense_delivery ⟨1, by decide, latency⟩ input n

end CasperLean.TapAsync.Memory

/-! The marker circuit after removal of the legacy sync_delay. The two
branches are described together, with unused registers unobservable.
Stream equations below specify the circuit using earlier inputs only. -/
namespace CasperLean.TapAsync.Sync

open Memory

abbrev Signal := Nat → Bool

def bits (b : Nat) := b.log2 + 1
def modulus (b : Nat) := 2 ^ bits b

theorem counter_range (b : Nat) : b < modulus b := Nat.lt_log2_self

def pending (s e : Signal) : Nat → Bool
  | 0 => false
  | t+1 => if e t then false else s t || pending s e t

def mark (interior : Bool) (s e : Signal) (t : Nat) :=
  if interior then s t else (s t || pending s e t) && e t

theorem gap_request (s e : Signal) (t : Nat) (gap : e t = false) (request : s t = true)
    (service : e (t+1) = true) :
    mark false s e t = false ∧ mark false s e (t+1) = true ∧ pending s e (t+2) = false := by
  simp [mark,pending,gap,request,service]

/-- The kth preceding enabled value. Age zero includes the present input. -/
def past (z : α) (gate : Signal) (x : Nat → α) : Nat → Nat → α
  | t, 0 => x t
  | 0, _+1 => z
  | t+1, k+1 => if gate t then past z gate x t k else past z gate x t (k+1)

def delayed (z : α) (x : Nat → α) (b t : Nat) :=
  if b ≤ t then x (t-b) else z

theorem past_dense (z : α) (x : Nat → α) (t k : Nat) :
    past z (fun _ => true) x t k = delayed z x k t := by
  induction t generalizing k with
  | zero => cases k <;> simp [past,delayed]
  | succ t ih => cases k <;> simp [past,delayed,ih]

def bubble (e : Signal) (t : Nat) : Bool := decide (0 < accepted e t) && !e t
def slot (e : Signal) (t : Nat) : Bool := !bubble e t
def returning (b : Nat) (e : Signal) (t : Nat) := !delayed false (bubble e) b t

def inflight (b : Nat) (e : Signal) (t : Nat) :=
  accepted (bubble e) t - accepted (bubble e) (t-b)

theorem inflight_bound (b : Nat) (e : Signal) (t : Nat) : inflight b e t ≤ b := by
  have bound (n u : Nat) (h : u ≤ n) :
      accepted (bubble e) n ≤ accepted (bubble e) u + (n-u) := by
    induction n with
    | zero => have : u = 0 := by omega
              simp [this]
    | succ n ih =>
      by_cases he : u = n+1
      · simp [he]
      have := ih (by omega)
      rw [accepted]; split <;> omega
  have := bound t (t-b) (by omega)
  unfold inflight
  omega

/-- Serial count through this clock, stored modulo the counter range. -/
def serial (b : Nat) (m : Signal) (t : Nat) := accepted m (t+1) % modulus b

def due (d b : Nat) (m e : Signal) (t : Nat) :=
  past 0 (slot e) (serial b m) t (d - inflight b e t)

def emitted (d b : Nat) (m e : Signal) : Nat → Nat
  | 0 => 0
  | t+1 =>
    let n := emitted d b m e t
    if returning b e t && decide (due d b m e t ≠ n % modulus b) then n+1 else n

def readMarker (d b : Nat) (m e : Signal) (t : Nat) :=
  if b < d then past false e m t (d-b) && e t else m t

/-- Input-history specification. In the shallow branch even a startup
empty can be a return slot. A bubble after startup cannot be one. -/
def output (d b : Nat) (m e : Signal) (t : Nat) : Bool :=
  if d < b then returning b e t && decide (due d b m e t ≠ emitted d b m e t % modulus b)
  else delayed false (readMarker d b m e) b t

structure State (d b : Nat) where
  request : Bool
  started : Bool
  history : Pipeline.Registers (d-b) Bool
  ram : Pipeline.Registers b Bool
  bubbles : Pipeline.Registers b Bool
  incoming : Nat
  outgoing : Nat
  next : Nat
  received : Nat
  counts : Pipeline.Registers d Nat
  sent : Nat
  ordinal : Nat

def initial (d b : Nat) : State d b :=
  ⟨false,false,fun _ => false,fun _ => false,fun _ => false,0,0,1 % modulus b,0,fun _ => 0,0,0⟩

def inc (q n : Nat) (enable : Bool) := if enable then (n+1) % q else n
def requestBit (i s e : Bool) (a : State d b) :=
  if i then s else (s || a.request) && e

def readBit (a : State d b) (m e : Bool) :=
  if d > b then Pipeline.read a.history m && e else m

def wrapped (q x y : Nat) := (x + q - y) % q

def dueMux (a : State d b) (m : Bool) :=
  let age := d - wrapped (modulus b) a.incoming a.outgoing
  if h : 0 < age then a.counts ⟨age-1, by dsimp [age] at *; omega⟩
  else if m then a.next else a.received

def observe (a : State d b) (i s e : Bool) : Bool :=
  let m := requestBit i s e a
  if d < b then
    let back := Pipeline.read a.bubbles (a.started && !e)
    !back && decide (dueMux a m ≠ a.sent)
  else Pipeline.read a.ram (readBit a m e)

def step (a : State d b) (i s e : Bool) : State d b :=
  let m := requestBit i s e a
  let hole := a.started && !e
  let pulse := observe a i s e
  { request := if e then false else s || a.request
    started := if e then e else a.started
    history := if e then Pipeline.shift a.history m else a.history
    ram := Pipeline.shift a.ram (readBit a m e)
    bubbles := Pipeline.shift a.bubbles hole
    incoming := inc (modulus b) a.incoming hole
    outgoing := inc (modulus b) a.outgoing (Pipeline.read a.bubbles hole)
    next := inc (modulus b) a.next m
    received := if m then a.next else a.received
    counts := if hole then a.counts else Pipeline.shift a.counts (if m then a.next else a.received)
    sent := inc (modulus b) a.sent pulse
    ordinal := if pulse then a.ordinal + 1 else a.ordinal }

def bank (n : Nat) (z : α) (e : Signal) (x : Nat → α) (t : Nat) : Pipeline.Registers n α :=
  fun k => past z e x t (k.val+1)

theorem bank_step (n : Nat) (z : α) (e : Signal) (x : Nat → α) (t : Nat) :
    bank n z e x (t+1) = if e t then Pipeline.shift (bank n z e x t) (x t) else bank n z e x t := by
  funext k
  cases he : e t <;> simp [bank,Pipeline.shift,past,he]
  split
  · next h => simp [h,past]
  · next h => rw [Nat.sub_add_cancel (by omega)]

theorem bank_read (n : Nat) (z : α) (e : Signal) (x : Nat → α) (t : Nat) :
    Pipeline.read (bank n z e x t) (x t) = past z e x t n := by
  unfold Pipeline.read bank
  split
  · next h => simp [h,past]
  · next h => rw [Nat.sub_add_cancel (by omega)]

def state (d b : Nat) (i : Bool) (s e : Signal) (t : Nat) : State d b :=
  let m := mark i s e
  let o := output d b m e
  ⟨pending s e t, decide (0 < accepted e t),bank (d-b) false e m t,
   Pipeline.states b false (readMarker d b m e) t, Pipeline.states b false (bubble e) t,
   accepted (bubble e) t % modulus b,accepted (bubble e) (t-b) % modulus b,
   (accepted m t + 1) % modulus b,accepted m t % modulus b,bank d 0 (slot e) (serial b m) t,
   accepted o t % modulus b,accepted o t⟩

theorem wrap_exact (q x y : Nat) (hq : 0 < q) (h : y ≤ x) (small : x-y < q) :
    wrapped q (x%q) (y%q) = x-y := by
  have hy := Nat.mod_lt y hq
  have hsum : x % q = (x-y + y%q) % q := by rw [Nat.add_mod_mod,Nat.sub_add_cancel h]
  unfold wrapped
  rw [hsum]
  by_cases hlt : x-y + y%q < q
  · rw [Nat.mod_eq_of_lt hlt,show x-y+y%q+q-y%q = x-y+q by omega,Nat.add_mod_right,Nat.mod_eq_of_lt small]
  rw [Nat.mod_eq_sub_mod (by omega : x-y+y%q ≥ q),Nat.mod_eq_of_lt (by omega : x-y+y%q-q < q),
      show x-y+y%q-q+q-y%q = x-y by omega,Nat.mod_eq_of_lt small]

theorem counter_exact (d b : Nat) (i : Bool) (s e : Signal) (t : Nat) :
    wrapped (modulus b) (state d b i s e t).incoming (state d b i s e t).outgoing =
      inflight b e t :=
  wrap_exact _ _ _ (Nat.two_pow_pos _) (accepted_mono _ (by omega))
    (Nat.lt_of_le_of_lt (inflight_bound b e t) (counter_range b))

theorem through (b : Nat) (m : Signal) (t : Nat) :
    (if m t then (accepted m t+1) % modulus b else accepted m t % modulus b) = serial b m t := by
  unfold serial
  rw [accepted]
  split <;> rfl

theorem due_exact (d b : Nat) (i : Bool) (s e : Signal) (t : Nat) :
    dueMux (state d b i s e t) (mark i s e t) = due d b (mark i s e) e t := by
  unfold dueMux due
  rw [← counter_exact d b i s e t]
  dsimp only
  split
  · next h =>
      change past _ _ _ _ (_ - 1 + 1) = _
      rw [Nat.sub_add_cancel h]
  · next h =>
      rw [show d - wrapped (modulus b) (state d b i s e t).incoming (state d b i s e t).outgoing = 0 by omega,past]
      exact through b _ _

theorem sent_count (d b : Nat) (m e : Signal) (t : Nat) (h : d < b) :
    accepted (output d b m e) t = emitted d b m e t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [accepted,ih,emitted]
    simp only [output,h,↓reduceIte]

theorem read_exact (d b : Nat) (i : Bool) (s e : Signal) (t : Nat) :
    readBit (state d b i s e t) (mark i s e t) (e t) = readMarker d b (mark i s e) e t := by
  simp only [readBit,state,bank_read,readMarker,gt_iff_lt]

theorem output_exact (d b : Nat) (i : Bool) (s e : Signal) (t : Nat) :
    observe (state d b i s e t) i (s t) (e t) = output d b (mark i s e) e t := by
  have hm : requestBit i (s t) (e t) (state d b i s e t) = mark i s e t := rfl
  unfold observe
  simp only [hm,read_exact,due_exact]
  by_cases h : d < b
  · simp only [h,↓reduceIte,output,state,sent_count _ _ _ _ _ h,returning]
    rw [show (decide (0 < accepted e t) && !e t) = bubble e t from rfl,Pipeline.read_states]
    rfl
  · simp only [h,↓reduceIte,output,state,Pipeline.read_states,delayed]

theorem initial_state (d b : Nat) (i : Bool) (s e : Signal) :
    state d b i s e 0 = initial d b := by
  simp [initial,state,pending,accepted,Pipeline.states]
  exact ⟨rfl,rfl,rfl⟩

theorem inc_count (q : Nat) (e : Signal) (t : Nat) :
    inc q (accepted e t % q) (e t) = accepted e (t+1) % q := by
  simp only [inc,accepted,Nat.mod_add_mod]
  split <;> rfl

theorem back_count (b : Nat) (e : Signal) (t : Nat) :
    inc (modulus b) (accepted e (t-b) % modulus b) (delayed false e b t) =
      accepted e (t+1-b) % modulus b := by
  unfold delayed
  split
  · next h => rw [show t+1-b = t-b+1 by omega,inc_count]
  · next h => rw [show t+1-b = 0 by omega,show t-b = 0 by omega]; rfl

theorem next_count (q : Nat) (m : Signal) (t : Nat) :
    inc q ((accepted m t + 1) % q) (m t) = (accepted m (t+1)+1) % q := by
  simp only [inc,accepted,Nat.mod_add_mod]
  split <;> rfl

theorem state_step (d b : Nat) (i : Bool) (s e : Signal) (t : Nat) :
    step (state d b i s e t) i (s t) (e t) = state d b i s e (t+1) := by
  have hm : requestBit i (s t) (e t) (state d b i s e t) = mark i s e t := rfl
  have hb : ((state d b i s e t).started && !e t) = bubble e t := rfl
  have hs : (if e t then e t else decide (0 < accepted e t)) = decide (0 < accepted e (t+1)) := by
    cases h : e t <;> simp [accepted,h]
  have back := back_count b (bubble e) t
  unfold delayed at back
  unfold step
  simp only [hm,hb,output_exact,read_exact]
  simp only [state,hs,Pipeline.read_states,inc_count,back,next_count,through,bank_step]
  have hc : (if bubble e t then bank d 0 (slot e) (serial b (mark i s e)) t
      else Pipeline.shift (bank d 0 (slot e) (serial b (mark i s e)) t) (serial b (mark i s e) t)) =
      bank d 0 (slot e) (serial b (mark i s e)) (t+1) := by
    rw [bank_step]; unfold slot; cases bubble e t <;> rfl
  rw [hc,bank_step]
  rfl

theorem dense_due (d b : Nat) (m : Signal) (t : Nat) :
    due d b m (fun _ => true) t = accepted m (t+1-d) % modulus b := by
  have empty (n : Nat) : accepted (fun _ => false) n = 0 := by
    induction n <;> simp_all [accepted]
  have noHole : bubble (fun _ => true) = fun _ => false := by funext; simp [bubble]
  have full : slot (fun _ => true) = fun _ => true := by funext; simp [slot,noHole]
  simp only [due,full,inflight,noHole,empty,Nat.sub_zero,past_dense,delayed,serial]
  split
  · next h => rw [show t+1-d = t-d+1 by omega]
  · next h => simp [show t+1-d = 0 by omega,accepted]

theorem counter_changes (b n : Nat) (h : 0 < b) :
    (n+1) % modulus b ≠ n % modulus b := by
  have := counter_range b
  have hn := Nat.mod_lt n (show 0 < modulus b by omega)
  rw [← Nat.mod_add_mod n (modulus b) 1]
  by_cases ht : n % modulus b + 1 < modulus b
  · rw [Nat.mod_eq_of_lt ht]; omega
  rw [show n % modulus b + 1 = modulus b by omega,Nat.mod_self]
  omega

theorem dense_fire (d b : Nat) (m : Signal) (t : Nat) (hb : 0 < b) :
    (returning b (fun _ => true) t &&
      decide (due d b m (fun _ => true) t ≠ accepted m (t-d) % modulus b)) =
    delayed false m d t := by
  have hr : returning b (fun _ => true) t = true := by
    simp [returning,delayed,bubble]
  rw [hr,dense_due]
  by_cases h : d ≤ t
  · rw [show t+1-d = t-d+1 by omega,accepted]
    cases he : m (t-d) <;> simp [delayed,h,he,counter_changes b _ hb]
  simp [delayed,h,show t+1-d = 0 by omega,show t-d = 0 by omega]

theorem dense_emitted (d b : Nat) (m : Signal) (t : Nat) (hb : 0 < b) :
    emitted d b m (fun _ => true) t = accepted m (t-d) := by
  induction t with
  | zero => simp [emitted,accepted]
  | succ t ih =>
    simp only [emitted,ih,dense_fire d b m t hb,delayed]
    split
    · next h => rw [show t+1-d = t-d+1 by omega,accepted]
    · next h => simp [show t+1-d = 0 by omega,show t-d = 0 by omega]

/-- Overlapping markers survive at full rate for every depth and latency,
including equality, counter wraps and zero BRAM latency. -/
theorem dense_output (d b : Nat) (i : Bool) (s : Signal) (t : Nat) :
    output d b (mark i s (fun _ => true)) (fun _ => true) t = delayed false s d t := by
  have hm : mark i s (fun _ => true) = s := by
    funext u; cases u <;> simp [mark,pending]
  rw [hm,output]
  split
  · next h =>
      rw [dense_emitted _ _ _ _ (by omega)]
      exact dense_fire d b s t (by omega)
  · next h =>
      by_cases hd : b < d
      · simp only [delayed,readMarker,hd,↓reduceIte,Bool.and_true,past_dense]
        have eq : t-b-(d-b) = t-d := by omega
        rw [eq]
        (repeat' split) <;> first | rfl | omega
      have eq : b = d := by omega
      subst b
      simp [readMarker,delayed]

theorem deep_service (d b : Nat) (m e : Signal) (t : Nat) (h : b < d) :
    output d b m e (t+b) = (past false e m t (d-b) && e t) := by
  simp [output,delayed,readMarker,h,show ¬d < b by omega]

theorem equal_service (b : Nat) (m e : Signal) (t : Nat) :
    output b b m e (t+b) = m t := by simp [output,delayed,readMarker]

theorem shallow_regressions :
    let isolated := fun t : Nat => decide (t = 7)
    let afterIdle := fun t : Nat => decide (t ≤ 4 ∨ t = 12 ∨ t = 13)
    let markers := fun t : Nat => decide (t = 12 ∨ t = 13)
    output 2 3 isolated isolated 9 = true ∧
    output 2 3 markers afterIdle 14 = false ∧ output 2 3 markers afterIdle 15 = true ∧
    output 2 3 markers afterIdle 16 = true := by decide +kernel

end CasperLean.TapAsync.Sync
