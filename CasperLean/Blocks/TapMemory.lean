import CasperLean.Blocks.LastTapReal

/-!
# The synchronous Block RAM `delay_bram` child of `casper_library_pfbs/tap`

This module executes the source's limited up-counter (`implementation='Fabric'`) and
finite read-before-write memory (`distributed_mem='Block RAM'`). A separate finite-register pipeline supplies the resolved RAM latency.
The public contract is a direct input-history formula. Empty provenance means
initial zero storage, not a physical valid pin. `zero` is supplied only when
converting that provenance-aware observation to its physical payload.

The source counter maximum is `D - B - 1`; its inclusive address period is
`capacity = D - B`. The enclosing source guard requires `capacity ≥ 2`.
The generic register lemma also covers zero stages. The enclosing fixed
initializer requires positive B for every active RAM. At zero delay the
parent bypasses this memory entirely.
-/

namespace CasperLean.Tap.Memory

universe u

/-- Resolved nonempty synchronous Block RAM child geometry (fabric address counter). -/
structure Params where
  capacity : Nat
  capacity_ge_two : 2 ≤ capacity
  bramLatency : Nat

/-- The source's external data delay, including memory readout registers. -/
def delay (p : Params) : Nat := p.capacity + p.bramLatency

theorem capacity_positive (p : Params) : 0 < p.capacity := by
  have := p.capacity_ge_two
  omega

theorem delay_positive (p : Params) : 0 < delay p := by
  have := p.capacity_ge_two
  unfold delay
  omega

/-- An input-clock identity accompanies each stored payload as ghost metadata. -/
abbrev Event (α : Type u) := Nat × α

/-- Exactly the reachable ring addresses; unvisited addresses initially contain zero. -/
structure RingState (p : Params) (α : Type u) where
  address : Fin p.capacity
  cells : Fin p.capacity → Option (Event α)

/-- `start_count = 0`, `initVector = 0`. -/
def ringInitial (p : Params) : RingState p α :=
  ⟨⟨0, capacity_positive p⟩, fun _ => none⟩

/-- A count-limited up-counter wraps after the inclusive maximum `capacity-1`. -/
def advance (p : Params) (a : Fin p.capacity) : Fin p.capacity :=
  if h : a.val + 1 < p.capacity then ⟨a.val + 1, h⟩
  else ⟨0, capacity_positive p⟩

/-- One unconditional write; readout uses the old state before this transition. -/
def ringStep (p : Params) (s : RingState p α) (event : Nat) (x : α) : RingState p α :=
  ⟨advance p s.address, fun i => if i = s.address then some (event, x) else s.cells i⟩

/-- Executable finite-memory state after the first `t` input clock edges. -/
def ringStates (p : Params) (input : Nat → α) : Nat → RingState p α
  | 0 => ringInitial p
  | t + 1 => ringStep p (ringStates p input t) t (input t)

/-- Independent address phase specified directly by clock number. -/
def phase (p : Params) (t : Nat) : Nat := t % p.capacity

theorem phase_lt (p : Params) (t : Nat) : phase p t < p.capacity :=
  Nat.mod_lt t (capacity_positive p)

theorem phase_le (p : Params) (t : Nat) : phase p t ≤ t := Nat.mod_le t p.capacity

theorem phase_small (p : Params) (t : Nat) (h : t < p.capacity) : phase p t = t :=
  Nat.mod_eq_of_lt h

theorem phase_add_capacity (p : Params) (t : Nat) :
    phase p (t + p.capacity) = phase p t := by
  simp [phase]

theorem phase_succ (p : Params) (t : Nat) :
    phase p (t + 1) =
      if phase p t + 1 < p.capacity then phase p t + 1 else 0 := by
  have hone : 1 < p.capacity := by have := p.capacity_ge_two; omega
  calc
    phase p (t + 1) = (phase p t + 1) % p.capacity := by
      unfold phase
      rw [Nat.add_mod, Nat.mod_eq_of_lt hone]
    _ = if phase p t + 1 < p.capacity then phase p t + 1 else 0 := by
      by_cases h : phase p t + 1 < p.capacity
      · rw [ite_eq_left h, Nat.mod_eq_of_lt h]
      · have heq : phase p t + 1 = p.capacity := by
          have := phase_lt p t
          omega
        rw [ite_eq_right h, heq, Nat.mod_self]

theorem advance_value (p : Params) (a : Fin p.capacity) :
    (advance p a).val = if a.val + 1 < p.capacity then a.val + 1 else 0 := by
  unfold advance
  split <;> rfl

/-- The represented counter visits every address in source order and wraps forever. -/
theorem ring_address (p : Params) (input : Nat → α) (t : Nat) :
    (ringStates p input t).address.val = phase p t := by
  induction t with
  | zero => simp [ringStates, ringInitial, phase]
  | succ t ih =>
    change (advance p (ringStates p input t).address).val = phase p (t + 1)
    rw [advance_value, ih, phase_succ]

/-- The last write at a fixed address, expressed without executing the memory.
Addresses below the current phase were written in this lap; remaining addresses
were written in the preceding lap, or have never been written during startup. -/
def memorySpec (p : Params) (input : Nat → α) (t : Nat) (i : Fin p.capacity) :
    Option (Event α) :=
  if i.val < phase p t then
    some (t - phase p t + i.val, input (t - phase p t + i.val))
  else if p.capacity ≤ t then
    some (t - phase p t - p.capacity + i.val,
      input (t - phase p t - p.capacity + i.val))
  else none

/-- Every physical address contains exactly the most recent write to that address.
This proves finite memory evolution, startup, and arbitrary repeated rollover. -/
theorem ring_cells (p : Params) (input : Nat → α) (t : Nat) (i : Fin p.capacity) :
    (ringStates p input t).cells i = memorySpec p input t i := by
  induction t with
  | zero =>
    have hp := capacity_positive p
    simp [ringStates, ringInitial, memorySpec, phase, Nat.not_le.mpr hp]
  | succ t ih =>
    change (if i = (ringStates p input t).address then some (t, input t)
      else (ringStates p input t).cells i) = memorySpec p input (t + 1) i
    have hphase := phase_lt p t
    have hle := phase_le p t
    have hiBound := i.isLt
    by_cases hi : i.val = phase p t
    · have heq : i = (ringStates p input t).address :=
        Fin.ext (hi.trans (ring_address p input t).symm)
      rw [ite_eq_left heq]
      unfold memorySpec
      rw [phase_succ]
      by_cases hn : phase p t + 1 < p.capacity
      · rw [ite_eq_left hn, ite_eq_left (by omega : i.val < phase p t + 1)]
        have hindex : t + 1 - (phase p t + 1) + i.val = t := by omega
        rw [hindex]
      · have hr : phase p t + 1 = p.capacity := by omega
        rw [ite_eq_right hn, ite_eq_right (by omega : ¬i.val < 0),
          ite_eq_left (by omega : p.capacity ≤ t + 1)]
        have hindex : t + 1 - 0 - p.capacity + i.val = t := by omega
        rw [hindex]
    · have hne : i ≠ (ringStates p input t).address := by
        intro heq
        have hv := congrArg Fin.val heq
        rw [ring_address] at hv
        exact hi hv
      rw [ite_eq_right hne, ih]
      unfold memorySpec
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
          ite_eq_left (by omega : p.capacity ≤ t + 1),
          ite_eq_left (by omega : i.val < phase p t)]
        have hindex : t + 1 - 0 - p.capacity + i.val =
            t - phase p t + i.val := by omega
        rw [hindex]

/-- Synchronous read-before-write sees the old contents of the current address. -/
def preedgeRead (p : Params) (input : Nat → α) (t : Nat) : Option (Event α) :=
  (ringStates p input t).cells (ringStates p input t).address

/-- The RAM ring alone implements `capacity` clocks, including exact provenance. -/
theorem preedgeRead_contract (p : Params) (input : Nat → α) (t : Nat) :
    preedgeRead p input t =
      if p.capacity ≤ t then some (t - p.capacity, input (t - p.capacity)) else none := by
  unfold preedgeRead
  rw [ring_cells]
  unfold memorySpec
  rw [ring_address]
  simp only [Nat.lt_irrefl, ↓reduceIte]
  by_cases h : p.capacity ≤ t
  · simp only [ite_eq_left h]
    have hp := phase_le p (t - p.capacity)
    have ht : t - p.capacity + p.capacity = t := Nat.sub_add_cancel h
    rw [← phase_add_capacity p (t - p.capacity), ht] at hp
    have hindex : t - phase p t - p.capacity + phase p t = t - p.capacity := by omega
    rw [hindex]
  · simp only [ite_eq_right h]

/-- Memory state is determined by exactly the accepted finite prefix. -/
theorem ringStates_prefix (p : Params) (a b : Nat → α) (n : Nat)
    (h : ∀ t, t < n → a t = b t) : ringStates p a n = ringStates p b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [ringStates, ringStates, ih a b (fun t ht => h t (by omega)), h n (by omega)]

/-- Complete child state: ring storage and the RAM's finite readout registers. -/
structure State (p : Params) (α : Type u) where
  ram : RingState p α
  readout : CasperLean.LastTapReal.Pipeline.Registers p.bramLatency (Option (Event α))

/-- Both memory and pipeline start without a contributing input event. -/
def initial (p : Params) : State p α :=
  ⟨ringInitial p, CasperLean.LastTapReal.Pipeline.initial⟩

/-- Physical RAM read-before-write is captured before the ring write at this edge. -/
def transition (p : Params) (s : State p α) (event : Nat) (x : α) : State p α :=
  ⟨ringStep p s.ram event x,
    CasperLean.LastTapReal.Pipeline.shift s.readout (s.ram.cells s.ram.address)⟩

/-- Executable ring and readout-register composition. -/
def states (p : Params) (input : Nat → α) (t : Nat) : State p α :=
  ⟨ringStates p input t,
    CasperLean.LastTapReal.Pipeline.states p.bramLatency (preedgeRead p input) t⟩

theorem states_zero (p : Params) (input : Nat → α) : states p input 0 = initial p := rfl

theorem states_succ (p : Params) (input : Nat → α) (t : Nat) :
    states p input (t + 1) = transition p (states p input t) t (input t) := rfl

/-- Empty readout registers and an initially empty RAM read both decode as no event. -/
def observe (p : Params) (s : State p α) : Option (Event α) :=
  (CasperLean.LastTapReal.Pipeline.read s.readout (s.ram.cells s.ram.address)).join

/-- Executable synchronous child entry point for an arbitrary unbounded history. -/
def run (p : Params) (input : Nat → α) (t : Nat) : Option (Event α) :=
  observe p (states p input t)

/-- All stored state, including every readout cell, is specified independently. -/
theorem state_contract (p : Params) (input : Nat → α) (t : Nat) :
    (states p input t).ram.address.val = phase p t ∧
    (∀ i, (states p input t).ram.cells i = memorySpec p input t i) ∧
    (∀ i : Fin p.bramLatency,
      (states p input t).readout i =
        if i.val < t then
          some (if p.capacity ≤ t - 1 - i.val then
            some (t - 1 - i.val - p.capacity, input (t - 1 - i.val - p.capacity))
          else none)
        else none) := by
  refine ⟨ring_address p input t, ring_cells p input t, ?_⟩
  intro i
  change CasperLean.LastTapReal.Pipeline.states p.bramLatency (preedgeRead p input) t i = _
  rw [CasperLean.LastTapReal.Pipeline.states_closed, preedgeRead_contract]

/-- Principal data-child result: finite RAM plus finite readout registers delivers
exactly the event `t - (capacity + B)`, for every history and clock. -/
theorem run_contract (p : Params) (input : Nat → α) (t : Nat) :
    run p input t =
      if delay p ≤ t then some (t - delay p, input (t - delay p)) else none := by
  unfold run observe states
  change (CasperLean.LastTapReal.Pipeline.read
    (CasperLean.LastTapReal.Pipeline.states p.bramLatency (preedgeRead p input) t)
    (preedgeRead p input t)).join = _
  rw [CasperLean.LastTapReal.Pipeline.read_states]
  by_cases hb : p.bramLatency ≤ t
  · rw [ite_eq_left hb]
    change preedgeRead p input (t - p.bramLatency) = _
    rw [preedgeRead_contract]
    have hc : (p.capacity ≤ t - p.bramLatency) ↔ (delay p ≤ t) := by
      unfold delay
      omega
    have hi : t - p.bramLatency - p.capacity = t - delay p := by
      unfold delay
      omega
    simp only [hc, hi]
  · rw [ite_eq_right hb]
    have hd : ¬delay p ≤ t := by unfold delay; omega
    simp [hd]

/-- The physical zero fill is stated separately from ghost event absence. -/
def payload (zero : α) (x : Option (Event α)) : α := x.elim zero Prod.snd

theorem payload_contract (p : Params) (zero : α) (input : Nat → α) (t : Nat) :
    payload zero (run p input t) =
      if delay p ≤ t then input (t - delay p) else zero := by
  rw [run_contract]
  by_cases h : delay p ≤ t <;> simp [h, payload]

theorem startup (p : Params) (input : Nat → α) (t : Nat) (h : t < delay p) :
    run p input t = none := by
  rw [run_contract, ite_eq_right (by omega)]

/-- Every accepted clock event is delivered once at the exact requested delay. -/
theorem delivery (p : Params) (input : Nat → α) (n : Nat) :
    run p input (n + delay p) = some (n, input n) := by
  rw [run_contract, ite_eq_left (by omega)]
  simp

/-- Event identities characterize delivery independently of equality of payloads. -/
theorem event_identity (p : Params) (input : Nat → α) (t n : Nat) :
    (run p input t).map Prod.fst = some n ↔ t = n + delay p := by
  rw [run_contract]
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

/-- Equal payloads cannot conceal duplicated input-clock identities. -/
theorem no_duplicate (p : Params) (input : Nat → α) (t₁ t₂ n : Nat)
    (h₁ : (run p input t₁).map Prod.fst = some n)
    (h₂ : (run p input t₂).map Prod.fst = some n) : t₁ = t₂ := by
  have h₁' := (event_identity p input t₁ n).mp h₁
  have h₂' := (event_identity p input t₂ n).mp h₂
  omega

/-- Distinct accepted events retain strict chronological order at the output. -/
theorem ordered_delivery (p : Params) (input : Nat → α) (n m : Nat) (h : n < m) :
    run p input (n + delay p) = some (n, input n) ∧
    run p input (m + delay p) = some (m, input m) ∧
    n + delay p < m + delay p := by
  exact ⟨delivery p input n, delivery p input m, by omega⟩

/-- Every finite prefix has the same observations in every extending history. -/
theorem prefix_consistency (p : Params) (a b : Nat → α) (t : Nat)
    (h : ∀ n, n < t → a n = b n) : run p a t = run p b t := by
  rw [run_contract, run_contract]
  by_cases hd : delay p ≤ t
  · simp only [ite_eq_left hd]
    have hp := delay_positive p
    rw [h (t - delay p) (by omega)]
  · simp only [ite_eq_right hd]

/-- Parameterized useful operation, even when every payload is equal. -/
theorem productive_history (p : Params) (x : α) (n : Nat) :
    run p (fun _ => x) (n + delay p) = some (n, x) := delivery p (fun _ => x) n

/-- Changing only the internal B/capacity split preserves external data behavior. -/
theorem same_delay (p q : Params) (h : delay p = delay q) (input : Nat → α) (t : Nat) :
    run p input t = run q input t := by
  simp only [run_contract, h]

end CasperLean.Tap.Memory
