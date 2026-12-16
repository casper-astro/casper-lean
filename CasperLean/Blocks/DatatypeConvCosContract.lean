import CasperLean.Core.Ports
import CasperLean.Blocks.DatatypeConvCosNumeric

namespace Casper.DatatypeConvCos

/-- Three physical register values plus an erased clock-identity annotation. -/
structure State where
  above : Option Bool
  below : Option Bool
  delayed : Option Int
  origin : Option Nat
  deriving DecidableEq, Repr

/-- The origin is a proof annotation, not a public hardware sideband. -/
structure Observation where
  origin : Nat
  word : Word
  deriving DecidableEq, Repr

/-- Unknown startup is represented by absence, independently of vendor initialization. -/
def initialState : State := ⟨none, none, none, none⟩

def latch (c : Config) (clock : Nat) (input : Option Int) : State :=
  ⟨input.map (gtOne c), input.map (ltMinusOne c), input,
    input.map (fun _ => clock)⟩

/-- Evaluation of the combinational suffix from the three registered signals. -/
def observeWord (c : Config) (state : State) : Option Word :=
  match state.above, state.below, state.delayed with
  | some above, some below, some delayed => some (finish c above below delayed)
  | _, _, _ => none

def observe (c : Config) (state : State) : Option Observation :=
  match state.origin, observeWord c state with
  | some origin, some word => some ⟨origin, word⟩
  | _, _ => none

/-- A clock emits the old registered result and simultaneously loads the new sample. -/
def step (c : Config) (state : State) (clock : Nat) (input : Option Int) :
    Option Observation × State :=
  (observe c state, latch c clock input)

def stateAt (c : Config) (input : Nat → Option Int) : Nat → State
  | 0 => initialState
  | t + 1 => (step c (stateAt c input t) t (input t)).2

def execute (c : Config) (input : Nat → Option Int) (t : Nat) : Option Observation :=
  observe c (stateAt c input t)

def executeWord (c : Config) (input : Nat → Option Int) (t : Nat) : Option Word :=
  observeWord c (stateAt c input t)

/-- Independent public trace specification: each input event appears one clock later. -/
def contractAt (c : Config) (input : Nat → Option Int) : Nat → Option Observation
  | 0 => none
  | t + 1 => (input t).map (fun x => ⟨t, numericSpec c x⟩)

theorem state_initial (c : Config) (input : Nat → Option Int) :
    stateAt c input 0 = initialState := rfl

theorem state_successor (c : Config) (input : Nat → Option Int) (t : Nat) :
    stateAt c input (t + 1) = latch c t (input t) := rfl

theorem registers_aligned (c : Config) (input : Nat → Option Int) (t : Nat) :
    (stateAt c input (t + 1)).above = (input t).map (gtOne c) ∧
    (stateAt c input (t + 1)).below = (input t).map (ltMinusOne c) ∧
    (stateAt c input (t + 1)).delayed = input t ∧
    (stateAt c input (t + 1)).origin = (input t).map (fun _ => t) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem observe_latch (c : Config) (clock : Nat) (input : Option Int) :
    observe c (latch c clock input) =
      input.map (fun x => ⟨clock, numericSpec c x⟩) := by
  cases input with
  | none => rfl
  | some x =>
      change some (Observation.mk clock (circuit c x)) =
        some (Observation.mk clock (numericSpec c x))
      rw [circuit_eq_spec]

theorem word_latch (c : Config) (clock : Nat) (input : Option Int) :
    observeWord c (latch c clock input) = input.map (numericSpec c) := by
  cases input with
  | none => rfl
  | some x =>
      change some (circuit c x) = some (numericSpec c x)
      rw [circuit_eq_spec]

theorem initialization (c : Config) (input : Nat → Option Int) :
    execute c input 0 = none ∧ executeWord c input 0 = none := ⟨rfl, rfl⟩

theorem execute_successor (c : Config) (input : Nat → Option Int) (t : Nat) :
    execute c input (t + 1) = (input t).map (fun x => ⟨t, numericSpec c x⟩) :=
  observe_latch c t (input t)

/-- The theorem is unconditional over all histories; admissibility is a source boundary. -/
theorem family_contract (c : Config) (input : Nat → Option Int) (t : Nat) :
    execute c input t = contractAt c input t := by
  cases t with
  | zero => rfl
  | succ t => exact execute_successor c input t

theorem word_contract (c : Config) (input : Nat → Option Int) (t : Nat) :
    executeWord c input (t + 1) = (input t).map (numericSpec c) :=
  word_latch c t (input t)

/-- Removing the ghost event tag recovers the physical data-path execution. -/
theorem erase_origin (c : Config) (input : Nat → Option Int) (t : Nat) :
    (execute c input t).map Observation.word = executeWord c input t := by
  cases t with
  | zero => rfl
  | succ t =>
      rw [execute_successor, word_contract]
      cases input t <;> rfl

theorem ghost_independent (c : Config) (above below : Option Bool)
    (delayed : Option Int) (origin₁ origin₂ : Option Nat) :
    observeWord c ⟨above, below, delayed, origin₁⟩ =
      observeWord c ⟨above, below, delayed, origin₂⟩ := rfl

theorem no_loss (c : Config) (input : Nat → Option Int) (t : Nat) (x : Int)
    (h : input t = some x) :
    execute c input (t + 1) = some ⟨t, numericSpec c x⟩ := by
  rw [execute_successor, h]
  rfl

theorem exact_absence (c : Config) (input : Nat → Option Int) (t : Nat) :
    execute c input (t + 1) = none ↔ input t = none := by
  rw [execute_successor]
  cases input t <;> simp

theorem event_identity (c : Config) (input : Nat → Option Int) (t : Nat)
    (result : Observation) (h : execute c input t = some result) :
    result.origin + 1 = t ∧
      ∃ x, input result.origin = some x ∧ result.word = numericSpec c x := by
  cases t with
  | zero => simp [execute, stateAt, observe, initialState] at h
  | succ t =>
      rw [execute_successor] at h
      cases hi : input t with
      | none => simp [hi] at h
      | some x =>
          simp only [hi, Option.map_some, Option.some.injEq] at h
          cases h
          exact ⟨rfl, x, hi, rfl⟩

theorem no_duplicate_event (c : Config) (input : Nat → Option Int)
    (t₁ t₂ : Nat) (r₁ r₂ : Observation)
    (h₁ : execute c input t₁ = some r₁) (h₂ : execute c input t₂ = some r₂)
    (same : r₁.origin = r₂.origin) : t₁ = t₂ := by
  have a := (event_identity c input t₁ r₁ h₁).1
  have b := (event_identity c input t₂ r₂ h₂).1
  omega

theorem preserves_order (c : Config) (input : Nat → Option Int)
    (t₁ t₂ : Nat) (r₁ r₂ : Observation)
    (h₁ : execute c input t₁ = some r₁) (h₂ : execute c input t₂ = some r₂)
    (order : t₁ < t₂) : r₁.origin < r₂.origin := by
  have a := (event_identity c input t₁ r₁ h₁).1
  have b := (event_identity c input t₂ r₂ h₂).1
  omega

theorem prefix_consistency (c : Config) (input other : Nat → Option Int)
    (horizon : Nat) (same : ∀ t, t < horizon → input t = other t)
    (t : Nat) (ht : t ≤ horizon) : execute c input t = execute c other t := by
  cases t with
  | zero => rfl
  | succ t =>
      rw [execute_successor, execute_successor, same t (by omega)]

/-- Finite output prefixes use clocks zero through horizon-1. -/
def run (c : Config) (input : Nat → Option Int) : Nat → List (Option Observation)
  | 0 => []
  | n + 1 => run c input n ++ [execute c input n]

theorem run_length (c : Config) (input : Nat → Option Int) (n : Nat) :
    (run c input n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run, ih]

theorem run_extension (c : Config) (input : Nat → Option Int) (n m : Nat) :
    ∃ suffix, run c input (n + m) = run c input n ++ suffix ∧ suffix.length = m := by
  induction m with
  | zero => exact ⟨[], by simp, rfl⟩
  | succ m ih =>
      obtain ⟨suffix, h, hl⟩ := ih
      refine ⟨suffix ++ [execute c input (n + m)], ?_, ?_⟩
      · change run c input (n + m) ++ [execute c input (n + m)] =
          run c input n ++ (suffix ++ [execute c input (n + m)])
        rw [h, List.append_assoc]
      · simp [hl]

theorem run_prefix_consistency (c : Config) (input other : Nat → Option Int)
    (n : Nat) (same : ∀ t, t < n → input t = other t) :
    run c input (n + 1) = run c other (n + 1) := by
  have general : ∀ k, k ≤ n + 1 → run c input k = run c other k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        simp only [run]
        rw [ih (by omega), prefix_consistency c input other n same k (by omega)]
  exact general (n + 1) (by omega)

/-- There is no output-path enable/reset input; every modeled clock samples input. -/
theorem step_overwrites (c : Config) (old₁ old₂ : State) (clock : Nat)
    (input : Option Int) :
    (step c old₁ clock input).2 = (step c old₂ clock input).2 := rfl

theorem bubble_recovery (c : Config) (input : Nat → Option Int) (t : Nat) (x : Int)
    (missing : input t = none) (next : input (t + 1) = some x) :
    execute c input (t + 1) = none ∧
      execute c input (t + 2) = some ⟨t + 1, numericSpec c x⟩ := by
  constructor
  · exact (exact_absence c input t).2 missing
  · exact no_loss c input (t + 1) x next

theorem constant_stream_productive (c : Config) (x : Int) (t : Nat) :
    execute c (fun _ => some x) (t + 1) = some ⟨t, numericSpec c x⟩ :=
  no_loss c (fun _ => some x) t x rfl

theorem unbounded_progress (c : Config) (input : Nat → Option Int)
    (service : ∀ start, ∃ t x, start ≤ t ∧ input t = some x) :
    ∀ start, ∃ t result, start ≤ t ∧ execute c input t = some result := by
  intro start
  obtain ⟨t, x, ht, hx⟩ := service start
  exact ⟨t + 1, ⟨t, numericSpec c x⟩, by omega, no_loss c input t x hx⟩

/-- A final present sample is delivered even if all following input samples are absent. -/
theorem final_sample_drain (c : Config) (input : Nat → Option Int) (last : Nat)
    (x : Int) (present : input last = some x)
    (ended : ∀ t, last < t → input t = none) :
    execute c input (last + 1) = some ⟨last, numericSpec c x⟩ ∧
      ∀ t, last + 1 < t → execute c input t = none := by
  refine ⟨no_loss c input last x present, ?_⟩
  intro t ht
  cases t with
  | zero => omega
  | succ t => exact (exact_absence c input t).2 (ended t (by omega))

/-- All finite lane counts use the same scalar circuit independently per lane. -/
def executeLanes (n : Nat) (c : Config) (input : Nat → Fin n → Option Int)
    (t : Nat) : Fin n → Option Observation :=
  fun lane => execute c (fun clock => input clock lane) t

theorem lane_contract (n : Nat) (c : Config) (input : Nat → Fin n → Option Int)
    (t : Nat) (lane : Fin n) :
    executeLanes n c input (t + 1) lane =
      (input t lane).map (fun x => ⟨t, numericSpec c x⟩) :=
  execute_successor c (fun clock => input clock lane) t

theorem lane_isolation (n : Nat) (c : Config)
    (input other : Nat → Fin n → Option Int) (lane : Fin n)
    (same : ∀ t, input t lane = other t lane) (t : Nat) :
    executeLanes n c input t lane = executeLanes n c other t lane := by
  unfold executeLanes
  have h : (fun clock => input clock lane) = (fun clock => other clock lane) := funext same
  rw [h]

theorem empty_lanes (c : Config) (input : Nat → Fin 0 → Option Int) (t : Nat) :
    executeLanes 0 c input t = fun lane => Fin.elim0 lane := by
  funext lane
  exact Fin.elim0 lane

theorem promoted_input_contract (c : Config) (format : InputFormat)
    (input : Nat → Option Nat) (t : Nat) :
    execute c (fun clock => (input clock).map (promote c format)) (t + 1) =
      (input t).map (fun raw => ⟨t, numericSpec c (promote c format raw)⟩) := by
  rw [execute_successor]
  cases input t <;> rfl

theorem default_latency_witness :
    execute defaultConfig (fun _ => some 0) 0 = none ∧
    execute defaultConfig (fun _ => some 0) 1 = some ⟨0, numericSpec defaultConfig 0⟩ :=
  ⟨rfl, constant_stream_productive defaultConfig 0 0⟩

theorem equal_payload_distinct_events (c : Config) (x : Int) (t : Nat) :
    execute c (fun _ => some x) (t + 1) = some ⟨t, numericSpec c x⟩ ∧
    execute c (fun _ => some x) (t + 2) = some ⟨t + 1, numericSpec c x⟩ ∧
    t ≠ t + 1 := by
  exact ⟨constant_stream_productive c x t,
    constant_stream_productive c x (t + 1), by omega⟩

end Casper.DatatypeConvCos

namespace Casper.DatatypeConvCos
namespace Simulink
open Casper.Simulink

def inputs (f : InputFormat) : Ports :=
  single (if f.signed then signedTy f.width f.binaryPoint else unsignedTy f.width f.binaryPoint)

def outputs (c : Config) : Ports := single (signedTy c.fftBits ((c.fftBits : Int) - 1))

variable (c : Config) (f : InputFormat)

def encode (x : Stream (inputs f)) (t : Nat) : Option Int :=
  some (promote c f ((x t).data ()).toNat)

/-- Use the observed event identity to align sync and silence the empty register. -/
def decode (x : Stream (inputs f)) (y : Option Observation) : PortFrame (outputs c) :=
  ⟨fun _ => BitVec.ofNat c.fftBits ((y.map (·.word.code)).getD 0),
    (y.map (fun v => (x v.origin).sync)).getD false⟩

def block : SimulinkBlock (inputs f) (outputs c) :=
  ⟨fun x t => decode c f x (execute c (encode c f x) t)⟩

theorem spec : Spec (block c f) (fun x t =>
    decode c f x (contractAt c (encode c f x) t)) := by
  intro x
  funext t
  exact congrArg (decode c f x) (family_contract c (encode c f x) t)

theorem sync : SyncContract (block c f) 1 := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec c f x]
  funext t
  cases t <;> rfl

end Simulink
end Casper.DatatypeConvCos
