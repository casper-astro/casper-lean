import CasperLean.Blocks.SimpleBramVaccProofs

/-! Executable event provenance for the accumulator.  The tags move through
the same generic datapath transition as the words.  Erasure commutes with
every transition, and a separate induction identifies the executed tags with
the input-only contributor specification. -/

namespace Casper.SimpleBramVacc

def dataMap (f : α → β) (s : DataState α) : DataState β :=
  ⟨f s.adder0, f s.adder1, f s.ram0, f s.ram1, s.memory.map f⟩

theorem dataMap_advance (f : α → β) (zero : α) (s : DataState α) (word : α) :
    dataMap f (s.advance zero word) = (dataMap f s).advance (f zero) (f word) := by
  cases s with
  | mk a0 a1 r0 r1 memory =>
    cases memory <;> simp [dataMap, DataState.advance, List.map_append]

def identityValue (c : Config) (input : Nat → Sample) (events : List Nat) : BitVec c.width :=
  BitVec.ofInt c.width (contributionSum c input events)

theorem identityValue_nil (c : Config) (input : Nat → Sample) :
    identityValue c input [] = 0 := by simp [identityValue, contributionSum]

theorem identityValue_append (c : Config) (input : Nat → Sample) (xs ys : List Nat) :
    identityValue c input (xs ++ ys) = identityValue c input xs + identityValue c input ys := by
  simp only [identityValue, contributionSum_append, BitVec.ofInt_add]

theorem identityValue_singleton (c : Config) (input : Nat → Sample) (t : Nat) :
    identityValue c input [t] = BitVec.ofInt c.width (scaledInput c (input t)) := by
  simp [identityValue, contributionSum]

theorem identityValue_injection (c : Config) (input : Nat → Sample) (flag : Bool)
    (events : List Nat) (t : Nat) :
    identityValue c input ((if flag then [] else events) ++ [t]) =
      addWord c (input t) (if flag then 0 else identityValue c input events) := by
  cases flag <;> simp [identityValue_append, identityValue_singleton,
    addWord_bits, BitVec.add_comm]

structure IdentityState (c : Config) where
  data : DataState (List Nat)
  control : Control

def IdentityState.initial (c : Config) : IdentityState c :=
  ⟨DataState.initial [] c.memorySize, initialControl⟩

/-- Tag the current input event and retain exactly the feedback chosen by
the real source control; no contributor specification is consulted here. -/
def identityStep (c : Config) (clock : Nat) (s : IdentityState c) (newAcc : Bool) : IdentityState c :=
  let feedback := if valid c.length s.control then [] else s.data.ram1
  ⟨s.data.advance [] (feedback ++ [clock]), controlStep c.length s.control newAcc⟩

def identityRun (c : Config) (newAcc : Nat → Bool) : Nat → IdentityState c
  | 0 => IdentityState.initial c
  | t + 1 => identityStep c t (identityRun c newAcc t) (newAcc t)

def identityOutput (c : Config) (newAcc : Nat → Bool) (t : Nat) : List Nat :=
  (identityRun c newAcc t).data.ram1

def eraseIdentity (c : Config) (input : Nat → Sample) (s : IdentityState c) : State c :=
  ⟨dataMap (identityValue c input) s.data, s.control⟩

theorem identity_step_erasure (c : Config) (input : Nat → Sample) (clock : Nat)
    (s : IdentityState c) (newAcc : Bool) :
    eraseIdentity c input (identityStep c clock s newAcc) =
      step c (eraseIdentity c input s) (input clock) newAcc := by
  simp only [eraseIdentity, identityStep, step]
  rw [dataMap_advance, identityValue_nil, identityValue_injection]
  rfl

/-- Erasure preserves every pipeline register, every active memory cell,
and both control registers at every clock on arbitrary histories. -/
theorem identity_erasure (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool) (t : Nat) :
    eraseIdentity c input (identityRun c newAcc t) = run c input newAcc t := by
  induction t with
  | zero =>
    simp [eraseIdentity, identityRun, run, IdentityState.initial,
      State.initial, dataMap, DataState.initial, identityValue_nil]
  | succ t ih =>
    rw [identityRun, identity_step_erasure, ih]
    rfl

theorem identity_control_projection (c : Config) (newAcc : Nat → Bool) (t : Nat) :
    (identityRun c newAcc t).control = controlRun c.length newAcc t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simpa only [identityRun, identityStep, controlRun] using
      (congrArg (fun q => controlStep c.length q (newAcc t)) ih)

theorem identity_memory_size (c : Config) (newAcc : Nat → Bool) (t : Nat) :
    (identityRun c newAcc t).data.memory.length = c.memorySize := by
  induction t with
  | zero => simp [identityRun, IdentityState.initial, DataState.initial]
  | succ t ih =>
    simpa only [identityRun, identityStep, memory_size_advance] using ih

theorem identity_memory_nonempty (c : Config) (newAcc : Nat → Bool) (t : Nat) :
    (identityRun c newAcc t).data.memory ≠ [] := by
  intro h
  have hs := identity_memory_size c newAcc t
  rw [h] at hs
  have hp := c.memoryPositive
  simp only [List.length_nil] at hs
  omega

def identityInjected (c : Config) (newAcc : Nat → Bool) (t : Nat) : List Nat :=
  (if valid c.length (identityRun c newAcc t).control then [] else identityOutput c newAcc t) ++ [t]

theorem identity_flattened_transition (c : Config) (newAcc : Nat → Bool) (t : Nat) :
    (identityRun c newAcc (t + 1)).data.flatten =
      queueStep (identityRun c newAcc t).data.flatten (identityInjected c newAcc t) := by
  exact flatten_advance [] _ _ (identity_memory_nonempty c newAcc t)

theorem identity_initial_flatten (c : Config) :
    (IdentityState.initial c).data.flatten = List.replicate c.length ([] : List Nat) := by
  change List.replicate 2 ([] : List Nat) ++
    (List.replicate c.memorySize [] ++ List.replicate 2 []) = _
  rw [replicate_append, replicate_append]
  congr 1
  simp [Config.length]
  omega

theorem identity_flattened_size (c : Config) (newAcc : Nat → Bool) (t : Nat) :
    (identityRun c newAcc t).data.flatten.length = c.length := by
  rw [flatten_size, identity_memory_size]
  rfl

/-- Every executed pipeline slot contains its exact chronological event list.
This relation is proved from the transition, not assumed of a child delay. -/
theorem identity_slots (c : Config) (newAcc : Nat → Bool) (t i : Nat) (hi : i < c.length) :
    slot [] (identityRun c newAcc t).data.flatten i = contributors c newAcc (t + i) := by
  induction t generalizing i with
  | zero =>
    rw [show identityRun c newAcc 0 = IdentityState.initial c from rfl,
      identity_initial_flatten, slot_replicate]
    simpa using (contributors_startup c newAcc i hi).symm
  | succ t ih =>
    have hs := identity_flattened_size c newAcc t
    rw [identity_flattened_transition, slot_queueStep [] _ _ i (by omega), hs]
    by_cases hin : i + 1 < c.length
    · rw [ite_eq_left hin, ih (i + 1) hin]
      have he : t + (i + 1) = t + 1 + i := by omega
      simp only [he]
    · rw [ite_eq_right hin]
      have hlast : i + 1 = c.length := by omega
      have he : t + 1 + i = t + c.length := by omega
      rw [he, contributors_delayed]
      have htags : identityOutput c newAcc t = contributors c newAcc t := by
        simpa [identityOutput, DataState.flatten, slot] using ih 0 (length_positive c)
      simp only [identityInjected, identity_control_projection, control_valid_refinement, htags]

theorem identity_output_exact (c : Config) (newAcc : Nat → Bool) (t : Nat) :
    identityOutput c newAcc t = contributors c newAcc t := by
  simpa [identityOutput, DataState.flatten, slot] using identity_slots c newAcc t 0 (length_positive c)

theorem identity_nodup (c : Config) (newAcc : Nat → Bool) (t : Nat) :
    (identityOutput c newAcc t).Nodup := by
  rw [identity_output_exact]
  exact contributors_nodup c newAcc t

theorem identity_ordered (c : Config) (newAcc : Nat → Bool) (t : Nat) :
    (identityOutput c newAcc t).Pairwise (fun a b => a < b) := by
  rw [identity_output_exact]
  exact contributors_ordered c newAcc t

theorem identity_lane (c : Config) (newAcc : Nat → Bool) (t e : Nat)
    (he : e ∈ identityOutput c newAcc t) : e % c.length = t % c.length := by
  rw [identity_output_exact] at he
  exact contribution_lane c newAcc t e he

theorem identity_before_output (c : Config) (newAcc : Nat → Bool) (t e : Nat)
    (he : e ∈ identityOutput c newAcc t) : e + c.length ≤ t := by
  rw [identity_output_exact] at he
  exact contribution_before_output c newAcc t e he

theorem identity_first_delivery (c : Config) (newAcc : Nat → Bool) (t : Nat) :
    t ∈ identityOutput c newAcc (t + c.length) := by
  rw [identity_output_exact]
  exact input_is_delivered c newAcc t

/-- Each event is present at its precise first-delivery clock and absent
from every earlier executed output, including invalid/startup cycles. -/
theorem identity_first_occurrence (c : Config) (newAcc : Nat → Bool) (e : Nat) :
    e ∈ identityOutput c newAcc (e + c.length) ∧
      ∀ t, t < e + c.length → e ∉ identityOutput c newAcc t := by
  refine ⟨identity_first_delivery c newAcc e, ?_⟩
  intro t ht he
  have hb := identity_before_output c newAcc t e he
  omega

theorem identity_newest (c : Config) (newAcc : Nat → Bool) (t : Nat) :
    (identityOutput c newAcc (t + c.length)).getLast? = some t := by
  rw [identity_output_exact]
  exact newest_event c newAcc t

theorem identity_first_delivery_order (c : Config) (newAcc : Nat → Bool) (s t : Nat) :
    s ∈ identityOutput c newAcc (s + c.length) ∧
      t ∈ identityOutput c newAcc (t + c.length) ∧
      (s + c.length < t + c.length ↔ s < t) :=
  ⟨identity_first_delivery c newAcc s, identity_first_delivery c newAcc t,
    first_delivery_order c s t⟩

structure IdentityContract (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool) : Prop where
  erasure : ∀ t, eraseIdentity c input (identityRun c newAcc t) = run c input newAcc t
  events : ∀ t, identityOutput c newAcc t = contributors c newAcc t
  unique : ∀ t, (identityOutput c newAcc t).Nodup
  ordered : ∀ t, (identityOutput c newAcc t).Pairwise (fun a b => a < b)
  lane : ∀ t e, e ∈ identityOutput c newAcc t → e % c.length = t % c.length
  earliest : ∀ t e, e ∈ identityOutput c newAcc t → e + c.length ≤ t
  delivered : ∀ t, t ∈ identityOutput c newAcc (t + c.length)
  current : ∀ t, (identityOutput c newAcc (t + c.length)).getLast? = some t

/-- An executable provenance contract includes state erasure as well as
output event identity, so equal payloads cannot conceal event mistakes. -/
theorem complete_identity_contract (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool) :
    IdentityContract c input newAcc :=
  ⟨identity_erasure c input newAcc, identity_output_exact c newAcc,
    identity_nodup c newAcc, identity_ordered c newAcc, identity_lane c newAcc,
    identity_before_output c newAcc, identity_first_delivery c newAcc, identity_newest c newAcc⟩

end Casper.SimpleBramVacc
