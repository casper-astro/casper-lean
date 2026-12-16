import CasperLean.Core.Ports
import CasperLean.Fixed.SyncDelay.Circuit

namespace Casper.Fixed.SyncDelay

abbrev Stream := Nat → Input

def Legal (c : Config) (x : Stream) : Prop :=
  c.programmable = true → ∀ t, (x t).delay < 2^bitWidth c

def run (c : Config) (x : Stream) : Nat → State
  | 0 => ⟨0, false⟩
  | t+1 => (clock (generate c) (run c x t) (ports c (x t))).1

def output (c : Config) (x : Stream) (t : Nat) : Value :=
  (clock (generate c) (run c x t) (ports c (x t))).2

theorem run_succ (c : Config) (x : Stream) (t : Nat) :
    run c x (t+1) = nextState c (run c x t) (x t) := by
  rw [run, routed_clock]

theorem sample_fits (c : Config) (x : Stream) (hx : Legal c x) (t : Nat) :
    sample c (x t) < 2^bitWidth c := by
  unfold sample
  split
  · exact hx ‹_› t
  · exact (load_capacity c).2

theorem counter_bound (c : Config) (x : Stream) (t : Nat) :
    (run c x t).count < 2^bitWidth c := by
  have hp : 0 < 2^bitWidth c := Nat.pow_pos (by decide)
  induction t with
  | zero => exact hp
  | succ t ih =>
    rw [run_succ]
    simp only [nextState, counterUpdate]
    split
    · exact Nat.mod_lt _ hp
    split
    · exact Nat.mod_lt _ hp
    · exact ih

theorem count_step (c : Config) (x : Stream) (hx : Legal c x) (t : Nat) :
    (run c x (t+1)).count =
      if accepted c (x t) then sample c (x t)
      else (run c x t).count - (service c (x t)).toNat := by
  rw [run_succ]
  have hc := counter_bound c x t
  have hv := Nat.mod_eq_of_lt (sample_fits c x hx t)
  simp only [nextState, counterUpdate, hv]
  cases ha : accepted c (x t) with
  | true => rfl
  | false =>
    by_cases hz : (run c x t).count = 0
    · simp [advance, ha, hz]
    have hmod : ((run c x t).count + 2^bitWidth c - 1) % 2^bitWidth c =
        (run c x t).count - 1 := by
      rw [show (run c x t).count + 2^bitWidth c - 1 =
        (run c x t).count - 1 + 2^bitWidth c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    cases he : c.enabled <;> cases hen : (x t).en <;>
      simp [advance, ha, hz, he, hen, service, hmod]

/-- Independent input history, including the clock of the most recent event
    strictly before t and the cumulative number of servicing clocks. -/
def latest (c : Config) (x : Stream) : Nat → Option Nat
  | 0 => none
  | t+1 => if accepted c (x t) then some t else latest c x t

def ticks (c : Config) (x : Stream) : Nat → Nat
  | 0 => 0
  | t+1 => ticks c x t + (service c (x t)).toNat

def moved (c : Config) (x : Stream) : Nat → Bool
  | 0 => false
  | t+1 => service c (x t)

theorem latest_bound (c : Config) (x : Stream) (t u : Nat)
    (hu : latest c x t = some u) : u < t := by
  induction t with
  | zero => simp [latest] at hu
  | succ t ih =>
    rw [latest] at hu
    split at hu
    · cases hu; omega
    · exact Nat.lt_succ_of_lt (ih hu)

theorem ticks_mono (c : Config) (x : Stream) (a b : Nat) (h : a ≤ b) :
    ticks c x a ≤ ticks c x b := by
  induction b with
  | zero => rw [show a = 0 by omega]; exact Nat.le_refl _
  | succ b ih =>
    by_cases he : a = b+1
    · rw [he]; exact Nat.le_refl _
    have := ih (by omega)
    rw [ticks]
    omega

def remaining (c : Config) (x : Stream) (t : Nat) : Nat :=
  match latest c x t with
  | none => 0
  | some u => sample c (x u) - (ticks c x t - ticks c x (u+1))

theorem count_history (c : Config) (x : Stream) (hx : Legal c x) (t : Nat) :
    (run c x t).count = remaining c x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [count_step c x hx t, ih]
    unfold remaining
    rw [latest]
    cases ha : accepted c (x t)
    · cases hu : latest c x t with
      | none => simp
      | some u =>
        have hm := ticks_mono c x (u+1) t (latest_bound c x t u hu)
        simp only [Bool.false_eq_true, ↓reduceIte, ticks]
        rw [ticks] at hm
        omega
    · simp

/-- The registered advance suppresses repeated strobes when count one stalls.
    Only a nonzero result can matter, so an idle enable has no effect. -/
theorem due_service (c : Config) (x : Stream) (t : Nat) (active : useCounter c = true) :
    due c (run c x t) = (decide (1 = (run c x t).count) && moved c x t) := by
  cases t with
  | zero => simp [run, due, moved]
  | succ t =>
    rw [run_succ, moved]
    by_cases h : (run c x t).count = 0
    · cases he : c.enabled <;> cases hen : (x t).en <;> cases hs : (x t).sync <;>
        simp [due, gated, active, service, he, nextState, advance, h, accepted, hen, hs,
          counterUpdate]
    · cases he : c.enabled <;> simp [due, gated, active, service, he, nextState, advance, h]

/-- Expiry depends only on the trigger timestamp and service history. -/
def expiry (c : Config) (x : Stream) (t : Nat) : Bool :=
  match latest c x t with
  | none => false
  | some u => decide (sample c (x u) = (ticks c x t - ticks c x (u+1)) + 1) && moved c x t

theorem due_history (c : Config) (x : Stream) (hx : Legal c x) (t : Nat)
    (active : useCounter c = true) : due c (run c x t) = expiry c x t := by
  rw [due_service c x t active, count_history c x hx t]
  unfold remaining expiry
  cases latest c x t with
  | none => rfl
  | some u =>
    simp only
    congr 1
    apply decide_eq_decide.mpr
    omega

def contract (c : Config) (x : Stream) (t : Nat) : Bool :=
  if c.programmable then expiry c x t || (accepted c (x t) && decide ((x t).delay = 0))
  else if c.delayLen = 0 then (x t).sync else expiry c x t

theorem output_history (c : Config) (x : Stream) (hx : Legal c x) (t : Nat) :
    output c x t = .bit (contract c x t) := by
  rw [output, routed_clock]
  simp only [pulse, contract]
  cases hp : c.programmable
  · by_cases hd : c.delayLen = 0
    · simp [useCounter, hp, hd]
    · have hu : useCounter c = true := by simp [useCounter, hp, hd]
      simp [hu, hd, due_history c x hx t hu]
  · have hu : useCounter c = true := by simp [useCounter, hp]
    simp [hu, due_history c x hx t hu]

theorem complete_contract (c : Config) (x : Stream) (hx : Legal c x) (t : Nat) :
    generate c = layout (rows c.delayLen (max 2 (c.delayLen.log2+1)) c.enabled c.programmable) ∧
    c.delayLen < 2^bitWidth c ∧ (run c x t).count < 2^bitWidth c ∧
    (run c x t).count = remaining c x t ∧ output c x t = .bit (contract c x t) :=
  ⟨graph_exact c, (load_capacity c).2, counter_bound c x t,
   count_history c x hx t, output_history c x hx t⟩

end Casper.Fixed.SyncDelay

namespace Casper.Fixed.SyncDelay
namespace Simulink
open Casper.Simulink

def inputs (c : Config) : Ports :=
  match c.enabled, c.programmable with
  | false, false => syncOnly
  | true, false => single flagTy
  | false, true => single (unsignedTy (bitWidth c))
  | true, true => join (single flagTy) (single (unsignedTy (bitWidth c)))

def outputs : Ports := syncOnly

def encode : (c : Config) → Casper.Simulink.Stream (inputs c) → Nat → Input
  | ⟨_, _, false, false⟩, x, t => ⟨(x t).sync, true, 0⟩
  | ⟨_, _, true, false⟩, x, t => ⟨(x t).sync, ((x t).data ()).getLsbD 0, 0⟩
  | ⟨_, _, false, true⟩, x, t => ⟨(x t).sync, true, ((x t).data ()).toNat⟩
  | ⟨_, _, true, true⟩, x, t =>
    ⟨(x t).sync, ((x t).data (.inl ())).getLsbD 0, ((x t).data (.inr ())).toNat⟩

def block (c : Config) : SimulinkBlock (inputs c) outputs :=
  ⟨fun x t => ⟨fun i => Empty.elim i, (output c (encode c x) t).bitVal⟩⟩

theorem spec (c : Config) : Spec (block c) (fun x t =>
    ⟨fun i => Empty.elim i, contract c (encode c x) t⟩) := by
  intro x
  have hx : Legal c (encode c x) := by
    intro hp t
    rcases c with ⟨k, d, e, p⟩
    change p = true at hp
    subst p
    cases e
    · exact ((x t).data ()).isLt
    · exact ((x t).data (.inr ())).isLt
  funext t
  simp only [block, (complete_contract c (encode c x) hx t).2.2.2.2, Value.bitVal]

/-- Longer delays can restart on the next trigger, suppressing an earlier pulse. -/
theorem sync (k : Storage) (d : Nat) (hd : d ≤ 1) :
    SyncContract (block ⟨k, d, false, false⟩) d := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  let c : Config := ⟨k, d, false, false⟩
  let u := encode c x
  have hx : Legal c u := by simp [Legal, c]
  change (output c u t).bitVal = _
  rw [output, routed_clock]
  rcases Nat.eq_zero_or_pos d with hz | hp
  · subst d
    rfl
  · have he : d = 1 := by omega
    subst d
    cases t with
    | zero => simp [pulse, useCounter, c, due, run, gated, shift, Value.bitVal]
    | succ t =>
      have hb : (run c u t).count ≤ 1 := by
        rw [count_history c u hx, remaining]
        cases latest c u t <;> simp [sample, c]
      simp only [pulse, due, count_step c u hx t]
      have hsub : (run c u t).count - 1 = 0 := by omega
      rw [show service c (u t) = true from rfl, Bool.toNat_true, hsub]
      simp [accepted, useCounter, gated, sample, c, shift, Value.bitVal, pulses, u, encode]

end Simulink
end Casper.Fixed.SyncDelay
