import CasperLean.Blocks.FreezeCounterEval
import CasperLean.Blocks.FreezeCounterHistory

namespace Casper.Blocks.FreezeCounter
open Casper.HW

/-- Principal input-history refinement, on the actual executable netlist. -/
theorem boolean_contract (w : Nat) (en rst : Nat → Bool) (port t : Nat) :
    execute w (inputs en rst) port t = BooleanContract w en rst port t := by
  rw [execute_contract]
  have he : inputs en rst 1 = fun t => some (bit (en t)) := by
    funext t; simp [inputs]
  have hr : inputs en rst 2 = fun t => some (bit (rst t)) := by
    funext t; simp [inputs]
  rw [he,hr,contract_boolean]

theorem boolean_run_contract (w : Nat) (en rst : Nat → Bool) (T p t : Nat)
    (hp : p < 3) (ht : t ≤ T) :
    (((run w (inputs en rst) T)[p]?.bind (·[t]?)).getD none) =
      BooleanContract w en rst (p+1) t := by
  simp [run,hp,show t<T+1 by omega,boolean_contract]

@[simp] theorem bit_injective (a b : Bool) : bit a = bit b ↔ a = b := by
  cases a <;> cases b <;> decide

/-- Write-event eligibility refers only to the input history, at every clock. -/
theorem firing_iff (w : Nat) (en rst : Nat → Bool) (t : Nat) :
    execute w (inputs en rst) 2 t = some (bit true) ↔
      rst t = false ∧ en t = true ∧ (requests en rst t).length < capacity w := by
  simp [boolean_contract,BooleanContract,writes_iff]

/-- Exact identities, order, absence of duplicate writes and gap-free addresses
within the current reset epoch, expressed on actual execution. -/
theorem event_contract (w : Nat) (en rst : Nat → Bool) (T : Nat) :
    (∀ k, k ∈ acceptedRequests w en rst T ↔
      k < T ∧ execute w (inputs en rst) 2 k = some (bit true) ∧
        ∀ j, k < j → j < T → rst j = false) ∧
    (acceptedRequests w en rst T).Nodup ∧
    (acceptedRequests w en rst T).Pairwise (fun a b => a < b) ∧
    (acceptedRequests w en rst T).map (fun k => execute w (inputs en rst) 1 k) =
      (List.range (count w en rst T)).map (fun k => some (word w k)) := by
  refine ⟨?_,accepted_nodup w en rst T,accepted_ordered w en rst T,?_⟩
  · intro k
    simpa [boolean_contract,BooleanContract] using accepted_membership w en rst T k
  · have h := congrArg (List.map (fun k => some (word w k)))
      (accepted_addresses w en rst T)
    simpa [List.map_map,Function.comp_def,boolean_contract,BooleanContract] using h

theorem event_address (w : Nat) (en rst : Nat → Bool) (T k : Nat)
    (hk : k ∈ acceptedRequests w en rst T) :
    execute w (inputs en rst) 1 k =
      some (word w ((acceptedRequests w en rst T).idxOf k)) := by
  simp [boolean_contract,BooleanContract,accepted_address_rank w en rst T k hk]

/-- Enough enabled, nonreset input events cause actual completion. -/
theorem completion (w : Nat) (en rst : Nat → Bool) (t : Nat)
    (service : capacity w ≤ (requests en rst t).length) :
    execute w (inputs en rst) 1 t = some (word w 0) ∧
    execute w (inputs en rst) 2 t = some (bit false) ∧
    execute w (inputs en rst) 3 t = some (bit true) := by
  simpa only [boolean_contract] using completion_by_requests w en rst t service

/-- Explicit input-side fairness suffices after arbitrary earlier history and
with arbitrary stalls. No output-production premise is assumed. -/
theorem eventual_completion (w : Nat) (en rst : Nat → Bool) (start : Nat)
    (noReset : ∀ k, start ≤ k → rst k = false)
    (service : ∀ bound, ∃ k, bound ≤ k ∧ en k = true) :
    ∃ t, start ≤ t ∧ execute w (inputs en rst) 3 t = some (bit true) := by
  simpa only [boolean_contract] using fair_completion w en rst start noReset service

theorem reset_priority (w : Nat) (en rst : Nat → Bool) (t : Nat)
    (hr : rst t = true) :
    execute w (inputs en rst) 2 t = some (bit false) ∧
    execute w (inputs en rst) 1 (t+1) = some (word w 0) ∧
    execute w (inputs en rst) 3 (t+1) = some (bit false) := by
  simpa only [boolean_contract] using reset_controls w en rst t hr

/-- The visible port equations from the fixed block document. The only
history input is a selection from the full clock range. -/
theorem documented_ports (w : Nat) (en rst : Nat → Bool) (t : Nat) :
    let n := (epochClocks en rst t).length
    execute w (inputs en rst) 1 t = some (word w (if n < 2^w then n else 0)) ∧
    execute w (inputs en rst) 2 t = some (bit (en t && !rst t && decide (n < 2^w))) ∧
    execute w (inputs en rst) 3 t = some (bit (decide (2^w ≤ n))) := by
  dsimp only
  rw [← requests_eq_epochClocks]
  by_cases h : (requests en rst t).length < 2^w
  · simp [boolean_contract, BooleanContract, count, writes, capacity, h,
      Nat.min_eq_left h.le, Nat.mod_eq_of_lt h, Nat.not_le_of_gt h, Bool.and_comm]
  · simp [boolean_contract, BooleanContract, count, writes, capacity, h, Nat.le_of_not_lt h]

theorem write_enable_iff (w : Nat) (en rst : Nat → Bool) (t : Nat) :
    execute w (inputs en rst) 2 t = some (bit true) ↔
      en t = true ∧ rst t = false ∧ execute w (inputs en rst) 3 t = some (bit false) := by
  rw [firing_iff]
  simp [boolean_contract, BooleanContract, and_left_comm]

/-- The rising edge occurs exactly one clock after the last write. A
stall at the last address cannot cause completion. -/
theorem done_rises_iff (w : Nat) (en rst : Nat → Bool) (t : Nat) :
    (execute w (inputs en rst) 3 t = some (bit false) ∧
     execute w (inputs en rst) 3 (t+1) = some (bit true)) ↔
    (execute w (inputs en rst) 2 t = some (bit true) ∧
     execute w (inputs en rst) 1 t = some (word w (2^w - 1))) := by
  rw [firing_iff]
  have hp := capacity_positive w
  have addr (k : Nat) : word w k = word w (2^w - 1) ↔ k = capacity w - 1 := by
    simp [word, capacity]
  by_cases h : (requests en rst t).length < capacity w
  · have hc : count w en rst t % capacity w = (requests en rst t).length := by
      simp [count, Nat.min_eq_left h.le, Nat.mod_eq_of_lt h]
    cases he : en t <;> cases hr : rst t <;>
      simp [boolean_contract, BooleanContract, addr, hc, requests, h, he, hr] <;> omega
  · simp [boolean_contract, BooleanContract, h]

/-- On completion, exactly one write has taken place per address in this
epoch, in order. All three outputs persist up to and including a reset clock. -/
theorem completed_epoch (w : Nat) (en rst : Nat → Bool) (t : Nat)
    (hd : execute w (inputs en rst) 3 t = some (bit true)) :
    (acceptedRequests w en rst t).length = 2^w ∧
    (acceptedRequests w en rst t).map (fun k => execute w (inputs en rst) 1 k) =
      (List.range (2^w)).map (fun k => some (word w k)) ∧
    ∀ u, t ≤ u → (∀ j, t ≤ j → j < u → rst j = false) →
      execute w (inputs en rst) 1 u = some (word w 0) ∧
      execute w (inputs en rst) 2 u = some (bit false) ∧
      execute w (inputs en rst) 3 u = some (bit true) := by
  have service : capacity w ≤ (requests en rst t).length := by
    simpa [boolean_contract, BooleanContract] using hd
  have hc : count w en rst t = 2^w := Nat.min_eq_right service
  refine ⟨(accepted_length w en rst t).trans hc, ?_, ?_⟩
  · rw [(event_contract w en rst t).2.2.2, hc]
  · intro u htu nr
    exact completion w en rst u (service.trans (requests_length_mono en rst t u htu nr))

/-- An eligible clock preceded by exactly 2^w - 1 requests writes the last
address with done still low. The very next sample is frozen, even if reset
is asserted at that sample. -/
theorem last_write_boundary (w : Nat) (en rst : Nat → Bool) (t : Nat)
    (last : (epochClocks en rst t).length + 1 = 2^w)
    (he : en t = true) (hr : rst t = false) :
    execute w (inputs en rst) 1 t = some (word w (2^w - 1)) ∧
    execute w (inputs en rst) 2 t = some (bit true) ∧
    execute w (inputs en rst) 3 t = some (bit false) ∧
    execute w (inputs en rst) 1 (t+1) = some (word w 0) ∧
    execute w (inputs en rst) 2 (t+1) = some (bit false) ∧
    execute w (inputs en rst) 3 (t+1) = some (bit true) := by
  obtain ⟨ha, hw, hd⟩ := documented_ports w en rst t
  have h : (epochClocks en rst t).length < 2^w := by omega
  rw [ite_eq_left h, show (epochClocks en rst t).length = 2^w - 1 by omega] at ha
  simp only [he, hr, h, Nat.not_le_of_gt h, decide_true, decide_false] at hw hd
  refine ⟨ha, hw, hd, completion w en rst (t+1) ?_⟩
  simp [requests, he, hr, requests_eq_epochClocks, capacity, last]

theorem productive_execution (w k : Nat) (hk : k < capacity w) :
    execute w (inputs (fun _ => true) (fun _ => false)) 1 k = some (word w k) ∧
    execute w (inputs (fun _ => true) (fun _ => false)) 2 k = some (bit true) ∧
    execute w (inputs (fun _ => true) (fun _ => false)) 3 k = some (bit false) := by
  simpa only [boolean_contract] using productive_witness w k hk

theorem completion_execution (w : Nat) :
    execute w (inputs (fun _ => true) (fun _ => false)) 1 (capacity w) = some (word w 0) ∧
    execute w (inputs (fun _ => true) (fun _ => false)) 2 (capacity w) = some (bit false) ∧
    execute w (inputs (fun _ => true) (fun _ => false)) 3 (capacity w) = some (bit true) := by
  simpa only [boolean_contract] using completion_witness w

theorem zero_width_execution :
    execute 0 (inputs (fun _ => true) (fun _ => false)) 2 0 = some (bit true) ∧
    execute 0 (inputs (fun _ => true) (fun _ => false)) 1 1 = some (word 0 0) ∧
    execute 0 (inputs (fun _ => true) (fun _ => false)) 2 1 = some (bit false) ∧
    execute 0 (inputs (fun _ => true) (fun _ => false)) 3 1 = some (bit true) := by
  simpa only [boolean_contract] using zero_width_witness

/-- The documented default, including every write and every subsequent
sample under continuous enable. -/
theorem default_pass (t : Nat) :
    let inp := inputs (fun _ => true) (fun _ => false)
    execute 5 inp 1 t = some (word 5 (if t < 32 then t else 0)) ∧
    execute 5 inp 2 t = some (bit (decide (t < 32))) ∧
    execute 5 inp 3 t = some (bit (decide (32 ≤ t))) := by
  simpa [← requests_eq_epochClocks, requests_always] using
    documented_ports 5 (fun _ => true) (fun _ => false) t

/-- A single disabled clock holds the address; the next enabled clock resumes
at that same address, without loss or an additional clock of latency. -/
theorem stall_resume_witness :
    execute 2 (inputs (fun t => decide (t ≠ 1)) (fun _ => false)) 1 1 = some (word 2 1) ∧
    execute 2 (inputs (fun t => decide (t ≠ 1)) (fun _ => false)) 2 1 = some (bit false) ∧
    execute 2 (inputs (fun t => decide (t ≠ 1)) (fun _ => false)) 1 2 = some (word 2 1) ∧
    execute 2 (inputs (fun t => decide (t ≠ 1)) (fun _ => false)) 2 2 = some (bit true) ∧
    execute 2 (inputs (fun t => decide (t ≠ 1)) (fun _ => false)) 1 3 = some (word 2 2) := by
  norm_num [boolean_contract,BooleanContract,count,requests,writes,capacity]

/-- Simultaneous reset and enable at a completed count suppress the current
write and restart on the following clock; done has no asynchronous clear. -/
theorem simultaneous_reset_witness :
    execute 1 (inputs (fun _ => true) (fun t => decide (t = 2))) 3 2 = some (bit true) ∧
    execute 1 (inputs (fun _ => true) (fun t => decide (t = 2))) 2 2 = some (bit false) ∧
    execute 1 (inputs (fun _ => true) (fun t => decide (t = 2))) 1 3 = some (word 1 0) ∧
    execute 1 (inputs (fun _ => true) (fun t => decide (t = 2))) 3 3 = some (bit false) ∧
    execute 1 (inputs (fun _ => true) (fun t => decide (t = 2))) 2 3 = some (bit true) := by
  norm_num [boolean_contract,BooleanContract,count,requests,writes,capacity]

theorem disabled_reset_witness :
    execute 1 (inputs (fun t => decide (t < 2 ∨ t = 4)) (fun t => decide (t = 3))) 3 3 =
      some (bit true) ∧
    execute 1 (inputs (fun t => decide (t < 2 ∨ t = 4)) (fun t => decide (t = 3))) 1 4 =
      some (word 1 0) ∧
    execute 1 (inputs (fun t => decide (t < 2 ∨ t = 4)) (fun t => decide (t = 3))) 3 4 =
      some (bit false) ∧
    execute 1 (inputs (fun t => decide (t < 2 ∨ t = 4)) (fun t => decide (t = 3))) 2 4 =
      some (bit true) := by
  norm_num [boolean_contract,BooleanContract,count,requests,writes,capacity]

theorem next_present_iff (w : Nat) (q : Option Nat) (e r : Option TV) :
    (next w q e r).isSome = true ↔
      q.isSome = true ∧ ∃ ev rv, e = some ev ∧ r = some rv ∧ ev.ty = boolTy := by
  cases q <;> cases e <;> cases r <;> simp [next]

theorem state_present_iff (w : Nat) (e r : Nat → Option TV) (t : Nat) :
    (state w e r t).isSome = true ↔
      ∀ k < t, ∃ ev rv, e k = some ev ∧ r k = some rv ∧ ev.ty = boolTy := by
  induction t with
  | zero => simp [state]
  | succ t ih =>
    rw [state,next_present_iff,ih]
    constructor
    · rintro ⟨hp,hnow⟩ k hk
      by_cases h : k=t
      · simpa [h] using hnow
      · exact hp k (by omega)
    · intro h
      exact ⟨fun k hk => h k (by omega),h t (by omega)⟩

theorem write_present_iff (w : Nat) (q : Option Nat) (e r : Option TV) :
    (write w q e r).isSome = true ↔
      q.isSome = true ∧ ∃ ev rv, e = some ev ∧ r = some rv ∧
        ev.ty = boolTy ∧ rv.ty = boolTy := by
  cases q <;> cases e <;> cases r <;> simp [write]

theorem absent_state_sticky (w : Nat) (e r : Nat → Option TV) (t n : Nat)
    (h : state w e r t = none) : state w e r (t+n) = none := by
  induction n with
  | zero => simpa using h
  | succ n ih => simp [state,next,ih]

theorem missing_control_poison (w : Nat) (e r : Nat → Option TV) (t : Nat)
    (h : e t = none ∨ r t = none) : state w e r (t+1) = none := by
  cases h with
  | inl h => cases state w e r t <;> simp [state,next,h]
  | inr h => cases state w e r t <;> cases e t <;> simp [state,next,h]

/-- A missing control or mistyped enable loses the current write and all
future outputs. Reset metadata alone affects only the combinational write. -/
theorem control_failure (w : Nat) (inp : Nat → Nat → Option TV) (t : Nat)
    (bad : inp 1 t = none ∨ inp 2 t = none ∨
      ∃ e, inp 1 t = some e ∧ e.ty ≠ boolTy) :
    execute w inp 2 t = none ∧ ∀ n p, execute w inp p (t+1+n) = none := by
  have invalid : ∀ e r, inp 1 t = some e → inp 2 t = some r → e.ty ≠ boolTy := by
    intro e r he hr
    rcases bad with h | h | ⟨v,h,hv⟩
    · simp [he] at h
    · simp [hr] at h
    · exact (Option.some.inj (he.symm.trans h)).symm ▸ hv
  have lost : state w (inp 1) (inp 2) (t+1) = none := by
    rw [state, ← Option.not_isSome_iff_eq_none, next_present_iff]
    rintro ⟨_, e, r, he, hr, hty⟩
    exact invalid e r he hr hty
  constructor
  · rw [execute_contract, Contract, ← Option.not_isSome_iff_eq_none, write_present_iff]
    rintro ⟨_, e, r, he, hr, hty, _⟩
    exact invalid e r he hr hty
  · intro n p
    have h := absent_state_sticky w _ _ (t+1) n lost
    rw [execute_contract]
    match p with
    | 0 | 1 | 2 | 3 | _ + 4 => simp [Contract, h, address, write, finished]

theorem mistyped_reset (w : Nat) (inp : Nat → Nat → Option TV)
    (he : inp 1 0 = some (bit true)) (hr : inp 2 0 = some (word 1 1)) :
    execute w inp 2 0 = none ∧
    execute w inp 1 1 = some (word w 0) ∧
    execute w inp 3 1 = some (bit false) := by
  simp [execute_contract, Contract, state, next, write, address, finished,
    he, hr, word, bit, boolTy, low, Nat.ne_of_gt (capacity_positive w)]

theorem initialization (w : Nat) (inp : Nat → Nat → Option TV) :
    execute w inp 1 0 = some (word w 0) ∧
    execute w inp 3 0 = some (bit false) := by
  simp [execute_contract,Contract,state,address,finished,Nat.ne_of_gt (capacity_positive w)]

theorem absent_startup_write (w : Nat) :
    execute w (fun _ _ => none) 1 0 = some (word w 0) ∧
    execute w (fun _ _ => none) 2 0 = none ∧
    execute w (fun _ _ => none) 3 0 = some (bit false) ∧
    execute w (fun _ _ => none) 1 1 = none := by
  simp [execute_contract,Contract,state,address,finished,write,next,Nat.ne_of_gt (capacity_positive w)]

end Casper.Blocks.FreezeCounter
