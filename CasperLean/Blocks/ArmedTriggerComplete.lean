import CasperLean.Blocks.ArmedTriggerProofs
import CasperLean.Blocks.ArmedTriggerHistory

namespace Casper.Blocks.ArmedTrigger
open Casper.HW

theorem edge_boolean (a : ℕ → Bool) (t : ℕ) :
    EdgeWordContract .rising true (fun u => some (bit (a u))) t =
      some (bit (rise a t)) := by
  by_cases hz : t=0
  · subst t
    cases h : a 0 <;>
      simp [EdgeWordContract,edgeWordValue,edgeWordPredicate,bit,edgeBit,rise,edgePrevious,h]
  · cases hn : a t <;> cases hp : a (t-1) <;>
      simp [EdgeWordContract,edgeWordValue,edgeWordPredicate,bit,edgeBit,rise,
        edgePrevious,hz,show 1≤t by omega,hn,hp]

theorem boolean_state (a x : ℕ → Bool) (t : ℕ) :
    wordState (fun u => some (bit (a u))) (fun u => some (bit (x u))) t =
      some (ready a x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [wordState,ih,edge_boolean]
    simp only [wordNext,Option.bind_eq_bind,Option.bind_some,bit_type,ite_true,low_bit,ready]
    cases rise a t <;> rfl

/-- Every Boolean history is admitted, with the exact one-bit, unsigned,
binary-point-zero Boolean output at the trigger's original clock. -/
theorem boolean_contract (a x : ℕ → Bool) (t : ℕ) :
    execute (booleanInputs a x) t = some (bit (fires a x t)) := by
  rw [execute_contract]
  have ha : booleanInputs a x 1 = fun u => some (bit (a u)) := by
    funext u; simp [booleanInputs]
  have hx : booleanInputs a x 2 = fun u => some (bit (x u)) := by
    funext u; simp [booleanInputs]
  rw [ha,hx]
  simp [WordContract,boolean_state,wordOutput,fires]

theorem boolean_run_contract (a x : ℕ → Bool) (T t : ℕ) (ht : t ≤ T) :
    (((run (booleanInputs a x) T)[0]?.bind (·[t]?)).getD none) =
      some (bit (fires a x t)) := by
  simp [run,show t<T+1 by omega,boolean_contract]

@[simp] theorem bit_eq_iff (a b : Bool) : bit a = bit b ↔ a=b := by
  cases a <;> cases b <;> decide

/-- Principal event clause on actual execution, independent of any observed
output hypothesis: eligibility is entirely a predicate on the input history. -/
theorem firing_iff (a x : ℕ → Bool) (t : ℕ) :
    execute (booleanInputs a x) t = some (bit true) ↔
      Available a x t ∧ x t = true := by
  simp only [boolean_contract,Option.some.injEq,bit_eq_iff,fires_iff_available]

/-- Input-side service ensures an actual delivered output at a bounded time. -/
theorem delivery (a x : ℕ → Bool) (r bound : ℕ)
    (edge : rise a r = true) (later : r < bound) (service : x bound = true) :
    ∃ t, r < t ∧ t ≤ bound ∧ execute (booleanInputs a x) t = some (bit true) := by
  obtain ⟨t,hr,hb,hf⟩ := rearm_delivery_by a x r bound edge later service
  exact ⟨t,hr,hb,by rw [boolean_contract,hf]⟩

theorem initial_delivery (a x : ℕ → Bool) (bound : ℕ) (service : x bound = true) :
    ∃ t, t ≤ bound ∧ execute (booleanInputs a x) t = some (bit true) := by
  obtain ⟨t,hb,hf⟩ := initial_delivery_by a x bound service
  exact ⟨t,hb,by rw [boolean_contract,hf]⟩

/-- Unbounded progress for arbitrary histories under explicit, satisfiable
input-side service: unbounded rearming and a later high trigger after each arm.
No output-production or scheduling-correctness premise is assumed. -/
theorem fair_delivery (a x : ℕ → Bool)
    (arms : ∀ bound, ∃ r, bound ≤ r ∧ rise a r = true)
    (service : ∀ r, rise a r = true → ∃ s, r < s ∧ x s = true) (bound : ℕ) :
    ∃ t, bound < t ∧ execute (booleanInputs a x) t = some (bit true) := by
  obtain ⟨r,hb,he⟩ := arms bound
  obtain ⟨s,hrs,hx⟩ := service r he
  obtain ⟨t,hrt,_,hf⟩ := delivery a x r s he hrs hx
  exact ⟨t,by omega,hf⟩

theorem fairness_witness :
    (∀ bound : ℕ, ∃ r, bound ≤ r ∧ rise periodicArm r = true) ∧
    (∀ r : ℕ, rise periodicArm r = true →
      ∃ s, r < s ∧ (fun _ : ℕ => true) s = true) := by
  constructor
  · intro bound
    exact ⟨2*bound,by omega,periodic_rise_even bound⟩
  · intro r _
    exact ⟨r+1,by omega,rfl⟩

theorem simultaneous_priority (a x : ℕ → Bool) (t : ℕ)
    (edge : rise a t = true) :
    execute (booleanInputs a x) (t+1) = some (bit (x (t+1))) := by
  rw [boolean_contract,next_output_after_rearm a x t edge]

/-- An independent observation of actual execution using clock identities. -/
def observedEvents (inp : ℕ → ℕ → Option TV) (T : ℕ) : List ℕ :=
  (List.range (T+1)).filter fun t => decide (execute inp t = some (bit true))

theorem observed_events_exact (a x : ℕ → Bool) (T : ℕ) :
    observedEvents (booleanInputs a x) T = eventTimes a x T := by
  unfold observedEvents eventTimes
  apply List.filter_congr
  intro t ht
  simp [boolean_contract]

/-- No loss of eligible triggers, no invented identity, no duplicate identity,
and strict input-clock order, all stated on the executable observation. -/
theorem event_identity (a x : ℕ → Bool) (T : ℕ) :
    (∀ t, t ∈ observedEvents (booleanInputs a x) T ↔
      t ≤ T ∧ Available a x t ∧ x t = true) ∧
    (observedEvents (booleanInputs a x) T).Nodup ∧
    (observedEvents (booleanInputs a x) T).Pairwise (fun u v => u < v) := by
  rw [observed_events_exact]
  exact ⟨eventTimes_spec a x T,eventTimes_nodup a x T,eventTimes_ordered a x T⟩

theorem repeated_delivery_requires_rearm (a x : ℕ → Bool) (u v : ℕ)
    (hu : execute (booleanInputs a x) u = some (bit true))
    (hv : execute (booleanInputs a x) v = some (bit true)) (order : u < v) :
    ∃ r, u ≤ r ∧ r < v ∧ rise a r = true := by
  apply two_fires_require_rearm a x u v _ _ order
  · simpa only [boolean_contract,Option.some.injEq,bit_eq_iff] using hu
  · simpa only [boolean_contract,Option.some.injEq,bit_eq_iff] using hv

/-- A productive actual-execution witness after every arbitrary idle length. -/
theorem productive_witness (n : ℕ) :
    execute (booleanInputs (fun _ => false) (fun t => decide (t=n))) n =
      some (bit true) := by rw [boolean_contract,one_shot_witness]

/-- Actual operation continues without a finite horizon bound. -/
theorem unbounded_delivery (n : ℕ) :
    execute (booleanInputs periodicArm (fun _ => true)) (2*n+1) = some (bit true) := by
  rw [boolean_contract,periodic_delivery]

/-- The stronger universal one-clock-pulse interpretation of the mask help is
false for the actual represented circuit. The source priority is retained. -/
theorem consecutive_high_execution :
    execute (booleanInputs (fun _ => true) (fun _ => true)) 0 = some (bit true) ∧
    execute (booleanInputs (fun _ => true) (fun _ => true)) 1 = some (bit true) ∧
    execute (booleanInputs (fun _ => true) (fun _ => true)) 2 = some (bit false) := by
  simp [boolean_contract,fires,ready,rise,edgePrevious]

theorem no_three_high_outputs (a x : ℕ → Bool) (t : ℕ)
    (h0 : execute (booleanInputs a x) t = some (bit true))
    (h1 : execute (booleanInputs a x) (t+1) = some (bit true)) :
    execute (booleanInputs a x) (t+2) = some (bit false) := by
  have hf0 : fires a x t = true := by
    simpa only [boolean_contract,Option.some.injEq,bit_eq_iff] using h0
  have hf1 : fires a x (t+1) = true := by
    simpa only [boolean_contract,Option.some.injEq,bit_eq_iff] using h1
  rw [boolean_contract,no_three_consecutive a x t hf0 hf1]

theorem no_same_clock_bypass (a x : ℕ → Bool) (t : ℕ)
    (hq : ready a x t = false) (he : rise a t = true) :
    execute (booleanInputs a x) t = some (bit false) ∧
    execute (booleanInputs a x) (t+1) = some (bit (x (t+1))) := by
  obtain ⟨hf,_,hn⟩ := disarmed_rearm_timing a x t hq he
  exact ⟨by rw [boolean_contract,hf],by rw [boolean_contract,hn]⟩

theorem output_metadata (q : Option Bool) (x : Option TV) (v : TV)
    (h : wordOutput q x = some v) :
    v.ty = boolTy ∧ v.bits < 2 ∧ v.val = (v.bits : ℤ) := by
  cases q with
  | none => simp [wordOutput] at h
  | some q =>
    cases x with
    | none => simp [wordOutput] at h
    | some x =>
      by_cases hx : x.ty = boolTy
      · simp [wordOutput,hx] at h
        subst v
        cases q && low x <;> decide
      · simp [wordOutput,hx] at h

theorem execute_metadata (inp : ℕ → ℕ → Option TV) (t : ℕ) (v : TV)
    (h : execute inp t = some v) :
    v.ty = boolTy ∧ v.bits < 2 ∧ v.val = (v.bits : ℤ) := by
  rw [execute_contract] at h
  exact output_metadata _ _ _ h

/-- Even a low register output does not hide absent or incompatible trigger data. -/
theorem output_present_iff (q : Option Bool) (x : Option TV) :
    (wordOutput q x).isSome = true ↔ q.isSome = true ∧ ∃ v, x=some v ∧ v.ty=boolTy := by
  cases q <;> cases x <;> simp [wordOutput]

theorem next_present_iff (q : Option Bool) (e x : Option TV) :
    (wordNext q e x).isSome = true ↔
      q.isSome = true ∧ e.isSome = true ∧ ∃ v, x=some v ∧ v.ty=boolTy := by
  cases q <;> cases e <;> cases x <;> simp [wordNext]

/-- One missing state is permanent in this optional-value interpreter, even if
later arm edges are present. This is an explicit model boundary, not HDL X behavior. -/
theorem absent_state_sticky (a x : ℕ → Option TV) (t k : ℕ)
    (h : wordState a x t = none) : wordState a x (t+k) = none := by
  induction k with
  | zero => simpa using h
  | succ k ih => simp [wordState,wordNext,ih]

theorem missing_trigger_poison (a x : ℕ → Option TV) (t : ℕ) (h : x t = none) :
    wordState a x (t+1) = none := by
  rw [wordState]
  cases wordState a x t <;> cases EdgeWordContract .rising true a t <;>
    simp [wordNext,h]

theorem missing_arm_poison (a x : ℕ → Option TV) (t : ℕ) (h : a t = none) :
    wordState a x (t+1) = none := by
  rw [wordState]
  cases wordState a x t <;> simp [wordNext,EdgeWordContract,h]

theorem wrong_trigger_type_poison (a x : ℕ → Option TV) (t : ℕ) (v : TV)
    (hx : x t = some v) (h : v.ty ≠ boolTy) : wordState a x (t+1) = none := by
  rw [wordState]
  cases wordState a x t <;> cases EdgeWordContract .rising true a t <;>
    simp [wordNext,hx,h]

theorem edge_prefix {a b : ℕ → Option TV} (t : ℕ)
    (h : ∀ u ≤ t, a u = b u) :
    EdgeWordContract .rising true a t = EdgeWordContract .rising true b t := by
  simp only [EdgeWordContract,h t (Nat.le_refl _),h (t-1) (Nat.sub_le _ _)]

theorem state_prefix {a b x y : ℕ → Option TV} (t : ℕ)
    (ha : ∀ u < t, a u=b u) (hx : ∀ u < t, x u=y u) :
    wordState a x t = wordState b y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [wordState,wordState,ih (fun u hu => ha u (by omega))
      (fun u hu => hx u (by omega)),edge_prefix t (fun u hu => ha u (by omega)),
      hx t (by omega)]

/-- No future input or unused input port can affect an already produced sample. -/
theorem prefix_consistency (inp inp' : ℕ → ℕ → Option TV) (t : ℕ)
    (ha : ∀ u ≤ t, inp 1 u = inp' 1 u)
    (hx : ∀ u ≤ t, inp 2 u = inp' 2 u) : execute inp t = execute inp' t := by
  rw [execute_contract,execute_contract]
  unfold WordContract
  rw [state_prefix t (fun u hu => ha u (by omega)) (fun u hu => hx u (by omega)),
    hx t (Nat.le_refl _)]

theorem run_prefix (inp : ℕ → ℕ → Option TV) (T U t : ℕ)
    (hT : t ≤ T) (hU : t ≤ U) :
    (((run inp T)[0]?.bind (·[t]?)).getD none) =
      (((run inp U)[0]?.bind (·[t]?)).getD none) := by
  rw [run_contract inp T t hT,run_contract inp U t hU]

theorem fuel_independence (inp : ℕ → ℕ → Option TV) (t f g : ℕ)
    (hf : fuel t ≤ f) (hg : fuel t ≤ g) :
    drawing.eval inp f t .out 1 = drawing.eval inp g t .out 1 := by
  exact (family_contract .fixed inp t f hf).trans (family_contract .fixed inp t g hg).symm

theorem zero_fuel_absent (inp : ℕ → ℕ → Option TV) (t : ℕ) :
    drawing.eval inp 0 t .out 1 = none := rfl

theorem run_outside_horizon (inp : ℕ → ℕ → Option TV) (T t : ℕ) (ht : T < t) :
    (((run inp T)[0]?.bind (·[t]?)).getD none) = none := by
  simp [run,show ¬t<T+1 by omega]

end Casper.Blocks.ArmedTrigger
