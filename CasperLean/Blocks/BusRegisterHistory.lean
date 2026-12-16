/-
# Scalar register execution and independent event-history contract

The executable state below calls the repository's `Prim.regRE` semantics.
The specification independently searches the control history for the latest
reset or load event, then selects that event's payload and type. A separate
finite-prefix predicate records the interpreter's optional-value convention.
Neither the event search nor the specification calls the primitive or runner.
-/
import CasperLean.Core.AcyclicRunLemmas
-- Reuse primitive equation lemmas already realized there; do not serialize duplicates.
import CasperLean.Core.EvalLemmas

namespace Casper.Blocks.BusRegisterHistory
open Casper.HW Casper.HW.Netlist Casper.Fixed

abbrev Stream := ℕ → Option TV

/-- Actual primitive port order: data, optional reset, optional enable. -/
def portInputs {α : Type} (reset enable : Bool) (d rst en : α) : List α :=
  d :: ((if reset then [rst] else []) ++ if enable then [en] else [])

@[simp] theorem portInputs_length {α : Type} (reset enable : Bool) (d rst en : α) :
    (portInputs reset enable d rst en).length =
      1 + (if reset then 1 else 0) + (if enable then 1 else 0) := by
  cases reset <;> cases enable <;> rfl

@[simp] theorem portInputs_map {α β : Type} (f : α → β)
    (reset enable : Bool) (d rst en : α) :
    (portInputs reset enable d rst en).map f =
      portInputs reset enable (f d) (f rst) (f en) := by
  cases reset <;> cases enable <;> rfl

/-- Zero changes only stored bits; reset adopts the current data input's type. -/
def zero (v : TV) : TV := { v with bits := 0 }

/-- A Boolean control is read as its low bit, exactly as `Prim.regRE` does. -/
def bit (v : Option TV) : Bool := (v.map fun x => decide (x.bits % 2 = 1)).getD false

def resetActive (reset : Bool) (rst : Option TV) : Bool := reset && bit rst
def enableActive (enable : Bool) (en : Option TV) : Bool := !enable || bit en

/-- The interpreter requires all present ports even on a reset or hold cycle. -/
def supplied (reset enable : Bool) (d rst en : Option TV) : Bool :=
  d.isSome && (!reset || rst.isSome) && (!enable || en.isSome)

/-- Startup needs data at cycle zero; each preceding transition needs every port. -/
def live (reset enable : Bool) (d rst en : Stream) (t : ℕ) : Bool :=
  (d 0).isSome && (List.range t).all fun k => supplied reset enable (d k) (rst k) (en k)

/-- Direct executable primitive semantics for an arbitrary stream, including absence. -/
def registerState (reset enable : Bool) (d rst en : Stream) : ℕ → Option TV
  | 0 => (Prim.regRE reset enable 0).initState
      (portInputs reset enable (d 0) (rst 0) (en 0))
  | t+1 => (Prim.regRE reset enable 0).stepState
      (registerState reset enable d rst en t)
      (portInputs reset enable (d t) (rst t) (en t))

/-- Event identity is independent of payload equality. -/
inductive Origin where
  | startup
  | resetAt (clock : ℕ)
  | loadedAt (clock : ℕ)
  deriving DecidableEq, Repr

/-- Search newest-to-oldest for a reset or enabled input event. -/
def origin (reset enable : Bool) (rst en : Stream) (t : ℕ) : Origin :=
  match (List.range t).reverse.find? (fun k =>
      resetActive reset (rst k) || enableActive enable (en k)) with
  | none => .startup
  | some k => if resetActive reset (rst k) then .resetAt k else .loadedAt k

/-- Read the payload only after choosing its independent event identity. -/
def originValue (d : Stream) : Origin → Option TV
  | .startup => (d 0).map zero
  | .resetAt k => (d k).map zero
  | .loadedAt k => d k

/-- Independent complete optional-value specification for the scalar register. -/
def historySpec (reset enable : Bool) (d rst en : Stream) (t : ℕ) : Option TV :=
  if live reset enable d rst en t then originValue d (origin reset enable rst en t) else none

@[simp] theorem live_zero (reset enable : Bool) (d rst en : Stream) :
    live reset enable d rst en 0 = (d 0).isSome := by
  simp [live]

@[simp] theorem live_succ (reset enable : Bool) (d rst en : Stream) (t : ℕ) :
    live reset enable d rst en (t+1) =
      (live reset enable d rst en t && supplied reset enable (d t) (rst t) (en t)) := by
  simp [live, List.range_succ, Bool.and_assoc]

@[simp] theorem origin_zero (reset enable : Bool) (rst en : Stream) :
    origin reset enable rst en 0 = .startup := by
  simp [origin]

/-- This is proved from the reverse-history search, not used as its definition. -/
theorem origin_succ (reset enable : Bool) (rst en : Stream) (t : ℕ) :
    origin reset enable rst en (t+1) =
      if resetActive reset (rst t) then .resetAt t
      else if enableActive enable (en t) then .loadedAt t
      else origin reset enable rst en t := by
  cases hr : resetActive reset (rst t) <;> cases he : enableActive enable (en t) <;>
    simp [origin, List.range_succ, List.reverse_append, hr, he]

@[simp] theorem registerState_zero (reset enable : Bool) (d rst en : Stream) :
    registerState reset enable d rst en 0 = (d 0).map zero := by
  simp [registerState, portInputs, Prim.initState, toBits]
  rfl

/-- Exact primitive reduction with optional controls, including missing values. -/
theorem primitive_step (reset enable : Bool) (s d rst en : Option TV) :
    (Prim.regRE reset enable 0).stepState s (portInputs reset enable d rst en) =
      if s.isSome && supplied reset enable d rst en then
        if resetActive reset rst then d.map zero
        else if enableActive enable en then d else s
      else none := by
  cases reset <;> cases enable <;> cases s <;> cases d <;> cases rst <;> cases en <;>
    simp [Prim.stepState, portInputs, supplied, resetActive, enableActive, bit, zero, toBits]

theorem primitive_step_isSome (reset enable : Bool) (s d rst en : Option TV) :
    ((Prim.regRE reset enable 0).stepState s (portInputs reset enable d rst en)).isSome =
      (s.isSome && supplied reset enable d rst en) := by
  rw [primitive_step]
  cases reset <;> cases enable <;> cases s <;> cases d <;> cases rst <;> cases en <;>
    simp [supplied, resetActive, enableActive, bit] <;> split_ifs <;> rfl

/-- Exact presence, with no well-formedness assumption on input values or types. -/
theorem registerState_isSome (reset enable : Bool) (d rst en : Stream) (t : ℕ) :
    (registerState reset enable d rst en t).isSome = live reset enable d rst en t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [registerState, primitive_step_isSome, ih, live_succ]

/-- Principal scalar theorem: executable primitive state equals the independent
latest-event specification for every finite prefix of every optional history. -/
theorem registerState_eq_historySpec (reset enable : Bool) (d rst en : Stream) (t : ℕ) :
    registerState reset enable d rst en t = historySpec reset enable d rst en t := by
  induction t with
  | zero =>
    cases hd : d 0 <;> simp [historySpec, originValue, hd]
  | succ t ih =>
    rw [registerState, primitive_step, registerState_isSome, ih]
    simp only [historySpec, live_succ, origin_succ]
    cases hl : live reset enable d rst en t <;>
      cases hs : supplied reset enable (d t) (rst t) (en t) <;>
      cases hr : resetActive reset (rst t) <;>
      cases he : enableActive enable (en t) <;>
      simp [originValue]

theorem live_eq_true_iff (reset enable : Bool) (d rst en : Stream) (t : ℕ) :
    live reset enable d rst en t = true ↔
      (d 0).isSome = true ∧
        ∀ k < t, supplied reset enable (d k) (rst k) (en k) = true := by
  simp [live, List.all_eq_true, List.mem_range]

theorem supplied_of_present (reset enable : Bool) (d rst en : Option TV)
    (hd : d.isSome = true)
    (hr : reset = true → rst.isSome = true)
    (he : enable = true → en.isSome = true) :
    supplied reset enable d rst en = true := by
  cases reset <;> cases enable <;> simp_all [supplied]

/-- The input-side totality assumptions are satisfiable for every control mode. -/
theorem live_of_all_present (reset enable : Bool) (d rst en : Stream)
    (hd : ∀ k, (d k).isSome = true)
    (hr : reset = true → ∀ k, (rst k).isSome = true)
    (he : enable = true → ∀ k, (en k).isSome = true) (t : ℕ) :
    live reset enable d rst en t = true := by
  rw [live_eq_true_iff]
  exact ⟨hd 0, fun k _ => supplied_of_present reset enable _ _ _ (hd k)
    (fun h => hr h k) (fun h => he h k)⟩

/-- Arbitrary histories need only agree on this finite prefix. -/
theorem registerState_congr_prefix (reset enable : Bool)
    (d rst en d' rst' en' : Stream) (t : ℕ)
    (hd : ∀ k ≤ t, d k = d' k)
    (hr : ∀ k ≤ t, rst k = rst' k)
    (he : ∀ k ≤ t, en k = en' k) :
    registerState reset enable d rst en t = registerState reset enable d' rst' en' t := by
  induction t with
  | zero => simp [hd 0 (by omega)]
  | succ t ih =>
    rw [registerState, registerState]
    rw [ih (fun k hk => hd k (by omega)) (fun k hk => hr k (by omega))
      (fun k hk => he k (by omega)), hd t (by omega), hr t (by omega), he t (by omega)]

theorem historySpec_congr_prefix (reset enable : Bool)
    (d rst en d' rst' en' : Stream) (t : ℕ)
    (hd : ∀ k ≤ t, d k = d' k)
    (hr : ∀ k ≤ t, rst k = rst' k)
    (he : ∀ k ≤ t, en k = en' k) :
    historySpec reset enable d rst en t = historySpec reset enable d' rst' en' t := by
  rw [← registerState_eq_historySpec, ← registerState_eq_historySpec]
  exact registerState_congr_prefix reset enable d rst en d' rst' en' t hd hr he

/-- Reset wins even when the enable control is low. -/
theorem registerState_reset (reset enable : Bool) (d rst en : Stream) (t : ℕ)
    (hl : live reset enable d rst en t = true)
    (hs : supplied reset enable (d t) (rst t) (en t) = true)
    (hr : resetActive reset (rst t) = true) :
    registerState reset enable d rst en (t+1) = (d t).map zero := by
  simp [registerState, primitive_step, registerState_isSome, hl, hs, hr]

/-- Each serviced input event is produced exactly one clock later. -/
theorem registerState_load (reset enable : Bool) (d rst en : Stream) (t : ℕ)
    (hl : live reset enable d rst en t = true)
    (hs : supplied reset enable (d t) (rst t) (en t) = true)
    (hr : resetActive reset (rst t) = false)
    (he : enableActive enable (en t) = true) :
    registerState reset enable d rst en (t+1) = d t := by
  simp [registerState, primitive_step, registerState_isSome, hl, hs, hr, he]

theorem registerState_hold (reset enable : Bool) (d rst en : Stream) (t : ℕ)
    (hl : live reset enable d rst en t = true)
    (hs : supplied reset enable (d t) (rst t) (en t) = true)
    (hr : resetActive reset (rst t) = false)
    (he : enableActive enable (en t) = false) :
    registerState reset enable d rst en (t+1) = registerState reset enable d rst en t := by
  simp [registerState, primitive_step, registerState_isSome, hl, hs, hr, he]

theorem registerState_none_succ (reset enable : Bool) (d rst en : Stream) (t : ℕ)
    (h : registerState reset enable d rst en t = none) :
    registerState reset enable d rst en (t+1) = none := by
  rw [registerState, primitive_step, h]
  simp

/-- In the optional interpreter a poisoned register never recovers, including on reset. -/
theorem registerState_none_add (reset enable : Bool) (d rst en : Stream) (t n : ℕ)
    (h : registerState reset enable d rst en t = none) :
    registerState reset enable d rst en (t+n) = none := by
  induction n with
  | zero => simpa using h
  | succ n ih => exact registerState_none_succ reset enable d rst en (t+n) ih

theorem missing_data_poisons (reset enable : Bool) (d rst en : Stream) (t : ℕ)
    (h : d t = none) : registerState reset enable d rst en (t+1) = none := by
  simp [registerState, primitive_step, supplied, h]

theorem missing_reset_poisons (enable : Bool) (d rst en : Stream) (t : ℕ)
    (h : rst t = none) : registerState true enable d rst en (t+1) = none := by
  simp [registerState, primitive_step, supplied, h]

theorem missing_enable_poisons (reset : Bool) (d rst en : Stream) (t : ℕ)
    (h : en t = none) : registerState reset true d rst en (t+1) = none := by
  simp [registerState, primitive_step, supplied, h]

/-- Event capture is visible even when its payload equals earlier payloads. -/
theorem origin_load (reset enable : Bool) (rst en : Stream) (t : ℕ)
    (hr : resetActive reset (rst t) = false)
    (he : enableActive enable (en t) = true) :
    origin reset enable rst en (t+1) = .loadedAt t := by
  simp [origin_succ, hr, he]

theorem origin_reset (reset enable : Bool) (rst en : Stream) (t : ℕ)
    (hr : resetActive reset (rst t) = true) :
    origin reset enable rst en (t+1) = .resetAt t := by
  simp [origin_succ, hr]

/-- Provenance remains fixed throughout any interval with no reset or load event. -/
theorem origin_quiet (reset enable : Bool) (rst en : Stream) (a n : ℕ)
    (hq : ∀ k < n, resetActive reset (rst (a+k)) = false ∧
      enableActive enable (en (a+k)) = false) :
    origin reset enable rst en (a+n) = origin reset enable rst en a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, origin_succ, (hq n (by omega)).1, (hq n (by omega)).2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ih (fun k hk => hq k (by omega))

def Origin.stamp : Origin → ℕ
  | .startup => 0
  | .resetAt k | .loadedAt k => k+1

/-- No output can claim a future input event. -/
theorem origin_stamp_le (reset enable : Bool) (rst en : Stream) (t : ℕ) :
    (origin reset enable rst en t).stamp ≤ t := by
  induction t with
  | zero => simp [Origin.stamp]
  | succ t ih =>
    rw [origin_succ]
    split_ifs <;> simp_all [Origin.stamp]; omega

/-- Chronological provenance never moves backwards, including through stalls. -/
theorem origin_stamp_mono (reset enable : Bool) (rst en : Stream) :
    Monotone (fun t => (origin reset enable rst en t).stamp) := by
  apply monotone_nat_of_le_succ
  intro t
  have hb := origin_stamp_le reset enable rst en t
  rw [origin_succ]
  split_ifs <;> simp_all [Origin.stamp] <;> omega

theorem origin_loadedAt_bound (reset enable : Bool) (rst en : Stream) (t k : ℕ)
    (h : origin reset enable rst en t = .loadedAt k) : k < t := by
  have hb := origin_stamp_le reset enable rst en t
  rw [h] at hb
  exact Nat.lt_of_succ_le hb

theorem origin_resetAt_bound (reset enable : Bool) (rst en : Stream) (t k : ℕ)
    (h : origin reset enable rst en t = .resetAt k) : k < t := by
  have hb := origin_stamp_le reset enable rst en t
  rw [h] at hb
  exact Nat.lt_of_succ_le hb

/-- An identified input event was actually enabled and was not reset. -/
theorem origin_loadedAt_service (reset enable : Bool) (rst en : Stream) (t k : ℕ)
    (h : origin reset enable rst en t = .loadedAt k) :
    resetActive reset (rst k) = false ∧ enableActive enable (en k) = true := by
  unfold origin at h
  cases hf : (List.range t).reverse.find? (fun j =>
      resetActive reset (rst j) || enableActive enable (en j)) with
  | none => simp [hf] at h
  | some j =>
    cases hr : resetActive reset (rst j) with
    | false =>
      have hj : j = k := by simpa [hf, hr] using h
      subst j
      have hv := List.find?_some hf
      simp only [hr, Bool.false_or] at hv
      exact ⟨hr,hv⟩
    | true => simp [hf,hr] at h

/-- Numeric contents selected by an event; reset and startup are exactly zero. -/
def originBits (x : ℕ → ℕ) : Origin → ℕ
  | .startup | .resetAt _ => 0
  | .loadedAt k => x k

theorem historySpec_typed (reset enable : Bool) (ty : Ty) (x : ℕ → ℕ)
    (rst en : Stream) (t : ℕ)
    (hl : live reset enable (fun k => some ⟨ty,x k⟩) rst en t = true) :
    historySpec reset enable (fun k => some ⟨ty,x k⟩) rst en t =
      some ⟨ty,originBits x (origin reset enable rst en t)⟩ := by
  simp only [historySpec, hl, ↓reduceIte]
  cases origin reset enable rst en t <;> rfl

theorem registerState_typed (reset enable : Bool) (ty : Ty) (x : ℕ → ℕ)
    (rst en : Stream) (t : ℕ)
    (hl : live reset enable (fun k => some ⟨ty,x k⟩) rst en t = true) :
    registerState reset enable (fun k => some ⟨ty,x k⟩) rst en t =
      some ⟨ty,originBits x (origin reset enable rst en t)⟩ := by
  rw [registerState_eq_historySpec]
  exact historySpec_typed reset enable ty x rst en t hl

theorem originBits_lt (x : ℕ → ℕ) (w : ℕ) (o : Origin)
    (hx : ∀ k, x k < 2^w) : originBits x o < 2^w := by
  cases o <;> simp [originBits, hx]

def control (b : Bool) : TV := ⟨{ w := 1, bool := true }, if b then 1 else 0⟩

@[simp] theorem bit_control (b : Bool) : bit (some (control b)) = b := by
  cases b <;> rfl

/-- A productive witness for every reset/enable port combination, arbitrary
payloads, arbitrary types, and unbounded operation through all finite prefixes. -/
theorem always_service (reset enable : Bool) (d : ℕ → TV) (t : ℕ) :
    live reset enable (fun k => some (d k))
      (fun _ => some (control false)) (fun _ => some (control true)) t = true ∧
    origin reset enable (fun _ => some (control false))
      (fun _ => some (control true)) (t+1) = .loadedAt t ∧
    registerState reset enable (fun k => some (d k))
      (fun _ => some (control false)) (fun _ => some (control true)) (t+1) = some (d t) := by
  have hl : live reset enable (fun k => some (d k))
      (fun _ => some (control false)) (fun _ => some (control true)) t = true := by
    apply live_of_all_present <;> simp
  refine ⟨hl, ?_, ?_⟩
  · apply origin_load <;> simp [resetActive, enableActive]
  · apply registerState_load _ _ _ _ _ _ hl
    · simp [supplied]
    · simp [resetActive]
    · simp [enableActive]

/-- Distinct serviced clocks have distinct provenance even for equal payloads. -/
theorem always_service_identity (reset enable : Bool) (a b : ℕ) :
    origin reset enable (fun _ => some (control false))
      (fun _ => some (control true)) (a+1) =
    origin reset enable (fun _ => some (control false))
      (fun _ => some (control true)) (b+1) ↔ a = b := by
  simp [origin_succ, resetActive, enableActive]

/-- A concrete optional-interpreter boundary: missing reset poisons the first
transition despite a low enable. A present asserted reset one clock later
cannot recover the absent state. This is not a physical-wire claim. -/
theorem absent_reset_poison_witness :
    let d : Stream := fun _ => some ⟨{ w := 8 }, 37⟩
    let rst : Stream := fun k => if k = 0 then none else some (control true)
    let en : Stream := fun _ => some (control false)
    registerState true true d rst en 0 = some ⟨{ w := 8 }, 0⟩ ∧
      registerState true true d rst en 1 = none ∧
      registerState true true d rst en 2 = none := by
  exact ⟨rfl, rfl, rfl⟩

private theorem forIn_states {β : Type} (xs : List ℕ) (states : ℕ → β)
    (f : ℕ → β → Id (ForInStep β))
    (h : ∀ i (hi : i < xs.length), f xs[i] (states i) = .yield (states (i+1))) :
    forIn xs (states 0) f = (pure (states xs.length) : Id β) := by
  induction xs generalizing states with
  | nil => rfl
  | cons a xs ih =>
    have h0 := h 0 (by simp)
    change f a (states 0) = .yield (states 1) at h0
    rw [List.forIn_cons, h0]
    change forIn xs ((fun i => states (i+1)) 0) f =
      (pure ((fun i => states (i+1)) xs.length) : Id β)
    apply ih (fun i => states (i+1))
    intro i hi
    have hn := h (i+1) (by simp; omega)
    change f xs[i] (states (i+1)) = .yield (states (i+1+1)) at hn
    exact hn

abbrev samples (xs : Array (Option TV)) : Stream := fun t => xs[t]?.getD none

/-- Exact bridge from the actual imperative primitive runner to scalar state.
No promise about total streams, stable types, or present controls is required. -/
theorem runBlockStreams_regRE (ins : Array (Array (Option TV))) (T : ℕ)
    (reset enable : Bool) (d rst en : Array (Option TV)) :
    runBlockStreams ins T (.regRE reset enable 0) (portInputs reset enable d rst en) =
      #[(List.range (T+1)).toArray.map
        (registerState reset enable (samples d) (samples rst) (samples en))] := by
  let st := registerState reset enable (samples d) (samples rst) (samples en)
  let states (n : ℕ) : Option TV × Array (Option TV) :=
    (st n, (List.range n).toArray.map st)
  let step (t : ℕ) (s : Option TV × Array (Option TV)) : Id (ForInStep
      (Option TV × Array (Option TV))) :=
    pure (.yield ((Prim.regRE reset enable 0).stepState s.1
      (portInputs reset enable (samples d t) (samples rst t) (samples en t)), s.2.push s.1))
  have hs : ∀ i (hi : i < (List.range (T+1)).length),
      step (List.range (T+1))[i] (states i) = .yield (states (i+1)) := by
    intro i hi
    simp only [List.getElem_range]
    dsimp only [step, states, st, Id.run, Pure.pure]
    congr 1
    apply Prod.ext
    · rfl
    · apply Array.ext'
      simp [List.range_succ]
  have hloop := forIn_states (List.range (T+1)) states step hs
  simp only [List.length_range] at hloop
  have hinit : ((Prim.regRE reset enable 0).initState
      (portInputs reset enable (samples d 0) (samples rst 0) (samples en 0)),
      (#[] : Array (Option TV))) = states 0 := by
    simp [states, st, registerState]
  unfold runBlockStreams
  simp only [Prim.stateful, ↓reduceIte, portInputs_map]
  rw [hinit]
  change (do let s ← forIn (List.range (T+1)) (states 0) step
             pure #[s.2]).run = _
  rw [hloop]
  rfl

theorem runBlockStreams_regRE_sample (ins : Array (Array (Option TV))) (T t : ℕ)
    (reset enable : Bool) (d rst en : Array (Option TV)) (ht : t ≤ T) :
    ((runBlockStreams ins T (.regRE reset enable 0)
        (portInputs reset enable d rst en))[0]?.bind (·[t]?)).getD none =
      registerState reset enable (samples d) (samples rst) (samples en) t := by
  rw [runBlockStreams_regRE]
  simp [show t < T+1 by omega]

/-- The imperative primitive runner satisfies the independent event-history contract. -/
theorem runBlockStreams_regRE_history (ins : Array (Array (Option TV))) (T t : ℕ)
    (reset enable : Bool) (d rst en : Array (Option TV)) (ht : t ≤ T) :
    ((runBlockStreams ins T (.regRE reset enable 0)
        (portInputs reset enable d rst en))[0]?.bind (·[t]?)).getD none =
      historySpec reset enable (samples d) (samples rst) (samples en) t := by
  rw [runBlockStreams_regRE_sample ins T t reset enable d rst en ht,
    registerState_eq_historySpec]

end Casper.Blocks.BusRegisterHistory
