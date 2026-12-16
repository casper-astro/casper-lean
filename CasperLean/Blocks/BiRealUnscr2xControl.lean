import Std

/-!
Clocked control primitives for the resolved bi_real_unscr_2x component circuit.
The machine state is observed before the current clock edge.  The specification
searches event identities and counts input-side service, rather than executing
the register machine.  `none` is unavailable modeled data, not a physical valid
port or a claim about System Generator register startup voltages.
-/
namespace Casper.BiRealUnscr2x

/-- The enabled one-register delay used by the source's odd path. -/
def enabledCell (enable : Nat → Bool) (data : Nat → Option α) : Nat → Option α
  | 0 => none
  | t + 1 => if enable t then data t else enabledCell enable data t

/-- Backwards search for the latest enabled clock in the strict input prefix. -/
def latestEnabled (enable : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | t + 1 => if enable t then some t else latestEnabled enable t

theorem enabledCell_contract (enable : Nat → Bool) (data : Nat → Option α)
    (t : Nat) :
    enabledCell enable data t = (latestEnabled enable t).bind data := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases h : enable t <;> simp [enabledCell, latestEnabled, h, ih]

theorem enabledCell_map (enable : Nat → Bool) (data : Nat → Option α)
    (f : α → β) (t : Nat) :
    enabledCell enable (fun s => (data s).map f) t =
      (enabledCell enable data t).map f := by
  induction t with
  | zero => rfl
  | succ t ih => cases h : enable t <;> simp [enabledCell, h, ih]

theorem latestEnabled_evidence (enable : Nat → Bool) (t s : Nat)
    (h : latestEnabled enable t = some s) :
    s < t ∧ enable s = true ∧
      ∀ u, s < u → u < t → enable u = false := by
  induction t generalizing s with
  | zero => simp [latestEnabled] at h
  | succ t ih =>
    cases he : enable t with
    | false =>
      have hp : latestEnabled enable t = some s := by
        simpa [latestEnabled, he] using h
      obtain ⟨hst, hs, hlast⟩ := ih s hp
      refine ⟨by omega, hs, ?_⟩
      intro u hsu hut
      by_cases hut' : u < t
      · exact hlast u hsu hut'
      · have hu : u = t := by omega
        simpa [hu] using he
    | true =>
      have hts : t = s := by simpa [latestEnabled, he] using h
      subst s
      exact ⟨by omega, he, by intro u htu hut; omega⟩

theorem latestEnabled_of_last (enable : Nat → Bool) (t s : Nat)
    (hst : s < t) (hs : enable s = true)
    (hlast : ∀ u, s < u → u < t → enable u = false) :
    latestEnabled enable t = some s := by
  induction t generalizing s with
  | zero => omega
  | succ t ih =>
    by_cases hst' : s < t
    · have he : enable t = false := hlast t hst' (by omega)
      rw [latestEnabled]
      simp only [he, Bool.false_eq_true, ↓reduceIte]
      exact ih s hst' hs (by intro u hsu hut; exact hlast u hsu (by omega))
    · have hst' : s = t := by omega
      subst s
      simp [latestEnabled, hs]

theorem latestEnabled_characterization (enable : Nat → Bool) (t s : Nat) :
    latestEnabled enable t = some s ↔
      s < t ∧ enable s = true ∧
        ∀ u, s < u → u < t → enable u = false :=
  ⟨latestEnabled_evidence enable t s,
    fun h => latestEnabled_of_last enable t s h.1 h.2.1 h.2.2⟩

theorem enabledCell_stall (enable : Nat → Bool) (data : Nat → Option α)
    (t : Nat) (h : enable t = false) :
    enabledCell enable data (t+1) = enabledCell enable data t := by
  simp [enabledCell, h]

theorem enabledCell_delivery (enable : Nat → Bool) (data : Nat → Option α)
    (s : Nat) (h : enable s = true) :
    enabledCell enable data (s+1) = data s := by
  simp [enabledCell, h]

theorem enabledCell_held_delivery (enable : Nat → Bool) (data : Nat → Option α)
    (t s : Nat) (hst : s < t) (hs : enable s = true)
    (hlast : ∀ u, s < u → u < t → enable u = false) :
    enabledCell enable data t = data s := by
  rw [enabledCell_contract, latestEnabled_of_last enable t s hst hs hlast]
  rfl

theorem enabledCell_prefix_consistency (enableA enableB : Nat → Bool)
    (dataA dataB : Nat → Option α) (t : Nat)
    (he : ∀ s, s < t → enableA s = enableB s)
    (hd : ∀ s, s < t → dataA s = dataB s) :
    enabledCell enableA dataA t = enabledCell enableB dataB t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he' := he t (by omega)
    have hd' := hd t (by omega)
    simp only [enabledCell, he', hd']
    split
    · rfl
    · exact ih (by intro s hs; exact he s (by omega))
        (by intro s hs; exact hd s (by omega))

theorem enabledCell_progress (enable : Nat → Bool) (data : Nat → Option α)
    (service : ∀ bound, ∃ s, bound ≤ s ∧ enable s = true ∧ ∃ v, data s = some v) :
    ∀ bound, ∃ t v, bound < t ∧ enabledCell enable data t = some v := by
  intro bound
  obtain ⟨s, hbs, he, v, hv⟩ := service bound
  refine ⟨s+1, v, by omega, ?_⟩
  rw [enabledCell_delivery enable data s he, hv]

/-- The provenance channel makes equal-payload enabled events distinguishable. -/
def enabledStamped (enable : Nat → Bool) (data : Nat → Option α) (t : Nat) :
    Option (Nat × α) :=
  enabledCell enable (fun s => (data s).map (fun v => (s, v))) t

theorem enabledStamped_projection (enable : Nat → Bool) (data : Nat → Option α)
    (t : Nat) :
    (enabledStamped enable data t).map Prod.snd = enabledCell enable data t := by
  unfold enabledStamped
  rw [← enabledCell_map]
  simp only [Option.map_map, Function.comp_def]
  simp

theorem enabledStamped_origin (enable : Nat → Bool) (data : Nat → Option α)
    (t s : Nat) (v : α) (h : enabledStamped enable data t = some (s,v)) :
    s < t ∧ enable s = true ∧ data s = some v ∧
      ∀ u, s < u → u < t → enable u = false := by
  unfold enabledStamped at h
  rw [enabledCell_contract] at h
  cases hi : latestEnabled enable t with
  | none => simp [hi] at h
  | some r =>
    cases hd : data r with
    | none => simp [hi, hd] at h
    | some w =>
      have hp : (r,w) = (s,v) := by simpa [hi, hd] using h
      cases hp
      obtain ⟨hrt, hr, hlast⟩ := latestEnabled_evidence enable t s hi
      exact ⟨hrt, hr, hd, hlast⟩

/-- Source Counter semantics: synchronous reset has priority over enable. -/
def counterCell (period : Nat) (reset enable : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 =>
      if reset t then 0
      else if enable t then (counterCell period reset enable t + 1) % period
      else counterCell period reset enable t

/-- The first clock after the latest reset, or zero before any reset. -/
def restartEpoch (reset : Nat → Bool) (t : Nat) : Nat :=
  ((latestEnabled reset t).map (fun r => r+1)).getD 0

theorem restartEpoch_zero (reset : Nat → Bool) : restartEpoch reset 0 = 0 := rfl

theorem restartEpoch_succ (reset : Nat → Bool) (t : Nat) :
    restartEpoch reset (t+1) = if reset t then t+1 else restartEpoch reset t := by
  cases h : reset t <;> simp [restartEpoch, latestEnabled, h]

theorem restartEpoch_le (reset : Nat → Bool) (t : Nat) : restartEpoch reset t ≤ t := by
  induction t with
  | zero => exact Nat.le_refl 0
  | succ t ih => rw [restartEpoch_succ]; split <;> omega

/-- Number of enabled events in [start,t), before applying counter wrap. -/
def serviceCountFrom (enable : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => serviceCountFrom enable start t +
      if start ≤ t ∧ enable t = true then 1 else 0

theorem serviceCountFrom_future (enable : Nat → Bool) (start t : Nat)
    (ht : t ≤ start) : serviceCountFrom enable start t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hst : ¬ start ≤ t := by omega
    simp [serviceCountFrom, ih (by omega), hst]

theorem counter_contract (period : Nat) (reset enable : Nat → Bool) (t : Nat) :
    counterCell period reset enable t =
      serviceCountFrom enable (restartEpoch reset t) t % period := by
  induction t with
  | zero => simp [counterCell, serviceCountFrom]
  | succ t ih =>
    cases hr : reset t with
    | true =>
      have hepoch : restartEpoch reset (t+1) = t+1 := by
        simp [restartEpoch_succ, hr]
      simp [counterCell, hr, hepoch, serviceCountFrom_future]
    | false =>
      have hepoch : restartEpoch reset (t+1) = restartEpoch reset t := by
        simp [restartEpoch_succ, hr]
      have hbound := restartEpoch_le reset t
      cases he : enable t <;>
        simp [counterCell, hr, he, hepoch, serviceCountFrom, hbound, ih, Nat.add_mod]

theorem counter_bounded (period : Nat) (hperiod : 0 < period)
    (reset enable : Nat → Bool) (t : Nat) :
    counterCell period reset enable t < period := by
  rw [counter_contract]
  exact Nat.mod_lt _ hperiod

theorem counter_reset_priority (period : Nat) (reset enable : Nat → Bool)
    (t : Nat) (hr : reset t = true) :
    counterCell period reset enable (t+1) = 0 := by
  simp [counterCell, hr]

theorem counter_stall (period : Nat) (reset enable : Nat → Bool)
    (t : Nat) (hr : reset t = false) (he : enable t = false) :
    counterCell period reset enable (t+1) = counterCell period reset enable t := by
  simp [counterCell, hr, he]

theorem counter_service (period : Nat) (reset enable : Nat → Bool)
    (t : Nat) (hr : reset t = false) (he : enable t = true) :
    counterCell period reset enable (t+1) =
      (counterCell period reset enable t + 1) % period := by
  simp [counterCell, hr, he]

theorem counter_prefix_consistency (period : Nat) (resetA resetB enableA enableB : Nat → Bool)
    (t : Nat) (hr : ∀ s, s < t → resetA s = resetB s)
    (he : ∀ s, s < t → enableA s = enableB s) :
    counterCell period resetA enableA t = counterCell period resetB enableB t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hr' := hr t (by omega)
    have he' := he t (by omega)
    have hp := ih (by intro s hs; exact hr s (by omega))
      (by intro s hs; exact he s (by omega))
    simp [counterCell, hr', he', hp]

theorem latestEnabled_never (t : Nat) : latestEnabled (fun _ => false) t = none := by
  induction t with
  | zero => rfl
  | succ t ih => simp [latestEnabled, ih]

theorem serviceCountFrom_always (start t : Nat) :
    serviceCountFrom (fun _ => true) start t = t-start := by
  induction t with
  | zero => simp [serviceCountFrom]
  | succ t ih =>
    simp only [serviceCountFrom, ih, and_true]
    split <;> omega

theorem counter_continuous_service (period t : Nat) :
    counterCell period (fun _ => false) (fun _ => true) t = t % period := by
  rw [counter_contract]
  simp [restartEpoch, latestEnabled_never, serviceCountFrom_always]

theorem counter_periodic_zero (period k : Nat) :
    counterCell period (fun _ => false) (fun _ => true) (period*k) = 0 := by
  rw [counter_continuous_service]
  simp

theorem startup_and_stall_witness :
    enabledCell (fun t => t == 0) (fun t => some t) 0 = none ∧
    enabledCell (fun t => t == 0) (fun t => some t) 1 = some 0 ∧
    enabledCell (fun t => t == 0) (fun t => some t) 3 = some 0 := by
  decide

theorem reset_enable_priority_witness :
    counterCell 4 (fun t => t == 1) (fun _ => true) 1 = 1 ∧
    counterCell 4 (fun t => t == 1) (fun _ => true) 2 = 0 ∧
    counterCell 4 (fun t => t == 1) (fun _ => true) 3 = 1 := by
  decide

theorem equal_payload_distinct_event_witness :
    enabledStamped (fun _ => true) (fun _ => some (7 : Nat)) 1 = some (0,7) ∧
    enabledStamped (fun _ => true) (fun _ => some (7 : Nat)) 2 = some (1,7) := by
  decide

end Casper.BiRealUnscr2x
