import CasperLean.Blocks.DelayBramProg

namespace Casper.DelayBramProg

/-! # Address-event contract for the read-before-write RAM

These theorems use the independently defined `lastVisit` history search.  They
do not assume anything about payload equality: event identity is the input
clock, so equal payloads cannot conceal a lost, duplicated, or reordered event.
An address can be visited in any order, including arbitrary programmable-delay
changes.  No fairness is needed for safety; delivery explicitly requires a
later visit to the written address.
-/

/-- A successful history search identifies exactly the latest strictly earlier
write to the requested address. -/
theorem lastVisit_some_iff (address : Nat → Nat) (t a s : Nat) :
    lastVisit address t a = some s ↔
      s < t ∧ address s = a ∧
        ∀ u, s < u → u < t → address u ≠ a := by
  induction t with
  | zero => simp [lastVisit]
  | succ t ih =>
      by_cases h : address t = a
      · simp only [lastVisit, ite_eq_left h, Option.some.injEq]
        constructor
        · intro hs
          subst s
          exact ⟨by omega, h, by intro u htu hut; omega⟩
        · intro hs
          by_cases heq : t = s
          · exact heq
          · exact False.elim (hs.2.2 t (by omega) (by omega) h)
      · rw [lastVisit, ite_eq_right h, ih]
        constructor
        · intro hs
          refine ⟨by omega, hs.2.1, ?_⟩
          intro u hsu hut
          by_cases heq : u = t
          · simpa [heq] using h
          · exact hs.2.2 u hsu (by omega)
        · intro hs
          have hst : s < t := by
            by_cases hst : s < t
            · exact hst
            · have heq : s = t := by omega
              exact False.elim (h (heq ▸ hs.2.1))
          exact ⟨hst, hs.2.1, by
            intro u hsu hut
            exact hs.2.2 u hsu (by omega)⟩

/-- `none` is the initial-memory origin, precisely when that address has never
been written. It is not a hardware-valid bit or an absent data output. -/
theorem lastVisit_none_iff (address : Nat → Nat) (t a : Nat) :
    lastVisit address t a = none ↔
      ∀ s, s < t → address s ≠ a := by
  induction t with
  | zero => simp [lastVisit]
  | succ t ih =>
      by_cases h : address t = a
      · constructor
        · intro hh
          simp [lastVisit, h] at hh
        · intro hh
          exact False.elim (hh t (by omega) h)
      · rw [lastVisit, ite_eq_right h, ih]
        constructor
        · intro hh s hs
          by_cases heq : s = t
          · simpa [heq] using h
          · exact hh s (by omega)
        · intro hh s hs
          exact hh s (by omega)

/-- Read-before-write never returns the input being written on the same clock. -/
theorem origin_strictly_earlier (address : Nat → Nat) (t s : Nat)
    (h : origin address t = some s) : s < t :=
  ((lastVisit_some_iff address t (address t) s).mp h).1

/-- The returned input was written to precisely the currently read address. -/
theorem origin_same_address (address : Nat → Nat) (t s : Nat)
    (h : origin address t = some s) : address s = address t :=
  ((lastVisit_some_iff address t (address t) s).mp h).2.1

/-- Every read also overwrites its cell, so an input event cannot be delivered
twice, even during arbitrary reprogramming. -/
theorem origin_no_duplication (address : Nat → Nat) (u v s : Nat)
    (hu : origin address u = some s)
    (hv : origin address v = some s) : u = v := by
  have hu' := (lastVisit_some_iff address u (address u) s).mp hu
  have hv' := (lastVisit_some_iff address v (address v) s).mp hv
  have had : address u = address v := hu'.2.1.symm.trans hv'.2.1
  by_cases huv : u < v
  · exact False.elim (hv'.2.2 u hu'.1 huv had)
  · by_cases hvu : v < u
    · exact False.elim (hu'.2.2 v hv'.1 hvu had.symm)
    · omega

/-- An input-side service condition: the write address is visited again, with
no intervening visit. It mentions only the address schedule. -/
def NextVisit (address : Nat → Nat) (s t : Nat) : Prop :=
  s < t ∧ address t = address s ∧
    ∀ u, s < u → u < t → address u ≠ address s

/-- Exact delivery criterion for any finite prefix of any address history. -/
theorem origin_iff_nextVisit (address : Nat → Nat) (t s : Nat) :
    origin address t = some s ↔ NextVisit address s t := by
  rw [origin, lastVisit_some_iff]
  constructor
  · intro h
    refine ⟨h.1, h.2.1.symm, ?_⟩
    intro u hsu hut
    simpa [h.2.1] using h.2.2 u hsu hut
  · intro h
    refine ⟨h.1, h.2.1.symm, ?_⟩
    intro u hsu hut
    simpa [h.2.1] using h.2.2 u hsu hut

theorem nextVisit_unique (address : Nat → Nat) (s u v : Nat)
    (hu : NextVisit address s u) (hv : NextVisit address s v) : u = v :=
  origin_no_duplication address u v s
    ((origin_iff_nextVisit address u s).mpr hu)
    ((origin_iff_nextVisit address v s).mpr hv)

/-- A finite address-service witness suffices; no oracle or assumed output
contract is used to choose the first later visit. -/
theorem nextVisit_exists_bounded (address : Nat → Nat) (s t : Nat)
    (h : ∃ u, s < u ∧ u ≤ t ∧ address u = address s) :
    ∃ u, u ≤ t ∧ NextVisit address s u := by
  classical
  revert h
  induction t with
  | zero =>
      intro h
      obtain ⟨u, hsu, hu, _⟩ := h
      omega
  | succ t ih =>
      intro h
      by_cases hp : ∃ u, s < u ∧ u ≤ t ∧ address u = address s
      · obtain ⟨u, hut, hn⟩ := ih hp
        exact ⟨u, by omega, hn⟩
      · obtain ⟨u, hsu, hut, ha⟩ := h
        have heq : u = t + 1 := by
          by_cases heq : u = t + 1
          · exact heq
          · exact False.elim (hp ⟨u, hsu, by omega, ha⟩)
        subst u
        refine ⟨t + 1, by omega, hsu, ha, ?_⟩
        intro v hsv hvt hva
        exact hp ⟨v, hsv, by omega, hva⟩

/-- Under a later address visit, the written event is delivered exactly once.
Unvisited cells can retain events forever; that excluded case is explicit. -/
theorem eventual_delivery_once (address : Nat → Nat) (s : Nat)
    (service : ∃ t, s < t ∧ address t = address s) :
    ∃ t, origin address t = some s ∧
      ∀ u, origin address u = some s → u = t := by
  obtain ⟨bound, hsb, ha⟩ := service
  obtain ⟨t, _, hn⟩ := nextVisit_exists_bounded address s bound
    ⟨bound, hsb, Nat.le_refl _, ha⟩
  have ht := (origin_iff_nextVisit address t s).mpr hn
  exact ⟨t, ht, fun u hu => origin_no_duplication address u t s hu ht⟩

/-- A recurrent input-side address schedule serves every input event. -/
theorem recurrent_addresses_deliver_once (address : Nat → Nat)
    (service : ∀ s, ∃ t, s < t ∧ address t = address s) :
    ∀ s, ∃ t, origin address t = some s ∧
      ∀ u, origin address u = some s → u = t :=
  fun s => eventual_delivery_once address s (service s)

/-- Extending an address history beyond the queried prefix cannot change a
past memory origin. -/
theorem lastVisit_prefix_consistency (a b : Nat → Nat) (t q : Nat)
    (same : ∀ s, s < t → a s = b s) :
    lastVisit a t q = lastVisit b t q := by
  revert same
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
      intro same
      have hs := same t (by omega)
      have hp := ih (fun s hst => same s (by omega))
      simp only [lastVisit, hs, hp]

theorem origin_prefix_consistency (a b : Nat → Nat) (t : Nat)
    (same : ∀ s, s ≤ t → a s = b s) :
    origin a t = origin b t := by
  unfold origin
  rw [same t (Nat.le_refl _)]
  exact lastVisit_prefix_consistency a b t (b t)
    (fun s hst => same s (by omega))

/-- Two different clocks less than one period apart cannot have the same
residue. The argument uses only integer division identities and order. -/
theorem residue_ne_between (period s u : Nat)
    (hsu : s < u) (hut : u < s + period) :
    u % period ≠ s % period := by
  intro heq
  have hs := Nat.mod_add_div s period
  have hu := Nat.mod_add_div u period
  have hdiv : s / period < u / period := by
    by_cases hh : s / period < u / period
    · exact hh
    · have hm := Nat.mul_le_mul_left period
        (show u / period ≤ s / period by omega)
      omega
  have hm := Nat.mul_le_mul_left period
    (show s / period + 1 ≤ u / period by omega)
  simp only [Nat.mul_add, Nat.mul_one] at hm
  omega

/-- A genuine cyclic address schedule gives exact input-event latency. This
proves order and absence of loss for the productive constant-period class,
without asserting either property for arbitrary programmable-delay changes. -/
theorem periodic_address_delivery (address : Nat → Nat) (start period s : Nat)
    (positive : 0 < period)
    (cyclic : ∀ t, start ≤ t → address t = (t - start) % period)
    (active : start ≤ s) :
    origin address (s + period) = some s := by
  apply (origin_iff_nextVisit address (s + period) s).mpr
  refine ⟨by omega, ?_, ?_⟩
  · rw [cyclic (s + period) (by omega), cyclic s active]
    have heq : s + period - start = (s - start) + period := by omega
    simp [heq]
  · intro u hsu hut
    rw [cyclic u (by omega), cyclic s active]
    exact residue_ne_between period (s - start) (u - start) (by omega) (by omega)

/-- All active event identities are delivered once and in increasing order in
the cyclic class. This statement is independent of payload values. -/
theorem periodic_no_loss_no_reordering (address : Nat → Nat) (start period : Nat)
    (positive : 0 < period)
    (cyclic : ∀ t, start ≤ t → address t = (t - start) % period) :
    (∀ s, start ≤ s → origin address (s + period) = some s) ∧
    (∀ s u, start ≤ s → s < u → s + period < u + period) := by
  constructor
  · exact fun s hs => periodic_address_delivery address start period s positive cyclic hs
  · intro s u _ hsu
    omega

/-! ## RAM output latency and the programmable counter -/

/-- RAM latency shifts an address-read event by exactly `bramLatency` clocks. -/
theorem outputOrigin_at_read (p : Config) (seed : Seed) (control : Nat → Control)
    (t : Nat) :
    outputOrigin p seed control (t + p.bramLatency) =
      origin (addressAt p seed control) t := by
  simp [outputOrigin, show ¬t + p.bramLatency < p.bramLatency by omega]

/-- No duplication remains true at the public output after the RAM pipeline. -/
theorem output_no_duplication (p : Config) (seed : Seed) (control : Nat → Control)
    (u v s : Nat)
    (hu : outputOrigin p seed control u = some s)
    (hv : outputOrigin p seed control v = some s) : u = v := by
  have hul : ¬u < p.bramLatency := by
    intro h
    simp [outputOrigin, h] at hu
  have hvl : ¬v < p.bramLatency := by
    intro h
    simp [outputOrigin, h] at hv
  have hu' : origin (addressAt p seed control) (u - p.bramLatency) = some s := by
    simpa [outputOrigin, hul] using hu
  have hv' : origin (addressAt p seed control) (v - p.bramLatency) = some s := by
    simpa [outputOrigin, hvl] using hv
  have h := origin_no_duplication (addressAt p seed control)
    (u - p.bramLatency) (v - p.bramLatency) s hu' hv'
  omega

/-- Exact payload delivery from an input-side next-visit condition. -/
theorem model_delivery (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (s t : Nat)
    (service : NextVisit (addressAt p seed control) s t) :
    modelOutput p zero seed control data (t + p.bramLatency) = data s := by
  rw [model_contract]
  unfold contractOutput
  rw [outputOrigin_at_read,
    (origin_iff_nextVisit (addressAt p seed control) t s).mpr service]
  rfl

/-- The modeled output never identifies the current or a future input event. -/
theorem output_origin_bound (p : Config) (seed : Seed) (control : Nat → Control)
    (t s : Nat) (h : outputOrigin p seed control t = some s) :
    s + p.bramLatency < t := by
  have ht : ¬t < p.bramLatency := by
    intro hh
    simp [outputOrigin, hh] at h
  have ho : origin (addressAt p seed control) (t - p.bramLatency) = some s := by
    simpa [outputOrigin, ht] using h
  have hp := origin_strictly_earlier (addressAt p seed control)
    (t - p.bramLatency) s ho
  omega

/-- With constant adjusted control and zero initialized control registers, the
first two counter updates hold address zero. The subsequent address trace is
the exact cyclic residue, for every width and every threshold. -/
theorem constant_threshold_address (p : Config) (control : Nat → Control) (h t : Nat)
    (stable : ∀ u, adjusted p (control u) = h) :
    addressAt p ⟨0, 0⟩ control (t + 2) = t % (h + 1) := by
  have hh : h < depth p := by
    rw [← stable 0]
    exact adjusted_lt p (control 0)
  induction t with
  | zero => simp [addressAt, limitAt]
  | succ t ih =>
      have hl : limitAt p ⟨0, 0⟩ control (t + 2) = h := by
        simp [limitAt, stable]
      change (if limitAt p ⟨0, 0⟩ control (t + 2) ≤
          addressAt p ⟨0, 0⟩ control (t + 2) then 0
        else (addressAt p ⟨0, 0⟩ control (t + 2) + 1) % depth p) =
          (t + 1) % (h + 1)
      rw [hl, ih]
      have hr : t % (h + 1) < h + 1 := Nat.mod_lt _ (by omega)
      by_cases he : t % (h + 1) = h
      · rw [ite_eq_left (show h ≤ t % (h + 1) by omega)]
        have hn : (t + 1) % (h + 1) = 0 := by
          calc
            (t + 1) % (h + 1) = (t % (h + 1) + 1) % (h + 1) := by
              simp [Nat.add_mod]
            _ = 0 := by rw [he]; exact Nat.mod_self _
        exact hn.symm
      · have hsmall : t % (h + 1) + 1 < depth p := by omega
        rw [ite_eq_right (show ¬h ≤ t % (h + 1) by omega), Nat.mod_eq_of_lt hsmall]
        have hn : (t + 1) % (h + 1) = t % (h + 1) + 1 := by
          calc
            (t + 1) % (h + 1) = (t % (h + 1) + 1) % (h + 1) := by
              simp [Nat.add_mod]
            _ = t % (h + 1) + 1 := Nat.mod_eq_of_lt (by omega)
        exact hn.symm

/-- The source RAM's read-before-write period is threshold plus one, and RAM
latency is added afterward. All inputs after control-pipeline startup are
delivered exactly at this clock, with no restriction on their payloads. -/
theorem constant_threshold_delivery (p : Config) (control : Nat → Control)
    (h s : Nat) (stable : ∀ u, adjusted p (control u) = h) (active : 2 ≤ s) :
    outputOrigin p ⟨0, 0⟩ control (s + (h + 1) + p.bramLatency) = some s := by
  rw [outputOrigin_at_read]
  apply periodic_address_delivery (addressAt p ⟨0, 0⟩ control) 2 (h + 1) s
    (by omega) ?_ active
  intro t ht
  have hc := constant_threshold_address p control h (t - 2) stable
  simpa [Nat.sub_add_cancel ht] using hc

theorem constant_threshold_values (p : Config) (zero : α) (control : Nat → Control)
    (data : Nat → α) (h s : Nat)
    (stable : ∀ u, adjusted p (control u) = h) (active : 2 ≤ s) :
    modelOutput p zero ⟨0, 0⟩ control data
      (s + (h + 1) + p.bramLatency) = data s := by
  rw [model_contract]
  unfold contractOutput
  rw [constant_threshold_delivery p control h s stable active]
  rfl

/-- Zero initialized AddSub stages cause the first two stored inputs to return
early. This is conditional on that explicit primitive-initialization choice. -/
theorem zero_seed_startup_origins (p : Config) (control : Nat → Control) :
    outputOrigin p ⟨0, 0⟩ control (1 + p.bramLatency) = some 0 ∧
    outputOrigin p ⟨0, 0⟩ control (2 + p.bramLatency) = some 1 := by
  simp [outputOrigin_at_read, origin, lastVisit, addressAt, limitAt]

/-- Every modeled configuration has a concrete productive command stream:
commanding the saturated constant makes the threshold zero and the RAM a
one-cell ring. This covers width/latency-zero mathematical boundaries as well
as positive parameter families, without a service axiom. -/
theorem productive_witness (p : Config) (zero : α) (data : Nat → α) (s : Nat) :
    modelOutput p zero ⟨0, 0⟩
      (fun _ => Control.ofInt (constantValue p)) data
      (s + 1 + p.bramLatency) = data s := by
  let control : Nat → Control := fun _ => Control.ofInt (constantValue p)
  have stable : ∀ u, adjusted p (control u) = 0 := by
    intro u
    simp [control, adjusted_ofInt]
  have addr : ∀ t, addressAt p ⟨0, 0⟩ control t = 0 := by
    intro t
    cases t with
    | zero => rfl
    | succ t =>
      cases t with
      | zero => simp [addressAt, limitAt]
      | succ t =>
        simpa only [Nat.zero_add, Nat.mod_one] using
          constant_threshold_address p control 0 t stable
  have ho : origin (addressAt p ⟨0, 0⟩ control) (s + 1) = some s := by
    simp [origin, lastVisit, addr]
  change modelOutput p zero ⟨0, 0⟩ control data
    (s + 1 + p.bramLatency) = data s
  rw [model_contract]
  unfold contractOutput
  rw [outputOrigin_at_read, ho]
  rfl

end Casper.DelayBramProg
