import CasperLean.Blocks.LastTapTree
import CasperLean.Blocks.FirstTapSync

/-!
# `pfb_fir` coefficient and synchronization clocks

The coefficient counter reads its old state at clock `t`; a sync at that clock
resets the state for `t+1`. Its fan registers precede the ROM, and the ROM's
BRAM registers precede the final register. Consequently ROM address zero, rather
than an absent coefficient, is visible during the fan pipeline's initial fill.

The tap sync paths use the accepted executable retriggerable countdown child.
An independent recursively composed event-window relation specifies their
behavior for arbitrary unbounded histories, including intervening triggers.
-/

namespace Casper.PfbFir.Clock

universe u

open CasperLean.LastTap

/-- Number of clocks after the most recent strictly earlier reset. The epoch
origin is zero until the first reset and otherwise one past its input clock. -/
def resetOrigin (sync : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if sync t then t + 1 else resetOrigin sync t

/-- Executable modulo counter immediately before the clock transition. -/
def counter (depth : Nat) (sync : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if sync t then 0 else (counter depth sync t + 1) % depth

theorem resetOrigin_le (sync : Nat → Bool) (t : Nat) :
    resetOrigin sync t ≤ t := by
  induction t with
  | zero => simp [resetOrigin]
  | succ t ih =>
    cases hs : sync t <;> simp [resetOrigin, hs] <;> omega

/-- The epoch records exactly the latest strictly earlier trigger. -/
theorem resetOrigin_last (sync : Nat → Bool) (t k : Nat) :
    resetOrigin sync t = k + 1 ↔
      k < t ∧ sync k = true ∧ ∀ j, k < j → j < t → sync j = false := by
  induction t generalizing k with
  | zero => simp [resetOrigin]
  | succ t ih =>
    cases hs : sync t with
    | false =>
      simp only [resetOrigin, hs, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      constructor
      · rintro ⟨hkt, hk, hquiet⟩
        refine ⟨by omega, hk, ?_⟩
        intro j hkj hjt
        by_cases he : j = t
        · simpa [he] using hs
        · exact hquiet j hkj (by omega)
      · rintro ⟨hkt, hk, hquiet⟩
        have hbefore : k < t := by
          rcases Nat.lt_or_ge k t with hlt | hge
          · exact hlt
          · have he : k = t := by omega
            subst k
            simp [hs] at hk
        exact ⟨hbefore, hk, fun j hkj hjt => hquiet j hkj (by omega)⟩
    | true =>
      simp only [resetOrigin, hs, ↓reduceIte]
      constructor
      · intro he
        have hk : k = t := by omega
        subst k
        exact ⟨by omega, hs, fun j hj htop => by omega⟩
      · rintro ⟨hkt, hk, hquiet⟩
        have he : k = t := by
          rcases Nat.lt_or_ge k t with hlt | hge
          · have hf := hquiet t hlt (by omega)
            simp [hs] at hf
          · omega
        omega

theorem resetOrigin_quiet (sync : Nat → Bool) (t : Nat)
    (h : ∀ k, k < t → sync k = false) : resetOrigin sync t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hs := h t (by omega)
    simp only [resetOrigin, hs, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun k hk => h k (by omega))

/-- Closed counter contract, independent of its repeated modular increments. -/
theorem counter_closed (depth : Nat) (sync : Nat → Bool) (t : Nat) :
    counter depth sync t = (t - resetOrigin sync t) % depth := by
  induction t with
  | zero => simp [counter, resetOrigin]
  | succ t ih =>
    cases hs : sync t with
    | true => simp [counter, resetOrigin, hs]
    | false =>
      have hb := resetOrigin_le sync t
      have he : t + 1 - resetOrigin sync t = (t - resetOrigin sync t) + 1 := by omega
      simp only [counter, resetOrigin, hs, Bool.false_eq_true, ↓reduceIte, ih, he]
      simp [Nat.add_mod]

theorem counter_initial (depth : Nat) (sync : Nat → Bool) :
    counter depth sync 0 = 0 := rfl

theorem counter_reset_priority (depth : Nat) (sync : Nat → Bool) (t : Nat)
    (hs : sync t = true) : counter depth sync (t + 1) = 0 := by
  simp [counter, hs]

theorem counter_increment (depth : Nat) (sync : Nat → Bool) (t : Nat)
    (hs : sync t = false) :
    counter depth sync (t + 1) = (counter depth sync t + 1) % depth := by
  simp [counter, hs]

theorem counter_bound (depth : Nat) (sync : Nat → Bool) (t : Nat)
    (hd : 0 < depth) : counter depth sync t < depth := by
  rw [counter_closed]
  exact Nat.mod_lt _ hd

theorem counter_quiet (depth : Nat) (sync : Nat → Bool) (t : Nat)
    (h : ∀ k, k < t → sync k = false) : counter depth sync t = t % depth := by
  rw [counter_closed, resetOrigin_quiet sync t h]
  simp

theorem counter_prefix (depth : Nat) (a b : Nat → Bool) (t : Nat)
    (h : ∀ k, k < t → a k = b k) : counter depth a t = counter depth b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [counter]
    rw [h t (by omega), ih (fun k hk => h k (by omega))]

def coefficientLatency (bram fan : Nat) : Nat := bram + fan + 1

/-- Finite-register execution: fan address registers, ROM, BRAM registers,
then the final register. A supplied zero preserves arbitrary word types. -/
def coeffWord (zero : α) (bram fan depth : Nat) (rom : Nat → α)
    (sync : Nat → Bool) (t : Nat) : α :=
  Pipeline.delay 1 zero
    (Pipeline.delay bram zero (fun s =>
      rom (Pipeline.delay fan 0 (counter depth sync) s))) t

/-- Independent source-clock formula, including both distinct fill regions. -/
def coefficientSpec (zero : α) (bram fan depth : Nat) (rom : Nat → α)
    (sync : Nat → Bool) (t : Nat) : α :=
  if bram + 1 ≤ t then
    if coefficientLatency bram fan ≤ t then
      rom ((t - coefficientLatency bram fan -
        resetOrigin sync (t - coefficientLatency bram fan)) % depth)
    else rom 0
  else zero

theorem coeffWord_contract (zero : α) (bram fan depth : Nat) (rom : Nat → α)
    (sync : Nat → Bool) (t : Nat) :
    coeffWord zero bram fan depth rom sync t =
      coefficientSpec zero bram fan depth rom sync t := by
  unfold coeffWord coefficientSpec
  rw [Pipeline.delay_add, Pipeline.delay_eq]
  by_cases hb : bram + 1 ≤ t
  · have hb' : 1 + bram ≤ t := by omega
    simp only [hb, hb', ↓reduceIte]
    rw [Pipeline.delay_eq]
    by_cases hf : coefficientLatency bram fan ≤ t
    · have hft : fan ≤ t - (1 + bram) := by
        unfold coefficientLatency at hf
        omega
      have he : t - (1 + bram) - fan = t - coefficientLatency bram fan := by
        unfold coefficientLatency
        omega
      simp only [hf, hft, ↓reduceIte, counter_closed, he]
    · have hft : ¬ fan ≤ t - (1 + bram) := by
        unfold coefficientLatency at hf
        omega
      simp only [hf, hft, ↓reduceIte]
  · have hb' : ¬ 1 + bram ≤ t := by omega
    simp only [hb, hb', ↓reduceIte]

theorem coeffWord_initial_fill (zero : α) (bram fan depth : Nat) (rom : Nat → α)
    (sync : Nat → Bool) (t : Nat) (ht : t < bram + 1) :
    coeffWord zero bram fan depth rom sync t = zero := by
  rw [coeffWord_contract]
  simp [coefficientSpec, Nat.not_le.mpr ht]

theorem coeffWord_fan_fill (zero : α) (bram fan depth : Nat) (rom : Nat → α)
    (sync : Nat → Bool) (t : Nat) (hb : bram + 1 ≤ t)
    (hf : t < coefficientLatency bram fan) :
    coeffWord zero bram fan depth rom sync t = rom 0 := by
  rw [coeffWord_contract]
  simp [coefficientSpec, hb, Nat.not_le.mpr hf]

theorem coeffWord_delivery (zero : α) (bram fan depth : Nat) (rom : Nat → α)
    (sync : Nat → Bool) (event : Nat) :
    coeffWord zero bram fan depth rom sync (event + coefficientLatency bram fan) =
      rom ((event - resetOrigin sync event) % depth) := by
  rw [coeffWord_contract]
  have hb : bram + 1 ≤ event + coefficientLatency bram fan := by
    unfold coefficientLatency
    omega
  simp [coefficientSpec, hb]

theorem coeffWord_prefix (zero : α) (bram fan depth : Nat) (rom : Nat → α)
    (a b : Nat → Bool) (t : Nat) (h : ∀ k, k ≤ t → a k = b k) :
    coeffWord zero bram fan depth rom a t = coeffWord zero bram fan depth rom b t := by
  unfold coeffWord
  apply Pipeline.delay_prefix
  intro s hs
  apply Pipeline.delay_prefix
  intro r hr
  congr 1
  apply Pipeline.delay_prefix
  intro q hq
  exact counter_prefix depth a b q (fun k hk => h k (by omega))

abbrev countdown := Casper.FirstTap.syncCounter
abbrev pulseOut := Casper.FirstTap.syncOutput

/-- Public event-window predicate; a trigger at the output clock is allowed.
The zero delay case records the source child's explicit bypass. -/
def WindowPulse (delay : Nat) (input : Nat → Prop) (t : Nat) : Prop :=
  if delay = 0 then input t else
    ∃ event, event + delay = t ∧ input event ∧
      ∀ j, event < j → j < t → ¬ input j

def Pulse (delay : Nat) (sync : Nat → Bool) (t : Nat) : Prop :=
  WindowPulse delay (fun k => sync k = true) t

theorem countdown_initial (delay : Nat) (sync : Nat → Bool) :
    countdown delay sync 0 = 0 := rfl

theorem countdown_step (delay : Nat) (sync : Nat → Bool) (t : Nat) :
    countdown delay sync (t + 1) =
      if sync t then delay else countdown delay sync t - 1 := rfl

theorem countdown_reset_priority (delay : Nat) (sync : Nat → Bool) (t : Nat)
    (hs : sync t = true) : countdown delay sync (t + 1) = delay := by
  simp [countdown, Casper.FirstTap.syncCounter, hs]

theorem pulseOut_contract (delay : Nat) (sync : Nat → Bool) (t : Nat) :
    pulseOut delay sync t = true ↔ Pulse delay sync t := by
  rw [Casper.FirstTap.syncOutput_contract]
  unfold Casper.FirstTap.SyncPulse Pulse WindowPulse
  by_cases hd : delay = 0
  · simp [hd]
  · simp only [hd, ↓reduceIte]
    constructor
    · rintro ⟨hdt, hs, hquiet⟩
      refine ⟨t - delay, by omega, hs, ?_⟩
      intro j hej hjt hj
      have hf := hquiet j hej hjt
      simp [hf] at hj
    · rintro ⟨event, he, hs, hquiet⟩
      have hdt : delay ≤ t := by omega
      have he' : t - delay = event := by omega
      refine ⟨hdt, by simpa [he'] using hs, ?_⟩
      intro j hej hjt
      have hn := hquiet j (by omega) hjt
      cases h : sync j with
      | false => rfl
      | true => exact False.elim (hn h)

theorem pulseOut_due_reload (delay : Nat) (sync : Nat → Bool) (t : Nat)
    (hd : 0 < delay) (hc : countdown delay sync t = 1) (hs : sync t = true) :
    pulseOut delay sync t = true ∧ countdown delay sync (t + 1) = delay :=
  Casper.FirstTap.syncOutput_due_reload delay sync t hd hc hs

theorem pulseOut_retrigger_suppresses (delay : Nat) (sync : Nat → Bool)
    (event newer : Nat) (hn : event < newer) (he : newer < event + delay)
    (hs : sync newer = true) : pulseOut delay sync (event + delay) = false :=
  Casper.FirstTap.syncOutput_retrigger_suppresses delay sync event newer hn he hs

theorem windowPulse_congr (delay : Nat) (a b : Nat → Prop) (t : Nat)
    (h : ∀ k, a k ↔ b k) : WindowPulse delay a t ↔ WindowPulse delay b t := by
  unfold WindowPulse
  by_cases hd : delay = 0
  · simpa [hd] using h t
  · simp only [hd, ↓reduceIte]
    constructor
    · rintro ⟨event, he, ha, hquiet⟩
      refine ⟨event, he, (h event).mp ha, ?_⟩
      intro j hej hjt hb
      exact hquiet j hej hjt ((h j).mpr hb)
    · rintro ⟨event, he, hb, hquiet⟩
      refine ⟨event, he, (h event).mpr hb, ?_⟩
      intro j hej hjt ha
      exact hquiet j hej hjt ((h j).mp ha)

def syncChain (delay : Nat) : Nat → (Nat → Bool) → Nat → Bool
  | 0, sync => sync
  | stages + 1, sync => pulseOut delay (syncChain delay stages sync)

/-- Independent relational composition of the tap event windows. -/
def ChainPulse (delay : Nat) : Nat → (Nat → Bool) → Nat → Prop
  | 0, sync, t => sync t = true
  | stages + 1, sync, t =>
      WindowPulse delay (fun k => ChainPulse delay stages sync k) t

theorem syncChain_contract (delay stages : Nat) (sync : Nat → Bool) (t : Nat) :
    syncChain delay stages sync t = true ↔ ChainPulse delay stages sync t := by
  induction stages generalizing t with
  | zero => rfl
  | succ stages ih =>
    change pulseOut delay (syncChain delay stages sync) t = true ↔
      WindowPulse delay (fun k => ChainPulse delay stages sync k) t
    rw [pulseOut_contract]
    exact windowPulse_congr delay _ _ t (fun k => ih k)

theorem syncChain_prefix (delay stages : Nat) (a b : Nat → Bool) (t : Nat)
    (h : ∀ k, k ≤ t → a k = b k) :
    syncChain delay stages a t = syncChain delay stages b t := by
  induction stages generalizing t with
  | zero => exact h t (Nat.le_refl _)
  | succ stages ih =>
    apply Casper.FirstTap.syncOutput_causal
    intro k hk
    exact ih k (fun j hj => h j (by omega))

/-- Every emitted pulse has the exact input clock implied by the full chain.
No equality of payloads is used to establish this identity. -/
theorem chainPulse_origin (delay stages : Nat) (sync : Nat → Bool) (t : Nat)
    (h : ChainPulse delay stages sync t) :
    stages * delay ≤ t ∧ sync (t - stages * delay) = true := by
  induction stages generalizing t with
  | zero => simpa [ChainPulse] using And.intro (Nat.zero_le t) h
  | succ stages ih =>
    change WindowPulse delay (fun k => ChainPulse delay stages sync k) t at h
    by_cases hd : delay = 0
    · subst delay
      simp only [WindowPulse, ↓reduceIte] at h
      simpa using ih t h
    · simp only [WindowPulse, hd, ↓reduceIte] at h
      obtain ⟨event, he, hp, _⟩ := h
      obtain ⟨hb, hs⟩ := ih event hp
      have hm : (stages + 1) * delay = stages * delay + delay := by
        simp [Nat.add_mul]
      have hi : t - (stages + 1) * delay = event - stages * delay := by omega
      exact ⟨by omega, by simpa [hi] using hs⟩

theorem syncChain_origin (delay stages : Nat) (sync : Nat → Bool) (t : Nat)
    (h : syncChain delay stages sync t = true) :
    stages * delay ≤ t ∧ sync (t - stages * delay) = true :=
  chainPulse_origin delay stages sync t ((syncChain_contract delay stages sync t).mp h)

theorem syncChain_origin_injective (delay stages : Nat) (sync : Nat → Bool)
    (a b : Nat) (ha : syncChain delay stages sync a = true)
    (hb : syncChain delay stages sync b = true)
    (he : a - stages * delay = b - stages * delay) : a = b := by
  have hba := (syncChain_origin delay stages sync a ha).1
  have hbb := (syncChain_origin delay stages sync b hb).1
  omega

theorem syncChain_origin_order (delay stages : Nat) (sync : Nat → Bool)
    (a b : Nat) (ha : syncChain delay stages sync a = true)
    (hb : syncChain delay stages sync b = true) (hab : a < b) :
    a - stages * delay < b - stages * delay := by
  have hba := (syncChain_origin delay stages sync a ha).1
  have hbb := (syncChain_origin delay stages sync b hb).1
  omega

theorem windowPulse_unique (delay : Nat) (p : Nat → Prop) (event t : Nat)
    (h : ∀ k, p k ↔ k = event) :
    WindowPulse delay p t ↔ t = event + delay := by
  unfold WindowPulse
  by_cases hd : delay = 0
  · simpa [hd] using h t
  · simp only [hd, ↓reduceIte]
    constructor
    · rintro ⟨k, he, hp, _⟩
      have hk := (h k).mp hp
      omega
    · intro ht
      refine ⟨event, by omega, (h event).mpr rfl, ?_⟩
      intro j hej hjt hp
      have he := (h j).mp hp
      omega

theorem chainPulse_single (delay stages event t : Nat) :
    ChainPulse delay stages (fun k => decide (k = event)) t ↔
      t = event + stages * delay := by
  induction stages generalizing t with
  | zero => simp [ChainPulse]
  | succ stages ih =>
    change WindowPulse delay
      (fun k => ChainPulse delay stages (fun j => decide (j = event)) k) t ↔ _
    have h := windowPulse_unique delay _ (event + stages * delay) t (fun k => ih k)
    simpa [Nat.add_mul, Nat.add_assoc] using h

theorem syncChain_single (delay stages event t : Nat) :
    syncChain delay stages (fun k => decide (k = event)) t = true ↔
      t = event + stages * delay := by
  rw [syncChain_contract, chainPulse_single]

def coefficientSync (bram fan : Nat) (sync : Nat → Bool) : Nat → Bool :=
  Pipeline.delay (coefficientLatency bram fan) false sync

def lastSyncLatency (taps mult add : Nat) : Nat :=
  mult + (Tree.ceilDepth taps + 1) * add

/-- Source composition for the connected `taps ≥ 2` parent: coefficient
sync registers, one countdown per nonterminal tap, and last-tap registers. -/
def syncOut (bram fan delay taps mult add : Nat) (sync : Nat → Bool) (t : Nat) : Bool :=
  Pipeline.delay (lastSyncLatency taps mult add) false
    (syncChain delay (taps - 1) (coefficientSync bram fan sync)) t

def SyncSpec (bram fan delay taps mult add : Nat) (sync : Nat → Bool) (t : Nat) : Prop :=
  lastSyncLatency taps mult add ≤ t ∧
    ChainPulse delay (taps - 1)
      (fun k => if coefficientLatency bram fan ≤ k
        then sync (k - coefficientLatency bram fan) else false)
      (t - lastSyncLatency taps mult add)

theorem syncOut_contract (bram fan delay taps mult add : Nat)
    (sync : Nat → Bool) (t : Nat) :
    syncOut bram fan delay taps mult add sync t = true ↔
      SyncSpec bram fan delay taps mult add sync t := by
  have hc : coefficientSync bram fan sync =
      (fun k => if coefficientLatency bram fan ≤ k
        then sync (k - coefficientLatency bram fan) else false) := by
    funext k
    exact Pipeline.delay_eq _ _ _ _
  unfold syncOut SyncSpec
  rw [Pipeline.delay_eq, hc]
  by_cases ht : lastSyncLatency taps mult add ≤ t
  · simp only [ht, ↓reduceIte, true_and]
    exact syncChain_contract delay (taps - 1) _ _
  · simp [ht]

def totalSyncLatency (bram fan delay taps mult add : Nat) : Nat :=
  coefficientLatency bram fan + (taps - 1) * delay + lastSyncLatency taps mult add

theorem syncOut_origin (bram fan delay taps mult add : Nat)
    (sync : Nat → Bool) (t : Nat)
    (h : syncOut bram fan delay taps mult add sync t = true) :
    totalSyncLatency bram fan delay taps mult add ≤ t ∧
      sync (t - totalSyncLatency bram fan delay taps mult add) = true := by
  obtain ⟨htail, hchain⟩ := (syncOut_contract bram fan delay taps mult add sync t).mp h
  obtain ⟨hcount, hsource⟩ := chainPulse_origin delay (taps - 1) _ _ hchain
  by_cases hf : coefficientLatency bram fan ≤
      t - lastSyncLatency taps mult add - (taps - 1) * delay
  · simp only [hf, ↓reduceIte] at hsource
    have hi : t - totalSyncLatency bram fan delay taps mult add =
        t - lastSyncLatency taps mult add - (taps - 1) * delay -
          coefficientLatency bram fan := by
      unfold totalSyncLatency
      omega
    refine ⟨?_, ?_⟩
    · unfold totalSyncLatency
      omega
    · simpa [hi] using hsource
  · simp [hf] at hsource

theorem syncOut_origin_injective (bram fan delay taps mult add : Nat)
    (sync : Nat → Bool) (a b : Nat)
    (ha : syncOut bram fan delay taps mult add sync a = true)
    (hb : syncOut bram fan delay taps mult add sync b = true)
    (he : a - totalSyncLatency bram fan delay taps mult add =
      b - totalSyncLatency bram fan delay taps mult add) : a = b := by
  have hba := (syncOut_origin bram fan delay taps mult add sync a ha).1
  have hbb := (syncOut_origin bram fan delay taps mult add sync b hb).1
  omega

theorem syncOut_origin_order (bram fan delay taps mult add : Nat)
    (sync : Nat → Bool) (a b : Nat)
    (ha : syncOut bram fan delay taps mult add sync a = true)
    (hb : syncOut bram fan delay taps mult add sync b = true) (hab : a < b) :
    a - totalSyncLatency bram fan delay taps mult add <
      b - totalSyncLatency bram fan delay taps mult add := by
  have hba := (syncOut_origin bram fan delay taps mult add sync a ha).1
  have hbb := (syncOut_origin bram fan delay taps mult add sync b hb).1
  omega

theorem syncOut_prefix (bram fan delay taps mult add : Nat)
    (a b : Nat → Bool) (t : Nat) (h : ∀ k, k ≤ t → a k = b k) :
    syncOut bram fan delay taps mult add a t =
      syncOut bram fan delay taps mult add b t := by
  unfold syncOut
  apply Pipeline.delay_prefix
  intro s hs
  apply syncChain_prefix
  intro r hr
  apply Pipeline.delay_prefix
  intro q hq
  exact h q (by omega)

theorem coefficientSync_single (bram fan event : Nat) :
    coefficientSync bram fan (fun k => decide (k = event)) =
      (fun k => decide (k = event + coefficientLatency bram fan)) := by
  funext k
  unfold coefficientSync
  rw [Pipeline.delay_eq]
  by_cases hk : coefficientLatency bram fan ≤ k
  · simp only [hk, ↓reduceIte]
    have he : k - coefficientLatency bram fan = event ↔
        k = event + coefficientLatency bram fan := by omega
    simp only [he]
  · have he : ¬ k = event + coefficientLatency bram fan := by omega
    simp [hk, he]

/-- Parameterized productive witness for every tap count and latency choice.
The actual parent uses this composition exactly on its connected branch. -/
theorem syncOut_single_delivery (bram fan delay taps mult add event : Nat) :
    syncOut bram fan delay taps mult add (fun k => decide (k = event))
      (event + coefficientLatency bram fan + (taps - 1) * delay +
        lastSyncLatency taps mult add) = true := by
  unfold syncOut
  rw [Pipeline.delay_delivery, coefficientSync_single]
  apply (syncChain_single delay (taps - 1) (event + coefficientLatency bram fan) _).mpr
  rfl

theorem coefficient_reset_witness :
    counter 8 (fun t => t == 2) 2 = 2 ∧
      counter 8 (fun t => t == 2) 3 = 0 ∧
      counter 8 (fun t => t == 2) 4 = 1 := by decide

theorem coefficient_fan_fill_witness :
    coeffWord (0 : Nat) 2 2 8 (fun address => address + 7) (fun _ => false) 2 = 0 ∧
      coeffWord (0 : Nat) 2 2 8 (fun address => address + 7) (fun _ => false) 3 = 7 ∧
      coeffWord (0 : Nat) 2 2 8 (fun address => address + 7) (fun _ => false) 5 = 7 ∧
      coeffWord (0 : Nat) 2 2 8 (fun address => address + 7) (fun _ => false) 6 = 8 := by
  decide

/-- For `T = 1` (CASPER-220), `syncChain` has 0 countdown stages and
`lastSyncLatency 1 mult add = mult + add`, matching `singleton_sync` directly
downstream of `pol1_in1_coeffs/2`. -/
theorem syncOut_singleton (bram fan delay mult add : Nat) (sync : Nat → Bool) (t : Nat) :
    syncOut bram fan delay 1 mult add sync t =
      Pipeline.delay (mult + add + coefficientLatency bram fan) false sync t := by
  unfold syncOut lastSyncLatency coefficientSync
  rw [Nat.sub_self, Tree.ceilDepth_small 1 (by decide)]
  simp only [syncChain, Nat.zero_add, Nat.one_mul]
  rw [Pipeline.delay_add]

/-- Fixed `sync_delay_init.m` bit-width computation: exact bit-length of
positive `DelayLen` (no floating `ceil(log2(DelayLen+1))` overflow) with floor 2. -/
def bitLength : Nat → Nat
  | 0 => 0
  | n + 1 => bitLength ((n + 1) / 2) + 1

def syncDelayBitWidth (delayLen : Nat) : Nat :=
  if delayLen = 0 then 2 else max 2 (bitLength delayLen)

theorem lt_two_pow_bitLength (n : Nat) : n < 2 ^ bitLength n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [bitLength]
    | succ k =>
      have hsub : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by decide)
      have hrec := ih ((k + 1) / 2) hsub
      simp only [bitLength, Nat.pow_succ]
      omega

theorem syncDelayBitWidth_fits (delayLen : Nat) :
    2 ≤ syncDelayBitWidth delayLen ∧ delayLen < 2 ^ syncDelayBitWidth delayLen := by
  unfold syncDelayBitWidth
  by_cases hz : delayLen = 0
  · subst hz
    decide
  · simp only [hz, ↓reduceIte]
    refine ⟨Nat.le_max_left _ _, ?_⟩
    have hlt := lt_two_pow_bitLength delayLen
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right 2 (bitLength delayLen))
    omega

end Casper.PfbFir.Clock
