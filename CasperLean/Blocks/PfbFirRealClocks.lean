import CasperLean.Blocks.PfbFirClocks
import CasperLean.Blocks.LastTapTree

/-!
# Real PFB FIR synchronization with independent conversion latency

Coefficient sync registers precede the retriggerable countdown in each
nonterminal tap. The final tap uses an ordinary multiplier-latency Delay;
the adder tree and the final sync Delay add their separate latencies.
`conv_latency` is independent of `add_latency`. For `T = 1` (`CASPER-220`),
`singleton_sync` (latency `mult_latency`) feeds the 0-stage `adder_tree` bypass
into `delay1` (`conv_latency`), yielding pure delay `front + mult + conv`.

The independent specification composes event-window predicates. It retains
arbitrary sync histories, including suppression by an intervening trigger and
a new trigger exactly when an older pulse is due. Optional data provenance is
not a physical valid signal; the physical synchronization port is a Bool at
every clock. Counter defaults and zero-register initialization remain explicit
source-to-vendor correspondence boundaries.
-/

namespace Casper.PfbFirReal.Clock

open CasperLean.LastTap

abbrev coefficientLatency := Casper.PfbFir.Clock.coefficientLatency
abbrev coefficientSync := Casper.PfbFir.Clock.coefficientSync
abbrev syncChain := Casper.PfbFir.Clock.syncChain
abbrev ChainPulse := Casper.PfbFir.Clock.ChainPulse
abbrev countdown := Casper.PfbFir.Clock.countdown
abbrev pulseOut := Casper.PfbFir.Clock.pulseOut
abbrev syncDelayBitWidth := Casper.PfbFir.Clock.syncDelayBitWidth

/-- Last real multiplier, adjacent-pair tree, and distinct converter alignment. -/
def lastSyncLatency (taps mult add conv : Nat) : Nat :=
  mult + Tree.ceilDepth taps * add + conv

def syncOut (bram fan delay taps mult add conv : Nat)
    (sync : Nat → Bool) (t : Nat) : Bool :=
  Pipeline.delay (lastSyncLatency taps mult add conv) false
    (syncChain delay (taps - 1) (coefficientSync bram fan sync)) t

/-- Independent source-clock and event-window specification. No executable
countdown, register state, or `syncOut` is called in this predicate. -/
def SyncSpec (bram fan delay taps mult add conv : Nat)
    (sync : Nat → Bool) (t : Nat) : Prop :=
  lastSyncLatency taps mult add conv ≤ t ∧
    ChainPulse delay (taps - 1)
      (fun k => if coefficientLatency bram fan ≤ k
        then sync (k - coefficientLatency bram fan) else false)
      (t - lastSyncLatency taps mult add conv)

theorem syncOut_contract (bram fan delay taps mult add conv : Nat)
    (sync : Nat → Bool) (t : Nat) :
    syncOut bram fan delay taps mult add conv sync t = true ↔
      SyncSpec bram fan delay taps mult add conv sync t := by
  have hc : coefficientSync bram fan sync =
      (fun k => if coefficientLatency bram fan ≤ k
        then sync (k - coefficientLatency bram fan) else false) := by
    funext k
    exact Pipeline.delay_eq _ _ _ _
  unfold syncOut SyncSpec
  rw [Pipeline.delay_eq, hc]
  by_cases ht : lastSyncLatency taps mult add conv ≤ t
  · simp only [ht, ↓reduceIte, true_and]
    exact Casper.PfbFir.Clock.syncChain_contract delay (taps - 1) _ _
  · simp [ht]

def totalSyncLatency (bram fan delay taps mult add conv : Nat) : Nat :=
  coefficientLatency bram fan + (taps - 1) * delay + lastSyncLatency taps mult add conv

/-- Every actual output identifies its raw input event at the exact clock.
This identity is meaningful even when all data payloads are equal. -/
theorem syncOut_origin (bram fan delay taps mult add conv : Nat)
    (sync : Nat → Bool) (t : Nat)
    (h : syncOut bram fan delay taps mult add conv sync t = true) :
    totalSyncLatency bram fan delay taps mult add conv ≤ t ∧
      sync (t - totalSyncLatency bram fan delay taps mult add conv) = true := by
  obtain ⟨htail, hchain⟩ := (syncOut_contract bram fan delay taps mult add conv sync t).mp h
  obtain ⟨hcount, hsource⟩ := Casper.PfbFir.Clock.chainPulse_origin delay (taps - 1) _ _ hchain
  by_cases hf : coefficientLatency bram fan ≤
      t - lastSyncLatency taps mult add conv - (taps - 1) * delay
  · simp only [hf, ↓reduceIte] at hsource
    have hi : t - totalSyncLatency bram fan delay taps mult add conv =
        t - lastSyncLatency taps mult add conv - (taps - 1) * delay -
          coefficientLatency bram fan := by
      unfold totalSyncLatency
      omega
    refine ⟨?_, ?_⟩
    · unfold totalSyncLatency
      omega
    · simpa [hi] using hsource
  · simp [hf] at hsource

theorem syncOut_origin_injective (bram fan delay taps mult add conv : Nat)
    (sync : Nat → Bool) (a b : Nat)
    (ha : syncOut bram fan delay taps mult add conv sync a = true)
    (hb : syncOut bram fan delay taps mult add conv sync b = true)
    (he : a - totalSyncLatency bram fan delay taps mult add conv =
      b - totalSyncLatency bram fan delay taps mult add conv) : a = b := by
  have hba := (syncOut_origin bram fan delay taps mult add conv sync a ha).1
  have hbb := (syncOut_origin bram fan delay taps mult add conv sync b hb).1
  omega

theorem syncOut_origin_order (bram fan delay taps mult add conv : Nat)
    (sync : Nat → Bool) (a b : Nat)
    (ha : syncOut bram fan delay taps mult add conv sync a = true)
    (hb : syncOut bram fan delay taps mult add conv sync b = true) (hab : a < b) :
    a - totalSyncLatency bram fan delay taps mult add conv <
      b - totalSyncLatency bram fan delay taps mult add conv := by
  have hba := (syncOut_origin bram fan delay taps mult add conv sync a ha).1
  have hbb := (syncOut_origin bram fan delay taps mult add conv sync b hb).1
  omega

theorem syncOut_startup (bram fan delay taps mult add conv : Nat)
    (sync : Nat → Bool) (t : Nat)
    (early : t < totalSyncLatency bram fan delay taps mult add conv) :
    syncOut bram fan delay taps mult add conv sync t = false := by
  cases h : syncOut bram fan delay taps mult add conv sync t with
  | false => rfl
  | true =>
    have filled := (syncOut_origin bram fan delay taps mult add conv sync t h).1
    omega

theorem syncOut_prefix (bram fan delay taps mult add conv : Nat)
    (a b : Nat → Bool) (t : Nat) (h : ∀ k, k ≤ t → a k = b k) :
    syncOut bram fan delay taps mult add conv a t =
      syncOut bram fan delay taps mult add conv b t := by
  unfold syncOut
  apply Pipeline.delay_prefix
  intro s hs
  apply Casper.PfbFir.Clock.syncChain_prefix
  intro r hr
  apply Pipeline.delay_prefix
  intro q hq
  exact h q (by omega)

theorem coefficient_sync_single (bram fan event : Nat) :
    coefficientSync bram fan (fun k => decide (k = event)) =
      (fun k => decide (k = event + coefficientLatency bram fan)) :=
  Casper.PfbFir.Clock.coefficientSync_single bram fan event

theorem chain_single (delay stages event t : Nat) :
    syncChain delay stages (fun k => decide (k = event)) t = true ↔
      t = event + stages * delay :=
  Casper.PfbFir.Clock.syncChain_single delay stages event t

/-- Every resolved latency and tap-count choice delivers an isolated input
event. This is an input-side witness, not an assumed output contract. -/
theorem syncOut_single_delivery (bram fan delay taps mult add conv event : Nat) :
    syncOut bram fan delay taps mult add conv (fun k => decide (k = event))
      (event + coefficientLatency bram fan + (taps - 1) * delay +
        lastSyncLatency taps mult add conv) = true := by
  unfold syncOut
  rw [Pipeline.delay_delivery, coefficient_sync_single]
  apply (Casper.PfbFir.Clock.syncChain_single delay (taps - 1)
    (event + coefficientLatency bram fan) _).mpr
  rfl

/-- Strong isolated-event statement: exactly one output at its specified clock,
with no second pulse during startup, between events, or after delivery. -/
theorem syncOut_single_exact (bram fan delay taps mult add conv event t : Nat) :
    syncOut bram fan delay taps mult add conv (fun k => decide (k = event)) t = true ↔
      t = event + totalSyncLatency bram fan delay taps mult add conv := by
  unfold syncOut
  rw [Pipeline.delay_eq, coefficient_sync_single]
  by_cases filled : lastSyncLatency taps mult add conv ≤ t
  · simp only [filled, ↓reduceIte]
    rw [chain_single]
    unfold totalSyncLatency
    omega
  · simp only [filled, ↓reduceIte, Bool.false_eq_true]
    have absent : ¬ t = event + totalSyncLatency bram fan delay taps mult add conv := by
      unfold totalSyncLatency
      omega
    simp [absent]

/-- For `T = 1` (`CASPER-220`), `syncChain` has 0 countdown stages and
`lastSyncLatency 1 mult add conv = mult + conv`, matching `pol1_in1_coeffs/2 ->
singleton_sync (mult) -> adder_1_1 (0 stages) -> delay1 (conv) -> sync_out`. -/
theorem syncOut_singleton (bram fan delay mult add conv : Nat)
    (sync : Nat → Bool) (t : Nat) :
    syncOut bram fan delay 1 mult add conv sync t =
      Pipeline.delay (mult + conv + coefficientLatency bram fan) false sync t := by
  unfold syncOut lastSyncLatency coefficientSync Casper.PfbFir.Clock.coefficientSync
  rw [Nat.sub_self, Tree.ceilDepth_small 1 (by decide)]
  simp only [syncChain, Casper.PfbFir.Clock.syncChain, Nat.zero_mul, Nat.add_zero]
  rw [Pipeline.delay_add]

theorem syncDelayBitWidth_fits (delayLen : Nat) :
    2 ≤ syncDelayBitWidth delayLen ∧ delayLen < 2 ^ syncDelayBitWidth delayLen :=
  Casper.PfbFir.Clock.syncDelayBitWidth_fits delayLen

theorem pulse_due_reload (delay : Nat) (sync : Nat → Bool) (t : Nat)
    (hd : 0 < delay) (hc : countdown delay sync t = 1) (hs : sync t = true) :
    pulseOut delay sync t = true ∧ countdown delay sync (t + 1) = delay :=
  Casper.PfbFir.Clock.pulseOut_due_reload delay sync t hd hc hs

theorem retrigger_suppresses (delay : Nat) (sync : Nat → Bool)
    (event newer : Nat) (hn : event < newer) (he : newer < event + delay)
    (hs : sync newer = true) : pulseOut delay sync (event + delay) = false :=
  Casper.PfbFir.Clock.pulseOut_retrigger_suppresses delay sync event newer hn he hs

/-- Two input events a clock apart suppress the first scheduled output, while
the second is delivered. An arbitrary-history pure-delay claim would be false. -/
theorem dense_sync_suppression_witness :
    syncOut 1 0 4 2 1 1 3 (fun t => t == 0 || t == 1) 11 = false ∧
      syncOut 1 0 4 2 1 1 3 (fun t => t == 0 || t == 1) 12 = true := by
  have depth : Tree.ceilDepth 2 = 1 := by
    rw [Tree.ceilDepth_step 2 (by decide), Tree.ceilDepth_small 1 (by decide)]
  have front (s : Nat → Bool) : coefficientSync 1 0 s =
      (fun k => if 2 ≤ k then s (k - 2) else false) := by
    funext k
    exact Pipeline.delay_eq _ _ _ _
  simp only [syncOut, lastSyncLatency, depth, Pipeline.delay_eq, front,
    syncChain, Casper.PfbFir.Clock.syncChain]
  decide

/-- A trigger exactly at the old due clock reloads the next state and preserves
the current pulse. Both corresponding root events are delivered. -/
theorem due_reload_witness :
    syncOut 1 0 4 2 1 1 3 (fun t => t == 0 || t == 4) 11 = true ∧
      syncOut 1 0 4 2 1 1 3 (fun t => t == 0 || t == 4) 15 = true := by
  have depth : Tree.ceilDepth 2 = 1 := by
    rw [Tree.ceilDepth_step 2 (by decide), Tree.ceilDepth_small 1 (by decide)]
  have front (s : Nat → Bool) : coefficientSync 1 0 s =
      (fun k => if 2 ≤ k then s (k - 2) else false) := by
    funext k
    exact Pipeline.delay_eq _ _ _ _
  simp only [syncOut, lastSyncLatency, depth, Pipeline.delay_eq, front,
    syncChain, Casper.PfbFir.Clock.syncChain]
  decide

end Casper.PfbFirReal.Clock
