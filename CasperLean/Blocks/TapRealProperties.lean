import CasperLean.Blocks.TapRealModel

/-!
# Timing, identity, controls, useful operation, and child/callback contracts

Every clock supplies one data word and coefficient word. Their paths are
unconditionally productive: data at `D` (`0` in bypass mode, `D ≥ 3` in BRAM
mode), product at `M`, coefficient tail at zero. Sync is combinational at
`D = 0` and a retriggerable countdown at `D > 0`, and never gates payload paths.

`Casper.TapReal.Mask` completes the executable contracts for `reuse_block.m`
(including preserved omitted parameters on reuse vs template reset on replace),
`delay_bram_init.m` (typed validation ahead of cache/redraw, `tap_child`
detection including scalar-cell `strcmp`, CASPER-204 zero-delay bypass and
`restore_tap_lines`, CASPER-336 exact diagnostics, rollback recovery), and
short-circuit error propagation in composite parent/child initialization.
-/
namespace Casper.TapReal

private theorem origin_clock_iff (delay t n : Nat) :
    (if delay ≤ t then some (t - delay) else none) = some n ↔ t = n + delay := by
  by_cases h : delay ≤ t
  · simp only [h, ↓reduceIte, Option.some.injEq]
    omega
  · have hne : t ≠ n + delay := by omega
    simp [h, hne]

theorem data_origin_iff (c : Config) (input : Nat → Input c) (t n : Nat) :
    (runCircuit c input t).dataOrigin = some n ↔ t = n + c.D := by
  rw [data_origin_closed]
  exact origin_clock_iff c.D t n

theorem product_origin_iff (c : Config) (input : Nat → Input c) (t n : Nat) :
    (runCircuit c input t).productOrigin = some n ↔ t = n + c.M := by
  rw [product_origin_closed]
  exact origin_clock_iff c.M t n

theorem coefficient_origin_iff (c : Config) (input : Nat → Input c) (t n : Nat) :
    (runCircuit c input t).coeffOrigin = n ↔ t = n := Iff.rfl

theorem data_delivery (c : Config) (input : Nat → Input c) (n : Nat) :
    (runCircuit c input (n + c.D)).dout = (input n).din ∧
    (runCircuit c input (n + c.D)).dataOrigin = some n := by
  rw [data_output_closed, data_origin_closed]
  simp

theorem product_delivery (c : Config) (input : Nat → Input c) (n : Nat) :
    (runCircuit c input (n + c.M)).tapsOut =
      some ⟨arithmeticSpec c (input n), true, c.productBP⟩ ∧
    (runCircuit c input (n + c.M)).productOrigin = some n := by
  rw [product_output_closed, product_origin_closed]
  simp

theorem coefficient_delivery (c : Config) (input : Nat → Input c) (n : Nat) :
    (runCircuit c input n).coeffOut =
      ⟨BitVec.ofNat (c.K - c.C) ((input n).coeff.bits.toNat >>> c.C), false, 0⟩ ∧
    (runCircuit c input n).coeffOrigin = n := coefficient_output_closed c input n

/-- Every accepted clock has a data delivery at `n + c.D` without a fairness
premise (`n ≤ t` covers both `c.D = 0` bypass and `c.D > 0` BRAM). -/
theorem data_progress (c : Config) (input : Nat → Input c) (n : Nat) :
    ∃ t, n ≤ t ∧ (runCircuit c input t).dataOrigin = some n ∧
      (runCircuit c input t).dout = (input n).din :=
  ⟨n + c.D, by omega, (data_delivery c input n).2, (data_delivery c input n).1⟩

theorem data_progress_pos (c : Config) (hd : 0 < c.D) (input : Nat → Input c) (n : Nat) :
    ∃ t, n < t ∧ (runCircuit c input t).dataOrigin = some n ∧
      (runCircuit c input t).dout = (input n).din :=
  ⟨n + c.D, by omega, (data_delivery c input n).2, (data_delivery c input n).1⟩

theorem product_progress (c : Config) (input : Nat → Input c) (n : Nat) :
    ∃ t, n ≤ t ∧ (runCircuit c input t).productOrigin = some n ∧
      (runCircuit c input t).tapsOut =
        some ⟨arithmeticSpec c (input n), true, c.productBP⟩ :=
  ⟨n + c.M, by omega, (product_delivery c input n).2,
    (product_delivery c input n).1⟩

theorem data_no_duplication (c : Config) (input : Nat → Input c) (a b n : Nat)
    (ha : (runCircuit c input a).dataOrigin = some n)
    (hb : (runCircuit c input b).dataOrigin = some n) : a = b := by
  rw [data_origin_iff] at ha hb
  omega

theorem product_no_duplication (c : Config) (input : Nat → Input c) (a b n : Nat)
    (ha : (runCircuit c input a).productOrigin = some n)
    (hb : (runCircuit c input b).productOrigin = some n) : a = b := by
  rw [product_origin_iff] at ha hb
  omega

theorem data_no_reordering (c : Config) (input : Nat → Input c) (a b m n : Nat)
    (ha : (runCircuit c input a).dataOrigin = some m)
    (hb : (runCircuit c input b).dataOrigin = some n) (hab : a < b) : m < n := by
  rw [data_origin_iff] at ha hb
  omega

theorem product_no_reordering (c : Config) (input : Nat → Input c) (a b m n : Nat)
    (ha : (runCircuit c input a).productOrigin = some m)
    (hb : (runCircuit c input b).productOrigin = some n) (hab : a < b) : m < n := by
  rw [product_origin_iff] at ha hb
  omega

/-- Value equality cannot hide duplication or reordering of input events. -/
theorem equal_payloads_distinct_origins (c : Config) (input : Nat → Input c)
    (a b : Nat) (hab : a < b) (he : (input a).din = (input b).din) :
    (runCircuit c input (a + c.D)).dout = (runCircuit c input (b + c.D)).dout ∧
    (runCircuit c input (a + c.D)).dataOrigin ≠
      (runCircuit c input (b + c.D)).dataOrigin := by
  have ha := data_delivery c input a
  have hb := data_delivery c input b
  constructor
  · rw [ha.1, hb.1, he]
  · rw [ha.2, hb.2]
    intro h
    have heq := Option.some.inj h
    omega

theorem independent_port_ages (c : Config) (input : Nat → Input c) (t : Nat)
    (hd : c.D ≤ t) (hm : c.M ≤ t) :
    (runCircuit c input t).dataOrigin = some (t - c.D) ∧
    (runCircuit c input t).productOrigin = some (t - c.M) ∧
    (runCircuit c input t).coeffOrigin = t := by
  simp only [data_origin_closed, product_origin_closed,
    (coefficient_output_closed c input t).2, hd, hm, ↓reduceIte, and_self]

theorem distinct_data_product_timing (c : Config) (input : Nat → Input c) (t : Nat)
    (hd : c.D ≤ t) (hm : c.M ≤ t) (hne : c.D ≠ c.M) :
    (runCircuit c input t).dataOrigin ≠ (runCircuit c input t).productOrigin := by
  rw [data_origin_closed, product_origin_closed]
  simp only [hd, hm, ↓reduceIte, ne_eq, Option.some.injEq]
  omega

theorem data_startup (c : Config) (input : Nat → Input c) (t : Nat) (ht : t < c.D) :
    (runCircuit c input t).dout = zeroWord c.N ∧
    (runCircuit c input t).dataOrigin = none ∧
    (runCircuit c input t).syncOut = false := by
  rw [data_output_closed, data_origin_closed, sync_output_closed]
  simp [Nat.not_le.mpr ht,
    Casper.FirstTap.syncOutput_startup c.D (fun n => (input n).sync) t ht]

theorem product_startup (c : Config) (input : Nat → Input c) (t : Nat) (ht : t < c.M) :
    (runCircuit c input t).tapsOut = none ∧
    (runCircuit c input t).productOrigin = none := by
  rw [product_output_closed, product_origin_closed]
  simp [Nat.not_le.mpr ht]

theorem zero_multiplier_latency (c : Config) (input : Nat → Input c) (t : Nat)
    (hm : c.M = 0) :
    (runCircuit c input t).tapsOut =
      some ⟨arithmeticSpec c (input t), true, c.productBP⟩ ∧
    (runCircuit c input t).productOrigin = some t := by
  simpa [hm] using product_delivery c input t

/-- CASPER-204 positive runtime contract: at `D = 0`, `delay_bram` draws
`bypassNetwork` (`din/1 -> dout/1`) and `sync_delay` sets `UseCounter = 0`,
so both `dout` and `sync_out` are exact 0-cycle pass-throughs. -/
theorem zero_delay_bypass_contract (c : Config) (hz : c.D = 0)
    (input : Nat → Input c) (t : Nat) :
    (generatedGraph c).ram = bypassNetwork ∧
    (runCircuit c input t).dout = (input t).din ∧
    (runCircuit c input t).dataOrigin = some t ∧
    (runCircuit c input t).syncOut = (input t).sync := by
  refine ⟨by simp [generatedGraph, hz], ?_, ?_, ?_⟩
  · rw [data_output_closed, hz]; simp
  · rw [data_origin_closed, hz]; simp
  · rw [sync_output_closed, hz]; simp [Casper.FirstTap.syncOutput]

theorem zero_delay_bypass_continual_sync (c : Config) (hz : c.D = 0)
    (input : Nat → Input c) (hs : ∀ n, (input n).sync = true) (t : Nat) :
    (runCircuit c input t).syncOut = true := by
  rw [(zero_delay_bypass_contract c hz input t).2.2.2, hs t]

theorem data_drain (c : Config) (input : Nat → Input c) (idle : Word c.N)
    (cutoff t : Nat) (hinput : ∀ n, cutoff ≤ n → (input n).din = idle)
    (ht : cutoff + c.D ≤ t) :
    (runCircuit c input t).dout = idle ∧
    (runCircuit c input t).dataOrigin = some (t - c.D) := by
  rw [data_output_closed, data_origin_closed]
  have hd : c.D ≤ t := by omega
  simp only [hd, ↓reduceIte]
  exact ⟨hinput (t - c.D) (by omega), True.intro⟩

theorem product_drain (c : Config) (input : Nat → Input c)
    (idle : BitVec (c.N + c.C)) (cutoff t : Nat)
    (hinput : ∀ n, cutoff ≤ n → arithmeticSpec c (input n) = idle)
    (ht : cutoff + c.M ≤ t) :
    (runCircuit c input t).tapsOut = some ⟨idle, true, c.productBP⟩ ∧
    (runCircuit c input t).productOrigin = some (t - c.M) := by
  rw [product_output_closed, product_origin_closed]
  have hm : c.M ≤ t := by omega
  simp only [hm, ↓reduceIte, hinput (t - c.M) (by omega), and_self]

theorem sync_delivery (c : Config) (input : Nat → Input c) (n : Nat)
    (hs : (input n).sync = true)
    (hq : ∀ k, n < k → k < n + c.D → (input k).sync = false) :
    (runCircuit c input (n + c.D)).syncOut = true := by
  by_cases hz : c.D = 0
  · simpa [hz] using (zero_delay_bypass_contract c hz input n).2.2.2.trans hs
  · rw [sync_output_closed]
    exact Casper.FirstTap.syncOutput_quiet_delivery c.D
      (fun k => (input k).sync) n (by omega) hs hq

/-- The only service premise is a quiet input interval before the due clock
(vacuously satisfied when `c.D = 0`). -/
theorem sync_progress (c : Config) (input : Nat → Input c) (n : Nat)
    (hs : (input n).sync = true)
    (hq : ∀ k, n < k → k < n + c.D → (input k).sync = false) :
    ∃ t, n ≤ t ∧ t = n + c.D ∧ (runCircuit c input t).syncOut = true :=
  ⟨n + c.D, by omega, rfl, sync_delivery c input n hs hq⟩

theorem sync_progress_pos (c : Config) (hd : 0 < c.D) (input : Nat → Input c) (n : Nat)
    (hs : (input n).sync = true)
    (hq : ∀ k, n < k → k < n + c.D → (input k).sync = false) :
    ∃ t, n < t ∧ t = n + c.D ∧ (runCircuit c input t).syncOut = true :=
  ⟨n + c.D, by omega, rfl, sync_delivery c input n hs hq⟩

theorem sync_retrigger_suppresses (c : Config) (input : Nat → Input c) (n k : Nat)
    (hnk : n < k) (hkd : k < n + c.D) (hs : (input k).sync = true) :
    (runCircuit c input (n + c.D)).syncOut = false := by
  rw [sync_output_closed]
  exact Casper.FirstTap.syncOutput_retrigger_suppresses c.D
    (fun k => (input k).sync) n k hnk hkd hs

theorem sync_due_reload (c : Config) (input : Nat → Input c) (t : Nat)
    (hcounter : (execState c input t).countdown = 1) (hs : (input t).sync = true) :
    (runCircuit c input t).syncOut = true ∧
    (execState c input (t + 1)).countdown = c.D := by
  rw [execState_eq_stateAfter] at hcounter
  have hbd : (stateAfter c input t).countdown ≤ c.D :=
    Casper.FirstTap.syncCounter_bound c.D (fun n => (input n).sync) t
  have hpos : 0 < c.D := by omega
  rw [sync_output_closed, execState_eq_stateAfter]
  exact Casper.FirstTap.syncOutput_due_reload c.D
    (fun n => (input n).sync) t hpos hcounter hs

/-- Arbitrary repeated triggers are suppressed whenever `0 < c.D` (since `c.D ≥ 3`). -/
theorem sync_continual_retrigger (c : Config) (hd : 0 < c.D) (input : Nat → Input c)
    (hs : ∀ n, (input n).sync = true) (t : Nat) :
    (runCircuit c input t).syncOut = false := by
  rw [sync_output_closed]
  have he : (fun n => (input n).sync) = (fun _ => true) := funext hs
  rw [he]
  have hge := c.delay_gt_latency hd
  exact Casper.FirstTap.syncOutput_continuous_retrigger c.D t (by omega)

theorem sync_origins_strictly_ordered (c : Config) (input : Nat → Input c) (a b : Nat)
    (ha : (runCircuit c input a).syncOut = true)
    (hb : (runCircuit c input b).syncOut = true) (hab : a < b) :
    a - c.D < b - c.D := by
  by_cases hz : c.D = 0
  · simp [hz, hab]
  · rw [sync_output_closed] at ha hb
    exact Casper.FirstTap.syncOutput_origin_order c.D
      (fun n => (input n).sync) a b (by omega) ha hb hab

theorem arithmetic_input_ext (c : Config) (a b : Input c)
    (hd : a.din = b.din) (hc : a.coeff = b.coeff) :
    arithmeticSpec c a = arithmeticSpec c b := by
  simp only [arithmeticSpec, productInteger, hd, hc]

theorem sync_does_not_gate_payloads (c : Config) (a b : Nat → Input c)
    (hd : ∀ n, (a n).din = (b n).din)
    (hc : ∀ n, (a n).coeff = (b n).coeff) (t : Nat) :
    (runCircuit c a t).dout = (runCircuit c b t).dout ∧
    (runCircuit c a t).tapsOut = (runCircuit c b t).tapsOut ∧
    (runCircuit c a t).coeffOut = (runCircuit c b t).coeffOut := by
  refine ⟨?_, ?_, ?_⟩
  · rw [data_output_closed, data_output_closed, hd]
  · rw [product_output_closed, product_output_closed,
      arithmetic_input_ext c _ _ (hd _) (hc _)]
  · rw [(coefficient_output_closed c a t).1, (coefficient_output_closed c b t).1, hc]

private theorem output_ext {c : Config} {a b : Output c}
    (hd : a.dout = b.dout) (hs : a.syncOut = b.syncOut)
    (hc : a.coeffOut = b.coeffOut) (hp : a.tapsOut = b.tapsOut)
    (hdo : a.dataOrigin = b.dataOrigin) (hpo : a.productOrigin = b.productOrigin)
    (hco : a.coeffOrigin = b.coeffOrigin) : a = b := by
  cases a
  cases b
  simp_all

theorem run_causal (c : Config) (a b : Nat → Input c) (t : Nat)
    (h : ∀ k, k ≤ t → a k = b k) : runCircuit c a t = runCircuit c b t := by
  apply output_ext
  · rw [data_output_closed, data_output_closed, h (t - c.D) (by omega)]
  · rw [sync_output_closed, sync_output_closed]
    apply Casper.FirstTap.syncOutput_causal
    intro k hk
    rw [h k hk]
  · rw [(coefficient_output_closed c a t).1, (coefficient_output_closed c b t).1, h t (by omega)]
  · rw [product_output_closed, product_output_closed, h (t - c.M) (by omega)]
  · rw [data_origin_closed, data_origin_closed]
  · rw [product_origin_closed, product_origin_closed]
  · rw [(coefficient_output_closed c a t).2, (coefficient_output_closed c b t).2]

theorem run_prefix_agrees (c : Config) (a b : Nat → Input c) (clocks : Nat)
    (h : ∀ k, k < clocks → a k = b k) :
    ∀ t, t < clocks → runCircuit c a t = runCircuit c b t := by
  intro t ht
  exact run_causal c a b t (fun k hk => h k (by omega))

private theorem extract_allOnes (width offset len : Nat) (h : offset + len ≤ width) :
    (BitVec.allOnes width).extractLsb' offset len = BitVec.allOnes len := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  have hs : offset + i < width := by omega
  simp [hi, hs]

/-- A nonzero history for every legal width, latency, binary point and flag pair. -/
def productiveInput (c : Config) (sync : Nat → Bool) (t : Nat) : Input c :=
  ⟨⟨BitVec.allOnes c.N, false, -7⟩, sync t, ⟨BitVec.allOnes c.K, true, 99⟩⟩

theorem productive_signed_product (c : Config) (sync : Nat → Bool) (t : Nat) :
    productInteger c (productiveInput c sync t) = 1 := by
  change (BitVec.allOnes c.N).toInt * coefficientInteger c (BitVec.allOnes c.K) = 1
  rw [← coefficient_integer]
  have he : coefficient c (BitVec.allOnes c.K) = BitVec.allOnes c.C :=
    extract_allOnes c.K 0 c.C (by have h := c.C_lt_K; omega)
  rw [he]
  simp [BitVec.toInt_allOnes, c.N_pos, c.C_pos]

theorem productive_family (c : Config) (sync : Nat → Bool) (n : Nat) :
    (runCircuit c (productiveInput c sync) (n + c.D)).dout.bits = BitVec.allOnes c.N ∧
    (runCircuit c (productiveInput c sync) (n + c.D)).dataOrigin = some n ∧
    (runCircuit c (productiveInput c sync) (n + c.M)).tapsOut =
      some ⟨BitVec.ofInt (c.N + c.C) 1, true, c.productBP⟩ ∧
    (runCircuit c (productiveInput c sync) (n + c.M)).productOrigin = some n := by
  have hd := data_delivery c (productiveInput c sync) n
  have hp := product_delivery c (productiveInput c sync) n
  refine ⟨?_, hd.2, ?_, hp.2⟩
  · rw [hd.1]
    rfl
  · rw [hp.1]
    simp only [arithmeticSpec, productive_signed_product]

/-- Minimum positive-delay BRAM configuration (`M=0, L=1, D=3`) under `validate_delay_bram`. -/
theorem zero_latency_witness :
    (standardConfig 0 0 0 0 0 0 (-2) (-3) true true (by decide)).M = 0 ∧
    (standardConfig 0 0 0 0 0 0 (-2) (-3) true true (by decide)).L = 1 ∧
    (standardConfig 0 0 0 0 0 0 (-2) (-3) true true (by decide)).D = 3 := by decide

/-- Zero-delay bypass with zero multiplier latency is combinational on all four ports. -/
theorem zero_delay_zero_mult_witness :
    let c := bypassConfig 0 0 0 0 (-7) (-2) (-3) true true
    c.M = 0 ∧ c.D = 0 ∧ c.R = 0 ∧ c.ramL = 0 ∧ (generatedGraph c).ram = bypassNetwork := by
  decide

/-- Input-side spacing is satisfiable at every arbitrarily late clock and for
every productive configuration; an isolated pulse is delivered exactly at `n + D`. -/
theorem isolated_sync_family (c : Config) (n : Nat) :
    (runCircuit c (productiveInput c (fun t => decide (t = n))) (n + c.D)).syncOut = true := by
  apply sync_delivery
  · simp [productiveInput]
  · intro k hnk _
    simp [productiveInput, Nat.ne_of_gt hnk]

theorem sync_no_duplication (c : Config) (input : Nat → Input c) (a b n : Nat)
    (ha : (runCircuit c input a).syncOut = true)
    (hb : (runCircuit c input b).syncOut = true)
    (hna : a - c.D = n) (hnb : b - c.D = n) : a = b := by
  have hda := ((sync_contract c input a).mp ha).1
  have hdb := ((sync_contract c input b).mp hb).1
  omega

theorem coefficient_no_duplication (c : Config) (input : Nat → Input c) (a b n : Nat)
    (ha : (runCircuit c input a).coeffOrigin = n)
    (hb : (runCircuit c input b).coeffOrigin = n) : a = b := by
  rw [coefficient_origin_iff] at ha hb
  omega

theorem coefficient_no_reordering (c : Config) (input : Nat → Input c) (a b : Nat)
    (hab : a < b) :
    (runCircuit c input a).coeffOrigin < (runCircuit c input b).coeffOrigin := by
  simpa only [(coefficient_output_closed c input a).2,
    (coefficient_output_closed c input b).2] using hab

/-- Two adjacent input pulses disprove the tempting unconditional sync-delay
contract; the second pulse restarts the same source countdown. -/
def retriggerInput (t : Nat) : Input defaultConfig :=
  productiveInput defaultConfig (fun k => decide (k = 0 ∨ k = 1)) t

theorem retrigger_counterexample :
    (retriggerInput 0).sync = true ∧
    (runCircuit defaultConfig retriggerInput 4).syncOut = false ∧
    (runCircuit defaultConfig retriggerInput 5).syncOut = true := by
  constructor
  · decide
  constructor
  · exact sync_retrigger_suppresses defaultConfig retriggerInput 0 1
      (by decide) (by decide) (by decide)
  · apply sync_delivery defaultConfig retriggerInput 1
    · decide
    · intro k h1 _
      simp [retriggerInput, productiveInput]
      omega

/-- A due-cycle pulse emits the old marker before reloading the countdown. -/
def dueReloadInput (t : Nat) : Input defaultConfig :=
  productiveInput defaultConfig (fun k => decide (k = 0 ∨ k = 4)) t

theorem due_reload_witness :
    (runCircuit defaultConfig dueReloadInput 4).syncOut = true ∧
    (execState defaultConfig dueReloadInput 5).countdown = 4 ∧
    (runCircuit defaultConfig dueReloadInput 8).syncOut = true := by
  refine ⟨?_, ?_, ?_⟩
  · apply sync_delivery defaultConfig dueReloadInput 0
    · decide
    · intro k h0 h4
      simp [dueReloadInput, productiveInput]
      have hd : defaultConfig.D = 4 := rfl
      rw [hd] at h4
      omega
  · rw [state_transition]
    rfl
  · apply sync_delivery defaultConfig dueReloadInput 4
    · decide
    · intro k h4 _
      simp [dueReloadInput, productiveInput]
      omega

/-- Default source data, product and coefficient-tail ports have different
input event identities at the same output clock. -/
theorem default_alignment_counterexample (input : Nat → Input defaultConfig) :
    (runCircuit defaultConfig input 4).dataOrigin = some 0 ∧
    (runCircuit defaultConfig input 4).productOrigin = some 2 ∧
    (runCircuit defaultConfig input 4).coeffOrigin = 4 := by
  rw [data_origin_closed, product_origin_closed,
    (coefficient_output_closed defaultConfig input 4).2]
  decide

/-- Arbitrary constant payloads still have two distinct delivered event clocks. -/
theorem equal_payload_order_witness (c : Config) (sync : Nat → Bool) :
    (runCircuit c (productiveInput c sync) c.D).dataOrigin = some 0 ∧
    (runCircuit c (productiveInput c sync) (1 + c.D)).dataOrigin = some 1 :=
  ⟨by simpa using (data_delivery c (productiveInput c sync) 0).2,
    (data_delivery c (productiveInput c sync) 1).2⟩

namespace Mask

/-! ## `reuse_block.m` handle resolution and preserved omitted parameters -/

def uniqueHandles : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then uniqueHandles xs else (x :: uniqueHandles xs).mergeSort

theorem unique_mem (h : Nat) (xs : List Nat) : h ∈ uniqueHandles xs ↔ h ∈ xs := by
  induction xs with
  | nil => simp [uniqueHandles]
  | cons x xs ih =>
    rw [uniqueHandles]
    split
    · rename_i hx
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ hx) id⟩
    · rw [(List.mergeSort_perm _ _).mem_iff]
      simp [ih]

theorem unique_nodup (xs : List Nat) : (uniqueHandles xs).Nodup := by
  induction xs with
  | nil => simp [uniqueHandles]
  | cons x xs ih =>
    rw [uniqueHandles]
    split
    · exact ih
    · rename_i hx
      rw [(List.mergeSort_perm _ _).nodup_iff, List.nodup_cons, unique_mem]
      exact ⟨hx, ih⟩

theorem unique_ascending (xs : List Nat) : (uniqueHandles xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [uniqueHandles]
  | cons x xs ih =>
    rw [uniqueHandles]
    split
    · exact ih
    · apply List.Pairwise.imp (R := fun a b : Nat => decide (a ≤ b) = true)
        (fun h => of_decide_eq_true h)
      apply List.pairwise_mergeSort
      · simp only [decide_eq_true_eq]
        exact fun _ _ _ => Nat.le_trans
      · simp [Nat.le_total]

structure Hit where
  parent : String
  name : String
  handle : Nat
  deriving DecidableEq, Repr

def directHandles (parent name : String) (hits : List Hit) : List Nat :=
  uniqueHandles ((hits.filter fun b => b.parent == parent && b.name == name).map Hit.handle)

inductive Placement where
  | create (path : String)
  | reuse (handle : Nat)
  | replace (handle : Nat) (path : String)
  | multiple
  deriving DecidableEq, Repr

def place (parent name : String) (hits : List Hit) (sourceMatches : Nat → Bool)
    (forced : Bool) : Placement :=
  let path := parent ++ "/" ++ name.replace "/" "//"
  match directHandles parent name hits with
  | [] => .create path
  | [h] => if sourceMatches h || forced then .reuse h else .replace h path
  | _ => .multiple

theorem placement_cases (p n : String) (hits : List Hit) (same : Nat → Bool) (force : Bool) :
    place p n hits same force =
      match uniqueHandles ((hits.filter fun b => b.parent == p && b.name == n).map Hit.handle) with
      | [] => .create (p ++ "/" ++ n.replace "/" "//")
      | [h] => if same h || force then .reuse h else .replace h (p ++ "/" ++ n.replace "/" "//")
      | _ => .multiple := rfl

theorem handle_witness :
    directHandles "p" "ram" [⟨"p", "ram", 7⟩, ⟨"other", "ram", 1⟩, ⟨"p", "ram", 3⟩,
      ⟨"p", "ram", 7⟩, ⟨"p", "counter", 2⟩] = [3, 7] := by
  simp [directHandles, uniqueHandles]

/-- Parameter-map overlay matching `set_param(existing_blk, varargin{:})`:
later pairs override earlier ones; omitted keys stay untouched. -/
def applyParams (base updates : List (String × String)) : List (String × String) :=
  updates.reverse ++ base

structure BlockState where
  source : String
  params : List (String × String)
  deriving DecidableEq, Repr

inductive ReuseOutcome where
  | created (path : String) (state : BlockState)
  | reused (handle : Nat) (state : BlockState)
  | replaced (handle : Nat) (path : String) (state : BlockState)
  | multipleBlocksError
  deriving DecidableEq, Repr

def reuseBlock (parent name refblk : String) (templateDefaults updates : List (String × String))
    (hits : List Hit) (existing : Nat → BlockState) (sourceMatches : Nat → Bool)
    (forced : Bool) : ReuseOutcome :=
  match place parent name hits sourceMatches forced with
  | .create path => .created path ⟨refblk, applyParams templateDefaults updates⟩
  | .reuse h => .reused h ⟨(existing h).source, applyParams (existing h).params updates⟩
  | .replace h path => .replaced h path ⟨refblk, applyParams templateDefaults updates⟩
  | .multiple => .multipleBlocksError

/-- On reuse, `reuse_block` calls `set_param(existing_blk, varargin{:})`, so
every parameter omitted from `updates` retains its existing value. -/
theorem reuse_preserves_omitted_params (base updates : List (String × String))
    (key : String) (hnot : updates.lookup key = none) :
    (applyParams base updates).lookup key = base.lookup key := by
  unfold applyParams
  have hrev : updates.reverse.lookup key = none := by
    induction updates with
    | nil => rfl
    | cons kv rest ih =>
      rcases kv with ⟨k, v⟩
      simp only [List.lookup_cons] at hnot
      split at hnot
      · contradiction
      · rename_i hne
        simp only [List.reverse_cons, List.lookup_append]
        rw [ih hnot]
        simp [List.lookup_cons, hne]
  rw [List.lookup_append, hrev]
  rfl

/-- On replacement or creation, `add_block` starts from template defaults so
stale parameters from a replaced block are not preserved. -/
theorem replace_resets_omitted_params (parent name refblk : String)
    (templateDefaults updates : List (String × String)) (hits : List Hit)
    (existing : Nat → BlockState) (sourceMatches : Nat → Bool)
    (h : Nat) (hsingle : directHandles parent name hits = [h])
    (hdiff : sourceMatches h = false) (key : String) (hnot : updates.lookup key = none) :
    reuseBlock parent name refblk templateDefaults updates hits existing sourceMatches false =
      .replaced h (parent ++ "/" ++ name.replace "/" "//")
        ⟨refblk, applyParams templateDefaults updates⟩ ∧
    (applyParams templateDefaults updates).lookup key = templateDefaults.lookup key := by
  refine ⟨?_, reuse_preserves_omitted_params templateDefaults updates key hnot⟩
  simp [reuseBlock, place, hsingle, hdiff]

/-! ## `delay_bram_init.m` `tap_child` detection, cache, probe, bypass & redraw -/

def tapChildMaskTypes : List String :=
  ["tap", "pfb_tap_real", "first_tap", "first_tap_real"]

/-- Exact `tap_child` predicate in `delay_bram_init.m` lines 25-32, using
MATLAB scalar-cell `strcmp` for `async`. -/
def tapChildDetect (asyncVal : Value) (blkName parentType parentMaskType : String) : Bool :=
  matlabStrcmp asyncVal "off" &&
    (blkName == "delay_bram") &&
    (parentType == "block") &&
    tapChildMaskTypes.contains parentMaskType

theorem tap_child_detection :
    tapChildDetect (text "off") "delay_bram" "block" "pfb_tap_real" = true ∧
    tapChildDetect (row [text "off"]) "delay_bram" "block" "pfb_tap_real" = true ∧
    tapChildDetect (text "off") "delay_bram" "block" "tap" = true ∧
    tapChildDetect (text "off") "delay_bram" "block" "first_tap" = true ∧
    tapChildDetect (text "off") "delay_bram" "block" "first_tap_real" = true ∧
    tapChildDetect (text "on") "delay_bram" "block" "pfb_tap_real" = false ∧
    tapChildDetect (text "off") "delay_bram" "block_diagram" "pfb_tap_real" = false ∧
    tapChildDetect (text "off") "delay_bram" "block" "other_mask" = false ∧
    tapChildDetect (text "off") "other_name" "block" "pfb_tap_real" = false := by
  simp only [tapChildDetect, matlabStrcmp, sameValues, text, row, List.length_cons,
    List.length_nil, tokens, tapChildMaskTypes]
  decide

def bramDefaults : List Arg :=
  [.pair "DelayLen" (num 0), .pair "bram_latency" (num 2),
   .pair "use_dsp48" (text "off"), .pair "async" (text "off"), .pair "block_version" (num 5)]

def childArgs (d l : Value) : List Arg :=
  [.pair "DelayLen" d, .pair "bram_latency" l,
   .pair "use_dsp48" (text "off"), .pair "async" (text "off")]

def readDelay (args : List Arg) : Value × Value × Value × Value :=
  let all := Arg.defaults bramDefaults :: args
  (getVar "DelayLen" all, getVar "bram_latency" all, getVar "use_dsp48" all, getVar "async" all)

theorem child_callback (d l : Value) :
    childArgs d l = [.pair "DelayLen" d, .pair "bram_latency" l,
      .pair "use_dsp48" (text "off"), .pair "async" (text "off")] ∧
    readDelay (childArgs d l) = (d, l, text "off", text "off") := by
  refine ⟨rfl, ?_⟩
  simp [readDelay, childArgs, getVar, pairs, List.lookup_cons]

theorem child_defaults :
    bramDefaults = [.pair "DelayLen" (num 0), .pair "bram_latency" (num 2),
      .pair "use_dsp48" (text "off"), .pair "async" (text "off"), .pair "block_version" (num 5)] ∧
    readDelay [] = (num 0, num 2, text "off", text "off") := by
  refine ⟨rfl, ?_⟩
  simp [readDelay, getVar, pairs, fallback, bramDefaults, List.lookup_cons]

def valueClass : Value → String
  | .cell .. => "cell"
  | .array c .. => className c

def timing (depth latency : Value) (d l : Nat) : Value :=
  if d = 0 then num 0 else row [
    .array .double [1, 2] false [integer d, integer l],
    text (valueClass depth), text (valueClass latency)]

def childState (tapChild : Bool) (args : List Arg) (t : Value) : List Arg :=
  [.defaults bramDefaults, .pair "tap_child" (flag tapChild)] ++ args ++ [.pair "exact_bram_timing" t]

def bramHit (host : Host) (tapChild : Bool) (args : List Arg) (t : Value) : Bool :=
  let key := flatArgs (childState tapChild args t)
  sameState host.cache (host.hash key) key &&
    (host.cache.parameters.lookup "exact_bram_timing").any (fun old => isequal old t)

theorem timing_key (depth latency : Value) (d l : Nat) (hd : d ≠ 0) :
    childState true (childArgs depth latency) (timing depth latency d l) =
      [.defaults bramDefaults, .pair "tap_child" (flag true), .pair "DelayLen" depth,
       .pair "bram_latency" latency, .pair "use_dsp48" (text "off"), .pair "async" (text "off"),
       .pair "exact_bram_timing" (row [.array .double [1, 2] false [integer d, integer l],
         text (valueClass depth), text (valueClass latency)])] ∧
    timing depth latency 0 l = num 0 := by
  rw [timing, ite_eq_right hd]
  exact ⟨rfl, rfl⟩

theorem exact_timing_gate (host : Host) (tapChild : Bool) (args : List Arg) (t : Value) :
    let key := flatArgs (childState tapChild args t)
    bramHit host tapChild args t = true ↔
      sameState host.cache (host.hash key) key = true ∧
      ∃ old, host.cache.parameters.lookup "exact_bram_timing" = some old ∧ isequal old t = true := by
  unfold bramHit
  cases h : host.cache.parameters.lookup "exact_bram_timing" <;> simp

inductive InputLine where
  | missing | dangling | driven (source : String)
  deriving DecidableEq, Repr

def restore (source : String) : InputLine → List String × InputLine
  | .missing => (["add"], .driven source)
  | .dangling => (["delete", "add"], .driven source)
  | .driven s => ([], .driven s)

theorem restore_cases (src existing : String) :
    restore src .missing = (["add"], .driven src) ∧
    restore src .dangling = (["delete", "add"], .driven src) ∧
    restore src (.driven existing) = ([], .driven existing) := ⟨rfl, rfl, rfl⟩

inductive Probe where
  | matches | resize | redraw | stillPending | failed (message : String)

structure Child where
  host : Host
  active : Bool
  pending : Bool
  blkName : String
  parentType : String
  parentMaskType : String
  probe : Nat → Nat → Probe
  live : Network
  din : InputLine
  dout : InputLine

inductive Action where
  | reuse | resize | rebuild | bypass | clearEmpty
  deriving DecidableEq, Repr

inductive Result where
  | hostError (message : String)
  | reentrant
  | invalid (reason : Diagnostic)
  | cached (unchanged : Network)
  | saved (action : Action) (graph : Network)
      (input output : List String × InputLine) (cache : Cache)

def emptyNetwork : Network := ⟨[], []⟩

def commitDraw (child : Child) (tapChild : Bool) (state : List Arg)
    (action : Action) (graph : Network) : Result :=
  let dinLine := if tapChild then restore "din/1" child.din else ([], child.din)
  let doutLine := if tapChild then restore "delay_bram/1" child.dout else ([], child.dout)
  Result.saved action graph dinLine doutLine
    (saveState child.host.library (child.host.hash (flatArgs state)) (flatArgs state) state)

def inspectDraw (child : Child) (tapChild : Bool) (state : List Arg) (d l : Nat) : Result :=
  match child.probe d l with
  | .failed msg => .hostError msg
  | .stillPending => .hostError "casper:bramGeometryRecovery"
  | outcome =>
    if d = 0 then
      if tapChild then commitDraw child true state .bypass bypassNetwork
      else commitDraw child false state .clearEmpty emptyNetwork
    else match outcome with
    | .matches => commitDraw child tapChild state .reuse child.live
    | .resize => commitDraw child tapChild state .resize (bramNetwork d)
    | _ => commitDraw child tapChild state .rebuild (bramNetwork d)

def afterValidation (child : Child) (tapChild : Bool) (args : List Arg)
    (t : Value) (d l : Nat) : Result :=
  let state := childState tapChild args t
  match preflight child.host.evaluation state with
  | some err => .hostError err
  | none =>
    if bramHit child.host tapChild args t && !child.pending then .cached child.live
    else inspectDraw child tapChild state d l

/-- Full `delay_bram_init.m` execution order: `check_mask_type`,
`begin_delay_redraw`, `get_var`, `tap_child`, `validate_delay_bram` (ahead of
cache and redraw!), `same_bram_delay_state`, `delay_bram_graph` probe,
`rollback_pending` guard, zero bypass / BRAM draw, `restore_tap_lines`,
`save_state`. -/
def childInit (child : Child) (depth latency : Value) : Result :=
  if !child.host.maskOK then .hostError "casper:MaskTypeMismatch"
  else if child.active then .reentrant
  else
    let args := childArgs depth latency
    let (x, y, _, asyncVal) := readDelay args
    let tc := tapChildDetect asyncVal child.blkName child.parentType child.parentMaskType
    match validateDelay x y with
    | .reject err => .invalid err
    | .bypass => afterValidation child tc args (num 0) 0 0
    | .draw d l => afterValidation child tc args (timing x y d l) d l

theorem validation_before_cache (c : Child) (x y : Value) (e : Diagnostic)
    (ok : c.host.maskOK = true) (idle : c.active = false)
    (bad : validateDelay x y = .reject e) :
    childInit c x y = .invalid e := by
  simp only [childInit, ok, idle, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    (child_callback x y).2, bad]

theorem geometry_before_cache (c : Child) (d l : Nat) (ok : c.host.maskOK = true)
    (idle : c.active = false) (hd : 0 < d) (bd : d ≤ 2 ^ 53)
    (hl : 0 < l) (bl : l ≤ 2 ^ 53) (short : d ≤ l + 1) :
    childInit c (num d) (num l) = .invalid (.geometry
      ("delay_bram_init: delay value (" ++ toString d ++ ") must exceed BRAM latency (" ++
        toString l ++ ") by at least two clocks.")) := by
  apply validation_before_cache _ _ _ _ ok idle
  simp [validation_partition, Nat.ne_of_gt hd, Nat.ne_of_gt hl, Nat.not_lt.mpr bd,
    Nat.not_lt.mpr bl, short]

theorem child_guard (c : Child) (x y : Value) :
    childInit { c with host := { c.host with maskOK := false } } x y =
      .hostError "casper:MaskTypeMismatch" ∧
    childInit { c with active := true, host := { c.host with maskOK := true } } x y =
      .reentrant := ⟨rfl, rfl⟩

def isTapRealChild (c : Child) : Prop :=
  c.blkName = "delay_bram" ∧ c.parentType = "block" ∧ c.parentMaskType = "pfb_tap_real"

theorem tap_real_child_flag (c : Child) (ht : isTapRealChild c) :
    tapChildDetect (text "off") c.blkName c.parentType c.parentMaskType = true := by
  rcases ht with ⟨h1, h2, h3⟩
  rw [h1, h2, h3]
  exact tap_child_detection.1

theorem zero_path (c : Child) (l : Value) (ok : c.host.maskOK = true)
    (idle : c.active = false) (ht : isTapRealChild c) :
    childInit c (num 0) l = afterValidation c true (childArgs (num 0) l) (num 0) 0 0 := by
  simp only [childInit, ok, idle, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    (child_callback _ _).2, tap_real_child_flag c ht, zero_skips_latency]

theorem child_path (c : Child) (p : Config) (ok : c.host.maskOK = true)
    (idle : c.active = false) (ht : isTapRealChild c) :
    childInit c (num p.raw.delay) (num p.raw.bramLatency) =
      if p.D = 0 then
        afterValidation c true (childArgs (num p.raw.delay) (num p.raw.bramLatency)) (num 0) 0 0
      else
        afterValidation c true (childArgs (num p.raw.delay) (num p.raw.bramLatency))
          (timing (num p.raw.delay) (num p.raw.bramLatency) p.D p.L) p.D p.L := by
  simp only [childInit, ok, idle, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    (child_callback _ _).2, tap_real_child_flag c ht, validated_config p]
  by_cases hz : p.D = 0 <;> simp [hz]

theorem cache_gate (c : Child) (tc : Bool) (args : List Arg) (t : Value) (d l : Nat)
    (ok : preflight c.host.evaluation (childState tc args t) = none) :
    afterValidation c tc args t d l =
      if bramHit c.host tc args t = true ∧ c.pending = false then .cached c.live
      else inspectDraw c tc (childState tc args t) d l := by
  simp [afterValidation, ok]

theorem probe_paths (c : Child) (s : List Arg) (d l : Nat) (hd : d ≠ 0) :
    (c.probe d l = .matches → inspectDraw c true s d l = commitDraw c true s .reuse c.live) ∧
    (c.probe d l = .resize → inspectDraw c true s d l = commitDraw c true s .resize (bramNetwork d)) ∧
    (c.probe d l = .redraw → inspectDraw c true s d l = commitDraw c true s .rebuild (bramNetwork d)) ∧
    (c.probe 0 0 = .redraw → inspectDraw c true s 0 0 = commitDraw c true s .bypass bypassNetwork) ∧
    (c.probe d l = .stillPending → inspectDraw c true s d l = .hostError "casper:bramGeometryRecovery") := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp only [inspectDraw, h, hd, ↓reduceIte]

theorem saved_drawing (c : Child) (args : List Arg) (a : Action) (g : Network) :
    commitDraw c true args a g = .saved a g (restore "din/1" c.din) (restore "delay_bram/1" c.dout)
      (saveState c.host.library (c.host.hash (flatArgs args)) (flatArgs args) args) := rfl

theorem child_preflight (c : Child) (tc : Bool) (args : List Arg) (t : Value) (d l : Nat) (msg : String)
    (err : preflight c.host.evaluation (childState tc args t) = some msg) :
    afterValidation c tc args t d l = .hostError msg := by
  simp [afterValidation, err]

theorem typed_child_partition (c : Child) (x y : Value)
    (ok : c.host.maskOK = true) (idle : c.active = false) (ht : isTapRealChild c) :
    childInit c x y =
      match validateDelay x y with
      | .reject e => .invalid e
      | .bypass => afterValidation c true (childArgs x y) (num 0) 0 0
      | .draw d l => afterValidation c true (childArgs x y) (timing x y d l) d l := by
  simp only [childInit, ok, idle, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    (child_callback x y).2, tap_real_child_flag c ht]

theorem no_stale_hit (c : Child) (tc : Bool) (args : List Arg) (t : Value) (d l : Nat)
    (ok : preflight c.host.evaluation (childState tc args t) = none)
    (h : c.pending = true ∨ c.host.cache.version = none ∨ c.host.cache.state = none ∨
      c.host.cache.parameters.lookup "exact_bram_timing" = none) :
    afterValidation c tc args t d l = inspectDraw c tc (childState tc args t) d l := by
  rw [cache_gate _ _ _ _ _ _ ok]
  rcases h with h | h | h | h <;> simp [h, bramHit, sameState]

theorem fresh_graph (c : Child) (p : Config) (hd : 0 < p.D)
    (ok : c.host.maskOK = true) (idle : c.active = false) (ht : isTapRealChild c)
    (old : c.host.cache.version = none)
    (checked : preflight c.host.evaluation
      (childState true (childArgs (num p.raw.delay) (num p.raw.bramLatency))
        (timing (num p.raw.delay) (num p.raw.bramLatency) p.D p.L)) = none)
    (fresh : c.probe p.D p.L = .redraw) :
    let args := childArgs (num p.raw.delay) (num p.raw.bramLatency)
    let s := childState true args (timing (num p.raw.delay) (num p.raw.bramLatency) p.D p.L)
    childInit c (num p.raw.delay) (num p.raw.bramLatency) =
      .saved .rebuild (generatedGraph p).ram (restore "din/1" c.din) (restore "delay_bram/1" c.dout)
        (saveState c.host.library (c.host.hash (flatArgs s)) (flatArgs s) s) := by
  have hne : p.D ≠ 0 := Nat.ne_of_gt hd
  rw [child_path c p ok idle ht]
  simp only [hne, ↓reduceIte]
  rw [no_stale_hit _ _ _ _ _ _ checked (.inr (.inl old)),
    (probe_paths c _ _ _ hne).2.2.1 fresh]
  simp [commitDraw, generatedGraph, hne]

/-- CASPER-204 end-to-end redraw contract: at `p.D = 0`, `delay_bram_init` draws
`bypassNetwork`, restores parent tap lines (`din/1 -> delay_bram/1` and
`delay_bram/1 -> dout/1`), and saves v3 state with `exact_bram_timing = 0`. -/
theorem fresh_bypass_graph (c : Child) (p : Config) (hz : p.D = 0)
    (ok : c.host.maskOK = true) (idle : c.active = false) (ht : isTapRealChild c)
    (old : c.host.cache.version = none)
    (checked : preflight c.host.evaluation
      (childState true (childArgs (num p.raw.delay) (num p.raw.bramLatency)) (num 0)) = none)
    (fresh : c.probe 0 0 = .redraw) :
    let args := childArgs (num p.raw.delay) (num p.raw.bramLatency)
    let s := childState true args (num 0)
    childInit c (num p.raw.delay) (num p.raw.bramLatency) =
      .saved .bypass (generatedGraph p).ram (restore "din/1" c.din) (restore "delay_bram/1" c.dout)
        (saveState c.host.library (c.host.hash (flatArgs s)) (flatArgs s) s) := by
  rw [child_path c p ok idle ht]
  simp only [hz, ↓reduceIte]
  rw [no_stale_hit _ _ _ _ _ _ checked (.inr (.inl old)),
    (probe_paths c _ 1 1 (by decide)).2.2.2.1 fresh]
  simp [commitDraw, generatedGraph, hz]

/-- Outside tap parents (`tap_child = false`), zero delay still clears the child. -/
theorem non_tap_zero_clears (c : Child) (s : List Arg) (fresh : c.probe 0 0 = .redraw) :
    inspectDraw c false s 0 0 =
      .saved .clearEmpty emptyNetwork ([], c.din) ([], c.dout)
        (saveState c.host.library (c.host.hash (flatArgs s)) (flatArgs s) s) := by
  simp [inspectDraw, fresh, commitDraw]

theorem cache_hit_retains (c : Child) (p : Config) (hd : 0 < p.D)
    (ok : c.host.maskOK = true) (idle : c.active = false) (ht : isTapRealChild c)
    (clear : c.pending = false)
    (checked : preflight c.host.evaluation
      (childState true (childArgs (num p.raw.delay) (num p.raw.bramLatency))
        (timing (num p.raw.delay) (num p.raw.bramLatency) p.D p.L)) = none)
    (hit : bramHit c.host true (childArgs (num p.raw.delay) (num p.raw.bramLatency))
      (timing (num p.raw.delay) (num p.raw.bramLatency) p.D p.L) = true) :
    childInit c (num p.raw.delay) (num p.raw.bramLatency) = .cached c.live := by
  have hne : p.D ≠ 0 := Nat.ne_of_gt hd
  rw [child_path c p ok idle ht]
  simp only [hne, ↓reduceIte]
  rw [cache_gate _ _ _ _ _ _ checked]
  simp [hit, clear]

/-! ## Composite parent + child initialization with short-circuit error semantics -/

inductive ParentInitResult where
  | error (message : String)
  | ok (steps : List ParentStep) (result : CallbackResult)
  deriving DecidableEq, Repr

def parentInit (parentOK : Bool) (parentErr : String) (hdl embedded : Bool) : ParentInitResult :=
  if !parentOK then .error parentErr
  else .ok (parentCallbackSteps hdl embedded) (applyCallback hdl embedded)

inductive CompositeResult where
  | parentError (message : String)
  | childValidationError (reason : Diagnostic)
  | childHostError (message : String)
  | ok (parentSteps : List ParentStep) (callback : CallbackResult) (child : Result)

/-- Composite initialization runs parent callback first, then `delay_bram_init`.
Any parent or child error short-circuits immediately without completing drawing. -/
def initTapReal (parentOK : Bool) (parentErr : String) (hdl embedded : Bool)
    (child : Child) (depth latency : Value) : CompositeResult :=
  match parentInit parentOK parentErr hdl embedded with
  | .error msg => .parentError msg
  | .ok steps cb =>
    match childInit child depth latency with
    | .invalid reason => .childValidationError reason
    | .hostError msg => .childHostError msg
    | res => .ok steps cb res

theorem parent_error_short_circuits (err : String) (hdl embedded : Bool)
    (child : Child) (depth latency : Value) :
    initTapReal false err hdl embedded child depth latency = .parentError err := rfl

theorem child_validation_short_circuits (err : String) (hdl embedded : Bool)
    (child : Child) (depth latency : Value) (reason : Diagnostic)
    (ok : child.host.maskOK = true) (idle : child.active = false)
    (bad : validateDelay depth latency = .reject reason) :
    initTapReal true err hdl embedded child depth latency = .childValidationError reason := by
  simp [initTapReal, parentInit, validation_before_cache child depth latency reason ok idle bad]

theorem child_host_error_short_circuits (err : String) (hdl embedded : Bool)
    (child : Child) (depth latency : Value)
    (badMask : child.host.maskOK = false) :
    initTapReal true err hdl embedded child depth latency =
      .childHostError "casper:MaskTypeMismatch" := by
  simp [initTapReal, parentInit, childInit, badMask]

/-- End-to-end contract tying `validateDelay`, `generatedGraph` (both bypass
and BRAM modes), `StateContract`, and `PublicContract` for every legal `Config`. -/
theorem tap_real_end_to_end_contract (c : Config) (i : Nat → Input c) (t : Nat) :
    validateDelay (num c.raw.delay) (num c.raw.bramLatency) =
      (if c.D = 0 then .bypass else .draw c.D c.L) ∧
    (generatedGraph c).ram = (if c.D = 0 then bypassNetwork else bramNetwork c.D) ∧
    (generatedGraph c).ringLength + (generatedGraph c).ramLatency = c.D ∧
    StateContract c i t (execState c i t) ∧
    PublicContract c i t (runCircuit c i t) :=
  ⟨validated_config c, rfl, c.R_add_ramL, state_contract c i t, complete_contract c i t⟩

end Mask

end Casper.TapReal
