import CasperLean.Blocks.FirstTapModel

/-!
# Timing, event identity and useful operation of the complete first-tap circuit

The three payload paths have independent latencies: `D` for data, `M` for the
two multiplier results, and zero for the coefficient tail.  The sync path is
the retriggerable child proved in `FirstTapSync`.  None of the payload paths is
gated by sync.  Origin fields are ghost clock tags, not physical valid ports.
-/
namespace Casper.FirstTap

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

theorem real_origin_iff (c : Config) (input : Nat → Input c) (t n : Nat) :
    (runCircuit c input t).realOrigin = some n ↔ t = n + c.M := by
  rw [(product_origin_closed c input t).1]
  exact origin_clock_iff c.M t n

theorem imag_origin_iff (c : Config) (input : Nat → Input c) (t n : Nat) :
    (runCircuit c input t).imagOrigin = some n ↔ t = n + c.M := by
  rw [(product_origin_closed c input t).2]
  exact origin_clock_iff c.M t n

/-- Every data event, including arbitrary upstream metadata, is delivered at
its unique clock after the BRAM delay. No input service predicate is needed. -/
theorem data_delivery (c : Config) (input : Nat → Input c) (n : Nat) :
    (runCircuit c input (n + c.D)).dout = (input n).din ∧
    (runCircuit c input (n + c.D)).dataOrigin = some n := by
  rw [data_output_closed, data_origin_closed]
  simp

/-- Both signed products are delivered together after the multiplier latency,
with the exact independent packed arithmetic specification. -/
theorem product_delivery (c : Config) (input : Nat → Input c) (n : Nat) :
    (runCircuit c input (n + c.M)).tapsOut = ⟨arithmeticSpec c (input n), false, 0⟩ ∧
    (runCircuit c input (n + c.M)).realOrigin = some n ∧
    (runCircuit c input (n + c.M)).imagOrigin = some n := by
  refine ⟨?_, ?_, ?_⟩
  · rw [product_output_closed]
    simp
  · simpa using (product_origin_closed c input (n + c.M)).1
  · simpa using (product_origin_closed c input (n + c.M)).2

theorem coefficient_delivery (c : Config) (input : Nat → Input c) (n : Nat) :
    (runCircuit c input n).coeffOut =
      ⟨(input n).coeffs.bits.extractLsb' c.C (c.K - c.C), false, 0⟩ ∧
    (runCircuit c input n).coeffOrigin = n := coefficient_output_closed c input n

theorem data_progress (c : Config) (input : Nat → Input c) (n : Nat) :
    ∃ t, n < t ∧ (runCircuit c input t).dataOrigin = some n ∧
      (runCircuit c input t).dout = (input n).din := by
  have hd := c.D_pos
  exact ⟨n + c.D, by omega, (data_delivery c input n).2, (data_delivery c input n).1⟩

theorem product_progress (c : Config) (input : Nat → Input c) (n : Nat) :
    ∃ t, n ≤ t ∧ (runCircuit c input t).realOrigin = some n ∧
      (runCircuit c input t).imagOrigin = some n ∧
      (runCircuit c input t).tapsOut = ⟨arithmeticSpec c (input n), false, 0⟩ := by
  have hd := product_delivery c input n
  exact ⟨n + c.M, by omega, hd.2.1, hd.2.2, hd.1⟩

theorem data_no_duplication (c : Config) (input : Nat → Input c) (a b n : Nat)
    (ha : (runCircuit c input a).dataOrigin = some n)
    (hb : (runCircuit c input b).dataOrigin = some n) : a = b := by
  rw [data_origin_iff] at ha hb
  omega

theorem product_no_duplication (c : Config) (input : Nat → Input c) (a b n : Nat)
    (ha : (runCircuit c input a).realOrigin = some n)
    (hb : (runCircuit c input b).realOrigin = some n) : a = b := by
  rw [real_origin_iff] at ha hb
  omega

theorem data_no_reordering (c : Config) (input : Nat → Input c) (a b m n : Nat)
    (ha : (runCircuit c input a).dataOrigin = some m)
    (hb : (runCircuit c input b).dataOrigin = some n) (hab : a < b) : m < n := by
  rw [data_origin_iff] at ha hb
  omega

theorem product_no_reordering (c : Config) (input : Nat → Input c) (a b m n : Nat)
    (ha : (runCircuit c input a).realOrigin = some m)
    (hb : (runCircuit c input b).realOrigin = some n) (hab : a < b) : m < n := by
  rw [real_origin_iff] at ha hb
  omega

/-- Identical payloads still carry distinct input identities; a value-only test
could not establish this claim. -/
theorem equal_data_payloads_distinct_origins (c : Config) (input : Nat → Input c)
    (a b : Nat) (hab : a < b) (he : (input a).din = (input b).din) :
    (runCircuit c input (a + c.D)).dout = (runCircuit c input (b + c.D)).dout ∧
    (runCircuit c input (a + c.D)).dataOrigin ≠
      (runCircuit c input (b + c.D)).dataOrigin := by
  have ha := data_delivery c input a
  have hb := data_delivery c input b
  constructor
  · rw [ha.1, hb.1]
    exact he
  · rw [ha.2, hb.2]
    intro h
    have heq := Option.some.inj h
    omega

theorem equal_products_distinct_origins (c : Config) (input : Nat → Input c)
    (a b : Nat) (hab : a < b)
    (he : arithmeticSpec c (input a) = arithmeticSpec c (input b)) :
    (runCircuit c input (a + c.M)).tapsOut = (runCircuit c input (b + c.M)).tapsOut ∧
    (runCircuit c input (a + c.M)).realOrigin ≠
      (runCircuit c input (b + c.M)).realOrigin := by
  have ha := product_delivery c input a
  have hb := product_delivery c input b
  constructor
  · rw [ha.1, hb.1, he]
  · rw [ha.2.1, hb.2.1]
    intro h
    have heq := Option.some.inj h
    omega

theorem product_components_aligned (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).realOrigin = (runCircuit c input t).imagOrigin := by
  rw [(product_origin_closed c input t).1, (product_origin_closed c input t).2]

theorem independent_port_ages (c : Config) (input : Nat → Input c) (t : Nat)
    (hd : c.D ≤ t) (hm : c.M ≤ t) :
    (runCircuit c input t).dataOrigin = some (t - c.D) ∧
    (runCircuit c input t).realOrigin = some (t - c.M) ∧
    (runCircuit c input t).imagOrigin = some (t - c.M) ∧
    (runCircuit c input t).coeffOrigin = t := by
  simp only [data_origin_closed, (product_origin_closed c input t).1,
    (product_origin_closed c input t).2, (coefficient_output_closed c input t).2,
    hd, hm, ↓reduceIte, and_self]

theorem distinct_data_product_timing (c : Config) (input : Nat → Input c) (t : Nat)
    (hd : c.D ≤ t) (hm : c.M ≤ t) (hne : c.D ≠ c.M) :
    (runCircuit c input t).dataOrigin ≠ (runCircuit c input t).realOrigin := by
  rw [data_origin_closed, (product_origin_closed c input t).1]
  simp only [hd, hm, ↓reduceIte, ne_eq, Option.some.injEq]
  omega

theorem data_tail_timing_distinct (c : Config) (input : Nat → Input c) (t : Nat)
    (hd : c.D ≤ t) :
    (runCircuit c input t).dataOrigin ≠ some (runCircuit c input t).coeffOrigin := by
  have hp := c.D_pos
  rw [data_origin_closed, (coefficient_output_closed c input t).2]
  simp only [hd, ↓reduceIte, ne_eq, Option.some.injEq]
  omega

theorem product_tail_timing_distinct (c : Config) (input : Nat → Input c) (t : Nat)
    (hm : c.M ≤ t) (hp : 0 < c.M) :
    (runCircuit c input t).realOrigin ≠ some (runCircuit c input t).coeffOrigin := by
  rw [(product_origin_closed c input t).1, (coefficient_output_closed c input t).2]
  simp only [hm, ↓reduceIte, ne_eq, Option.some.injEq]
  omega

theorem data_startup (c : Config) (input : Nat → Input c) (t : Nat) (ht : t < c.D) :
    (runCircuit c input t).dout = zeroWord c.N ∧
    (runCircuit c input t).dataOrigin = none ∧
    (runCircuit c input t).syncOut = false := by
  rw [data_output_closed, data_origin_closed, sync_output_closed]
  simp [Nat.not_le.mpr ht, syncOutput_startup c.D (fun n => (input n).sync) t ht]

theorem product_startup (c : Config) (input : Nat → Input c) (t : Nat) (ht : t < c.M) :
    (runCircuit c input t).tapsOut = zeroWord ((c.B + c.C) + (c.B + c.C)) ∧
    (runCircuit c input t).realOrigin = none ∧
    (runCircuit c input t).imagOrigin = none := by
  rw [product_output_closed, (product_origin_closed c input t).1,
    (product_origin_closed c input t).2]
  simp [Nat.not_le.mpr ht, zeroWord]

theorem zero_multiplier_latency (c : Config) (input : Nat → Input c) (t : Nat)
    (hm : c.M = 0) :
    (runCircuit c input t).tapsOut = ⟨arithmeticSpec c (input t), false, 0⟩ ∧
    (runCircuit c input t).realOrigin = some t ∧
    (runCircuit c input t).imagOrigin = some t := by
  simpa [hm] using product_delivery c input t

theorem data_drain (c : Config) (input : Nat → Input c) (idle : Word c.N)
    (cutoff t : Nat) (hinput : ∀ n, cutoff ≤ n → (input n).din = idle)
    (ht : cutoff + c.D ≤ t) :
    (runCircuit c input t).dout = idle ∧
    (runCircuit c input t).dataOrigin = some (t - c.D) := by
  rw [data_output_closed, data_origin_closed]
  have hd : c.D ≤ t := by omega
  simp only [hd, ↓reduceIte]
  exact ⟨hinput (t - c.D) (by omega), trivial⟩

theorem product_drain (c : Config) (input : Nat → Input c)
    (idle : BitVec ((c.B + c.C) + (c.B + c.C))) (cutoff t : Nat)
    (hinput : ∀ n, cutoff ≤ n → arithmeticSpec c (input n) = idle)
    (ht : cutoff + c.M ≤ t) :
    (runCircuit c input t).tapsOut = ⟨idle, false, 0⟩ ∧
    (runCircuit c input t).realOrigin = some (t - c.M) ∧
    (runCircuit c input t).imagOrigin = some (t - c.M) := by
  rw [product_output_closed, (product_origin_closed c input t).1,
    (product_origin_closed c input t).2]
  have hm : c.M ≤ t := by omega
  simp only [hm, ↓reduceIte, hinput (t - c.M) (by omega), and_self]

theorem arithmetic_input_ext (c : Config) (a b : Input c)
    (hd : a.din = b.din) (hc : a.coeffs = b.coeffs) :
    arithmeticSpec c a = arithmeticSpec c b := by
  simp only [arithmeticSpec, realInteger, imagInteger, hd, hc]

/-- The source has no enable/reset/backpressure port. Arbitrarily changing its
sync history does not stall, clear, drop or gate any of the three payload paths. -/
theorem sync_inputs_do_not_gate_payloads (c : Config) (a b : Nat → Input c)
    (hd : ∀ n, (a n).din = (b n).din)
    (hc : ∀ n, (a n).coeffs = (b n).coeffs) (t : Nat) :
    (runCircuit c a t).dout = (runCircuit c b t).dout ∧
    (runCircuit c a t).tapsOut = (runCircuit c b t).tapsOut ∧
    (runCircuit c a t).coeffOut = (runCircuit c b t).coeffOut ∧
    (runCircuit c a t).dataOrigin = (runCircuit c b t).dataOrigin ∧
    (runCircuit c a t).realOrigin = (runCircuit c b t).realOrigin ∧
    (runCircuit c a t).imagOrigin = (runCircuit c b t).imagOrigin := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [data_output_closed, data_output_closed, hd (t - c.D)]
  · rw [product_output_closed, product_output_closed,
      arithmetic_input_ext c (a (t - c.M)) (b (t - c.M)) (hd _) (hc _)]
  · rw [(coefficient_output_closed c a t).1, (coefficient_output_closed c b t).1, hc t]
  · rw [data_origin_closed, data_origin_closed]
  · rw [(product_origin_closed c a t).1, (product_origin_closed c b t).1]
  · rw [(product_origin_closed c a t).2, (product_origin_closed c b t).2]

theorem circuit_sync_delivery (c : Config) (input : Nat → Input c) (n : Nat)
    (hs : (input n).sync = true)
    (hq : ∀ k, n < k → k < n + c.D → (input k).sync = false) :
    (runCircuit c input (n + c.D)).syncOut = true := by
  rw [sync_output_closed]
  exact syncOutput_quiet_delivery c.D (fun k => (input k).sync) n c.D_pos hs hq

theorem circuit_sync_retrigger (c : Config) (input : Nat → Input c) (n k : Nat)
    (hnk : n < k) (hkd : k < n + c.D) (hs : (input k).sync = true) :
    (runCircuit c input (n + c.D)).syncOut = false := by
  rw [sync_output_closed]
  exact syncOutput_retrigger_suppresses c.D (fun k => (input k).sync) n k hnk hkd hs

theorem circuit_sync_due_reload (c : Config) (input : Nat → Input c) (t : Nat)
    (hcounter : (stateAfter c input t).countdown = 1) (hs : (input t).sync = true) :
    (runCircuit c input t).syncOut = true ∧
    (stateAfter c input (t + 1)).countdown = c.D := by
  rw [sync_output_closed]
  exact syncOutput_due_reload c.D (fun n => (input n).sync) t c.D_pos hcounter hs

theorem circuit_sync_continual_retrigger (c : Config) (input : Nat → Input c)
    (hs : ∀ n, (input n).sync = true) (t : Nat) :
    (runCircuit c input t).syncOut = false := by
  rw [sync_output_closed]
  have he : (fun n => (input n).sync) = (fun _ => true) := funext hs
  rw [he]
  exact syncOutput_continuous_retrigger c.D t (by have h := c.D_ge_two; omega)

private theorem output_ext {c : Config} {a b : Output c}
    (hd : a.dout = b.dout) (hs : a.syncOut = b.syncOut)
    (hc : a.coeffOut = b.coeffOut) (ht : a.tapsOut = b.tapsOut)
    (hdo : a.dataOrigin = b.dataOrigin) (hro : a.realOrigin = b.realOrigin)
    (hio : a.imagOrigin = b.imagOrigin) (hco : a.coeffOrigin = b.coeffOrigin) : a = b := by
  cases a
  cases b
  simp_all

/-- Equal input prefixes give equal complete outputs, so the infinite-stream
contract consistently applies to arbitrary finite executions. -/
theorem run_causal (c : Config) (a b : Nat → Input c) (t : Nat)
    (h : ∀ k, k ≤ t → a k = b k) : runCircuit c a t = runCircuit c b t := by
  apply output_ext
  · rw [data_output_closed, data_output_closed, h (t - c.D) (by omega)]
  · rw [sync_output_closed, sync_output_closed]
    apply syncOutput_causal
    intro k hk
    rw [h k hk]
  · rw [(coefficient_output_closed c a t).1, (coefficient_output_closed c b t).1,
      h t (by omega)]
  · rw [product_output_closed, product_output_closed, h (t - c.M) (by omega)]
  · rw [data_origin_closed, data_origin_closed]
  · rw [(product_origin_closed c a t).1, (product_origin_closed c b t).1]
  · rw [(product_origin_closed c a t).2, (product_origin_closed c b t).2]
  · rw [(coefficient_output_closed c a t).2, (coefficient_output_closed c b t).2]

theorem run_prefix_agrees (c : Config) (a b : Nat → Input c) (clocks : Nat)
    (h : ∀ k, k < clocks → a k = b k) :
    ∀ t, t < clocks → runCircuit c a t = runCircuit c b t := by
  intro t ht
  exact run_causal c a b t (fun k hk => h k (by omega))

theorem extract_allOnes (width offset len : Nat) (h : offset + len ≤ width) :
    (BitVec.allOnes width).extractLsb' offset len = BitVec.allOnes len := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  have hs : offset + i < width := by omega
  simp [hi, hs]

/-- A useful input for every supported width configuration, including overlapping
data slices and one-bit signed components. Sync is entirely arbitrary. -/
def productiveInput (c : Config) (sync : Nat → Bool) (t : Nat) : Input c :=
  ⟨⟨BitVec.allOnes c.N, false, 0⟩, sync t,
   ⟨BitVec.allOnes c.K, false, 0⟩⟩

theorem productive_fields (c : Config) :
    realSlice c (BitVec.allOnes c.N) = BitVec.allOnes c.B ∧
    imagSlice c (BitVec.allOnes c.N) = BitVec.allOnes c.B ∧
    coefficient c (BitVec.allOnes c.K) = BitVec.allOnes c.C := by
  have hb := c.B_le_N
  have hc := c.C_lt_K
  exact ⟨extract_allOnes c.N (c.N - c.B) c.B (by omega),
    extract_allOnes c.N 0 c.B (by omega), extract_allOnes c.K 0 c.C (by omega)⟩

/-- Both signed input components and the signed coefficient are -1, including
one-bit words. Their exact full-precision products are therefore +1. -/
theorem productive_signed_products (c : Config) (sync : Nat → Bool) (t : Nat) :
    realInteger c (productiveInput c sync t) = 1 ∧
    imagInteger c (productiveInput c sync t) = 1 := by
  have hf := productive_fields c
  constructor
  · change signedField c.B (c.N - c.B) (BitVec.allOnes c.N) *
      signedField c.C 0 (BitVec.allOnes c.K) = 1
    rw [← realSlice_integer, ← coefficient_integer, hf.1, hf.2.2]
    simp [BitVec.toInt_allOnes, c.B_pos, c.C_pos]
  · change signedField c.B 0 (BitVec.allOnes c.N) *
      signedField c.C 0 (BitVec.allOnes c.K) = 1
    rw [← imagSlice_integer, ← coefficient_integer, hf.2.1, hf.2.2]
    simp [BitVec.toInt_allOnes, c.B_pos, c.C_pos]

/-- A nonzero numerical and event-progress witness for every supported family
member and every sync history, quantified over unbounded operation. -/
theorem productive_family (c : Config) (sync : Nat → Bool) (n : Nat) :
    (runCircuit c (productiveInput c sync) (n + c.D)).dout.bits = BitVec.allOnes c.N ∧
    (runCircuit c (productiveInput c sync) (n + c.D)).dataOrigin = some n ∧
    (((runCircuit c (productiveInput c sync) (n + c.M)).tapsOut.bits).extractLsb'
      (c.B + c.C) (c.B + c.C)).toInt = 1 ∧
    (((runCircuit c (productiveInput c sync) (n + c.M)).tapsOut.bits).extractLsb'
      0 (c.B + c.C)).toInt = 1 ∧
    (runCircuit c (productiveInput c sync) (n + c.M)).realOrigin = some n ∧
    (runCircuit c (productiveInput c sync) (n + c.M)).imagOrigin = some n := by
  have hd := data_delivery c (productiveInput c sync) n
  have hp := product_delivery c (productiveInput c sync) n
  have hn := productive_signed_products c sync n
  have hmath := packed_numerical_contract c (productiveInput c sync n)
  rw [datapath_contract] at hmath
  refine ⟨?_, hd.2, ?_, ?_, hp.2.1, hp.2.2⟩
  · rw [hd.1]
    rfl
  · rw [hp.1]
    exact hmath.1.trans hn.1
  · rw [hp.1]
    exact hmath.2.trans hn.2

def signedWitnessInput (t : Nat) : Input defaultConfig :=
  ⟨⟨BitVec.ofNat 16 65277, false, -4⟩, t == 0,
   ⟨BitVec.ofNat 32 305419779, true, 99⟩⟩

theorem default_signed_product_witness :
    realInteger defaultConfig (signedWitnessInput 0) = -6 ∧
    imagInteger defaultConfig (signedWitnessInput 0) = -9 ∧
    ((runCircuit defaultConfig signedWitnessInput 1).tapsOut.bits.extractLsb' 16 16).toInt = -6 ∧
    ((runCircuit defaultConfig signedWitnessInput 1).tapsOut.bits.extractLsb' 0 16).toInt = -9 ∧
    (runCircuit defaultConfig signedWitnessInput 0).coeffOut.bits.toNat = 1193046 := by decide

theorem default_three_latency_witness :
    (runCircuit defaultConfig signedWitnessInput 1).dataOrigin = none ∧
    (runCircuit defaultConfig signedWitnessInput 1).realOrigin = some 0 ∧
    (runCircuit defaultConfig signedWitnessInput 1).imagOrigin = some 0 ∧
    (runCircuit defaultConfig signedWitnessInput 1).coeffOrigin = 1 ∧
    (runCircuit defaultConfig signedWitnessInput 1).syncOut = false := by decide

/-- A sync marking data event 0 is not a valid marker for product event 0 at
the same output clock: the pinned default latencies are 16 and 1. -/
theorem default_sync_product_nonalignment_witness :
    (runCircuit defaultConfig signedWitnessInput 16).syncOut = true ∧
    (runCircuit defaultConfig signedWitnessInput 16).dataOrigin = some 0 ∧
    (runCircuit defaultConfig signedWitnessInput 16).realOrigin = some 15 ∧
    (runCircuit defaultConfig signedWitnessInput 16).imagOrigin = some 15 ∧
    (runCircuit defaultConfig signedWitnessInput 16).coeffOrigin = 16 := by decide

def retriggerWitnessInput (t : Nat) : Input defaultConfig :=
  { signedWitnessInput t with sync := t == 0 || t == 8 }

theorem default_retrigger_witness :
    (runCircuit defaultConfig retriggerWitnessInput 16).syncOut = false ∧
    (runCircuit defaultConfig retriggerWitnessInput 24).syncOut = true ∧
    (runCircuit defaultConfig retriggerWitnessInput 16).dataOrigin = some 0 ∧
    (runCircuit defaultConfig retriggerWitnessInput 16).realOrigin = some 15 := by decide

theorem default_equal_payload_identity_witness :
    (runCircuit defaultConfig signedWitnessInput 16).dout =
      (runCircuit defaultConfig signedWitnessInput 17).dout ∧
    (runCircuit defaultConfig signedWitnessInput 16).dataOrigin = some 0 ∧
    (runCircuit defaultConfig signedWitnessInput 17).dataOrigin = some 1 := by decide

end Casper.FirstTap

namespace Casper.FirstTap.Mask

/- Handles stand for exact numeric identities in their native order. -/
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
      exact ⟨hx,ih⟩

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
    directHandles "p" "ram" [⟨"p","ram",7⟩,⟨"other","ram",1⟩,⟨"p","ram",3⟩,
      ⟨"p","ram",7⟩,⟨"p","counter",2⟩] = [3,7] := by
  simp [directHandles, uniqueHandles]

def bramDefaults : List Arg :=
  [.pair "DelayLen" (num 0), .pair "bram_latency" (num 2),
   .pair "use_dsp48" (text "off"), .pair "async" (text "off"), .pair "block_version" (num 5)]

def childArgs (d l : Value) : List Arg :=
  [.pair "DelayLen" d, .pair "bram_latency" l,
   .pair "use_dsp48" (text "off"), .pair "async" (text "off")]

def readDelay (args : List Arg) :=
  let all := Arg.defaults bramDefaults :: args
  (getVar "DelayLen" all, getVar "bram_latency" all, getVar "use_dsp48" all, getVar "async" all)

theorem child_callback (d l : Value) :
    childArgs d l = [.pair "DelayLen" d, .pair "bram_latency" l,
      .pair "use_dsp48" (text "off"), .pair "async" (text "off")] ∧
    readDelay (childArgs d l) = (d,l,text "off",text "off") := by
  refine ⟨rfl, ?_⟩
  simp [readDelay, childArgs, getVar, pairs, List.lookup_cons]

theorem child_defaults :
    bramDefaults = [.pair "DelayLen" (num 0), .pair "bram_latency" (num 2),
      .pair "use_dsp48" (text "off"), .pair "async" (text "off"), .pair "block_version" (num 5)] ∧
    readDelay [] = (num 0,num 2,text "off",text "off") := by
  refine ⟨rfl, ?_⟩
  simp [readDelay, getVar, pairs, fallback, bramDefaults, List.lookup_cons]

def valueClass : Value → String
  | .cell .. => "cell"
  | .array c .. => className c

def timing (depth latency : Value) (d l : Nat) : Value :=
  if d = 0 then num 0 else row [
    .array .double [1,2] false [integer d, integer l],
    text (valueClass depth), text (valueClass latency)]

def childState (args : List Arg) (t : Value) : List Arg :=
  [.defaults bramDefaults, .pair "tap_child" (flag true)] ++ args ++ [.pair "exact_bram_timing" t]

def bramHit (host : Host) (args : List Arg) (t : Value) : Bool :=
  let key := flatArgs (childState args t)
  sameState host.cache (host.hash key) key &&
    (host.cache.parameters.lookup "exact_bram_timing").any (fun old => isequal old t)

theorem timing_key (depth latency : Value) (d l : Nat) (hd : d ≠ 0) :
    childState (childArgs depth latency) (timing depth latency d l) =
      [.defaults bramDefaults, .pair "tap_child" (flag true), .pair "DelayLen" depth,
       .pair "bram_latency" latency, .pair "use_dsp48" (text "off"), .pair "async" (text "off"),
       .pair "exact_bram_timing" (row [.array .double [1,2] false [integer d,integer l],
         text (valueClass depth), text (valueClass latency)])] ∧
    timing depth latency 0 l = num 0 := by
  rw [timing, ite_eq_right hd]
  exact ⟨rfl,rfl⟩

theorem exact_timing_gate (host : Host) (args : List Arg) (t : Value) :
    let key := flatArgs (childState args t)
    bramHit host args t = true ↔
      sameState host.cache (host.hash key) key = true ∧
      ∃ old, host.cache.parameters.lookup "exact_bram_timing" = some old ∧ isequal old t = true := by
  unfold bramHit
  cases h : host.cache.parameters.lookup "exact_bram_timing" <;> simp

inductive InputLine where
  | missing | dangling | driven (source : String)
  deriving DecidableEq, Repr

def restore (source : String) : InputLine → List String × InputLine
  | .missing => (["add"], .driven source)
  | .dangling => (["delete","add"], .driven source)
  | .driven s => ([], .driven s)

theorem restore_cases (src existing : String) :
    restore src .missing = (["add"],.driven src) ∧
    restore src .dangling = (["delete","add"],.driven src) ∧
    restore src (.driven existing) = ([],.driven existing) := ⟨rfl,rfl,rfl⟩

/-- Outcomes of checking the live Simulink drawing, after any journal recovery.
A resize includes migration of a legacy terminal or RAM latency expression. -/
inductive Probe where
  | matches | resize | redraw | stillPending | failed (message : String)

structure Child where
  host : Host
  active : Bool
  pending : Bool
  probe : Nat → Nat → Probe
  live : Network
  din : InputLine
  dout : InputLine

inductive Action where
  | reuse | resize | rebuild | bypass
  deriving DecidableEq, Repr

inductive Result where
  | hostError (message : String)
  | reentrant
  | invalid (reason : Diagnostic)
  | cached (unchanged : Network)
  | saved (action : Action) (graph : Network) (input output : List String × InputLine) (cache : Cache)

def commitDraw (child : Child) (state : List Arg) (action : Action) (graph : Network) :=
  Result.saved action graph (restore "din/1" child.din) (restore "delay_bram/1" child.dout)
    (saveState child.host.library (child.host.hash (flatArgs state)) (flatArgs state) state)

def inspectDraw (child : Child) (state : List Arg) (d l : Nat) : Result :=
  match child.probe d l with
  | .failed msg => .hostError msg
  | .stillPending => .hostError "casper:bramGeometryRecovery"
  | outcome =>
    if d = 0 then commitDraw child state .bypass bypassNetwork
    else match outcome with
    | .matches => commitDraw child state .reuse child.live
    | .resize => commitDraw child state .resize (bramNetwork d)
    | _ => commitDraw child state .rebuild (bramNetwork d)

def afterValidation (child : Child) (args : List Arg) (t : Value) (d l : Nat) : Result :=
  let state := childState args t
  match preflight child.host.evaluation state with
  | some err => .hostError err
  | none =>
    if bramHit child.host args t && !child.pending then .cached child.live
    else inspectDraw child state d l

/-- The synchronous off/off reference with Name=delay_bram, parent block
MaskType=first_tap. Re-entry is suppressed before any evaluation. -/
def childInit (child : Child) (depth latency : Value) : Result :=
  if !child.host.maskOK then .hostError "casper:MaskTypeMismatch"
  else if child.active then .reentrant
  else
    let args := childArgs depth latency
    let (x,y,_,_) := readDelay args
    match validateDelay x y with
    | .reject err => .invalid err
    | .bypass => afterValidation child args (num 0) 0 0
    | .draw d l => afterValidation child args (timing x y d l) d l

theorem validation_before_cache (c : Child) (x y : Value) (e : Diagnostic)
    (ok : c.host.maskOK = true) (idle : c.active = false)
    (bad : validateDelay x y = .reject e) :
    childInit c x y = .invalid e := by
  simp only [childInit, ok, idle, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    (child_callback x y).2, bad]

theorem geometry_before_cache (c : Child) (d l : Nat) (ok : c.host.maskOK = true)
    (idle : c.active = false) (hd : 0 < d) (bd : d ≤ 2^53)
    (hl : 0 < l) (bl : l ≤ 2^53) (short : d ≤ l + 1) :
    childInit c (num d) (num l) = .invalid (.geometry
      ("delay_bram_init: delay value (" ++ toString d ++ ") must exceed BRAM latency (" ++
        toString l ++ ") by at least two clocks.")) := by
  apply validation_before_cache _ _ _ _ ok idle
  simp [validation_partition, Nat.ne_of_gt hd, Nat.ne_of_gt hl, Nat.not_lt.mpr bd,
    Nat.not_lt.mpr bl, short]

theorem child_guard (c : Child) (x y : Value) :
    childInit { c with host := {c.host with maskOK := false} } x y =
      .hostError "casper:MaskTypeMismatch" ∧
    childInit { c with active := true, host := {c.host with maskOK := true} } x y =
      .reentrant := ⟨rfl,rfl⟩

theorem zero_path (c : Child) (l : Value) (ok : c.host.maskOK = true) (idle : c.active = false) :
    childInit c (num 0) l = afterValidation c (childArgs (num 0) l) (num 0) 0 0 := by
  simp only [childInit, ok, idle, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    (child_callback _ _).2, zero_skips_latency]

theorem child_path (c : Child) (p : Config) (ok : c.host.maskOK = true) (idle : c.active = false) :
    let args := childArgs (num p.D) (num p.L)
    let t := timing (num p.D) (num p.L) p.D p.L
    childInit c (num p.D) (num p.L) = afterValidation c args t p.D p.L := by
  simp only [childInit, ok, idle, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    (child_callback _ _).2, validated_config]

theorem cache_gate (c : Child) (args : List Arg) (t : Value) (d l : Nat)
    (ok : preflight c.host.evaluation (childState args t) = none) :
    afterValidation c args t d l =
      if bramHit c.host args t = true ∧ c.pending = false then .cached c.live
      else inspectDraw c (childState args t) d l := by simp [afterValidation, ok]

theorem probe_paths (c : Child) (s : List Arg) (d l : Nat) (hd : d ≠ 0) :
    (c.probe d l = .matches → inspectDraw c s d l = commitDraw c s .reuse c.live) ∧
    (c.probe d l = .resize → inspectDraw c s d l = commitDraw c s .resize (bramNetwork d)) ∧
    (c.probe d l = .redraw → inspectDraw c s d l = commitDraw c s .rebuild (bramNetwork d)) ∧
    (c.probe 0 0 = .redraw → inspectDraw c s 0 0 = commitDraw c s .bypass bypassNetwork) ∧
    (c.probe d l = .stillPending → inspectDraw c s d l = .hostError "casper:bramGeometryRecovery") := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro h <;> simp only [inspectDraw, h, hd, ↓reduceIte]

theorem saved_drawing (c : Child) (args : List Arg) (a : Action) (g : Network) :
    commitDraw c args a g = .saved a g (restore "din/1" c.din) (restore "delay_bram/1" c.dout)
      (saveState c.host.library (c.host.hash (flatArgs args)) (flatArgs args) args) := rfl

def callbacks (p : Host) (c : Child) (config : Config) (fw : Value) :=
  (parentInit p (parentArgs config.raw fw), childInit c (num config.D) (num config.L))

theorem independent_callbacks (p : Host) (c : Child) (config : Config) (fw : Value) :
    (callbacks p c config fw).1 = parentInit p (parentArgs config.raw fw) ∧
    (callbacks p c config fw).2 = childInit c (num config.D) (num config.L) := ⟨rfl,rfl⟩

end Casper.FirstTap.Mask

namespace Casper.FirstTap.Mask

theorem child_preflight (c : Child) (args : List Arg) (t : Value) (d l : Nat) (msg : String)
    (err : preflight c.host.evaluation (childState args t) = some msg) :
    afterValidation c args t d l = .hostError msg := by simp [afterValidation, err]

/-- Independent of every host cache field, including rollback status. -/
theorem typed_child_partition (c : Child) (x y : Value)
    (ok : c.host.maskOK = true) (idle : c.active = false) :
    childInit c x y =
      match validateDelay x y with
      | .reject e => .invalid e
      | .bypass => afterValidation c (childArgs x y) (num 0) 0 0
      | .draw d l => afterValidation c (childArgs x y) (timing x y d l) d l := by
  simp only [childInit, ok, idle, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    (child_callback x y).2]

theorem no_stale_hit (c : Child) (args : List Arg) (t : Value) (d l : Nat)
    (ok : preflight c.host.evaluation (childState args t) = none)
    (h : c.pending = true ∨ c.host.cache.version = none ∨ c.host.cache.state = none ∨
      c.host.cache.parameters.lookup "exact_bram_timing" = none) :
    afterValidation c args t d l = inspectDraw c (childState args t) d l := by
  rw [cache_gate _ _ _ _ _ ok]
  rcases h with h|h|h|h <;> simp [h, bramHit, sameState]

theorem fresh_graph (c : Child) (p : Config)
    (ok : c.host.maskOK = true) (idle : c.active = false)
    (old : c.host.cache.version = none)
    (checked : preflight c.host.evaluation
      (childState (childArgs (num p.D) (num p.L)) (timing (num p.D) (num p.L) p.D p.L)) = none)
    (fresh : c.probe p.D p.L = .redraw) :
    let args := childArgs (num p.D) (num p.L)
    let s := childState args (timing (num p.D) (num p.L) p.D p.L)
    childInit c (num p.D) (num p.L) =
      .saved .rebuild (generatedGraph p).ram (restore "din/1" c.din) (restore "delay_bram/1" c.dout)
        (saveState c.host.library (c.host.hash (flatArgs s)) (flatArgs s) s) := by
  rw [child_path c p ok idle, no_stale_hit _ _ _ _ _ checked (.inr (.inl old)),
    (probe_paths c _ _ _ p.no_zero_delay).2.2.1 fresh]
  rfl

theorem first_tap_contract (c : Config) (i : Nat → Input c) (t : Nat) :
    validateDelay (num c.D) (num c.L) = .draw c.D c.L ∧
    (generatedGraph c).ram = bramNetwork c.D ∧
    (generatedGraph c).counterTerminal + 1 + c.L = c.D ∧
    PublicContract c i t (runCircuit c i t) := by
  have h := c.delay_gt_latency
  refine ⟨validated_config c, rfl, ?_, complete_contract c i t⟩
  change c.D - c.L - 1 + 1 + c.L = c.D
  omega

end Casper.FirstTap.Mask

namespace Casper.FirstTap.Mask

/-- Once validateattributes has extracted integral magnitudes, the decision
depends only on those magnitudes. The timing key retains class. -/
theorem typed_geometry (x y : Value) (d l : Nat)
    (depth : checkScalar x = .ok d) (latency : checkScalar y = .ok l) :
    validateDelay x y =
      if 2^53 < d then .reject (.invalid "delay_bram_init" "DelayLen" .flintmax)
      else if d = 0 then .bypass
      else if l = 0 then .reject (.invalid "delay_bram_init" "bram_latency" .positive)
      else if 2^53 < l then .reject (.invalid "delay_bram_init" "bram_latency" .flintmax)
      else if d ≤ l + 1 then .reject (.geometry
        ("delay_bram_init: delay value (" ++ toString d ++ ") must exceed BRAM latency (" ++
          toString l ++ ") by at least two clocks."))
      else .draw d l := by
  rw [← validation_partition]
  simp only [validateDelay, depth, latency, scalar_nat]

theorem depth_dominates (x y : Value) (d : Nat) (depth : checkScalar x = .ok d) :
    (d = 0 → validateDelay x y = .bypass) ∧
    (2^53 < d → validateDelay x y = .reject (.invalid "delay_bram_init" "DelayLen" .flintmax)) := by
  constructor
  · intro hz
    subst d
    rw [validateDelay, depth]
    rfl
  · intro h
    simp [validateDelay, depth, h]

theorem address_count_contract (d l : Nat) :
    addressCount d l = if 0 < l ∧ l + 2 ≤ d then d - l else 0 := by
  unfold addressCount
  split <;> split <;> first | rfl | omega

theorem positive_ring_iff (d l : Nat) :
    validateDelay (num d) (num l) = .draw d l ↔ d ≤ 2^53 ∧ 0 < l ∧ l + 2 ≤ d := by
  rw [validation_partition]
  repeat' first | split | (constructor <;> intro h <;> first | contradiction | rfl | omega)

/-- The signed adapter agrees for integral exponents at least zero. Nonpositive latencies map to zero.
Larger exponents and a too-short address ring cannot be silently truncated. -/
theorem rejection_iff_validation (r : RawConfig)
    (he : 0 ≤ r.pfbSize - r.nInputs) :
    let d : Nat := 2 ^ (r.pfbSize - r.nInputs).toNat
    let l := r.bramLatency.toNat
    sourceReject r ↔ validateDelay (num d) (num l) ≠ .draw d l := by
  dsimp only
  rw [sourceReject_integral_iff r he, ne_eq, positive_ring_iff]
  have cap : (2 : Nat) ^ (r.pfbSize - r.nInputs).toNat ≤ 2^53 ↔
      (r.pfbSize - r.nInputs).toNat ≤ 53 := Nat.pow_le_pow_iff_right (by decide)
  rw [cap]
  omega

theorem cache_hit_retains (c : Child) (p : Config) (ok : c.host.maskOK = true)
    (idle : c.active = false) (clear : c.pending = false)
    (checked : preflight c.host.evaluation
      (childState (childArgs (num p.D) (num p.L)) (timing (num p.D) (num p.L) p.D p.L)) = none)
    (hit : bramHit c.host (childArgs (num p.D) (num p.L))
      (timing (num p.D) (num p.L) p.D p.L) = true) :
    childInit c (num p.D) (num p.L) = .cached c.live := by
  rw [child_path c p ok idle, cache_gate _ _ _ _ _ checked]
  simp [hit, clear]

theorem raw_cell_precedence (n : String) (k : Value) (xs rest : List Value)
    (hk : sameValues k (text n) = false) (hd : sameValues k (text "defaults") = true)
    (dims nested : List Nat) :
    rawDefaults n (.cell dims (k :: .cell nested xs :: rest)) =
      (scanCells n rest).1.getD (rawDefaults n (.cell nested xs)) := by
  simp [rawDefaults, scanCells, hk, hd]

theorem raw_cell_first_match (n : String) (k v : Value) (rest : List Value)
    (hk : sameValues k (text n) = true) (dims : List Nat) :
    rawDefaults n (.cell dims (k :: v :: rest)) = v := by
  cases v <;> simp [rawDefaults, scanCells, hk]

theorem typed_class_collision (v : Option Value) (h : Nat) (a b : Class)
    (diff : a ≠ b) (i : Int) (tail : List Value) :
    sameState ⟨v, some h, some (row [row (scalar a i :: tail)]), []⟩ h
      (row [row (scalar b i :: tail)]) = false := by
  simp [sameState, nested_class_miss a b diff]

theorem cell_not_numeric (s : List Nat) (xs : List Value) (y : Value) :
    validateDelay (.cell s xs) y = .reject (.invalid "delay_bram_init" "DelayLen" .numeric) := rfl

end Casper.FirstTap.Mask
