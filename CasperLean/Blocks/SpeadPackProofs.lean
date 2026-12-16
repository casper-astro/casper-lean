import CasperLean.Core.Ports
import CasperLean.Blocks.SpeadPackModel

namespace Casper.SpeadPack

/-- Independent history fold: a reset erases previous sets. -/
def latch (reset set : Nat → Bool) : Nat → Bool
  | 0 => false
  | t + 1 => if reset t then false else set t || latch reset set t

/-- Unbounded event count since the latest reset; has no circuit counter width or saturation. -/
def epochCount (reset event : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if reset t then 0 else epochCount reset event t + if event t then 1 else 0

def specificationSync (x : Nat → Input) (t : Nat) : Bool :=
  latch (rising (fun k => (x k).valid)) (fun k => (x k).ready) t &&
    rising (fun k => (x k).valid) t

def specificationHeader (c : Config) (x : Nat → Input) : Nat → Bool :=
  latch (rising (payloadValid c x)) (specificationSync x)

def specificationControl (c : Config) (x : Nat → Input) (t : Nat) : Control :=
  { armed := latch (rising (fun k => (x k).valid)) (fun k => (x k).ready) t
    headerArmed := specificationHeader c x t
    selector := min c.slots (epochCount (specificationSync x) (specificationHeader c x) t)
    dataCount := epochCount (specificationSync x) (payloadValid c x) t % c.counterModulus }

theorem register_set (old set reset : Bool) :
    register old set reset set = if reset then false else set || old := by
  cases old <;> cases set <;> cases reset <;> rfl

theorem bounded_counter_step (k n : Nat) (set reset : Bool) :
    limitedCounter k (min k n) reset (set && decide (min k n < k)) =
      min k (if reset then 0 else n + if set then 1 else 0) := by
  cases reset <;> cases set <;> simp [limitedCounter]
  by_cases h : n < k
  · have hn : min k n = n := Nat.min_eq_right (by omega)
    have hn1 : min k (n + 1) = n + 1 := Nat.min_eq_right (by omega)
    simp [hn, hn1, h, show n ≠ k by omega]
  · have hn : min k n = k := Nat.min_eq_left (by omega)
    have hn1 : min k (n + 1) = k := Nat.min_eq_left (by omega)
    simp [hn, hn1]

theorem modulo_counter_step (q n : Nat) (event reset : Bool) :
    freeCounter q (n % q) reset event =
      (if reset then 0 else n + if event then 1 else 0) % q := by
  cases reset <;> cases event <;> simp [freeCounter, Nat.add_mod]

theorem control_ext (a b : Control) (ha : a.armed = b.armed)
    (hb : a.headerArmed = b.headerArmed) (hc : a.selector = b.selector)
    (hd : a.dataCount = b.dataCount) : a = b := by
  cases a
  cases b
  simp_all

/-- Circuit registers and bounded primitives refine independent unbounded history folds. -/
theorem circuit_specification (c : Config) (x : Nat → Input) (t : Nat) :
    run c x t = specificationControl c x t := by
  induction t with
  | zero => simp [run, initialControl, specificationControl, specificationHeader, latch, epochCount]
  | succ t ih =>
    rw [run, ih]
    apply control_ext
    · simp [step, specificationControl, latch, register_set]
    · simp [step, specificationControl, specificationHeader, latch, newSync, specificationSync, register_set]
    · simp only [step, specificationControl, newSync, specificationSync, writingHeader]
      exact bounded_counter_step _ _ _ _
    · simp only [step, specificationControl, newSync, specificationSync]
      exact modulo_counter_step _ _ _ _

/-- Reachable header counters never wrap, including overlapping sync histories. -/
theorem selector_bound (c : Config) (x : Nat → Input) (t : Nat) :
    (run c x t).selector ≤ c.slots := by
  rw [circuit_specification]
  exact Nat.min_le_left _ _

theorem data_count_bound (c : Config) (x : Nat → Input) (t : Nat) :
    (run c x t).dataCount < c.counterModulus := by
  rw [circuit_specification]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

/-- Independent packet word equation, using only history indices and header arithmetic. -/
def specifiedWord (c : Config) (x : Nat → Input) (t selector : Nat) : Nat :=
  (if selector = 0 then
      83 * 2 ^ 56 + (c.version % 256) * 2 ^ 48 +
      ((c.wordBits - c.valueBits) / 8 % 256) * 2 ^ 40 +
      (c.valueBits / 8 % 256) * 2 ^ 32 + c.headers % 65536
    else if selector ≤ c.headers then
      (c.headerIds[selector - 1]?.getD 0) * 2 ^ c.valueBits +
      (if selector = 4 then
        (match c.narrowing with
          | .wrap => delay 5 t (fun k => (x k).header 4 % 2 ^ c.valueBits) %
              2 ^ (c.valueBits - c.padBits)
          | .saturate => min (delay 5 t (fun k => (x k).header 4 % 2 ^ c.valueBits))
              (2 ^ (c.valueBits - c.padBits) - 1)) * 2 ^ c.padBits
      else delay (selector + 1) t (fun k => (x k).header selector % 2 ^ c.valueBits) % 2 ^ c.valueBits)
    else delay c.payloadDelay t (fun k => (x k).data)) % 2 ^ c.wordBits

def specifiedOrigin (c : Config) (t selector : Nat) : Origin :=
  if selector = 0 then .preamble
  else if selector ≤ c.headers then
    .item selector (if selector + 1 ≤ t then some (t - (selector + 1)) else none)
  else .payload (if c.headers + 2 ≤ t then some (t - (c.headers + 2)) else none)

def specifiedBusy (c : Config) (x : Nat → Input) (t : Nat) : Bool :=
  (specificationHeader c x t && decide ((specificationControl c x t).selector < c.slots)) ||
    delayBool (c.headers + 2) t (fun k => (x k).valid)

def specification (c : Config) (x : Nat → Input) : Nat → Output
  | 0 => ⟨0, false, false, false, .fill⟩
  | t + 1 =>
    ⟨specifiedWord c x t (specificationControl c x t).selector,
      specifiedBusy c x t,
      decide (((epochCount (specificationSync x) (payloadValid c x) t % c.counterModulus : Nat) : Int) =
        (delay 5 t (fun k => (x k).header 4 % 2 ^ c.valueBits) : Int) - 1),
      specifiedBusy c x (t + 1) && specificationSync x (t + 1),
      specifiedOrigin c t (specificationControl c x t).selector⟩

theorem mux_word (c : Config) (x : Nat → Input) (t selector : Nat) :
    (mux c x t selector).value % 2 ^ c.wordBits = specifiedWord c x t selector := by
  by_cases hz : selector = 0
  · simp [mux, specifiedWord, hz, prefixWord, concatenate, Nat.add_assoc]
  · by_cases hh : selector ≤ c.headers
    · by_cases hf : selector = 4
      · subst selector
        simp [mux, specifiedWord, hz, hh, itemWord, concatenate, headerLow,
          headerDelay, narrowedLength]
        rfl
      · simp [mux, specifiedWord, hz, hh, hf, itemWord, concatenate, headerLow]
    · simp [mux, specifiedWord, hz, hh]

theorem mux_origin (c : Config) (x : Nat → Input) (t selector : Nat) :
    (mux c x t selector).origin = specifiedOrigin c t selector := by
  by_cases hz : selector = 0 <;> by_cases hh : selector ≤ c.headers <;>
    simp [mux, specifiedOrigin, delayedClock, headerDelay, Config.payloadDelay, hz, hh] <;> rfl

/-- Every public output and proof-only origin tag agrees for all arbitrary input histories. -/
theorem full_contract (c : Config) (x : Nat → Input) (t : Nat) :
    output c x t = specification c x t := by
  cases t with
  | zero => simp [output, specification, overflowAt, run, initialControl, newSync]
  | succ t =>
    simp only [output, specification]
    rw [circuit_specification]
    simp only [mux_word, mux_origin, overflowAt, circuit_specification]
    rfl

/-- Input-side service: enough header-arm clocks since the last qualified valid rise.
It is computed solely from ready/valid input history and configuration, with no output premise. -/
def PayloadService (c : Config) (x : Nat → Input) (inputClock : Nat) : Prop :=
  c.slots ≤ epochCount (specificationSync x) (specificationHeader c x)
    (inputClock + c.payloadDelay)

/-- Every serviced input clock is delivered after H+3 clocks; bubbles retain their identity. -/
theorem payload_delivery (c : Config) (x : Nat → Input) (t : Nat)
    (hs : PayloadService c x t) :
    (output c x (t + c.outputLatency)).data = (x t).data % 2 ^ c.wordBits ∧
    (output c x (t + c.outputLatency)).valid = (x t).valid ∧
    (output c x (t + c.outputLatency)).origin = .payload (some t) := by
  have hc : t + c.outputLatency = (t + c.payloadDelay) + 1 := by
    simp [Config.outputLatency, Config.payloadDelay]
    omega
  have hn : min c.slots (epochCount (specificationSync x) (specificationHeader c x)
      (t + c.payloadDelay)) = c.slots := Nat.min_eq_left hs
  have hselector : (run c x (t + c.payloadDelay)).selector = c.slots := by
    rw [circuit_specification]
    exact hn
  rw [hc]
  simp only [output, hselector]
  simp [mux, Config.slots, busy, writingHeader, hselector,
    show ¬c.headers + 1 ≤ c.headers by omega,
    payloadValid, delayedClock, delay, delayBool]

/-- Exact input identity is retained even when all payload words are numerically equal. -/
theorem selection_identity (c : Config) (x : Nat → Input) (t : Nat)
    (hs : PayloadService c x t) :
    (output c x (t + c.outputLatency)).origin = .payload (some t) :=
  (payload_delivery c x t hs).2.2

theorem no_loss_no_duplication (c : Config) (x : Nat → Input) (i j : Nat)
    (hi : PayloadService c x i) (hj : PayloadService c x j) :
    ((output c x (i + c.outputLatency)).valid = (x i).valid) ∧
    ((output c x (j + c.outputLatency)).valid = (x j).valid) ∧
    ((output c x (i + c.outputLatency)).origin =
      (output c x (j + c.outputLatency)).origin ↔ i = j) := by
  constructor
  · exact (payload_delivery c x i hi).2.1
  constructor
  · exact (payload_delivery c x j hj).2.1
  rw [selection_identity c x i hi, selection_identity c x j hj]
  simp

theorem no_reordering (c : Config) (i j : Nat) :
    i + c.outputLatency < j + c.outputLatency ↔ i < j := by omega

theorem output_word_width (c : Config) (x : Nat → Input) (t : Nat) :
    (output c x t).data < 2 ^ c.wordBits := by
  have hp : 0 < 2 ^ c.wordBits := Nat.pow_pos (by decide)
  cases t with
  | zero => simpa [output] using hp
  | succ t => exact Nat.mod_lt _ hp

theorem prefix_consistency (c : Config) (x : Nat → Input) (m n : Nat)
    (i : Fin m) (h : m ≤ n) :
    executePrefix c x m i = executePrefix c x n ⟨i.val, by omega⟩ := rfl

theorem register_reset_priority (old data en : Bool) :
    register old data true en = false := by simp [register]

theorem simultaneous_ready_valid_rise (c : Config) (x : Nat → Input) (t : Nat)
    (hr : rising (fun k => (x k).valid) t = true) :
    (run c x (t + 1)).armed = false := by
  simp [run, step, register, hr]

theorem no_length_cutoff (c : Config) (x : Nat → Input) (t : Nat)
    (hs : PayloadService c x t) (hv : (x t).valid = true) :
    (output c x (t + c.outputLatency)).valid = true := by
  rw [(payload_delivery c x t hs).2.1, hv]

/-- The repaired Convert contributes no extra header-four pipeline stage. -/
theorem header_four_no_pipeline_shift (c : Config) :
    headerDelay c 4 = 5 := rfl

/-- All generated item paths carry the same input epoch when their ordinal
positions are selected, including item four. This holds for arbitrary histories. -/
theorem aligned_header_origin (c : Config) (x : Nat → Input) (epoch i : Nat)
    (hi : 1 ≤ i) (hh : i ≤ c.headers) :
    (mux c x (epoch + (i + 1)) i).origin = .item i (some epoch) := by
  simp [mux, show i ≠ 0 by omega, hh, delayedClock, headerDelay]

/-- The length item samples its own ordinal delay at every clock after startup;
its byte conversion does not read the preceding input clock. -/
theorem header_four_samples_current_epoch (c : Config) (x : Nat → Input) (epoch : Nat) :
    headerLow c x (epoch + 5) 4 =
      narrowedLength c ((x epoch).header 4 % 2 ^ c.valueBits) * 2 ^ c.padBits := by
  simp [headerLow, headerDelay, delay]

/-- Exact decoding of concatenated unsigned fields, independent of any packet schedule. -/
theorem concatenate_decode (bits high low : Nat) (hlow : low < 2 ^ bits) :
    concatenate bits high low % 2 ^ bits = low ∧
    concatenate bits high low / 2 ^ bits = high := by
  constructor
  · simp [concatenate, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hlow]
  · rw [concatenate, Nat.mul_comm high, Nat.mul_add_div (Nat.pow_pos (by decide))]
    simp [Nat.div_eq_of_lt hlow]

theorem narrowed_length_bound (c : Config) (value : Nat) :
    narrowedLength c value < 2 ^ (c.valueBits - c.padBits) := by
  have hp : 0 < 2 ^ (c.valueBits - c.padBits) := Nat.pow_pos (by decide)
  cases h : c.narrowing with
  | wrap => simp only [narrowedLength, h]; exact Nat.mod_lt _ hp
  | saturate => simp only [narrowedLength, h]; have := Nat.min_le_right value (2 ^ (c.valueBits - c.padBits) - 1); omega

/-- Every representable word count survives the length-field Convert exactly,
for either explicitly resolved overflow mode. -/
theorem narrowed_length_exact (c : Config) (value : Nat)
    (hfit : value < 2 ^ (c.valueBits - c.padBits)) :
    narrowedLength c value = value := by
  cases hm : c.narrowing with
  | wrap => simp [narrowedLength, hm, Nat.mod_eq_of_lt hfit]
  | saturate =>
    simp only [narrowedLength, hm]
    exact Nat.min_eq_left (by omega)

theorem header_low_bound (c : Config) (x : Nat → Input) (t i : Nat)
    (hp : c.padBits ≤ c.valueBits) : headerLow c x t i < 2 ^ c.valueBits := by
  by_cases hi : i = 4
  · simp only [headerLow, hi, ↓reduceIte]
    have hn := narrowed_length_bound c
      (delay (headerDelay c i) t (fun k => (x k).header i % 2 ^ c.valueBits))
    have hm := Nat.mul_lt_mul_of_pos_right hn (Nat.pow_pos (show 0 < (2 : Nat) by decide) : 0 < 2 ^ c.padBits)
    have he : 2 ^ (c.valueBits - c.padBits) * 2 ^ c.padBits = 2 ^ c.valueBits := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rwa [hi, he] at hm
  · simp only [headerLow, hi, ↓reduceIte]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem assert_header_identity (c : Config) (x : Nat → Input) (hx : LegalInput c x)
    (t i : Nat) (hi : 1 ≤ i) (hh : i ≤ c.headers) :
    (x t).header i % 2 ^ c.valueBits = (x t).header i :=
  Nat.mod_eq_of_lt ((hx t).2 i hi hh)

theorem typed_payload_delivery (c : Config) (x : Nat → Input) (hx : LegalInput c x)
    (t : Nat) (hs : PayloadService c x t) :
    (output c x (t + c.outputLatency)).data = (x t).data ∧
    (output c x (t + c.outputLatency)).valid = (x t).valid ∧
    (output c x (t + c.outputLatency)).origin = .payload (some t) := by
  simpa [Nat.mod_eq_of_lt (hx t).1] using payload_delivery c x t hs

/-- Composition of the two physical input delays, including startup fill. -/
theorem delay_compose (a b t : Nat) (x : Nat → Nat) :
    delay a t (fun k => delay b k x) = delay (a + b) t x := by
  by_cases ha : a ≤ t
  · by_cases hb : b ≤ t - a
    · have hab : a + b ≤ t := by omega
      have hi : t - a - b = t - (a + b) := by omega
      simp [delay, ha, hb, hab, hi]
    · have hab : ¬a + b ≤ t := by omega
      simp [delay, ha, hb, hab]
  · have hab : ¬a + b ≤ t := by omega
    simp [delay, ha, hab]

theorem delayBool_compose (a b t : Nat) (x : Nat → Bool) :
    delayBool a t (fun k => delayBool b k x) = delayBool (a + b) t x := by
  by_cases ha : a ≤ t
  · by_cases hb : b ≤ t - a
    · have hab : a + b ≤ t := by omega
      have hi : t - a - b = t - (a + b) := by omega
      simp [delayBool, ha, hb, hab, hi]
    · have hab : ¬a + b ≤ t := by omega
      simp [delayBool, ha, hb, hab]
  · have hab : ¬a + b ≤ t := by omega
    simp [delayBool, ha, hab]

theorem payload_delay_composition (c : Config) (x : Nat → Input) (t : Nat) :
    delay (c.headers + 1) t (fun k => delay 1 k (fun j => (x j).data)) =
      delay c.payloadDelay t (fun k => (x k).data) ∧
    delayBool (c.headers + 1) t (fun k => delayBool 1 k (fun j => (x j).valid)) =
      payloadValid c x t := by
  simp [delay_compose, delayBool_compose, payloadValid, Config.payloadDelay, Nat.add_assoc]

/-- The reachable edge_detect child is NOR(not current, previous), not an axiom. -/
theorem edge_detect_nor (x : Nat → Bool) (t : Nat) :
    Bool.not (Bool.not (x t) || delayBool 1 t x) = rising x t := by
  cases hx : x t <;> cases hp : delayBool 1 t x <;> simp [rising, hx, hp]

/-- Composition of actual initialization, scalar checks, generated/cached graph resolution,
and synchronous execution against the independent public specification. -/
def executeInitialized (p : Parameters) (old : Graph) (latency : Nat) (mode : Narrowing)
    (x : Nat → Input) (n : Nat) : Option (Fin n → Output) :=
  (initializeCircuit p old latency mode).map (fun c => executePrefix c x n)

theorem initialization_to_contract (p : Parameters) (old : Graph) (latency : Nat)
    (mode : Narrowing) (c : Config) (h : initializeCircuit p old latency mode = some c)
    (x : Nat → Input) (n : Nat) :
    Encodable c ∧ executeInitialized p old latency mode x n =
      some (fun i : Fin n => specification c x i.val) := by
  constructor
  · exact initializeCircuit_encodable h
  · simp only [executeInitialized, h, Option.map_some]
    congr 1
    funext i
    exact full_contract c x i.val

/-- Input-side fairness: productive serviced inputs occur arbitrarily far into the history. -/
def FairService (c : Config) (x : Nat → Input) : Prop :=
  ∀ n, ∃ t, n ≤ t ∧ PayloadService c x t ∧ (x t).valid = true

theorem progress_under_service (c : Config) (x : Nat → Input) (h : FairService c x) (n : Nat) :
    ∃ t, n ≤ t ∧ (output c x (t + c.outputLatency)).valid = true ∧
      (output c x (t + c.outputLatency)).origin = .payload (some t) := by
  rcases h n with ⟨t, ht, hs, hv⟩
  have hd := payload_delivery c x t hs
  exact ⟨t, ht, by rw [hd.2.1, hv], hd.2.2⟩

theorem zero_advertised_length_never_eof (c : Config) (x : Nat → Input)
    (h : ∀ t, (x t).header 4 = 0) (t : Nat) : (output c x t).eof = false := by
  cases t with
  | zero => rfl
  | succ t =>
    simp only [output, eofCompare]
    have hz : delay 5 t (fun k => (x k).header 4 % 2 ^ c.valueBits) = 0 := by
      simp [delay, h]
    rw [hz]
    simp

/-- Every payload-origin tag, at any output clock, identifies its unique source clock. -/
theorem payload_origin_time (c : Config) (x : Nat → Input) (u s : Nat)
    (h : (output c x u).origin = .payload (some s)) : u = s + c.outputLatency := by
  cases u with
  | zero => simp [output] at h
  | succ t =>
    change (mux c x t (run c x t).selector).origin = .payload (some s) at h
    by_cases hz : (run c x t).selector = 0
    · simp [mux, hz] at h
    · by_cases hh : (run c x t).selector ≤ c.headers
      · simp [mux, hz, hh] at h
      · by_cases hd : c.payloadDelay ≤ t
        · have ht : t - c.payloadDelay = s := by
            simpa [mux, hz, hh, delayedClock, hd] using h
          simp only [Config.outputLatency, Config.payloadDelay] at *
          omega
        · simp [mux, hz, hh, delayedClock, hd] at h

/-- Global uniqueness includes clocks outside the scheduled delivery set. -/
theorem payload_origin_unique (c : Config) (x : Nat → Input) (u v s : Nat)
    (hu : (output c x u).origin = .payload (some s))
    (hv : (output c x v).origin = .payload (some s)) : u = v := by
  rw [payload_origin_time c x u s hu, payload_origin_time c x v s hv]

theorem payload_origin_order (c : Config) (x : Nat → Input) (u v i j : Nat)
    (hu : (output c x u).origin = .payload (some i))
    (hv : (output c x v).origin = .payload (some j)) : u < v ↔ i < j := by
  rw [payload_origin_time c x u i hu, payload_origin_time c x v j hv]
  omega

theorem exactly_once_payload (c : Config) (x : Nat → Input) (t : Nat)
    (hs : PayloadService c x t) :
    ∃ u, (output c x u).origin = .payload (some t) ∧
      ∀ v, (output c x v).origin = .payload (some t) → v = u := by
  refine ⟨t + c.outputLatency, selection_identity c x t hs, ?_⟩
  intro u hu
  exact payload_origin_time c x u t hu

/-- Source header-counter bit width accommodates every reachable Count Limited value. -/
theorem selector_word_width (c : Config) (x : Nat → Input) (t : Nat) :
    (run c x t).selector < 2 ^ (layout c).headerCounterBits := by
  have hk : c.slots ≠ 0 := by simp [Config.slots]
  have hp : c.slots < 2 ^ (Nat.log2 c.slots + 1) :=
    (Nat.log2_lt hk).mp (by omega)
  exact Nat.lt_of_le_of_lt (selector_bound c x t) hp

theorem delay_map_zero (d t : Nat) (x f : Nat → Nat) (hzero : f 0 = 0) :
    delay d t (fun k => f (x k)) = f (delay d t x) := by
  by_cases hd : d ≤ t <;> simp [delay, hd, hzero]

theorem narrowed_length_zero (c : Config) : narrowedLength c 0 = 0 := by
  cases h : c.narrowing <;> simp [narrowedLength, h]

/-- The generated header-four Delay feeds a zero-latency Convert. Startup fill
and the arithmetic conversion both remain explicit in the composition. -/
theorem header_four_child_composition (c : Config) (x : Nat → Nat) (t : Nat) :
    delay 0 t (fun k => narrowedLength c (delay 5 k x)) =
      narrowedLength c (delay 5 t x) := by
  simp [delay]

/-- Every preamble field is exact on the source-compatible domain; internal normalization is inactive. -/
theorem preamble_fields_exact (c : Config) (hc : Encodable c) :
    prefixWord c = 83 * 2 ^ 56 + c.version * 2 ^ 48 +
      ((c.wordBits - c.valueBits) / 8) * 2 ^ 40 + (c.valueBits / 8) * 2 ^ 32 + c.headers := by
  rcases hc with ⟨_, _, _, _, _, _, _, hid, hval, hv, hh, _⟩
  simp [prefixWord, concatenate, Nat.mod_eq_of_lt hid, Nat.mod_eq_of_lt hval,
    Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hh, Nat.add_assoc]

end Casper.SpeadPack

namespace Casper.SpeadPack
namespace Simulink
open Casper.Simulink

inductive Pin (n : Nat)
  | ready | valid | data | header (index : Fin n)
inductive OutPin | data | valid | eof | overflow

def inputs (c : Config) : Ports :=
  ⟨Pin c.headers, fun
    | .data => unsignedTy c.wordBits
    | .header _ => unsignedTy c.valueBits
    | _ => flagTy, false⟩

def outputs (c : Config) : Ports :=
  ⟨OutPin, fun
    | .data => unsignedTy c.wordBits
    | _ => flagTy, false⟩

/-- Header numbers in the source start at one. -/
def pins {c : Config} (x : Stream (inputs c)) (t : Nat) : Input :=
  let d := (x t).data
  ⟨d .ready == 1, d .valid == 1, (d .data).toNat, fun
    | 0 => 0
    | i + 1 => if h : i < c.headers then (d (.header ⟨i, h⟩)).toNat else 0⟩

def frame (c : Config) (o : Output) : PortFrame (outputs c) :=
  ⟨fun
    | .data => BitVec.ofNat c.wordBits o.data
    | .valid => BitVec.ofBool o.valid
    | .eof => BitVec.ofBool o.eof
    | .overflow => BitVec.ofBool o.overflow, false⟩

def block (c : Config) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => frame c (output c (pins x) t)⟩

theorem spec (c : Config) :
    Spec (block c) (fun x t => frame c (specification c (pins x) t)) := by
  intro x
  funext t
  exact congrArg (frame c) (full_contract c (pins x) t)

end Simulink
end Casper.SpeadPack
