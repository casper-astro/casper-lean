import CasperLean.Blocks.Cmult4bitSlConjArithmetic
import CasperLean.Core.Ports

/-! Register-state, trace, identity and liveness contracts for the complete resolved family. -/
namespace Casper.Cmult4bitSlConj

theorem delay_state_initial (latency : Nat) (x : Trace α) :
    delayStateAt latency x 0 = emptyDelay := by
  funext i
  have h : ¬ (i < latency ∧ latency ≤ 0 + i) := by omega
  simp only [delayStateAt, emptyDelay, ite_eq_right h]

theorem delay_state_read (latency : Nat) (x : Trace α) (t : Nat) :
    delayRead latency (delayStateAt latency x t) (x t) = delay latency x t := by
  by_cases h : latency = 0
  · subst latency
    simp [delayRead, delay]
  · have hp : 0 < latency := by omega
    simp [delayRead, h, delayStateAt, hp, delay]

theorem delay_state_advance (latency : Nat) (x : Trace α) (t : Nat) :
    delayNext latency (delayStateAt latency x t) (x t) =
      delayStateAt latency x (t + 1) := by
  funext i
  by_cases hi : i < latency
  · by_cases hn : i + 1 < latency
    · simp [delayNext, delayStateAt, hi, hn, Nat.add_comm, Nat.add_left_comm]
    · have hc : latency ≤ t + 1 + i := by omega
      have he : t + 1 + i - latency = t := by omega
      simp [delayNext, delayStateAt, hi, hn, hc, he]
  · simp [delayNext, delayStateAt, hi]

theorem delay_zero (x : Trace α) (t : Nat) : delay 0 x t = x t := by
  simp [delay]

theorem map_delay (f : α → β) (latency : Nat) (x : Trace α) (t : Nat) :
    (delay latency x t).map f = delay latency (fun k => (x k).map f) t := by
  unfold delay
  split <;> rfl

theorem delay_compose (m a : Nat) (x : Trace α) (t : Nat) :
    delay a (delay m x) t = delay (m + a) x t := by
  by_cases h : m + a ≤ t
  · have ha : a ≤ t := by omega
    have hm : m ≤ t - a := by omega
    have he : t - a - m = t - (m + a) := by omega
    simp [delay, h, ha, hm, he]
  · by_cases ha : a ≤ t
    · have hm : ¬ m ≤ t - a := by omega
      simp [delay, h, ha, hm]
    · simp [delay, h, ha]

theorem product_stateAt (f : Formats) (c : Config) (inputs : Trace Input) (t : Nat) :
    productStep c t (stateAt f c inputs t) (inputs t) = productStream c inputs t := by
  exact delay_state_read c.multLatency (fun k => (inputs k).map (productSample k)) t

theorem stateAt_advance (f : Formats) (c : Config) (inputs : Trace Input) (t : Nat) :
    advance f c t (stateAt f c inputs t) (inputs t) = stateAt f c inputs (t + 1) := by
  unfold advance
  rw [product_stateAt]
  change CircuitState.mk
    (delayNext c.multLatency (delayStateAt c.multLatency
      (fun k => (inputs k).map (productSample k)) t) ((inputs t).map (productSample t)))
    (delayNext c.addLatency (delayStateAt c.addLatency (sumStream f c inputs) t)
      (sumStream f c inputs t)) = _
  rw [delay_state_advance, delay_state_advance]
  rfl

/-- Every register at every finite time, including empty fill and all later clocks. -/
theorem run_state_contract (f : Formats) (c : Config) (inputs : Trace Input) (t : Nat) :
    runState f c inputs t = stateAt f c inputs t := by
  induction t with
  | zero => simp [runState, stateAt, initialState, delay_state_initial]
  | succ t ih => simpa [runState, ih] using stateAt_advance f c inputs t

/-- The concrete sequential state machine and the staged trace interpreter agree. -/
theorem runOut_eq_execute (f : Formats) (c : Config) (inputs : Trace Input) (t : Nat) :
    runOut f c inputs t = execute f c inputs t := by
  unfold runOut
  rw [run_state_contract]
  unfold resultStep
  rw [product_stateAt]
  exact delay_state_read c.addLatency (sumStream f c inputs) t

theorem sum_stream_contract (f : Formats) (c : Config) (inputs : Trace Input) :
    sumStream f c inputs =
      delay c.multLatency (fun k => (inputs k).map (specSample f k)) := by
  funext t
  unfold sumStream productStream
  rw [map_delay]
  have hm : (fun k => ((inputs k).map (productSample k)).map (addSample f)) =
      (fun k => (inputs k).map (specSample f k)) := by
    funext k
    cases inputs k <;> simp [addSample_productSample]
  rw [hm]

theorem execute_contract (f : Formats) (c : Config) (inputs : Trace Input) (t : Nat) :
    execute f c inputs t =
      if totalLatency c ≤ t then
        (inputs (t - totalLatency c)).map (specSample f (t - totalLatency c))
      else none := by
  unfold execute
  rw [sum_stream_contract, delay_compose]
  rfl

/-- Complete independent value, identity, optional-presence and exact-timing contract. -/
theorem run_contract (f : Formats) (c : Config) (inputs : Trace Input) (t : Nat) :
    runOut f c inputs t =
      if totalLatency c ≤ t then
        (inputs (t - totalLatency c)).map (specSample f (t - totalLatency c))
      else none := by
  rw [runOut_eq_execute, execute_contract]

theorem startup_empty (f : Formats) (c : Config) (inputs : Trace Input)
    (t : Nat) (ht : t < totalLatency c) : runOut f c inputs t = none := by
  rw [run_contract]
  simp [show ¬ totalLatency c ≤ t by omega]

theorem input_delivery (f : Formats) (c : Config) (inputs : Trace Input)
    (t : Nat) (x : Input) (hx : inputs t = some x) :
    runOut f c inputs (t + totalLatency c) = some (specSample f t x) := by
  rw [run_contract]
  simp [hx]

theorem input_gap (f : Formats) (c : Config) (inputs : Trace Input)
    (t : Nat) (hx : inputs t = none) :
    runOut f c inputs (t + totalLatency c) = none := by
  rw [run_contract]
  simp [hx]

/-- Every observed output has exactly the mathematical payload and its contributing input. -/
theorem output_origin (f : Formats) (c : Config) (inputs : Trace Input)
    (t : Nat) (y : ResultFrame) (hy : runOut f c inputs t = some y) :
    ∃ x, totalLatency c ≤ t ∧ inputs (t - totalLatency c) = some x ∧
      y = specSample f (t - totalLatency c) x := by
  rw [run_contract] at hy
  split at hy
  next ht =>
    cases hinput : inputs (t - totalLatency c) with
    | none => simp [hinput] at hy
    | some x =>
      simp only [hinput, Option.map_some, Option.some.injEq] at hy
      exact ⟨x, ht, rfl, hy.symm⟩
  next => contradiction

theorem output_presence_iff (f : Formats) (c : Config) (inputs : Trace Input)
    (t : Nat) :
    (∃ y, runOut f c inputs t = some y) ↔
      totalLatency c ≤ t ∧ ∃ x, inputs (t - totalLatency c) = some x := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, ht, hx, _⟩ := output_origin f c inputs t y hy
    exact ⟨ht, x, hx⟩
  · rintro ⟨ht, x, hx⟩
    refine ⟨specSample f (t - totalLatency c) x, ?_⟩
    rw [run_contract]
    simp [ht, hx]

/-- The ghost origin is a sample index, so equal input payloads cannot conceal duplication. -/
theorem no_duplicate_origin (f : Formats) (c : Config) (inputs : Trace Input)
    (t u : Nat) (y z : ResultFrame)
    (hy : runOut f c inputs t = some y) (hz : runOut f c inputs u = some z)
    (ho : y.origin = z.origin) : t = u := by
  obtain ⟨x, ht, _, rfl⟩ := output_origin f c inputs t y hy
  obtain ⟨w, hu, _, rfl⟩ := output_origin f c inputs u z hz
  simp only [specSample] at ho
  omega

theorem output_order (f : Formats) (c : Config) (inputs : Trace Input)
    (t u : Nat) (y z : ResultFrame)
    (hy : runOut f c inputs t = some y) (hz : runOut f c inputs u = some z)
    (htu : t < u) : y.origin < z.origin := by
  obtain ⟨x, ht, _, rfl⟩ := output_origin f c inputs t y hy
  obtain ⟨w, hu, _, rfl⟩ := output_origin f c inputs u z hz
  change t - totalLatency c < u - totalLatency c
  omega

theorem productive_every_config (f : Formats) (c : Config) (x : Input) (t : Nat) :
    runOut f c (fun _ => some x) (t + totalLatency c) = some (specSample f t x) := by
  exact input_delivery f c (fun _ => some x) t x rfl

theorem progress_unbounded (f : Formats) (c : Config) (inputs : Trace Input)
    (service : ∀ n, ∃ t, n ≤ t ∧ ∃ x, inputs t = some x) :
    ∀ n, ∃ t, n ≤ t ∧ ∃ y, runOut f c inputs t = some y := by
  intro n
  obtain ⟨t, ht, x, hx⟩ := service n
  exact ⟨t + totalLatency c, by omega, specSample f t x,
    input_delivery f c inputs t x hx⟩

theorem zero_latency_contract (f : Formats) (inputs : Trace Input) (t : Nat) :
    runOut f ⟨0, 0⟩ inputs t = (inputs t).map (specSample f t) := by
  rw [run_contract]
  simp [totalLatency]

theorem default_latency_contract (f : Formats) (inputs : Trace Input) (t : Nat) :
    runOut f defaultConfig inputs (t + 1) = (inputs t).map (specSample f t) := by
  rw [run_contract]
  simp [totalLatency, defaultConfig]

theorem register_shape (f : Formats) (c : Config) (inputs : Trace Input) (t : Nat) :
    (∀ i, c.multLatency ≤ i → (runState f c inputs t).mult i = none) ∧
    (∀ i, c.addLatency ≤ i → (runState f c inputs t).add i = none) := by
  rw [run_state_contract]
  constructor
  · intro i hi
    simp [stateAt, delayStateAt, show ¬ i < c.multLatency by omega]
  · intro i hi
    simp [stateAt, delayStateAt, show ¬ i < c.addLatency by omega]

theorem drain_after_last_input (f : Formats) (c : Config) (inputs : Trace Input)
    (n : Nat) (hn : ∀ k, n ≤ k → inputs k = none) (t : Nat)
    (ht : n + totalLatency c ≤ t) : runOut f c inputs t = none := by
  rw [run_contract]
  have hl : totalLatency c ≤ t := by omega
  simp [hl, hn (t - totalLatency c) (by omega)]

theorem equal_payload_distinct_events (f : Formats) (c : Config) (x : Input)
    (t u : Nat) (htu : t ≠ u) :
    runOut f c (fun _ => some x) (t + totalLatency c) ≠
      runOut f c (fun _ => some x) (u + totalLatency c) := by
  rw [productive_every_config, productive_every_config]
  intro h
  have he := congrArg (fun y : Option ResultFrame => y.map Tagged.origin) h
  simp only [Option.map_some, Option.some.injEq, specSample] at he
  exact htu he

theorem signed_fourbit_timed_headroom (c : Config) (point : Int) (t : Nat) :
    ∃ y, runOut (uniformFormats 4 true point) c
      (fun _ => some ⟨7, tupleValues (-8) (-8) (-8) (-8)⟩)
      (t + totalLatency c) = some y ∧
      y.origin = t ∧ y.token = 7 ∧ y.payload .real = 128 ∧ y.payload .imag = 0 := by
  refine ⟨specSample (uniformFormats 4 true point) t
    ⟨7, tupleValues (-8) (-8) (-8) (-8)⟩, productive_every_config _ _ _ _, rfl, rfl, ?_⟩
  exact (full_precision_headroom_witness point).2

/-- Prefix agreement implies output agreement; future events cannot affect present output. -/
theorem prefix_consistency (f : Formats) (c : Config) (xs ys : Trace Input)
    (n : Nat) (h : ∀ k, k ≤ n → xs k = ys k) (t : Nat) (ht : t ≤ n) :
    runOut f c xs t = runOut f c ys t := by
  rw [run_contract, run_contract]
  by_cases hl : totalLatency c ≤ t
  · simp only [ite_eq_left hl]
    rw [h (t - totalLatency c) (by omega)]
  · simp [hl]

/-- Both register banks ignore future events as well. -/
theorem state_prefix_consistency (f : Formats) (c : Config) (xs ys : Trace Input)
    (n : Nat) (h : ∀ k, k < n → xs k = ys k) :
    runState f c xs n = runState f c ys n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [runState]
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem lane_contract (n : Nat) (formats : Fin n → Formats) (c : Config)
    (inputs : Fin n → Trace Input) (t : Nat) (lane : Fin n) :
    runLanes n formats c inputs t lane =
      if totalLatency c ≤ t then
        (inputs lane (t - totalLatency c)).map
          (specSample (formats lane) (t - totalLatency c))
      else none := by
  exact run_contract (formats lane) c (inputs lane) t

theorem no_lane_loss_or_reordering (n : Nat) (formats : Fin n → Formats) (c : Config)
    (inputs : Fin n → Trace Input) (t : Nat) (lane : Fin n) (x : Input)
    (hx : inputs lane t = some x) :
    runLanes n formats c inputs (t + totalLatency c) lane =
      some (specSample (formats lane) t x) := by
  exact input_delivery (formats lane) c (inputs lane) t x hx

theorem empty_lanes (formats : Fin 0 → Formats) (c : Config)
    (inputs : Fin 0 → Trace Input) (t : Nat) :
    ∀ lane, runLanes 0 formats c inputs t lane = none := by
  intro lane
  exact Fin.elim0 lane

/-- A concrete adapter from independently typed input words to the scalar circuit. -/
def wordInputs (f : Formats) (tokens : Nat → Nat) (xs : Trace (Words f)) : Trace Input :=
  fun t => (xs t).map (fun w => ⟨tokens t, decodeWords f w⟩)

/-- End-to-end contract on every inherited signed/unsigned word format. -/
theorem word_run_contract (f : Formats) (c : Config) (tokens : Nat → Nat)
    (xs : Trace (Words f)) (t : Nat) :
    runOut f c (wordInputs f tokens xs) t =
      if totalLatency c ≤ t then
        (xs (t - totalLatency c)).map (fun w =>
          Tagged.mk (t - totalLatency c) (tokens (t - totalLatency c))
            (publicSpec f (decodeWords f w)))
      else none := by
  rw [run_contract]
  by_cases h : totalLatency c ≤ t
  · simp only [ite_eq_left h, wordInputs]
    cases xs (t - totalLatency c) <;> rfl
  · simp [h]

theorem signed_fourbit_word_delivery (point : Int) (c : Config) (tokens : Nat → Nat)
    (xs : Trace (Words (uniformFormats 4 true point))) (t : Nat)
    (w : Words (uniformFormats 4 true point)) (hw : xs t = some w) :
    ∃ y, runOut (uniformFormats 4 true point) c
      (wordInputs (uniformFormats 4 true point) tokens xs) (t + totalLatency c) = some y ∧
      y.origin = t ∧ y.token = tokens t ∧
      (∀ p, (BitVec.ofInt 9 (y.payload p)).toInt = y.payload p) := by
  refine ⟨specSample (uniformFormats 4 true point) t
    ⟨tokens t, decodeWords (uniformFormats 4 true point) w⟩, ?_, rfl, rfl, ?_⟩
  · apply input_delivery
    simp [wordInputs, hw]
  · intro p
    exact fourbit_nine_bit_packing point _ (decoded_fourbit point w) p

/-- Every format has a productive encoded input; legalFormats is not an output hypothesis. -/
theorem encoded_zero_productive (f : Formats) (c : Config) (t : Nat) :
    ∃ y, runOut f c (wordInputs f (fun k => k) (fun _ => some (zeroWords f)))
      (t + totalLatency c) = some y ∧
      y.origin = t ∧ y.token = t ∧ y.payload = (fun _ => 0) := by
  refine ⟨specSample f t ⟨t, decodeWords f (zeroWords f)⟩, ?_, rfl, rfl, ?_⟩
  · apply input_delivery
    rfl
  · exact zeroWords_arithmetic f

end Casper.Cmult4bitSlConj

namespace Casper.Cmult4bitSlConj
namespace Simulink
open Casper.Simulink

def inputs (f : Formats) : Ports :=
  ⟨InputPort, fun i =>
    { w := (f i).width, bp := (f i).binPoint,
      arith := if (f i).signed then .signed else .unsigned }, true⟩

/-- Reserve a sign bit for unsigned products and align both terms before
adding the carry bit. Signed four-bit operands give nine-bit results. -/
def outputs (f : Formats) : Ports :=
  let width := fun o p =>
    let a := f (mulInputs p).1
    let b := f (mulInputs p).2
    a.width + b.width + (!(a.signed || b.signed)).toNat +
      (outputPoint f o - productPoint f p).toNat
  ⟨OutputPort, fun o => signedTy
    (max (width o (addInputs o).1) (width o (addInputs o).2) + 1) (outputPoint f o), true⟩

variable {f : Formats}

def encode (x : Stream (inputs f)) : Trace Input :=
  fun t => some ⟨t, decodeWords f (x t).data⟩

def frame (x : Stream (inputs f)) : Option ResultFrame → PortFrame (outputs f)
  | none => ⟨fun _ => 0, false⟩
  | some e => ⟨fun i => BitVec.ofInt _ (e.payload i), (x e.origin).sync⟩

def block (f : Formats) (c : Config) : SimulinkBlock (inputs f) (outputs f) :=
  ⟨fun x t => frame x (runOut f c (encode x) t)⟩

theorem spec (f : Formats) (c : Config) :
    Spec (block f c) (fun x t => frame x (if totalLatency c ≤ t then
      (encode x (t - totalLatency c)).map (specSample f (t - totalLatency c))
      else none)) := by
  intro x
  funext t
  exact congrArg (frame x) (run_contract f c (encode x) t)

theorem sync (f : Formats) (c : Config) : SyncContract (block f c) (totalLatency c) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec f c x]
  funext t
  simp only [pulses, shift]
  split <;> rfl

end Simulink
end Casper.Cmult4bitSlConj
