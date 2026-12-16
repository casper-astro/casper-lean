import Std

namespace Casper.Cmac.History

/-- The ordered mathematical sum of the products at exactly `start,...,start+n-1`.
This specification has no finite-word state or interpreter call. -/
def intervalSum (product : Nat → Int) (start : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => intervalSum product start n + product (start + n)

theorem intervalSum_congr (p q : Nat → Int) (start target n : Nat)
    (h : ∀ j, j < n → p (start + j) = q (target + j)) :
    intervalSum p start n = intervalSum q target n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [intervalSum, intervalSum, h n (by omega), ih (fun j hj => h j (by omega))]

/-- After pipeline fill, the whole window contains precisely the translated
input clocks, not merely an equal multiset of numerical payloads. -/
theorem intervalSum_delay (p : Nat → Int) (delay start n : Nat) (filled : delay ≤ start) :
    intervalSum (fun t => p (t - delay)) start n = intervalSum p (start - delay) n := by
  apply intervalSum_congr
  intro j _
  congr 1
  omega

/-- The most recent asserted reset strictly before the observation clock. -/
def lastReset (reset : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | t + 1 => if reset t then some t else lastReset reset t

theorem lastReset_lt (reset : Nat → Bool) (t s : Nat)
    (h : lastReset reset t = some s) : s < t := by
  induction t with
  | zero => simp [lastReset] at h
  | succ t ih =>
    cases hr : reset t
    · simp only [lastReset, hr, Bool.false_eq_true, ite_false] at h
      have hs := ih h
      omega
    · simp only [lastReset, hr, ite_true, Option.some.injEq] at h
      omega

/-- Independent public arithmetic specification. Before any reset, retain the
chosen initial accumulator. Afterwards include every product starting at the
last reset, including that reset clock's product and excluding the current
observation clock. -/
def historySpec (initial : Int) (reset : Nat → Bool) (product : Nat → Int)
    (t : Nat) : Int :=
  match lastReset reset t with
  | none => initial + intervalSum product 0 t
  | some start => intervalSum product start (t - start)

theorem historySpec_zero (initial : Int) (reset : Nat → Bool) (product : Nat → Int) :
    historySpec initial reset product 0 = initial := by
  simp [historySpec, lastReset, intervalSum]

theorem historySpec_step (initial : Int) (reset : Nat → Bool)
    (product : Nat → Int) (t : Nat) :
    historySpec initial reset product (t + 1) =
      if reset t then product t else historySpec initial reset product t + product t := by
  cases hr : reset t
  · cases hl : lastReset reset t with
    | none => simp [historySpec, lastReset, hr, hl, intervalSum, Int.add_assoc]
    | some start =>
      have hs := lastReset_lt reset t start hl
      have hlen : t + 1 - start = (t - start) + 1 := by omega
      have hclock : start + (t - start) = t := by omega
      simp [historySpec, lastReset, hr, hl, hlen, intervalSum, hclock]
  · simp [historySpec, lastReset, hr, intervalSum]

/-- A one-clock finite accumulator with reset/bypass loading the current input.
This is the declared resolved primitive interpretation, not an assertion about
undocumented System Generator startup or reset behavior. -/
def accStep (w : Nat) (reset : Bool) (q : BitVec w) (product : Int) : BitVec w :=
  if reset then BitVec.ofInt w product else q + BitVec.ofInt w product

def accRun (w : Nat) (initial : Int) (reset : Nat → Bool)
    (product : Nat → Int) : Nat → BitVec w
  | 0 => BitVec.ofInt w initial
  | t + 1 => accStep w (reset t) (accRun w initial reset product t) (product t)

theorem encode_add (w : Nat) (a b : Int) :
    BitVec.ofInt w a + BitVec.ofInt w b = BitVec.ofInt w (a + b) := by
  simp [BitVec.ofInt_add]

/-- Every width, initial word, clock and control/data history refines the
independent latest-reset sum, exactly modulo the actual accumulator width. -/
theorem accumulator_contract (w : Nat) (initial : Int) (reset : Nat → Bool)
    (product : Nat → Int) (t : Nat) :
    accRun w initial reset product t = BitVec.ofInt w (historySpec initial reset product t) := by
  induction t with
  | zero => simp [accRun, historySpec_zero]
  | succ t ih =>
    rw [accRun, historySpec_step]
    cases hr : reset t <;> simp [accStep, ih, encode_add]

theorem reset_includes_current (w : Nat) (initial : Int) (reset : Nat → Bool)
    (product : Nat → Int) (t : Nat) (h : reset t = true) :
    accRun w initial reset product (t + 1) = BitVec.ofInt w (product t) := by
  simp [accRun, accStep, h]

/-- A productive nonempty interval is a sum over exactly its ordered input
clocks; nothing before the first reset remains. No output premise is used. -/
theorem interval_contract (w : Nat) (initial : Int) (reset : Nat → Bool)
    (product : Nat → Int) (start n : Nat) (first : reset start = true)
    (quiet : ∀ j, 0 < j → j < n + 1 → reset (start + j) = false) :
    accRun w initial reset product (start + n + 1) =
      BitVec.ofInt w (intervalSum product start (n + 1)) := by
  induction n with
  | zero => simpa [intervalSum] using reset_includes_current w initial reset product start first
  | succ n ih =>
    have hs : start + (n + 1) + 1 = (start + n + 1) + 1 := by omega
    have hn : reset (start + n + 1) = false := by
      simpa [Nat.add_assoc] using quiet (n + 1) (by omega) (by omega)
    rw [hs, accRun, accStep, hn]
    simp only [Bool.false_eq_true, ite_false]
    rw [ih (fun j hj hj' => quiet j hj (by omega)), encode_add]
    simp [intervalSum, Nat.add_assoc]

theorem accumulator_prefix (w : Nat) (initial : Int) (r s : Nat → Bool)
    (p q : Nat → Int) (t : Nat)
    (hr : ∀ k, k < t → r k = s k) (hp : ∀ k, k < t → p k = q k) :
    accRun w initial r p t = accRun w initial s q t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [accRun, accRun, hr t (by omega), hp t (by omega),
      ih (fun k hk => hr k (by omega)) (fun k hk => hp k (by omega))]

/-- Exact source-clock identities for an ordered reset-delimited interval. -/
def intervalClock (start n : Nat) (slot : Fin n) : Nat := start + slot.val

theorem interval_identity_unique (start n : Nat) (i j : Fin n) :
    intervalClock start n i = intervalClock start n j ↔ i = j := by
  constructor
  · intro h
    apply Fin.ext
    simp only [intervalClock] at h
    omega
  · intro h
    subst j
    rfl

theorem interval_identity_order (start n : Nat) (i j : Fin n) :
    intervalClock start n i < intervalClock start n j ↔ i.val < j.val := by
  simp [intervalClock]

theorem interval_identity_total (start n t : Nat) (h : start ≤ t ∧ t < start + n) :
    ∃ slot : Fin n, intervalClock start n slot = t := by
  refine ⟨⟨t - start, by omega⟩, ?_⟩
  simp only [intervalClock]
  omega

theorem adjacent_intervals_order (start n : Nat) (i j : Fin n) :
    intervalClock start n i < intervalClock (start + n) n j := by
  have hi := i.isLt
  simp only [intervalClock]
  omega

/-- Both physical data muxes and the valid mux have two registers. Their
initial contents are explicit parameters, since the source does not set them. -/
structure MuxState (α : Type) where
  stage0 : α
  stage1 : α
  deriving Repr

def muxStep {α : Type} (state : MuxState α) (selected : α) : MuxState α :=
  ⟨selected, state.stage0⟩

def muxState {α : Type} (initial0 initial1 : α) (selected : Nat → α) : Nat → MuxState α
  | 0 => ⟨initial0, initial1⟩
  | t + 1 => muxStep (muxState initial0 initial1 selected t) (selected t)

def muxRun {α : Type} (initial0 initial1 : α) (selected : Nat → α) (t : Nat) : α :=
  (muxState initial0 initial1 selected t).stage1

theorem mux_contract {α : Type} (initial0 initial1 : α) (selected : Nat → α) (t : Nat) :
    muxRun initial0 initial1 selected (t + 2) = selected t := by rfl

theorem mux_startup {α : Type} (initial0 initial1 : α) (selected : Nat → α) :
    muxRun initial0 initial1 selected 0 = initial1 ∧
      muxRun initial0 initial1 selected 1 = initial0 := by
  exact ⟨rfl, rfl⟩

theorem mux_prefix {α : Type} (initial0 initial1 : α) (p q : Nat → α) (t : Nat)
    (h : ∀ k, k < t → p k = q k) :
    muxState initial0 initial1 p t = muxState initial0 initial1 q t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [muxState, muxState, h t (by omega), ih (fun k hk => h k (by omega))]

/-- State of the represented CMAC sequential composition. `α` is the public
payload plus validity/identity metadata after the chosen fixed-point alignment.
No ready, enable or stall exists in this circuit. -/
structure CircuitState (w : Nat) (α : Type) where
  realAcc : BitVec w
  imagAcc : BitVec w
  mux : MuxState α
  deriving Repr

def circuitStep {w : Nat} {α : Type} (emitLocal : BitVec w → BitVec w → α)
    (state : CircuitState w α) (reset : Bool) (product : Int × Int)
    (forwarded : α) : CircuitState w α :=
  ⟨accStep w reset state.realAcc product.1,
    accStep w reset state.imagAcc product.2,
    muxStep state.mux (if reset then emitLocal state.realAcc state.imagAcc else forwarded)⟩

def runCircuit (w : Nat) {α : Type} (emitLocal : BitVec w → BitVec w → α)
    (initialRe initialIm : Int) (initialMux0 initialMux1 : α)
    (reset : Nat → Bool) (products : Nat → Int × Int) (forwarded : Nat → α) :
    Nat → CircuitState w α
  | 0 => ⟨BitVec.ofInt w initialRe, BitVec.ofInt w initialIm, ⟨initialMux0, initialMux1⟩⟩
  | t + 1 => circuitStep emitLocal
      (runCircuit w emitLocal initialRe initialIm initialMux0 initialMux1 reset products forwarded t)
      (reset t) (products t) (forwarded t)

theorem circuit_accumulators (w : Nat) {α : Type} (emitLocal : BitVec w → BitVec w → α)
    (initialRe initialIm : Int) (initialMux0 initialMux1 : α)
    (reset : Nat → Bool) (products : Nat → Int × Int) (forwarded : Nat → α) (t : Nat) :
    (runCircuit w emitLocal initialRe initialIm initialMux0 initialMux1 reset products forwarded t).realAcc =
      accRun w initialRe reset (fun k => (products k).1) t ∧
    (runCircuit w emitLocal initialRe initialIm initialMux0 initialMux1 reset products forwarded t).imagAcc =
      accRun w initialIm reset (fun k => (products k).2) t := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih => simp [runCircuit, circuitStep, accRun, ih.1, ih.2]

theorem circuit_mux (w : Nat) {α : Type} (emitLocal : BitVec w → BitVec w → α)
    (initialRe initialIm : Int) (initialMux0 initialMux1 : α)
    (reset : Nat → Bool) (products : Nat → Int × Int) (forwarded : Nat → α) (t : Nat) :
    (runCircuit w emitLocal initialRe initialIm initialMux0 initialMux1 reset products forwarded t).mux =
      muxState initialMux0 initialMux1
        (fun k => if reset k then
          emitLocal (accRun w initialRe reset (fun j => (products j).1) k)
            (accRun w initialIm reset (fun j => (products j).2) k)
          else forwarded k) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have sums := circuit_accumulators w emitLocal initialRe initialIm initialMux0 initialMux1
      reset products forwarded t
    simp only [runCircuit, circuitStep, muxState, ih, sums.1, sums.2]

/-- Complete arbitrary-history public sequential contract. Local selection
exports the accumulator BEFORE the simultaneous reset loads the new product. -/
theorem circuit_output (w : Nat) {α : Type} (emitLocal : BitVec w → BitVec w → α)
    (initialRe initialIm : Int) (initialMux0 initialMux1 : α)
    (reset : Nat → Bool) (products : Nat → Int × Int) (forwarded : Nat → α) (t : Nat) :
    (runCircuit w emitLocal initialRe initialIm initialMux0 initialMux1 reset products forwarded
      (t + 2)).mux.stage1 =
      if reset t then
        emitLocal (BitVec.ofInt w (historySpec initialRe reset (fun j => (products j).1) t))
          (BitVec.ofInt w (historySpec initialIm reset (fun j => (products j).2) t))
      else forwarded t := by
  rw [circuit_mux]
  change muxRun initialMux0 initialMux1 _ (t + 2) = _
  rw [mux_contract, accumulator_contract, accumulator_contract]

theorem circuit_startup (w : Nat) {α : Type} (emitLocal : BitVec w → BitVec w → α)
    (initialRe initialIm : Int) (initialMux0 initialMux1 : α)
    (reset : Nat → Bool) (products : Nat → Int × Int) (forwarded : Nat → α) :
    (runCircuit w emitLocal initialRe initialIm initialMux0 initialMux1 reset products forwarded 0).mux.stage1 =
      initialMux1 ∧
    (runCircuit w emitLocal initialRe initialIm initialMux0 initialMux1 reset products forwarded 1).mux.stage1 =
      initialMux0 := by
  exact ⟨rfl, rfl⟩

theorem circuit_prefix (w : Nat) {α : Type} (emitLocal : BitVec w → BitVec w → α)
    (initialRe initialIm : Int) (initialMux0 initialMux1 : α)
    (r s : Nat → Bool) (p q : Nat → Int × Int) (a b : Nat → α) (t : Nat)
    (hr : ∀ k, k < t → r k = s k) (hp : ∀ k, k < t → p k = q k)
    (ha : ∀ k, k < t → a k = b k) :
    runCircuit w emitLocal initialRe initialIm initialMux0 initialMux1 r p a t =
      runCircuit w emitLocal initialRe initialIm initialMux0 initialMux1 s q b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [runCircuit, runCircuit, hr t (by omega), hp t (by omega), ha t (by omega),
      ih (fun k hk => hr k (by omega)) (fun k hk => hp k (by omega))
        (fun k hk => ha k (by omega))]

/-- Count Limited is modulo the requested period, including non-powers of two.
Reset has priority over increment. Zero is totalized only for boundary analysis. -/
def counter (period : Nat) (sync : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if sync t then 0 else (counter period sync t + 1) % period

def boundary (period : Nat) (sync : Nat → Bool) : Nat → Bool
  | 0 => false
  | t + 1 => decide (counter period sync t = 0)

/-- Independent closed-form control specification: elapsed clocks since the
latest reset, or since startup if no reset has occurred, reduced modulo the
requested Count Limited period. This definition never calls `counter`. -/
def countHistorySpec (period : Nat) (sync : Nat → Bool) (t : Nat) : Nat :=
  match lastReset sync t with
  | none => t % period
  | some start => (t - (start + 1)) % period

theorem countHistorySpec_step (period : Nat) (sync : Nat → Bool) (t : Nat) :
    countHistorySpec period sync (t + 1) =
      if sync t then 0 else (countHistorySpec period sync t + 1) % period := by
  cases hr : sync t
  · cases hl : lastReset sync t with
    | none => simp [countHistorySpec, lastReset, hr, hl, Nat.add_mod]
    | some start =>
      have hs := lastReset_lt sync t start hl
      have hlen : t + 1 - (start + 1) = (t - (start + 1)) + 1 := by omega
      simp [countHistorySpec, lastReset, hr, hl, hlen, Nat.add_mod]
  · simp [countHistorySpec, lastReset, hr]

theorem counter_history (period : Nat) (sync : Nat → Bool) (t : Nat) :
    counter period sync t = countHistorySpec period sync t := by
  induction t with
  | zero => simp [counter, countHistorySpec, lastReset]
  | succ t ih => rw [counter, countHistorySpec_step, ih]

/-- The registered zero comparison, expressed only through elapsed input-side
sync history. Startup false is an explicit model convention. -/
def boundarySpec (period : Nat) (sync : Nat → Bool) : Nat → Bool
  | 0 => false
  | t + 1 => decide (countHistorySpec period sync t = 0)

theorem boundary_spec (period : Nat) (sync : Nat → Bool) (t : Nat) :
    boundary period sync t = boundarySpec period sync t := by
  cases t with
  | zero => rfl
  | succ t => simp [boundary, boundarySpec, counter_history]

def delayBool (delay : Nat) (input : Nat → Bool) (t : Nat) : Bool :=
  if t < delay then false else input (t - delay)

theorem delayBool_exact (delay : Nat) (input : Nat → Bool) (t : Nat) :
    delayBool delay input (t + delay) = input t := by
  simp [delayBool]

theorem delayBool_startup (delay : Nat) (input : Nat → Bool) (t : Nat) (h : t < delay) :
    delayBool delay input t = false := by simp [delayBool, h]

theorem delayBool_false (delay t : Nat) : delayBool delay (fun _ => false) t = false := by
  simp [delayBool]

theorem counter_bound (period : Nat) (positive : 0 < period) (sync : Nat → Bool) (t : Nat) :
    counter period sync t < period := by
  cases t with
  | zero => simpa [counter] using positive
  | succ t =>
    cases h : sync t
    · simp only [counter, h, Bool.false_eq_true, ite_false]
      exact Nat.mod_lt _ positive
    · simp [counter, h, positive]

theorem counter_reset_priority (period : Nat) (sync : Nat → Bool) (t : Nat)
    (h : sync t = true) : counter period sync (t + 1) = 0 := by
  simp [counter, h]

theorem sync_causes_boundary (period : Nat) (sync : Nat → Bool) (t : Nat)
    (h : sync t = true) : boundary period sync (t + 2) = true := by
  simp [boundary, counter, h]

theorem delayed_sync_boundary (period delay : Nat) (sync : Nat → Bool) (t : Nat)
    (h : sync t = true) : boundary period (delayBool delay sync) (t + delay + 2) = true := by
  apply sync_causes_boundary
  simpa [delayBool_exact] using h

theorem counter_prefix (period : Nat) (r s : Nat → Bool) (t : Nat)
    (h : ∀ k, k < t → r k = s k) : counter period r t = counter period s t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [counter, counter, h t (by omega), ih (fun k hk => h k (by omega))]

theorem counter_without_sync (period t : Nat) : counter period (fun _ => false) t = t % period := by
  induction t with
  | zero => simp [counter]
  | succ t ih => simp [counter, ih, Nat.add_mod]

theorem boundary_without_sync (period t : Nat) :
    boundary period (fun _ => false) (t + 1) = decide (t % period = 0) := by
  simp [boundary, counter_without_sync]

theorem periodic_boundary (period frame : Nat) :
    boundary period (fun _ => false) (1 + period * frame) = true := by
  rw [show 1 + period * frame = period * frame + 1 by omega, boundary_without_sync]
  simp

theorem periodic_quiet (period frame slot : Nat) (h : 0 < slot ∧ slot < period) :
    boundary period (fun _ => false) (1 + period * frame + slot) = false := by
  rw [show 1 + period * frame + slot = (period * frame + slot) + 1 by omega,
    boundary_without_sync]
  have hs : slot ≠ 0 := by omega
  simp [Nat.add_mod, Nat.mod_eq_of_lt h.2, hs]

theorem periodic_accumulator (w period : Nat) (positive : 0 < period) (initial : Int)
    (product : Nat → Int) (frame : Nat) :
    accRun w initial (boundary period (fun _ => false)) product (1 + period * (frame + 1)) =
      BitVec.ofInt w (intervalSum product (1 + period * frame) period) := by
  have h := interval_contract w initial (boundary period (fun _ => false)) product
    (1 + period * frame) (period - 1) (periodic_boundary period frame)
    (fun j hj hj' => periodic_quiet period frame j ⟨hj, by omega⟩)
  have hn : period - 1 + 1 = period := by omega
  have ht : 1 + period * frame + (period - 1) + 1 = 1 + period * (frame + 1) := by
    rw [Nat.mul_add]
    simp only [Nat.mul_one]
    omega
  simpa only [hn, ht] using h

/-- Every positive period has arbitrarily many completed local windows even
when the upstream validity signal is always false. The generic `forwarded`
value cannot suppress a local boundary. -/
theorem circuit_periodic_output (w period : Nat) (positive : 0 < period)
    {α : Type} (emitLocal : BitVec w → BitVec w → α)
    (initialRe initialIm : Int) (initialMux0 initialMux1 : α)
    (products : Nat → Int × Int) (forwarded : Nat → α) (frame : Nat) :
    (runCircuit w emitLocal initialRe initialIm initialMux0 initialMux1
      (boundary period (fun _ => false)) products forwarded
      (1 + period * (frame + 1) + 2)).mux.stage1 =
      emitLocal (BitVec.ofInt w (intervalSum (fun j => (products j).1) (1 + period * frame) period))
        (BitVec.ofInt w (intervalSum (fun j => (products j).2) (1 + period * frame) period)) := by
  rw [circuit_mux]
  change muxRun initialMux0 initialMux1 _ (1 + period * (frame + 1) + 2) = _
  rw [mux_contract, periodic_boundary]
  simp only [ite_true]
  rw [periodic_accumulator w period positive, periodic_accumulator w period positive]

theorem periodic_output_order (period : Nat) (positive : 0 < period) (f g : Nat) :
    1 + period * (f + 1) + 2 < 1 + period * (g + 1) + 2 ↔ f < g := by
  have hm : period * (f + 1) < period * (g + 1) ↔ f + 1 < g + 1 :=
    Nat.mul_lt_mul_left positive
  omega

theorem periodic_progress_clock (period : Nat) (positive : 0 < period) (deadline : Nat) :
    ∃ frame, deadline ≤ 1 + period * (frame + 1) + 2 := by
  refine ⟨deadline, ?_⟩
  have hm : deadline + 1 ≤ period * (deadline + 1) := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left (deadline + 1) positive
  omega

/-- A reset pulse establishes a new count phase regardless of all preceding
history. Further input-side sync is only required to remain low afterwards. -/
theorem counter_after_sync (period : Nat) (sync : Nat → Bool) (start : Nat)
    (pulse : sync start = true) (quiet : ∀ k, sync (start + 1 + k) = false) (k : Nat) :
    counter period sync (start + 1 + k) = k % period := by
  induction k with
  | zero => simpa using counter_reset_priority period sync start pulse
  | succ k ih =>
    rw [show start + 1 + (k + 1) = (start + 1 + k) + 1 by omega, counter, quiet k]
    simp [ih, Nat.add_mod]

theorem boundary_after_sync (period : Nat) (sync : Nat → Bool) (start : Nat)
    (pulse : sync start = true) (quiet : ∀ k, sync (start + 1 + k) = false) (k : Nat) :
    boundary period sync (start + 2 + k) = decide (k % period = 0) := by
  rw [show start + 2 + k = (start + 1 + k) + 1 by omega, boundary,
    counter_after_sync period sync start pulse quiet]

theorem sync_periodic_boundary (period : Nat) (sync : Nat → Bool) (start : Nat)
    (pulse : sync start = true) (quiet : ∀ k, sync (start + 1 + k) = false) (frame : Nat) :
    boundary period sync (start + 2 + period * frame) = true := by
  rw [boundary_after_sync period sync start pulse quiet]
  simp

theorem sync_periodic_quiet (period : Nat) (sync : Nat → Bool) (start : Nat)
    (pulse : sync start = true) (quiet : ∀ k, sync (start + 1 + k) = false)
    (frame slot : Nat) (h : 0 < slot ∧ slot < period) :
    boundary period sync (start + 2 + period * frame + slot) = false := by
  rw [show start + 2 + period * frame + slot = start + 2 + (period * frame + slot) by omega,
    boundary_after_sync period sync start pulse quiet]
  have hs : slot ≠ 0 := by omega
  simp [Nat.add_mod, Nat.mod_eq_of_lt h.2, hs]

theorem sync_periodic_accumulator (w period : Nat) (positive : 0 < period) (initial : Int)
    (product : Nat → Int) (sync : Nat → Bool) (start : Nat)
    (pulse : sync start = true) (quiet : ∀ k, sync (start + 1 + k) = false) (frame : Nat) :
    accRun w initial (boundary period sync) product (start + 2 + period * (frame + 1)) =
      BitVec.ofInt w (intervalSum product (start + 2 + period * frame) period) := by
  have h := interval_contract w initial (boundary period sync) product
    (start + 2 + period * frame) (period - 1)
    (sync_periodic_boundary period sync start pulse quiet frame)
    (fun j hj hj' => sync_periodic_quiet period sync start pulse quiet frame j ⟨hj, by omega⟩)
  have hn : period - 1 + 1 = period := by omega
  have ht : start + 2 + period * frame + (period - 1) + 1 = start + 2 + period * (frame + 1) := by
    rw [Nat.mul_add]
    simp only [Nat.mul_one]
    omega
  simpa only [hn, ht] using h

/-- Exact complete-window delivery after an input-side sync pulse. Earlier
register contents and arbitrary earlier sync/data cannot affect these windows. -/
theorem circuit_after_sync_output (w period : Nat) (positive : 0 < period)
    {α : Type} (emitLocal : BitVec w → BitVec w → α)
    (initialRe initialIm : Int) (initialMux0 initialMux1 : α)
    (products : Nat → Int × Int) (forwarded : Nat → α)
    (sync : Nat → Bool) (start : Nat)
    (pulse : sync start = true) (quiet : ∀ k, sync (start + 1 + k) = false) (frame : Nat) :
    (runCircuit w emitLocal initialRe initialIm initialMux0 initialMux1
      (boundary period sync) products forwarded
      (start + 2 + period * (frame + 1) + 2)).mux.stage1 =
      emitLocal
        (BitVec.ofInt w (intervalSum (fun j => (products j).1) (start + 2 + period * frame) period))
        (BitVec.ofInt w (intervalSum (fun j => (products j).2) (start + 2 + period * frame) period)) := by
  rw [circuit_mux]
  change muxRun initialMux0 initialMux1 _ (start + 2 + period * (frame + 1) + 2) = _
  rw [mux_contract, sync_periodic_boundary period sync start pulse quiet]
  simp only [ite_true]
  rw [sync_periodic_accumulator w period positive _ _ sync start pulse quiet,
    sync_periodic_accumulator w period positive _ _ sync start pulse quiet]

theorem circuit_unbounded_progress (w period : Nat) (positive : 0 < period)
    {α : Type} (emitLocal : BitVec w → BitVec w → α)
    (initialRe initialIm : Int) (initialMux0 initialMux1 : α)
    (products : Nat → Int × Int) (forwarded : Nat → α) (deadline : Nat) :
    ∃ frame, deadline ≤ 1 + period * (frame + 1) + 2 ∧
      (runCircuit w emitLocal initialRe initialIm initialMux0 initialMux1
        (boundary period (fun _ => false)) products forwarded
        (1 + period * (frame + 1) + 2)).mux.stage1 =
        emitLocal
          (BitVec.ofInt w (intervalSum (fun j => (products j).1) (1 + period * frame) period))
          (BitVec.ofInt w (intervalSum (fun j => (products j).2) (1 + period * frame) period)) := by
  obtain ⟨frame, hf⟩ := periodic_progress_clock period positive deadline
  exact ⟨frame, hf, circuit_periodic_output w period positive emitLocal initialRe initialIm
    initialMux0 initialMux1 products forwarded frame⟩

/-- Concrete distinguishing witnesses: reset loads rather than clears; the
two-register selector exports pre-update state rather than the current product. -/
theorem reset_load_witness : accRun 4 3 (fun _ => true) (fun _ => 5) 1 = 5 := by decide

theorem preupdate_export_witness :
    (runCircuit 4 (fun re _ => re) 3 0 11 12 (fun _ => true)
      (fun _ => (5, 7)) (fun _ => 9) 2).mux.stage1 = 3 := by decide

theorem mux_latency_witness :
    muxRun 11 12 (fun t => 100 + t) 0 = 12 ∧
      muxRun 11 12 (fun t => 100 + t) 1 = 11 ∧
      muxRun 11 12 (fun t => 100 + t) 2 = 100 := by decide

theorem nonpower_period_witness :
    boundary 3 (fun _ => false) 1 = true ∧
      boundary 3 (fun _ => false) 2 = false ∧
      boundary 3 (fun _ => false) 3 = false ∧
      boundary 3 (fun _ => false) 4 = true := by decide

theorem period_one_boundary (t : Nat) : boundary 1 (fun _ => false) (t + 1) = true := by
  simp [boundary_without_sync, Nat.mod_one]


theorem counter_step_nonzero (period : Nat) (positive : 0 < period)
    (sync : Nat → Bool) (t : Nat) (nonzero : counter period sync (t + 1) ≠ 0) :
    counter period sync (t + 1) = counter period sync t + 1 := by
  have bound := counter_bound period positive sync t
  cases hs : sync t
  · have step : counter period sync (t + 1) = (counter period sync t + 1) % period := by
      simp [counter, hs]
    have lt : counter period sync t + 1 < period := by
      by_cases h : counter period sync t + 1 = period
      · have zero : counter period sync (t + 1) = 0 := by simp [step, h]
        exact False.elim (nonzero zero)
      · omega
    simpa [Nat.mod_eq_of_lt lt] using step
  · simp [counter, hs] at nonzero

/-- Any positive Count Limited counter visits zero in the next period clocks,
regardless of arbitrary resynchronization. No fairness or output premise. -/
theorem counter_future_zero (period : Nat) (positive : 0 < period)
    (sync : Nat → Bool) (t : Nat) :
    ∃ k, k < period ∧ counter period sync (t + k) = 0 := by
  apply Classical.byContradiction
  intro absent
  have nonzero : ∀ k, k < period → counter period sync (t + k) ≠ 0 := by
    intro k hk hz
    exact absent ⟨k, hk, hz⟩
  have linear : ∀ k, k < period → counter period sync (t + k) = counter period sync t + k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ht : t + (k + 1) = (t + k) + 1 := by omega
      have hnz := nonzero (k + 1) hk
      rw [ht] at hnz
      rw [ht, counter_step_nonzero period positive sync (t + k) hnz, ih (by omega)]
      omega
  have hlen : period - 1 < period := by omega
  have hzero := nonzero 0 positive
  have cpos : 0 < counter period sync t := by simpa using Nat.pos_of_ne_zero hzero
  have bound := counter_bound period positive sync (t + (period - 1))
  rw [linear (period - 1) hlen] at bound
  omega

theorem boundary_within_period (period : Nat) (positive : 0 < period)
    (sync : Nat → Bool) (t : Nat) :
    ∃ gap, 0 < gap ∧ gap ≤ period ∧ boundary period sync (t + gap) = true := by
  obtain ⟨k, hk, hz⟩ := counter_future_zero period positive sync t
  refine ⟨k + 1, by omega, by omega, ?_⟩
  rw [show t + (k + 1) = (t + k) + 1 by omega, boundary, hz]
  rfl

theorem lastReset_latest (reset : Nat → Bool) (t s : Nat)
    (h : lastReset reset t = some s) :
    reset s = true ∧ ∀ k, s < k → k < t → reset k = false := by
  induction t with
  | zero => simp [lastReset] at h
  | succ t ih =>
    cases hr : reset t
    · have prev : lastReset reset t = some s := by simpa [lastReset, hr] using h
      have old := ih prev
      refine ⟨old.1, ?_⟩
      intro k hk hkt
      by_cases heq : k = t
      · simpa [heq] using hr
      · exact old.2 k hk (by omega)
    · have heq : t = s := by simpa [lastReset, hr] using h
      refine ⟨by simpa [← heq] using hr, ?_⟩
      intro k hk hkt
      omega

/-- Every reset-delimited running sum has at most the requested number of
products. Arbitrary sync can shorten a window but cannot enlarge it. -/
theorem active_window_bound (period : Nat) (positive : 0 < period)
    (sync : Nat → Bool) (t start : Nat)
    (latest : lastReset (boundary period sync) t = some start) :
    t - start ≤ period := by
  have recent := lastReset_latest (boundary period sync) t start latest
  obtain ⟨gap, hgap, hle, pulse⟩ := boundary_within_period period positive sync start
  by_cases before : start + gap < t
  · have quiet := recent.2 (start + gap) (by omega) before
    rw [pulse] at quiet
    cases quiet
  · omega


/-- There is a local result within the next requested period of selection
clocks on every sync history. Neither upstream validity nor a no-sync/fairness
assumption can suppress this delivery in the resolved synchronous model. -/
theorem circuit_all_sync_progress (w period : Nat) (positive : 0 < period)
    {α : Type} (emitLocal : BitVec w → BitVec w → α)
    (initialRe initialIm : Int) (initialMux0 initialMux1 : α)
    (sync : Nat → Bool) (products : Nat → Int × Int) (forwarded : Nat → α)
    (deadline : Nat) :
    ∃ t, deadline < t ∧ t ≤ deadline + period ∧
      (runCircuit w emitLocal initialRe initialIm initialMux0 initialMux1
        (boundary period sync) products forwarded (t + 2)).mux.stage1 =
        emitLocal
          (BitVec.ofInt w (historySpec initialRe (boundary period sync) (fun j => (products j).1) t))
          (BitVec.ofInt w (historySpec initialIm (boundary period sync) (fun j => (products j).2) t)) := by
  obtain ⟨gap, positiveGap, boundedGap, pulse⟩ := boundary_within_period period positive sync deadline
  refine ⟨deadline + gap, by omega, by omega, ?_⟩
  rw [circuit_output, pulse]
  rfl

end Casper.Cmac.History
