import CasperLean.Blocks.Cmult4bitSlModel
import CasperLean.Core.Ports

namespace Casper.Cmult4bitSl

/-- Closed-form delay used only as the independently indexed trace specification. -/
def delayed (depth : Nat) (input : Nat → Option α) (t : Nat) : Option α :=
  if depth ≤ t then input (t - depth) else none

theorem register_contents (depth : Nat) (input : Nat → Option α) (t k : Nat) :
    bankAt depth input t k =
      if k < depth ∧ k < t then input (t - k - 1) else none := by
  induction t generalizing k with
  | zero => simp [bankAt, emptyBank]
  | succ t ih =>
      by_cases hd : k < depth
      · cases k with
        | zero => simp [bankAt, shiftBank, hd]
        | succ k =>
            have hk : k < depth := by omega
            simp [bankAt, shiftBank, hd, ih, hk, Nat.succ_sub_succ_eq_sub]
      · simp [bankAt, shiftBank, hd]

theorem register_outside (depth : Nat) (input : Nat → Option α) (t k : Nat)
    (h : depth ≤ k) : bankAt depth input t k = none := by
  rw [register_contents]
  simp [show ¬k < depth by omega]

theorem machine_registers_bounded (c : Config) (input : Nat → Option Input) (t k : Nat) :
    (c.multLatency ≤ k →
      (machineAt c input t).products.ac k = none ∧
      (machineAt c input t).products.bd k = none ∧
      (machineAt c input t).products.ad k = none ∧
      (machineAt c input t).products.bc k = none) ∧
    (c.addLatency ≤ k →
      (machineAt c input t).realRegs k = none ∧
      (machineAt c input t).imagRegs k = none) := by
  rw [machineAt_eq_stateAt]
  constructor
  · intro h
    exact ⟨register_outside _ _ _ _ h, register_outside _ _ _ _ h,
      register_outside _ _ _ _ h, register_outside _ _ _ _ h⟩
  · intro h
    exact ⟨register_outside _ _ _ _ h, register_outside _ _ _ _ h⟩

theorem readBank_bankAt (depth : Nat) (input : Nat → Option α) (t : Nat) :
    readBank depth (bankAt depth input t) (input t) = delayed depth input t := by
  cases depth with
  | zero => simp [readBank, delayed]
  | succ d =>
      rw [readBank, register_contents]
      by_cases h : d < t
      · have hd : d + 1 ≤ t := by omega
        have he : t - d - 1 = t - (d + 1) := by omega
        simp [delayed, h, hd, he]
      · have hd : ¬ d + 1 ≤ t := by omega
        simp [delayed, h, hd]

theorem delayed_compose (m a : Nat) (input : Nat → Option α) (t : Nat) :
    delayed a (delayed m input) t = delayed (m + a) input t := by
  by_cases ha : a ≤ t
  · by_cases hm : m ≤ t - a
    · have hma : m + a ≤ t := by omega
      have he : t - a - m = t - (m + a) := by omega
      simp [delayed, ha, hm, hma, he]
    · have hma : ¬ m + a ≤ t := by omega
      simp [delayed, ha, hm, hma]
  · have hma : ¬ m + a ≤ t := by omega
    simp [delayed, ha, hma]

theorem zip_delayed (f : α → β → γ) (d : Nat)
    (x : Nat → Option (Sample α)) (y : Nat → Option (Sample β)) (t : Nat) :
    zipSample f (delayed d x t) (delayed d y t) =
      delayed d (fun k => zipSample f (x k) (y k)) t := by
  by_cases h : d ≤ t <;> simp [delayed, h, zipSample]

theorem zip_mapped (op : β → γ → δ) (f : α → β) (g : α → γ)
    (e : Option (Sample α)) :
    zipSample op (mapSample f e) (mapSample g e) =
      mapSample (fun v => op (f v) (g v)) e := by
  cases e <;> simp [mapSample, zipSample]

theorem real_sum_trace (c : Config) (input : Nat → Option Input) (t : Nat) :
    (sumsAt c input t).real =
      delayed c.multLatency
        (fun k => mapSample (fun v => (multiplySpec v).real) (inputAt input k)) t := by
  unfold sumsAt sumInputs productOutputs productsAt
  simp only [readBank_bankAt]
  rw [zip_delayed]
  congr 1
  funext k
  unfold productInputs
  rw [zip_mapped]
  rfl

theorem imag_sum_trace (c : Config) (input : Nat → Option Input) (t : Nat) :
    (sumsAt c input t).imag =
      delayed c.multLatency
        (fun k => mapSample (fun v => (multiplySpec v).imag) (inputAt input k)) t := by
  unfold sumsAt sumInputs productOutputs productsAt
  simp only [readBank_bankAt]
  rw [zip_delayed]
  congr 1
  funext k
  unfold productInputs
  rw [zip_mapped]
  simp only [multiplyChildren, multiplySpec, Int.add_comm]

theorem combined_sum_trace (c : Config) (input : Nat → Option Input) (t : Nat) :
    zipSample Output.mk (sumsAt c input t).real (sumsAt c input t).imag =
      delayed c.multLatency (fun k => mapSample multiplySpec (inputAt input k)) t := by
  rw [real_sum_trace, imag_sum_trace, zip_delayed]
  congr 1
  funext k
  rw [zip_mapped]

theorem run_as_delayed_sums (c : Config) (input : Nat → Option Input) (t : Nat) :
    run c input t = delayed c.addLatency
      (fun k => zipSample Output.mk (sumsAt c input k).real (sumsAt c input k).imag) t := by
  change zipSample Output.mk
    (readBank c.addLatency (bankAt c.addLatency (fun k => (sumsAt c input k).real) t)
      (sumsAt c input t).real)
    (readBank c.addLatency (bankAt c.addLatency (fun k => (sumsAt c input k).imag) t)
      (sumsAt c input t).imag) = _
  rw [readBank_bankAt, readBank_bankAt, zip_delayed]

/-- Every sample prefix of the six-bank execution agrees with the public contract. -/
theorem run_contract (c : Config) (input : Nat → Option Input) (t : Nat) :
    run c input t = traceSpec c input t := by
  rw [run_as_delayed_sums]
  have hs : (fun k => zipSample Output.mk (sumsAt c input k).real (sumsAt c input k).imag) =
      delayed c.multLatency (fun k => mapSample multiplySpec (inputAt input k)) := by
    funext k
    exact combined_sum_trace c input k
  rw [hs, delayed_compose]
  simp [traceSpec, totalLatency, delayed, mapSample, inputAt, Option.map_map, Function.comp_def]
  rfl

/-- The step-by-step six-bank machine satisfies the independently stated contract. -/
theorem execute_contract (c : Config) (input : Nat → Option Input) (t : Nat) :
    execute c input t = traceSpec c input t := by
  rw [execute_eq_run, run_contract]

theorem run_startup (c : Config) (input : Nat → Option Input) (t : Nat)
    (h : t < totalLatency c) : run c input t = none := by
  rw [run_contract]
  simp [traceSpec, show ¬totalLatency c ≤ t by omega]

theorem run_delivery (c : Config) (input : Nat → Option Input) (k : Nat) (v : Input)
    (h : input k = some v) :
    run c input (k + totalLatency c) = some ⟨k, multiplySpec v⟩ := by
  rw [run_contract]
  simp [traceSpec, h]

theorem run_gap (c : Config) (input : Nat → Option Input) (k : Nat)
    (h : input k = none) : run c input (k + totalLatency c) = none := by
  rw [run_contract]
  simp [traceSpec, h]

theorem run_some_iff (c : Config) (input : Nat → Option Input) (t : Nat)
    (out : Sample Output) :
    run c input t = some out ↔
      ∃ v, totalLatency c ≤ t ∧ input (t - totalLatency c) = some v ∧
        out = ⟨t - totalLatency c, multiplySpec v⟩ := by
  rw [run_contract]
  by_cases h : totalLatency c ≤ t
  · cases hv : input (t - totalLatency c) with
    | none => simp [traceSpec, h, hv]
    | some v => simp [traceSpec, h, hv, eq_comm]
  · simp [traceSpec, h]

theorem run_origin (c : Config) (input : Nat → Option Input) (t : Nat)
    (out : Sample Output) (h : run c input t = some out) :
    totalLatency c ≤ t ∧ out.origin + totalLatency c = t := by
  obtain ⟨v, ht, _, he⟩ := (run_some_iff c input t out).mp h
  subst out
  exact ⟨ht, by simp only; omega⟩

/-- Equal payloads cannot hide duplicated or reordered event identities. -/
theorem run_event_unique (c : Config) (input : Nat → Option Input) (t u : Nat)
    (x y : Sample Output) (hx : run c input t = some x) (hy : run c input u = some y)
    (h : x.origin = y.origin) : t = u := by
  have hxt := (run_origin c input t x hx).2
  have hyu := (run_origin c input u y hy).2
  omega

theorem run_event_order (c : Config) (input : Nat → Option Input) (t u : Nat)
    (x y : Sample Output) (hx : run c input t = some x) (hy : run c input u = some y)
    (h : t < u) : x.origin < y.origin := by
  have hxt := (run_origin c input t x hx).2
  have hyu := (run_origin c input u y hy).2
  omega

theorem run_exact_event (c : Config) (input : Nat → Option Input) (t k : Nat)
    (out : Output) :
    run c input t = some ⟨k, out⟩ ↔
      t = k + totalLatency c ∧ ∃ v, input k = some v ∧ out = multiplySpec v := by
  constructor
  · intro h
    obtain ⟨v, ht, hi, he⟩ := (run_some_iff c input t ⟨k, out⟩).mp h
    have hk : k = t - totalLatency c := congrArg Sample.origin he
    have hv : out = multiplySpec v := congrArg Sample.value he
    exact ⟨by omega, v, by simpa [← hk] using hi, hv⟩
  · rintro ⟨rfl, v, hi, rfl⟩
    exact run_delivery c input k v hi

theorem run_progress (c : Config) (input : Nat → Option Input)
    (service : ∀ k, ∃ v, input k = some v) (k : Nat) :
    ∃ out, run c input (k + totalLatency c) = some out ∧ out.origin = k := by
  obtain ⟨v, hv⟩ := service k
  exact ⟨⟨k, multiplySpec v⟩, run_delivery c input k v hv, rfl⟩

theorem run_drain (c : Config) (input : Nat → Option Input) (stop t : Nat)
    (stopped : ∀ k, stop ≤ k → input k = none)
    (ht : stop + totalLatency c ≤ t) : run c input t = none := by
  rw [run_contract]
  have hle : totalLatency c ≤ t := by omega
  have hstop : stop ≤ t - totalLatency c := by omega
  simp [traceSpec, hle, stopped _ hstop]

theorem run_prefix_consistency (c : Config) (input other : Nat → Option Input) (t : Nat)
    (h : ∀ k, k ≤ t → input k = other k) : run c input t = run c other t := by
  rw [run_contract, run_contract]
  unfold traceSpec
  by_cases ht : totalLatency c ≤ t
  · simp [ht, h _ (by omega : t - totalLatency c ≤ t)]
  · simp [ht]

theorem runPrefix_length (c : Config) (input : Nat → Option Input) (n : Nat) :
    (runPrefix c input n).length = n := by
  simp [runPrefix]

theorem runPrefix_consistency (c : Config) (input other : Nat → Option Input) (n : Nat)
    (h : ∀ k, k < n → input k = other k) : runPrefix c input n = runPrefix c other n := by
  unfold runPrefix
  apply List.map_congr_left
  intro t ht
  apply run_prefix_consistency
  intro k hk
  exact h k (by have := List.mem_range.mp ht; omega)

theorem runLanes_contract {n : Nat} (c : Config)
    (input : Nat → Option (Fin n → Input)) (t : Nat) (lane : Fin n) :
    runLanes c input t lane =
      if totalLatency c ≤ t then
        (input (t - totalLatency c)).map fun values =>
          ⟨t - totalLatency c, multiplySpec (values lane)⟩
      else none := by
  unfold runLanes
  rw [run_contract]
  simp [traceSpec, Option.map_map, Function.comp_def]

def onesInput : Input := ⟨1, 1, 1, 1⟩

theorem productive_all_configurations (c : Config) (k : Nat) :
    run c (fun _ => some onesInput) (k + totalLatency c) = some ⟨k, ⟨0, 2⟩⟩ := by
  simpa [onesInput, multiplySpec] using
    run_delivery c (fun _ => some onesInput) k onesInput rfl

theorem productive_four_classes (m a k : Nat) :
    run ⟨0, 0⟩ (fun _ => some onesInput) k = some ⟨k, ⟨0, 2⟩⟩ ∧
    run ⟨m + 1, 0⟩ (fun _ => some onesInput) (k + m + 1) = some ⟨k, ⟨0, 2⟩⟩ ∧
    run ⟨0, a + 1⟩ (fun _ => some onesInput) (k + a + 1) = some ⟨k, ⟨0, 2⟩⟩ ∧
    run ⟨m + 1, a + 1⟩ (fun _ => some onesInput) (k + (m + 1) + (a + 1)) =
      some ⟨k, ⟨0, 2⟩⟩ := by
  exact ⟨by simpa [totalLatency] using productive_all_configurations ⟨0, 0⟩ k,
    by simpa [totalLatency, Nat.add_assoc] using productive_all_configurations ⟨m + 1, 0⟩ k,
    by simpa [totalLatency, Nat.add_assoc] using productive_all_configurations ⟨0, a + 1⟩ k,
    by simpa [totalLatency, Nat.add_assoc] using productive_all_configurations ⟨m + 1, a + 1⟩ k⟩

theorem first_output_boundary (c : Config) (h : 0 < totalLatency c) :
    run c (fun _ => some onesInput) (totalLatency c - 1) = none ∧
    run c (fun _ => some onesInput) (totalLatency c) = some ⟨0, ⟨0, 2⟩⟩ := by
  exact ⟨run_startup c _ _ (by omega),
    by simpa using productive_all_configurations c 0⟩

theorem equal_payload_distinct_events (c : Config) (k : Nat) :
    run c (fun _ => some onesInput) (k + totalLatency c) = some ⟨k, ⟨0, 2⟩⟩ ∧
    run c (fun _ => some onesInput) (k + 1 + totalLatency c) = some ⟨k + 1, ⟨0, 2⟩⟩ ∧
    k ≠ k + 1 := by
  exact ⟨productive_all_configurations c k,
    productive_all_configurations c (k + 1), by omega⟩

end Casper.Cmult4bitSl

namespace Casper.Cmult4bitSl
namespace Simulink
open Casper.Simulink

/-- Input order is real A, imaginary A, real B, imaginary B. -/
def inputs : Ports := bus (Fin 4) (signedTy 4 3)

def outputs : Ports := bus (Fin 2) (signedTy 9 6)

def encode (x : Stream inputs) (t : Nat) : Option Input :=
  some ⟨((x t).data (0 : Fin 4)).toInt, ((x t).data (1 : Fin 4)).toInt,
    ((x t).data (2 : Fin 4)).toInt, ((x t).data (3 : Fin 4)).toInt⟩

def frame (x : Stream inputs) : Option (Sample Output) → PortFrame outputs
  | none => ⟨fun _ => 0, false⟩
  | some e => ⟨fun i => BitVec.ofInt 9
      (if i.val = 0 then e.value.real else e.value.imag), (x e.origin).sync⟩

def block (c : Config) : SimulinkBlock inputs outputs :=
  ⟨fun x t => frame x (execute c (encode x) t)⟩

theorem spec (c : Config) :
    Spec (block c) (fun x t => frame x (traceSpec c (encode x) t)) := by
  intro x
  funext t
  simp only [block, execute_contract]

theorem sync (c : Config) : SyncContract (block c) (totalLatency c) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec c x]
  funext t
  simp only [pulses, shift, traceSpec]
  split <;> rfl

end Simulink
end Casper.Cmult4bitSl
