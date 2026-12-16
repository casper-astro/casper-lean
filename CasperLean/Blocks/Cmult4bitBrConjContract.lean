import CasperLean.Blocks.Cmult4bitBrConjModel
import CasperLean.Core.Ports

/-!
Public complete-family contract for the finite-register source-graph model.

All traces are arbitrary unbounded sequences of simultaneous input samples.
The theorem covers every represented positive width split and every pair of
nonnegative integer delays. A sample-period tick is the timing unit. There is
no model-side enable/reset/valid port because the source exposes none. `none`
means no originating input sample has reached the output yet; it does not
mean that the physical output wires are electrically absent.
-/

namespace CasperLean.Cmult4bitBrConj

/-- The independent public value/timing contract. This specification never
calls the graph interpreter, the ROM image, or the state transition. -/
def publicSpec (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w) (t : Nat) :
    Option (Tagged Components) :=
  if totalLatency cfg ≤ t then
    some ⟨t - totalLatency cfg, rawSpec w (input (t - totalLatency cfg))⟩
  else none

/-- Principal theorem: exact output, exact originating sample, aligned real
and imaginary components, all startup ticks, and every subsequent tick. -/
theorem complete_contract (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w)
    (t : Nat) :
    run cfg w input t =
      if totalLatency cfg ≤ t then
        some ⟨t - totalLatency cfg, rawSpec w (input (t - totalLatency cfg))⟩
      else none := by
  rw [run_eq_staged, delay_run_exact]
  by_cases ha : cfg.addLatency ≤ t
  · rw [ite_eq_left ha]
    simp only [sumTrace, delay_run_exact]
    by_cases hm : cfg.multLatency ≤ t - cfg.addLatency
    · rw [ite_eq_left hm]
      have ht : totalLatency cfg ≤ t := by unfold totalLatency; omega
      have hi : t - cfg.addLatency - cfg.multLatency = t - totalLatency cfg := by
        unfold totalLatency
        omega
      simp only [productTrace, Option.map_some, mapTagged, source_graph_arithmetic,
        hi, ite_eq_left ht]
    · rw [ite_eq_right hm]
      have ht : ¬totalLatency cfg ≤ t := by unfold totalLatency; omega
      simp [ht]
  · rw [ite_eq_right ha]
    have ht : ¬totalLatency cfg ≤ t := by unfold totalLatency; omega
    simp [ht]

theorem run_refines_publicSpec (cfg : Config) (w : SplitWidth)
    (input : Nat → RawInputs w) : run cfg w input = publicSpec cfg w input := by
  funext t
  exact complete_contract cfg w input t

theorem startup (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w)
    (t : Nat) (h : t < totalLatency cfg) : run cfg w input t = none := by
  rw [complete_contract, ite_eq_right (by omega)]

theorem delivery (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w)
    (n : Nat) :
    run cfg w input (n + totalLatency cfg) = some ⟨n, rawSpec w (input n)⟩ := by
  have h : totalLatency cfg ≤ n + totalLatency cfg := by omega
  simpa [h] using complete_contract cfg w input (n + totalLatency cfg)

theorem output_origin (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w)
    (t : Nat) (out : Tagged Components) (h : run cfg w input t = some out) :
    out.origin + totalLatency cfg = t ∧ out.value = rawSpec w (input out.origin) := by
  rw [complete_contract] at h
  split at h
  next ht =>
    have he := Option.some.inj h
    rw [← he]
    constructor
    · change t - totalLatency cfg + totalLatency cfg = t
      omega
    · rfl
  next ht => contradiction

theorem no_loss (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w)
    (n : Nat) :
    ∃ t, run cfg w input t = some ⟨n, rawSpec w (input n)⟩ :=
  ⟨n + totalLatency cfg, delivery cfg w input n⟩

theorem delivery_unique (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w)
    (n t : Nat) (out : Tagged Components)
    (h : run cfg w input t = some out) (ho : out.origin = n) :
    t = n + totalLatency cfg := by
  have hi := (output_origin cfg w input t out h).1
  omega

theorem no_duplication (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w)
    (t₁ t₂ : Nat) (out₁ out₂ : Tagged Components)
    (h₁ : run cfg w input t₁ = some out₁) (h₂ : run cfg w input t₂ = some out₂)
    (hsame : out₁.origin = out₂.origin) : t₁ = t₂ := by
  have ho₁ := (output_origin cfg w input t₁ out₁ h₁).1
  have ho₂ := (output_origin cfg w input t₂ out₂ h₂).1
  omega

theorem strict_order (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w)
    (t₁ t₂ : Nat) (out₁ out₂ : Tagged Components)
    (h₁ : run cfg w input t₁ = some out₁) (h₂ : run cfg w input t₂ = some out₂)
    (ht : t₁ < t₂) : out₁.origin < out₂.origin := by
  have ho₁ := (output_origin cfg w input t₁ out₁ h₁).1
  have ho₂ := (output_origin cfg w input t₂ out₂ h₂).1
  omega

theorem no_spurious_output (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w)
    (t : Nat) :
    (∃ out, run cfg w input t = some out) ↔ totalLatency cfg ≤ t := by
  constructor
  · rintro ⟨out, h⟩
    have ho := (output_origin cfg w input t out h).1
    omega
  · intro h
    refine ⟨⟨t - totalLatency cfg, rawSpec w (input (t - totalLatency cfg))⟩, ?_⟩
    rw [complete_contract, ite_eq_left h]

/-- Every finite prefix of a longer trace has exactly the same observations.
This is a causality statement over sample identity, including equal payloads. -/
theorem finite_prefix_consistency (cfg : Config) (w : SplitWidth)
    (input₁ input₂ : Nat → RawInputs w) (t : Nat)
    (h : ∀ n, n ≤ t → input₁ n = input₂ n) :
    run cfg w input₁ t = run cfg w input₂ t := by
  rw [complete_contract, complete_contract]
  split
  next ht => rw [h (t - totalLatency cfg) (by omega)]
  next ht => rfl

theorem state_prefix_consistency (cfg : Config) (w : SplitWidth) (t : Nat)
    (input₁ input₂ : Nat → RawInputs w)
    (h : ∀ n, n < t → input₁ n = input₂ n) :
    execute cfg w input₁ t = execute cfg w input₂ t := by
  induction t generalizing input₁ input₂ with
  | zero => rfl
  | succ t ih =>
    have hp : ∀ n, n < t → input₁ n = input₂ n := by
      intro n hn
      exact h n (by omega)
    simp only [execute]
    rw [ih input₁ input₂ hp, h t (by omega)]

/-- A finite batch's final originating sample is delivered after the fixed
delay even when the continuing stream carries arbitrary filler samples. -/
theorem finite_batch_drain (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w)
    (size : Nat) (_hsize : 0 < size) :
    run cfg w input (size - 1 + totalLatency cfg) =
      some ⟨size - 1, rawSpec w (input (size - 1))⟩ :=
  delivery cfg w input (size - 1)

theorem exact_numeric_outputs (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w)
    (t : Nat) (out : Tagged Components) (h : run cfg w input t = some out) :
    -112 ≤ out.value.real ∧ out.value.real ≤ 128 ∧
      -120 ≤ out.value.imag ∧ out.value.imag ≤ 120 ∧
      decodeSigned9 (encodeSigned9 out.value.real) = out.value.real ∧
      decodeSigned9 (encodeSigned9 out.value.imag) = out.value.imag := by
  have hv := (output_origin cfg w input t out h).2
  have he := rawDatapath_contract w (input out.origin)
  have hb := rawDatapath_bounds w (input out.origin)
  have hs := output_storage_exact w (input out.origin)
  rw [hv, ← he]
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, hs.1, hs.2⟩

theorem nibble_complete_contract (cfg : Config) (input : Nat → NibbleInputs) (t : Nat) :
    run cfg ⟨3, by decide⟩ (fun n => asRawNibbles (input n)) t =
      if totalLatency cfg ≤ t then
        some ⟨t - totalLatency cfg, complexSpec (input (t - totalLatency cfg))⟩
      else none := by
  rw [complete_contract]
  split
  next ht =>
    have he (x : NibbleInputs) : rawSpec ⟨3, by decide⟩ (asRawNibbles x) = complexSpec x := by
      rw [← rawDatapath_contract, raw_nibble_agreement, nibbleDatapath_contract]
    rw [he]
  next ht => rfl

theorem two_pow_positive (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [Nat.pow_succ]; omega

def zeroRawInputs (w : SplitWidth) : RawInputs w :=
  ⟨⟨0, two_pow_positive _⟩, ⟨0, two_pow_positive _⟩,
   ⟨0, two_pow_positive _⟩, ⟨0, two_pow_positive _⟩⟩

theorem zeroRaw_spec (w : SplitWidth) : rawSpec w (zeroRawInputs w) = ⟨0, 0⟩ := by
  simp [rawSpec, zeroRawInputs, concatAddress, addressProduct, highNibble, lowNibble,
    signedNibble]

/-- A productive witness for every width split and every latency pair. -/
theorem productive_every_configuration (cfg : Config) (w : SplitWidth) (n : Nat) :
    run cfg w (fun _ => zeroRawInputs w) (n + totalLatency cfg) = some ⟨n, ⟨0, 0⟩⟩ := by
  simpa only [zeroRaw_spec] using delivery cfg w (fun _ => zeroRawInputs w) n

theorem equal_payload_distinct_events (cfg : Config) (w : SplitWidth)
    (payload : RawInputs w) (n : Nat) :
    run cfg w (fun _ => payload) (n + totalLatency cfg) = some ⟨n, rawSpec w payload⟩ ∧
    run cfg w (fun _ => payload) (n + 1 + totalLatency cfg) =
      some ⟨n + 1, rawSpec w payload⟩ ∧ n ≠ n + 1 := by
  exact ⟨delivery cfg w (fun _ => payload) n,
    delivery cfg w (fun _ => payload) (n + 1), by omega⟩

theorem default_one_tick (input : Nat → NibbleInputs) (n : Nat) :
    run defaultConfig ⟨3, by decide⟩ (fun t => asRawNibbles (input t)) (n + 1) =
      some ⟨n, complexSpec (input n)⟩ := by
  simpa [defaultConfig, totalLatency] using
    nibble_complete_contract defaultConfig input (n + 1)

/-- Zero ROM delay is represented as an ideal logical LUT. This theorem
asserts its model behavior without asserting vendor Block RAM legality. -/
theorem zero_latency_logical_model (w : SplitWidth) (input : Nat → RawInputs w) (t : Nat) :
    run ⟨0, 0⟩ w input t = some ⟨t, rawSpec w (input t)⟩ := by
  simpa [totalLatency] using complete_contract ⟨0, 0⟩ w input t

def initialRomValue (event : Option (Tagged Products)) : Products :=
  match event with
  | none => ⟨0, 0, 0, 0⟩
  | some x => x.value

theorem initial_rom_value_zero (cfg : Config) (i : Fin cfg.multLatency) :
    initialRomValue ((initialState cfg).rom i) = ⟨0, 0, 0, 0⟩ := by rfl

theorem initial_state_empty (cfg : Config) :
    (∀ i, (initialState cfg).rom i = none) ∧
      (∀ i, (initialState cfg).add i = none) := by
  exact ⟨fun _ => rfl, fun _ => rfl⟩

end CasperLean.Cmult4bitBrConj

namespace CasperLean.Cmult4bitBrConj
namespace Simulink
open Casper.Simulink

/-- Input order is real A, imaginary A, real B, imaginary B. -/
def inputs (w : SplitWidth) : Ports :=
  ⟨Fin 4, fun i => if i.val < 2 then packed (leftWidth w) else packed (rightWidth w), true⟩

def outputs : Ports := bus (Fin 2) (signedTy 9 6)

variable {w : SplitWidth}

def encode (x : Stream (inputs w)) (t : Nat) : RawInputs w :=
  ⟨((x t).data (0 : Fin 4)).toFin, ((x t).data (1 : Fin 4)).toFin,
    ((x t).data (2 : Fin 4)).toFin, ((x t).data (3 : Fin 4)).toFin⟩

def frame (x : Stream (inputs w)) : Option (Tagged Components) → PortFrame outputs
  | none => ⟨fun _ => 0, false⟩
  | some e => ⟨fun i => BitVec.ofInt 9
      (if i.val = 0 then e.value.real else e.value.imag), (x e.origin).sync⟩

def block (c : Config) (w : SplitWidth) : SimulinkBlock (inputs w) outputs :=
  ⟨fun x t => frame x (run c w (encode x) t)⟩

theorem spec (c : Config) (w : SplitWidth) :
    Spec (block c w) (fun x t => frame x (if totalLatency c ≤ t then
        some ⟨t - totalLatency c, rawSpec w (encode x (t - totalLatency c))⟩ else none)) := by
  intro x
  funext t
  simp only [block, complete_contract]

theorem sync (c : Config) (w : SplitWidth) : SyncContract (block c w) (totalLatency c) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec c w x]
  funext t
  simp only [pulses, shift]
  split <;> rfl

end Simulink
end CasperLean.Cmult4bitBrConj
