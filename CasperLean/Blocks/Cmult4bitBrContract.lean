import CasperLean.Blocks.Cmult4bitBrSemantics
import CasperLean.Core.Ports

/-!
Complete unbounded-history contract for the source-routed four-ROM circuit.
The theorem first composes the independent ROM and AddSub execution, then
uses the proved bridge from simultaneous finite-register updates to streams.
Event indices distinguish equal-valued inputs. There is no environmental
fairness premise: every clock supplies one input and the circuit cannot stall.
-/
namespace Casper.Cmult4bitBr

/-- All source-routed paths produce the independent value at their common event. -/
theorem execute_correct (c : Config) (input : History) (t : Nat) :
    execute c input t = specification c input t := by
  by_cases ready : latency c ≤ t
  · have ha : c.addLatency ≤ t := by unfold latency at ready; omega
    have hm : c.multLatency ≤ t - c.addLatency := by unfold latency at ready; omega
    have ht : t - c.addLatency - c.multLatency = t - latency c := by
      unfold latency
      omega
    simp only [execute, adderStream, delay, ite_eq_left ha, adderInput, romStream,
      ite_eq_left hm, combinePackets_same, pairPackets_same, specification, ite_eq_left ready]
    change some (t - c.addLatency - c.multLatency,
        routedValue (input (t - c.addLatency - c.multLatency))) =
      some (t - latency c, specValue (input (t - latency c)))
    rw [ht, routedValue_eq_spec]
  · by_cases ha : c.addLatency ≤ t
    · have hm : ¬ c.multLatency ≤ t - c.addLatency := by
        unfold latency at ready
        omega
      simp [execute, adderStream, delay, ha, adderInput, romStream, hm,
        combinePackets, pairPackets, specification, ready]
    · simp [execute, adderStream, delay, ha, pairPackets, specification, ready]

/-- Principal public-output contract; the state clauses are a separate theorem suite. -/
theorem complete_contract (c : Config) (input : History) (t : Nat) :
    runOutput c input t = specification c input t := by
  rw [runOutput_eq_execute, execute_correct]

/-- Absence denotes unfilled event provenance, not a physical valid pin. -/
theorem startup (c : Config) (input : History) (t : Nat) :
    runOutput c input t = none ↔ t < latency c := by
  rw [complete_contract]
  by_cases h : latency c ≤ t
  · simp [specification, h, Nat.not_lt.mpr h]
  · have ht : t < latency c := by omega
    simp [specification, h, ht]

/-- Each event is delivered at exactly its fixed clock offset. -/
theorem delivery (c : Config) (input : History) (event : Nat) :
    runOutput c input (event + latency c) = some (event, specValue (input event)) := by
  rw [complete_contract]
  simp [specification]

/-- This characterization includes output value, event identity, and exact timing. -/
theorem delivery_iff (c : Config) (input : History) (t event : Nat) (value : ComplexWord) :
    runOutput c input t = some (event, value) ↔
      t = event + latency c ∧ value = specValue (input event) := by
  constructor
  · intro hout
    rw [complete_contract] at hout
    unfold specification at hout
    split at hout
    · rename_i ready
      have hp := Option.some.inj hout
      have he : t - latency c = event := congrArg Prod.fst hp
      have hv : specValue (input (t - latency c)) = value := congrArg Prod.snd hp
      exact ⟨by omega, by simpa only [he] using hv.symm⟩
    · simp at hout
  · rintro ⟨rfl, rfl⟩
    exact delivery c input event

/-- Every input event has an output; no condition on its payload is needed. -/
theorem no_loss (c : Config) (input : History) (event : Nat) :
    ∃ value, runOutput c input (event + latency c) = some (event, value) :=
  ⟨specValue (input event), delivery c input event⟩

/-- An input event cannot be delivered twice, even when payload values coincide. -/
theorem no_duplication (c : Config) (input : History) (t u event : Nat)
    (x y : ComplexWord)
    (hx : runOutput c input t = some (event, x))
    (hy : runOutput c input u = some (event, y)) : t = u ∧ x = y := by
  have htx := (delivery_iff c input t event x).mp hx
  have hty := (delivery_iff c input u event y).mp hy
  exact ⟨htx.1.trans hty.1.symm, htx.2.trans hty.2.symm⟩

/-- Strict input-event order is preserved at the output. -/
theorem no_reordering (c : Config) (input : History) (t u e f : Nat)
    (x y : ComplexWord)
    (hx : runOutput c input t = some (e, x))
    (hy : runOutput c input u = some (f, y)) (hef : e < f) : t < u := by
  have ht := ((delivery_iff c input t e x).mp hx).1
  have hu := ((delivery_iff c input u f y).mp hy).1
  omega

/-- Unconditional bounded progress for each supplied event. -/
theorem progress (c : Config) (input : History) (event : Nat) :
    ∃ t value, event ≤ t ∧ t ≤ event + latency c ∧
      runOutput c input t = some (event, value) := by
  exact ⟨event + latency c, specValue (input event), by omega, by omega,
    delivery c input event⟩

/-- Every delivered output fits signed nine bits exactly at binary point six. -/
theorem delivered_numerics (c : Config) (input : History) (t event : Nat)
    (value : ComplexWord) (hout : runOutput c input t = some (event, value)) :
    ((-120 ≤ value.real ∧ value.real ≤ 120) ∧
      (-112 ≤ value.imag ∧ value.imag ≤ 128)) ∧
      decode9 (encode9 value.real) = value.real ∧
      decode9 (encode9 value.imag) = value.imag := by
  have hv := ((delivery_iff c input t event value).mp hout).2
  have hb := specValue_bounds (input event)
  rw [← hv] at hb
  exact ⟨hb, decode9_encode9 _ (by omega) (by omega),
    decode9_encode9 _ (by omega) (by omega)⟩

/-- Any two histories agreeing through this clock have the same observation. -/
theorem causal (c : Config) (left right : History) (t : Nat)
    (agree : ∀ s, s ≤ t → left s = right s) :
    runOutput c left t = runOutput c right t := by
  rw [complete_contract, complete_contract]
  unfold specification
  by_cases h : latency c ≤ t
  · rw [ite_eq_left h, ite_eq_left h, agree (t - latency c) (by omega)]
  · rw [ite_eq_right h, ite_eq_right h]

/-- A finite prefix is obtained from the same simultaneous-update run. -/
def runPrefix (c : Config) (input : History) (length : Nat) : List (Packet ComplexWord) :=
  (List.range length).map (runOutput c input)

theorem prefix_length (c : Config) (input : History) (length : Nat) :
    (runPrefix c input length).length = length := by simp [runPrefix]

/-- The full finite prefix satisfies the independent contract, for every length. -/
theorem prefix_contract (c : Config) (input : History) (length : Nat) :
    runPrefix c input length = (List.range length).map (specification c input) := by
  have h : runOutput c input = specification c input := funext (complete_contract c input)
  simp only [runPrefix, h]

theorem prefix_succ (c : Config) (input : History) (length : Nat) :
    runPrefix c input (length + 1) = runPrefix c input length ++ [runOutput c input length] := by
  simp [runPrefix, List.range_succ]

/-- Extending the run cannot alter, remove, or duplicate an earlier observation. -/
theorem prefix_extension (c : Config) (input : History) (length extra : Nat) :
    ∃ suffix, runPrefix c input (length + extra) = runPrefix c input length ++ suffix := by
  induction extra with
  | zero => exact ⟨[], by simp⟩
  | succ extra ih =>
    obtain ⟨suffix, hs⟩ := ih
    refine ⟨suffix ++ [runOutput c input (length + extra)], ?_⟩
    rw [show length + (extra + 1) = (length + extra) + 1 by omega, prefix_succ, hs]
    simp only [List.append_assoc]

theorem prefix_consistency (c : Config) (input : History) (short long : Nat)
    (h : short ≤ long) :
    ∃ suffix, runPrefix c input long = runPrefix c input short ++ suffix := by
  have hl : long = short + (long - short) := by omega
  rw [hl]
  exact prefix_extension c input short (long - short)

/-- Metadata is erased by the source Reinterpret blocks before ROM addressing. -/
def runWords (c : Config) (input : Nat → InputWords) (t : Nat) : Packet ComplexWord :=
  runOutput c (fun s => eraseMetadata (input s)) t

theorem metadata_history_irrelevant (c : Config) (left right : Nat → InputWords) (t : Nat)
    (agree : ∀ s, s ≤ t → eraseMetadata (left s) = eraseMetadata (right s)) :
    runWords c left t = runWords c right t := by
  exact causal c _ _ t agree

/-- Every latency class has a legal history delivering a nonzero value forever. -/
theorem productive_configuration (c : Config) :
    ∃ input : History, ∀ event,
      runOutput c input (event + latency c) = some (event, ⟨1, 0⟩) := by
  refine ⟨fun _ => unitSample, ?_⟩
  intro event
  have hv : specValue unitSample = ⟨1, 0⟩ :=
    (circuitValue_eq_spec unitSample).symm.trans unitSample_value
  simpa only [hv] using delivery c (fun _ => unitSample) event

/-- The source default fills for one clock, then delivers the first input event. -/
theorem default_latency_witness :
    runOutput defaultConfig (fun _ => unitSample) 0 = none ∧
    runOutput defaultConfig (fun _ => unitSample) 1 = some (0, ⟨1, 0⟩) := by
  constructor
  · rw [complete_contract]
    simp [specification, defaultConfig, latency]
  · have h := delivery defaultConfig (fun _ => unitSample) 0
    have hv : specValue unitSample = ⟨1, 0⟩ :=
      (circuitValue_eq_spec unitSample).symm.trans unitSample_value
    simpa only [defaultConfig, latency, Nat.zero_add, hv] using h

/-- Both zero-latency stages bypass their empty register banks. -/
theorem zero_latency_witness (input : History) (t : Nat) :
    runOutput ⟨0, 0⟩ input t = some (t, specValue (input t)) := by
  rw [complete_contract]
  simp [specification, latency]

/-- Nine-bit headroom remains observable after every supported latency pair. -/
theorem headroom_delivery (c : Config) (event : Nat) :
    runOutput c (fun _ => headroomSample) (event + latency c) =
      some (event, ⟨0, 128⟩) := by
  have hv : specValue headroomSample = ⟨0, 128⟩ :=
    (circuitValue_eq_spec headroomSample).symm.trans headroom_witness.1
  simpa only [hv] using delivery c (fun _ => headroomSample) event

/-- The ordinary product has negative real part for i times i at every latency. -/
theorem sign_delivery (c : Config) (event : Nat) :
    runOutput c (fun _ => signSample) (event + latency c) =
      some (event, ⟨-1, 0⟩) := by
  have hv : specValue signSample = ⟨-1, 0⟩ :=
    (circuitValue_eq_spec signSample).symm.trans nonconjugating_sign_witness
  simpa only [hv] using delivery c (fun _ => signSample) event

/-- The unchanged SLX mask's conjugated second factor still predicts +1 for i times i. -/
theorem mask_factor_disagreement (c : Config) (event : Nat) :
    runOutput c (fun _ => signSample) (event + latency c) = some (event, ⟨-1, 0⟩) ∧
    multiplyComplex ⟨decode4 signSample.a, decode4 signSample.b⟩
      ⟨decode4 signSample.c, -(decode4 signSample.d)⟩ = ⟨1, 0⟩ :=
  ⟨sign_delivery c event, by decide⟩

/-- The corrected guide's two factors determine each delivered register result. -/
theorem documented_delivery (c : Config) (input : History) (event : Nat) :
    runOutput c input (event + latency c) =
      some (event, multiplyComplex
        ⟨decode4 (input event).a, decode4 (input event).b⟩
        ⟨decode4 (input event).c, decode4 (input event).d⟩) := by
  rw [delivery, (documented_product (input event)).1]
  rfl

/-- A nonzero bc term distinguishes ad+bc from ad-bc, independently of d. -/
theorem cross_term_delivery (c : Config) (event : Nat) (d : Nibble) :
    runOutput c (fun _ => ⟨0, 1, 1, d⟩) (event + latency c) =
      some (event, ⟨-(decode4 d), 1⟩) := by
  rw [delivery]
  simp [specValue, show decode4 0 = 0 from rfl, show decode4 1 = 1 from rfl]

/-- Representation bridge applied to every actual register-bank observation. -/
def runPackedOutput (c : Config) (input : History) (t : Nat) : Packet PackedComplex :=
  (runOutput c input t).map (fun p => (p.1, packComplex p.2))

/-- Exact packed execution, including startup, event identity, and fixed metadata. -/
theorem packed_execution (c : Config) (input : History) (t : Nat) :
    runPackedOutput c input t =
      if latency c ≤ t then
        some (t - latency c, packComplex (specValue (input (t - latency c)))) else none := by
  unfold runPackedOutput
  rw [complete_contract]
  by_cases ready : latency c ≤ t
  · simp [specification, ready]
  · simp [specification, ready]

theorem packed_delivery (c : Config) (input : History) (event : Nat) :
    runPackedOutput c input (event + latency c) =
      some (event, packComplex (specValue (input event))) := by
  unfold runPackedOutput
  rw [delivery]
  rfl

/-- Decode the actual public words in guide port order, retaining the event tag. -/
theorem documented_ports (c : Config) (input : History) (event : Nat) :
    (runPackedOutput c input (event + latency c)).map
      (fun p => (p.1, decodePacked p.2)) =
    some (event, ⟨decode4 (input event).a * decode4 (input event).c -
                    decode4 (input event).b * decode4 (input event).d,
                  decode4 (input event).a * decode4 (input event).d +
                    decode4 (input event).b * decode4 (input event).c⟩) := by
  rw [packed_delivery]
  simp only [Option.map_some, packComplex_spec_exact]
  rw [(documented_product (input event)).1, (documented_product (input event)).2]

/-- Every successful packed observation carries the proved signed9/binpoint6 format. -/
theorem packed_metadata (c : Config) (input : History) (t event : Nat)
    (value : PackedComplex)
    (hout : runPackedOutput c input t = some (event, value)) :
    value.format = outputFormat := by
  rw [packed_execution] at hout
  split at hout
  · have hp := Option.some.inj hout
    have hv : packComplex (specValue (input (t - latency c))) = value :=
      congrArg Prod.snd hp
    rw [← hv]
    rfl
  · simp at hout

/-- Decoding every successful packed observation returns the exact independent value. -/
theorem packed_output_exact (c : Config) (input : History) (t event : Nat)
    (value : PackedComplex)
    (hout : runPackedOutput c input t = some (event, value)) :
    decodePacked value = specValue (input event) := by
  rw [packed_execution] at hout
  split at hout
  · have hp := Option.some.inj hout
    have he : t - latency c = event := congrArg Prod.fst hp
    have hv : packComplex (specValue (input (t - latency c))) = value :=
      congrArg Prod.snd hp
    rw [← hv, packComplex_spec_exact, he]
  · simp at hout

end Casper.Cmult4bitBr

namespace Casper.Cmult4bitBr
namespace Simulink
open Casper.Simulink

/-- Input order is real A, imaginary A, real B, imaginary B. -/
def inputs : Ports := bus (Fin 4) (signedTy 4 3)

def outputs : Ports := bus (Fin 2) (signedTy 9 6)

def encode (x : Stream inputs) : History := fun t =>
  ⟨((x t).data (0 : Fin 4)).toFin, ((x t).data (1 : Fin 4)).toFin,
    ((x t).data (2 : Fin 4)).toFin, ((x t).data (3 : Fin 4)).toFin⟩

def frame (x : Stream inputs) : Packet ComplexWord → PortFrame outputs
  | none => ⟨fun _ => 0, false⟩
  | some e => ⟨fun i => BitVec.ofInt 9
      (if i.val = 0 then e.2.real else e.2.imag), (x e.1).sync⟩

def block (c : Config) : SimulinkBlock inputs outputs :=
  ⟨fun x t => frame x (runOutput c (encode x) t)⟩

theorem spec (c : Config) :
    Spec (block c) (fun x t => frame x (specification c (encode x) t)) := by
  intro x
  funext t
  simp only [block, complete_contract]

theorem sync (c : Config) : SyncContract (block c) (latency c) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec c x]
  funext t
  simp only [pulses, shift, specification]
  split <;> rfl

end Simulink
end Casper.Cmult4bitBr
