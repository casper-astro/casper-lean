import CasperLean.Blocks.LoOscModel
import CasperLean.Core.Ports

/-!
# Complete contract of the represented `lo_osc` family

All results quantify over every positive counter/output width, every signed
start and step, all nonnegative ROM latencies, every resolved finite image, and
arbitrary reset histories. Counter correctness and ROM list/register-chain
correctness are proved dependencies, not semantic premises.
-/

namespace Casper.Blocks.LoOscFamily

theorem child_word (c : Config) (bits : Nat) :
    SincosFamily.word (childConfig c) bits = word c bits := rfl

theorem child_coefficientSample (c : Config) (images : Images c) (reset : Reset)
    (w : SincosFamily.Waveform) (t : Nat) :
    SincosFamily.coefficientSample (childConfig c) images (childInputs c reset) w t =
      some (sampleSpec c images reset w t) := by
  unfold SincosFamily.coefficientSample
  rw [childInputs_address, counterAddress_eq_specAddress]
  have hb := (specAddress c.width c.start c.step reset t).isLt
  simp [childConfig, hb, sampleSpec, SincosFamily.word, word,
    SincosFamily.binaryPoint, SincosFamily.coefficientBinPoint]

theorem child_dataSpec (c : Config) (images : Images c) (reset : Reset)
    (w : SincosFamily.Waveform) (t : Nat) :
    SincosFamily.dataSpec (childConfig c) images (childInputs c reset) w t =
      dataSpec c images reset w t := by
  change (if t < c.latency then some ⟨.data (word c 0), none⟩ else
    SincosFamily.coefficientSample (childConfig c) images (childInputs c reset)
      w (t - c.latency)) = _
  simp only [child_coefficientSample, dataSpec]

theorem child_publicSpec (c : Config) (images : Images c) (reset : Reset)
    (port t : Nat) :
    SincosFamily.publicSpec (childConfig c) images (childInputs c reset) () port t =
      publicSpec c images reset port t := by
  simp only [SincosFamily.publicSpec, child_dataSpec]
  have hw : c.width ≠ 0 := Nat.ne_of_gt c.width_pos
  by_cases h1 : port = 1 <;> by_cases h2 : port = 2 <;>
    simp [childConfig, SincosFamily.hasSine, SincosFamily.hasCosine,
      SincosFamily.dataPort, SincosFamily.inputBase, hw, publicSpec, h1, h2]

/-- Principal all-port, all-time refinement of the executable composed circuit
to the independent public history specification. It includes startup and
absent ports. No image-correctness or desired-output premise occurs. -/
theorem outputAt_eq_publicSpec (c : Config) (images : Images c) (reset : Reset)
    (port t : Nat) :
    outputAt (generate c images) (portInputs reset) port t =
      publicSpec c images reset port t := by
  unfold outputAt
  rw [wiredInputs_generated]
  change SincosFamily.outputAt (SincosFamily.generate (childConfig c) images) (childInputs c reset) () port t = _
  rw [SincosFamily.outputAt_eq_publicSpec, child_publicSpec]

/-- Principal finite-trace refinement, for every horizon, with exact labels and
source order. This does not restrict the unbounded history theorem above. -/
theorem run_eq_specRun (c : Config) (images : Images c) (reset : Reset) (T : Nat) :
    run (generate c images) (portInputs reset) T = specRun c images reset T := by
  unfold run
  rw [wiredInputs_generated]
  change SincosFamily.run (SincosFamily.generate (childConfig c) images) (childInputs c reset) () T = _
  have hs : SincosFamily.publicSpec (childConfig c) images (childInputs c reset) () =
      publicSpec c images reset := by
    funext port t
    exact child_publicSpec c images reset port t
  rw [SincosFamily.run_eq_specRun, SincosFamily.specRun, hs]
  have hw : c.width ≠ 0 := Nat.ne_of_gt c.width_pos
  simp [SincosFamily.publicPorts, childConfig, hw, SincosFamily.dataPort, SincosFamily.inputBase,
    specRun]

theorem run_shape (c : Config) (images : Images c) (reset : Reset) (T : Nat) :
    (run (generate c images) (portInputs reset) T).map
      (fun row => (row.1, row.2.length)) = [(1, T + 1), (2, T + 1)] := by
  rw [run_eq_specRun]
  simp [specRun]

theorem output_sin (c : Config) (images : Images c) (reset : Reset) (t : Nat) :
    outputAt (generate c images) (portInputs reset) 1 t =
      dataSpec c images reset .sine t := by
  rw [outputAt_eq_publicSpec]
  simp [publicSpec]

theorem output_cos (c : Config) (images : Images c) (reset : Reset) (t : Nat) :
    outputAt (generate c images) (portInputs reset) 2 t =
      dataSpec c images reset .cosine t := by
  rw [outputAt_eq_publicSpec]
  simp [publicSpec]

theorem output_absent (c : Config) (images : Images c) (reset : Reset)
    (port t : Nat) (h1 : port ≠ 1) (h2 : port ≠ 2) :
    outputAt (generate c images) (portInputs reset) port t = none := by
  rw [outputAt_eq_publicSpec]
  simp [publicSpec, h1, h2]

def waveformPort : SincosFamily.Waveform → Nat
  | .sine => 1
  | .cosine => 2

theorem output_waveform (c : Config) (images : Images c) (reset : Reset)
    (w : SincosFamily.Waveform) (t : Nat) :
    outputAt (generate c images) (portInputs reset) (waveformPort w) t =
      dataSpec c images reset w t := by
  cases w
  · exact output_sin c images reset t
  · exact output_cos c images reset t

/-- Every request is delivered exactly latency clocks later, even if reset
occurs during those clocks. The result carries the original request identity. -/
theorem delivery (c : Config) (images : Images c) (reset : Reset)
    (w : SincosFamily.Waveform) (request : Nat) :
    outputAt (generate c images) (portInputs reset) (waveformPort w)
      (request + c.latency) = some (sampleSpec c images reset w request) := by
  rw [output_waveform]
  simp [dataSpec]

theorem startup (c : Config) (images : Images c) (reset : Reset)
    (w : SincosFamily.Waveform) (t : Nat) (h : t < c.latency) :
    outputAt (generate c images) (portInputs reset) (waveformPort w) t =
      some ⟨.data (word c 0), none⟩ := by
  rw [output_waveform]
  simp [dataSpec, h]

theorem zero_latency (c : Config) (images : Images c) (reset : Reset)
    (w : SincosFamily.Waveform) (t : Nat) (h : c.latency = 0) :
    outputAt (generate c images) (portInputs reset) (waveformPort w) t =
      some (sampleSpec c images reset w t) := by
  rw [output_waveform]
  simp [dataSpec, h]

/-- Total operation needs only the already explicit advancing-clock domain.
No fairness assumption or future reset restriction is needed. -/
theorem always_produces (c : Config) (images : Images c) (reset : Reset)
    (w : SincosFamily.Waveform) (t : Nat) :
    ∃ token, outputAt (generate c images) (portInputs reset) (waveformPort w) t =
      some token := by
  rw [output_waveform]
  unfold dataSpec
  split <;> exact ⟨_, rfl⟩

theorem origin_formula (c : Config) (images : Images c) (reset : Reset)
    (w : SincosFamily.Waveform) (t : Nat) :
    SincosFamily.originOf (outputAt (generate c images) (portInputs reset) (waveformPort w) t) =
      if t < c.latency then none else some (t - c.latency) := by
  rw [output_waveform]
  unfold dataSpec
  split <;> rfl

theorem pair_aligned (c : Config) (images : Images c) (reset : Reset) (t : Nat) :
    SincosFamily.originOf (outputAt (generate c images) (portInputs reset) 1 t) =
    SincosFamily.originOf (outputAt (generate c images) (portInputs reset) 2 t) := by
  exact (origin_formula c images reset .sine t).trans
    (origin_formula c images reset .cosine t).symm

/-- Event identity cannot be hidden by equal ROM payloads. Each request identity
occurs at exactly one output clock on each output path. -/
theorem unique_delivery_time (c : Config) (images : Images c) (reset : Reset)
    (w : SincosFamily.Waveform) (request t : Nat) :
    SincosFamily.originOf (outputAt (generate c images) (portInputs reset) (waveformPort w) t) =
      some request ↔ t = request + c.latency := by
  rw [origin_formula]
  split <;> simp_all <;> omega

theorem delivery_order (c : Config) (a b : Nat) :
    a + c.latency < b + c.latency ↔ a < b := by omega

theorem word_format (c : Config) (bits : Nat) :
    (word c bits).width = c.bitWidth ∧
    (word c bits).binaryPoint = (c.bitWidth : Int) - 1 ∧
    (word c bits).signed = true := ⟨rfl, rfl, rfl⟩

theorem resolved_word_fits (c : Config) (images : Images c) (reset : Reset)
    (w : SincosFamily.Waveform) (t : Nat) :
    (images w (specAddress c.width c.start c.step reset t)).val < 2 ^ c.bitWidth :=
  (images w (specAddress c.width c.start c.step reset t)).isLt

theorem sampleSpec_prefix (c : Config) (images : Images c) (reset other : Reset)
    (w : SincosFamily.Waveform) (t : Nat) (h : ∀ k, k < t → reset k = other k) :
    sampleSpec c images reset w t = sampleSpec c images other w t := by
  have ha : specAddress c.width c.start c.step reset t =
      specAddress c.width c.start c.step other t := by
    rw [← counterAddress_eq_specAddress, ← counterAddress_eq_specAddress]
    exact counterAddress_prefix c.width c.start c.step reset other t h
  simp only [sampleSpec, ha]

/-- A reset at/after the contributing request cannot flush that request from
the ROM pipeline. All strict input prefixes determine consistent outputs. -/
theorem output_prefix (c : Config) (images : Images c) (reset other : Reset)
    (port t : Nat) (h : ∀ k, k < t - c.latency → reset k = other k) :
    outputAt (generate c images) (portInputs reset) port t =
      outputAt (generate c images) (portInputs other) port t := by
  rw [outputAt_eq_publicSpec, outputAt_eq_publicSpec]
  have hs := sampleSpec_prefix c images reset other SincosFamily.Waveform.sine (t - c.latency) h
  have hc := sampleSpec_prefix c images reset other SincosFamily.Waveform.cosine (t - c.latency) h
  simp only [publicSpec, dataSpec, hs, hc]

theorem reset_does_not_flush (c : Config) (images : Images c) (reset other : Reset)
    (w : SincosFamily.Waveform) (request : Nat)
    (h : ∀ k, k < request → reset k = other k) :
    outputAt (generate c images) (portInputs reset) (waveformPort w)
      (request + c.latency) =
    outputAt (generate c images) (portInputs other) (waveformPort w)
      (request + c.latency) := by
  rw [delivery, delivery, sampleSpec_prefix c images reset other w request h]

/-- Reset's first newly loaded request is at s+1, delivered at s+1+latency;
not at s+latency. This equation proves the priority from counter semantics. -/
theorem reset_first_phase (c : Config) (images : Images c) (reset : Reset)
    (w : SincosFamily.Waveform) (s : Nat) (h : reset s = true) :
    outputAt (generate c images) (portInputs reset) (waveformPort w)
      (s + 1 + c.latency) =
      some ⟨.data (word c (images w
        (counterAddress c.width c.start c.step (fun _ => true) 0)).val), some (s + 1)⟩ := by
  rw [delivery]
  have ha : specAddress c.width c.start c.step reset (s + 1) =
      counterAddress c.width c.start c.step (fun _ => true) 0 := by
    rw [← counterAddress_eq_specAddress]
    apply Fin.ext
    simp only [counterAddress_val, counter_reset c.width c.start c.step reset s h,
      counter_initial]
  simp [sampleSpec, ha]

/-- Principal contract suite for every running represented configuration.
The constituent theorems additionally expose format, numerical reference,
prefix causality, exact reset timing, and source structure. -/
theorem complete_contract (c : Config) (images : Images c) (reset : Reset) :
    (∀ port t, outputAt (generate c images) (portInputs reset) port t =
      publicSpec c images reset port t) ∧
    (∀ T, run (generate c images) (portInputs reset) T = specRun c images reset T) ∧
    (∀ w request, outputAt (generate c images) (portInputs reset) (waveformPort w)
      (request + c.latency) = some (sampleSpec c images reset w request)) ∧
    (∀ w request t,
      SincosFamily.originOf (outputAt (generate c images) (portInputs reset) (waveformPort w) t) =
        some request ↔ t = request + c.latency) ∧
    (∀ w t, ∃ token, outputAt (generate c images) (portInputs reset) (waveformPort w) t =
      some token) := by
  exact ⟨outputAt_eq_publicSpec c images reset, run_eq_specRun c images reset,
    delivery c images reset, unique_delivery_time c images reset,
    always_produces c images reset⟩

theorem empty_complete_contract (ins : PublicInputs) :
    (∀ port t, outputAt emptyCircuit ins port t = none) ∧
    (∀ T, run emptyCircuit ins T = []) ∧
    emptyCircuit.lookup.inputPorts = [] ∧ emptyCircuit.lookup.paths = [] ∧
    emptyCircuit.outputNames = [] := by
  exact ⟨empty_output ins, empty_run ins, rfl, rfl, rfl⟩

end Casper.Blocks.LoOscFamily

namespace Casper.Blocks.LoOscFamily
namespace Simulink
open Casper.Simulink

def inputs : Ports := syncOnly

def outputs (c : Config) : Ports :=
  bus SincosFamily.Waveform (signedTy c.bitWidth (c.bitWidth - 1 : Int))

/-- Sync resets the oscillator. The output marker follows the pre-edge ROM
request through the sine path, which has the same latency as cosine. -/
def frame (c : Config) (x : Stream inputs) (y : Nat → Option Token) :
    PortFrame (outputs c) :=
  ⟨fun w => match y (waveformPort w) with
    | some ⟨.data v, _⟩ => BitVec.ofNat _ v.bits
    | _ => 0,
   ((SincosFamily.originOf (y 1)).map (pulses x)).getD false⟩

def block (c : Config) (images : Images c) : SimulinkBlock inputs (outputs c) :=
  ⟨fun x t => frame c x (fun p => outputAt (generate c images) (portInputs (pulses x)) p t)⟩

theorem spec (c : Config) (images : Images c) :
    Spec (block c images) (fun x t => frame c x (fun p => publicSpec c images (pulses x) p t)) := by
  intro x
  funext t
  exact congrArg (frame c x) (funext fun p => (complete_contract c images (pulses x)).1 p t)

theorem sync (c : Config) (images : Images c) : SyncContract (block c images) c.latency := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec c images x]
  funext t
  change ((SincosFamily.originOf (publicSpec c images (pulses x) 1 t)).map
    (pulses x)).getD false = _
  simp only [publicSpec, dataSpec, shift, ↓reduceIte]
  repeat (first | split | rfl | omega)

end Simulink
end Casper.Blocks.LoOscFamily
