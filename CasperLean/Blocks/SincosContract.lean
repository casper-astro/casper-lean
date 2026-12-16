import CasperLean.Blocks.SincosModel
import CasperLean.Blocks.SincosNumerics
import CasperLean.Core.Ports

/-!
# Complete execution contract for the represented `sincos` drawing

The source-order generator is interpreted by `run`/`outputAt`.  The public
specification uses direct input-history indexing and finite image functions;
it does not call the generator, list-ROM reader, register-chain evaluator, or
execution functions.  All histories and every natural observation time are
quantified.  Theorems concerning `referenceImages` additionally close the
mathematical reference coefficient and conversion construction.
-/

namespace Casper.Blocks.SincosFamily

theorem pipeline_eq_delaySpec (initial : β) (input : Nat → β) (d t : Nat) :
    pipeline initial input d t = delaySpec initial input d t := by
  induction d generalizing t with
  | zero => simp [pipeline, delaySpec]
  | succ d ih =>
    cases t with
    | zero => simp [pipeline, delaySpec]
    | succ t => simpa [pipeline, delaySpec] using ih t

theorem pipeline_initial (initial : β) (input : Nat → β) (d : Nat) :
    pipeline initial input (d + 1) 0 = initial := rfl

theorem pipeline_transition (initial : β) (input : Nat → β) (d t : Nat) :
    pipeline initial input (d + 1) (t + 1) = pipeline initial input d t := rfl

theorem pipeline_zero_latency (initial : β) (input : Nat → β) (t : Nat) :
    pipeline initial input 0 t = input t := rfl

theorem pipeline_prefix (initial : β) (input other : Nat → β) (d t T : Nat)
    (ht : t ≤ T) (h : ∀ s, s ≤ T → input s = other s) :
    pipeline initial input d t = pipeline initial other d t := by
  rw [pipeline_eq_delaySpec, pipeline_eq_delaySpec]
  unfold delaySpec
  split
  · rfl
  · exact h (t - d) (by omega)

@[simp] theorem makeROM_length (c : Config) (images : Images c) (name : String)
    (w : Waveform) :
    (makeROM c images name w).contents.length = 2 ^ c.depthBits := by
  simp [makeROM]

@[simp] theorem makeROM_port (c : Config) (images : Images c) (name : String)
    (w : Waveform) : (makeROM c images name w).outputPort = dataPort c w := rfl

theorem makeROM_lookup (c : Config) (images : Images c) (name : String)
    (w : Waveform) (a : Nat) :
    (makeROM c images name w).contents[a]? =
      if h : a < 2 ^ c.depthBits then some (images w ⟨a, h⟩).val else none := by
  by_cases ha : a < 2 ^ c.depthBits
  · have hal : a < (makeROM c images name w).contents.length := by simpa using ha
    rw [List.getElem?_eq_getElem hal]
    simp [makeROM, ha]
  · have hal : (makeROM c images name w).contents.length ≤ a := by
      simpa using Nat.le_of_not_gt ha
    rw [List.getElem?_eq_none hal]
    simp [ha]

theorem readROM_makeROM (c : Config) (images : Images c) (name : String)
    (w : Waveform) (ins : Inputs α) :
    readROM (makeROM c images name w) ins = coefficientSample c images ins w := by
  funext t
  unfold readROM coefficientSample
  simp only [makeROM]
  cases h : addressAt ins (thetaPort c) t with
  | none => simp
  | some a =>
    by_cases ha : a < 2 ^ c.depthBits
    · simp [ha, word]
    · simp [ha]

theorem evalPath_makeROM (c : Config) (images : Images c) (name : String)
    (w : Waveform) (ins : Inputs α) (initial : α) :
    evalPath (.rom (makeROM c images name w)) ins initial = dataSpec c images ins w := by
  funext t
  simp only [evalPath]
  rw [readROM_makeROM, pipeline_eq_delaySpec]
  rfl

theorem evalPath_sync (c : Config) (ins : Inputs α) (initial : α) :
    evalPath (.sync 1 1 c.latency) ins initial = syncSpec c ins initial := by
  funext t
  simp only [evalPath, pipeline_eq_delaySpec, delaySpec, syncSpec]
  split
  · rfl
  · cases h : syncAt ins 1 (t - c.latency) <;> simp [readSync, h]

/-- All requested public outputs, including absent ports and startup. -/
theorem outputAt_eq_publicSpec (c : Config) (images : Images c) (ins : Inputs α)
    (initial : α) (port t : Nat) :
    outputAt (generate c images) ins initial port t =
      publicSpec c images ins initial port t := by
  by_cases hd : c.depthBits = 0
  · simp [outputAt, generate, publicSpec, hd]
  · cases hm : c.mode <;> cases hs : c.handleSync <;>
      by_cases h1 : port = 1 <;> by_cases h2 : port = 2 <;> by_cases h3 : port = 3 <;>
      simp [outputAt, generate, publicSpec, hd, hm, hs, Path.port,
        hasSine, hasCosine, dataPort, inputBase, @eq_comm ℕ 1 port,
        @eq_comm ℕ 2 port, @eq_comm ℕ 3 port,
        h1, h2, h3, evalPath_makeROM, evalPath_sync]

/-- Complete finite trace equality, retaining source port labels and order. -/
theorem run_eq_specRun (c : Config) (images : Images c) (ins : Inputs α)
    (initial : α) (T : Nat) :
    run (generate c images) ins initial T = specRun c images ins initial T := by
  by_cases hd : c.depthBits = 0
  · simp [run, generate, specRun, publicPorts, hd]
  · cases hm : c.mode <;> cases hs : c.handleSync <;>
      simp [run, generate, specRun, publicPorts, publicSpec, hd, hm, hs,
        Path.port, hasSine, hasCosine, dataPort, inputBase,
        evalPath_makeROM, evalPath_sync]

theorem run_shape (c : Config) (images : Images c) (ins : Inputs α)
    (initial : α) (T : Nat) :
    (run (generate c images) ins initial T).map (fun x => (x.1, x.2.length)) =
      (publicPorts c).map (fun port => (port, T + 1)) := by
  rw [run_eq_specRun]
  simp [specRun, List.map_map]

theorem run_port_labels (c : Config) (images : Images c) (ins : Inputs α)
    (initial : α) (T : Nat) :
    (run (generate c images) ins initial T).map Prod.fst = publicPorts c := by
  rw [run_eq_specRun]
  simp [specRun, List.map_map, Function.comp_def]

theorem evalPath_prefix (path : Path) (ins other : Inputs α) (initial : α)
    (t T : Nat) (ht : t ≤ T)
    (h : ∀ port s, s ≤ T → ins port s = other port s) :
    evalPath path ins initial t = evalPath path other initial t := by
  cases path with
  | rom r =>
    apply pipeline_prefix _ _ _ r.latency t T ht
    intro s hs
    simp only [readROM, addressAt, h r.inputPort s hs]
  | sync port out latency =>
    apply pipeline_prefix _ _ _ latency t T ht
    intro s hs
    simp only [readSync, syncAt, h port s hs]

/-- Input agreement on a finite prefix suffices at every time in that prefix;
there is no dependence on a future clock or on a chosen simulation horizon. -/
theorem outputAt_prefix (drawing : Drawing) (ins other : Inputs α) (initial : α)
    (port t T : Nat) (ht : t ≤ T)
    (h : ∀ p s, s ≤ T → ins p s = other p s) :
    outputAt drawing ins initial port t = outputAt drawing other initial port t := by
  unfold outputAt
  cases hp : drawing.paths.find? (fun path => path.port == port) with
  | none => rfl
  | some path =>
    simpa using evalPath_prefix path ins other initial t T ht h

theorem outputAt_sine (c : Config) (images : Images c) (ins : Inputs α)
    (initial : α) (t : Nat) (hd : c.depthBits ≠ 0) (hm : hasSine c.mode = true) :
    outputAt (generate c images) ins initial (dataPort c .sine) t =
      dataSpec c images ins .sine t := by
  rw [outputAt_eq_publicSpec]
  cases hmode : c.mode <;> cases hs : c.handleSync <;>
    simp_all [publicSpec, hasSine, dataPort, inputBase]

theorem outputAt_cosine (c : Config) (images : Images c) (ins : Inputs α)
    (initial : α) (t : Nat) (hd : c.depthBits ≠ 0) (hm : hasCosine c.mode = true) :
    outputAt (generate c images) ins initial (dataPort c .cosine) t =
      dataSpec c images ins .cosine t := by
  rw [outputAt_eq_publicSpec]
  cases hmode : c.mode <;> cases hs : c.handleSync <;>
    simp_all [publicSpec, hasSine, hasCosine, dataPort, inputBase]

theorem outputAt_sync (c : Config) (images : Images c) (ins : Inputs α)
    (initial : α) (t : Nat) (hd : c.depthBits ≠ 0) (hs : c.handleSync = true) :
    outputAt (generate c images) ins initial 1 t = syncSpec c ins initial t := by
  rw [outputAt_eq_publicSpec]
  simp [publicSpec, hd, hs]

/-- Every reference coefficient and conversion is constructed internally; no
image-correctness hypothesis is needed for the reference-image corollary. -/
noncomputable def referenceImages (c : Config) (rounding : Rounding)
    (overflow : Overflow) : Images c := fun w k =>
  referenceWord (expression c w) c.bitWidth (binaryPoint c) rounding overflow k.val

theorem referenceImages_exact (c : Config) (rounding : Rounding) (overflow : Overflow)
    (w : Waveform) (k : Fin (2 ^ c.depthBits)) :
    referenceImages c rounding overflow w k =
      referenceWord (expression c w) c.bitWidth (binaryPoint c) rounding overflow k.val := rfl

/-- Exact numerical and timing formula for every active reference-image output.
Only nonempty drawing and output-selection premises are required. -/
theorem reference_output_formula (c : Config) (rounding : Rounding) (overflow : Overflow)
    (ins : Inputs α) (initial : α) (w : Waveform) (t : Nat)
    (hd : c.depthBits ≠ 0)
    (hm : (match w with | .sine => hasSine c.mode | .cosine => hasCosine c.mode) = true) :
    outputAt (generate c (referenceImages c rounding overflow)) ins initial (dataPort c w) t =
      if t < c.latency then some ⟨.data (word c 0), none⟩ else
        (addressAt ins (thetaPort c) (t - c.latency)).bind (fun a =>
          if a < 2 ^ c.depthBits then
            some ⟨.data (word c (referenceWord (expression c w) c.bitWidth
              (binaryPoint c) rounding overflow a).val), some (t - c.latency)⟩
          else none) := by
  cases w with
  | sine =>
    rw [outputAt_sine c _ ins initial t hd hm]
    rfl
  | cosine =>
    rw [outputAt_cosine c _ ins initial t hd hm]
    rfl

end Casper.Blocks.SincosFamily

namespace Casper.Blocks.SincosFamily
namespace Simulink
open Casper.Simulink

def inputs (c : Config) : Ports :=
  ⟨Fin (if c.depthBits = 0 then 0 else 1), fun _ => unsignedTy c.depthBits,
    c.depthBits != 0 && c.handleSync⟩

def outputs (c : Config) : Ports :=
  ⟨{w : Waveform // c.depthBits ≠ 0 ∧
      (match w with | .sine => hasSine c.mode | .cosine => hasCosine c.mode) = true},
    fun _ => signedTy c.bitWidth (binaryPoint c), (inputs c).hasSync⟩

def encode (c : Config) (x : Stream (inputs c)) : Inputs Bool :=
  portInputs c (fun t => if h : c.depthBits = 0 then none
    else some ((x t).data ⟨0, by simp [h]⟩).toNat) (fun t => some (x t).sync)

def frame (c : Config) (y : Nat → Option (Token Bool)) : PortFrame (outputs c) :=
  ⟨fun i => match y (dataPort c i.val) with
    | some ⟨.data v, _⟩ => BitVec.ofNat _ v.bits
    | _ => 0,
   match y 1 with
    | some ⟨.sync b, _⟩ => b
    | _ => false⟩

def block (c : Config) (images : Images c) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => frame c (fun p => outputAt (generate c images) (encode c x) false p t)⟩

theorem spec (c : Config) (images : Images c) :
    Spec (block c images) (fun x t =>
      frame c (fun p => publicSpec c images (encode c x) false p t)) := by
  intro x
  funext t
  exact congrArg (frame c) (funext fun p => outputAt_eq_publicSpec c images (encode c x) false p t)

theorem sync (c : Config) (images : Images c) (hd : c.depthBits ≠ 0)
    (hs : c.handleSync = true) : SyncContract (block c images) c.latency := by
  have hi : (inputs c).hasSync = true := by simp [inputs, hd, hs]
  refine ⟨hi, hi, fun x => ?_⟩
  funext t
  have ho : (outputs c).hasSync = true := hi
  have h : (t < c.latency) = (¬ c.latency ≤ t) := propext (by omega)
  by_cases ht : c.latency ≤ t <;>
    simp [pulses, PortFrame.sync, ho, block, frame, outputAt_sync c images _ _ t hd hs,
      syncSpec, shift, h, ht, syncAt, encode, portInputs, thetaPort, inputBase, hs]

end Simulink
end Casper.Blocks.SincosFamily
