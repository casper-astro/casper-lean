import CasperLean.Blocks.DdsModel
import CasperLean.Core.Ports

/-!
# DDS parent refinement, state, identity, timing and progress

All child obligations are discharged by the accepted executable child proofs.
The generic refinement includes every lane count, empty-child output and
out-of-interface named lane. Constant and oscillator corollaries expose exact
values, arbitrary reset histories, initialization and all physical ROM stages.
-/

namespace Casper.Dds

theorem childOutput_eq_childSpec (child : Child) (lane : Nat) (reset : Reset)
    (waveform : Waveform) (t : Nat) :
    childOutput child lane reset waveform t = childSpec child lane reset waveform t := by
  cases child with
  | constant request resolved =>
      by_cases hz : request.nBits = 0 <;> cases waveform <;>
        simp [childOutput, childSpec, constantIndex, Casper.LoConst.output_presence, hz]
  | oscillator config images =>
      have hp : childPort waveform = Casper.Blocks.LoOscFamily.waveformPort waveform := by
        cases waveform <;> rfl
      simp only [childOutput, childSpec, hp, Casper.Blocks.LoOscFamily.output_waveform]
  | emptyOscillator => rfl

/-- The actual parent follows its driver; generated routing establishes the
source lane and waveform before the child refinement theorem is applied. -/
theorem outputAt_eq_publicSpec (lanes : Nat) (sync : Option Nat) (children : Nat → Child)
    (ins : Inputs) (port : Port) (t : Nat) :
    outputAt (generate lanes sync children) ins port t =
      publicSpec lanes children (sourceReset sync ins) port t := by
  by_cases h : port.lane < lanes <;>
    simp [outputAt, generate, routing, publicSpec, h, childOutput_eq_childSpec]

theorem run_eq_specRun (lanes : Nat) (sync : Option Nat) (children : Nat → Child)
    (ins : Inputs) (horizon : Nat) :
    run (generate lanes sync children) ins horizon =
      specRun lanes children (sourceReset sync ins) horizon := by
  have h : outputAt (generate lanes sync children) ins =
      publicSpec lanes children (sourceReset sync ins) := by
    funext port t
    exact outputAt_eq_publicSpec lanes sync children ins port t
  unfold run specRun
  rw [h]
  rfl

theorem output_absent_lane (lanes : Nat) (sync : Option Nat) (children : Nat → Child)
    (ins : Inputs) (port : Port) (t : Nat) (h : lanes ≤ port.lane) :
    outputAt (generate lanes sync children) ins port t = none := by
  rw [outputAt_eq_publicSpec]
  simp [publicSpec, Nat.not_lt.mpr h]

theorem run_shape (g : Circuit) (ins : Inputs) (horizon : Nat) :
    (run g ins horizon).map (fun row => (row.1, row.2.length)) =
      (publicPorts g.lanes).map (fun port => (port, horizon + 1)) := by
  simp [run, List.map_map, Function.comp_def]

theorem run_output_count (g : Circuit) (ins : Inputs) (horizon : Nat) :
    (run g ins horizon).length = 2 * g.lanes := by
  simp [run, publicPorts_length]

/-- Consistency of all finite prefixes follows from the unbounded observation
semantics. No horizon can affect an earlier child's state or word. -/
theorem run_prefix (g : Circuit) (ins : Inputs) (short long : Nat) (h : short ≤ long) :
    run g ins short = (run g ins long).map
      (fun row => (row.1, row.2.take (short + 1))) := by
  simp [run, List.map_map, Function.comp_def, ← List.map_take, List.take_range,
    Nat.min_eq_left (Nat.succ_le_succ h)]

/-- Principal generic composition contract. Its hypotheses are concrete
configuration data only: no child-correctness or desired-output premise. -/
theorem complete_contract (lanes : Nat) (sync : Option Nat) (children : Nat → Child)
    (ins : Inputs) :
    (∀ port t, outputAt (generate lanes sync children) ins port t =
      publicSpec lanes children (sourceReset sync ins) port t) ∧
    (∀ horizon, run (generate lanes sync children) ins horizon =
      specRun lanes children (sourceReset sync ins) horizon) ∧
    (∀ horizon, (run (generate lanes sync children) ins horizon).length = 2 * lanes) ∧
    (publicPorts lanes).Nodup := by
  exact ⟨outputAt_eq_publicSpec lanes sync children ins,
    run_eq_specRun lanes sync children ins,
    fun horizon => run_output_count (generate lanes sync children) ins horizon,
    publicPorts_nodup lanes⟩

theorem empty_complete_contract (ins : Inputs) :
    (∀ port t, outputAt emptyCircuit ins port t = none) ∧
    (∀ horizon, run emptyCircuit ins horizon = []) ∧
    emptyCircuit.syncPort = none ∧ publicPorts emptyCircuit.lanes = [] := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro port t
    simp [emptyCircuit, outputAt, generate, routing]
  · intro horizon
    rfl

def constantValue (resolved : Casper.LoConst.Resolved) : Waveform → Casper.HW.TV
  | .sine => Casper.LoConst.value resolved.sin
  | .cosine => Casper.LoConst.value resolved.cos

theorem constant_output (p : ConstantParams) (resolved : Nat → Casper.LoConst.Resolved)
    (ins : Inputs) (port : Port) (t : Nat) :
    outputAt (constantCircuit p resolved) ins port t =
      if port.lane < p.lanes ∧ p.nBits ≠ 0 then
        some (.constant port.lane t (constantValue (resolved port.lane) port.waveform))
      else none := by
  rw [constantCircuit, outputAt_eq_publicSpec]
  cases port with
  | mk lane waveform =>
      cases waveform <;>
        by_cases hl : lane < p.lanes <;> by_cases hz : p.nBits = 0 <;>
        simp [publicSpec, constantChildren, childSpec, constantRequest, constantValue, hl, hz]

theorem constant_input_independence (p : ConstantParams)
    (resolved : Nat → Casper.LoConst.Resolved) (ins other : Inputs) (port : Port) (t : Nat) :
    outputAt (constantCircuit p resolved) ins port t =
      outputAt (constantCircuit p resolved) other port t := by
  rw [constant_output, constant_output]

theorem constant_word_contract (p : ConstantParams)
    (resolved : Nat → Casper.LoConst.Resolved) (ins : Inputs)
    (lane t : Nat) (h : lane < p.lanes) (hw : 0 < p.nBits) :
    outputAt (constantCircuit p resolved) ins ⟨lane, .sine⟩ t =
      some (.constant lane t (Casper.LoConst.value (resolved lane).sin)) ∧
    outputAt (constantCircuit p resolved) ins ⟨lane, .cosine⟩ t =
      some (.constant lane t (Casper.LoConst.value (resolved lane).cos)) ∧
    (Casper.LoConst.value (resolved lane).sin).bits < 2 ^ (resolved lane).sin.ty.w ∧
    (Casper.LoConst.value (resolved lane).cos).bits < 2 ^ (resolved lane).cos.ty.w ∧
    (constantRequest p lane).nBits = p.nBits ∧
    (constantRequest p lane).phase = p.phase lane := by
  have hne : p.nBits ≠ 0 := by omega
  exact ⟨by simp [constant_output, constantValue, h, hne],
    by simp [constant_output, constantValue, h, hne],
    Casper.LoConst.constant_bits_lt _, Casper.LoConst.constant_bits_lt _, rfl, rfl⟩

theorem constant_origin (p : ConstantParams) (resolved : Nat → Casper.LoConst.Resolved)
    (ins : Inputs) (port : Port) (t : Nat) (h : port.lane < p.lanes) (hw : p.nBits ≠ 0) :
    originOf (outputAt (constantCircuit p resolved) ins port t) = some (port.lane, t) := by
  simp [constant_output, h, hw, originOf]

theorem constant_productive (p : ConstantParams) (resolved : Nat → Casper.LoConst.Resolved)
    (ins : Inputs) (port : Port) (t : Nat) (h : port.lane < p.lanes) (hw : p.nBits ≠ 0) :
    ∃ sample, outputAt (constantCircuit p resolved) ins port t = some sample := by
  simp [constant_output, h, hw]

theorem constant_unique_delivery (p : ConstantParams)
    (resolved : Nat → Casper.LoConst.Resolved) (ins : Inputs)
    (port : Port) (lane request t : Nat) (h : port.lane < p.lanes) (hw : p.nBits ≠ 0) :
    originOf (outputAt (constantCircuit p resolved) ins port t) = some (lane, request) ↔
      port.lane = lane ∧ t = request := by
  rw [constant_origin p resolved ins port t h hw]
  simp

/-- Every drawn Constant child and outport is stateless; the parent routing
adds no state, hidden enable, or delayed scheduling obligation. -/
theorem constant_child_stateless (p : ConstantParams)
    (resolved : Nat → Casper.LoConst.Resolved) (lane node : Nat) (block : Casper.HW.Prim)
    (h : (node, block) ∈
      (Casper.LoConst.full (constantRequest p lane) (resolved lane)).blocks) :
    block.stateful = false ∧ block.latency = 0 ∧
      (∀ k, block ≠ .inport k) ∧
      (∀ k, block = .outport k → k = 1 ∨ k = 2) :=
  Casper.LoConst.full_interface (constantRequest p lane) (resolved lane) node block h

theorem constant_decoded_codes (resolved : Nat → Casper.LoConst.Resolved) (lane : Nat)
    (hs : 0 < (resolved lane).sin.ty.w) (hc : 0 < (resolved lane).cos.ty.w) :
    (constantValue (resolved lane) .sine).val = Casper.LoConst.code (resolved lane).sin ∧
    (constantValue (resolved lane) .cosine).val = Casper.LoConst.code (resolved lane).cos :=
  ⟨Casper.LoConst.constant_decoded _ hs, Casper.LoConst.constant_decoded _ hc⟩

/-- This equality exposes the executed child, before applying its contract. -/
theorem oscillator_output_child (p : OscParams) (images : OscImages p) (reset : Reset)
    (port : Port) (t : Nat) (h : port.lane < p.lanes) :
    outputAt (oscillatorCircuit p images) (portInputs reset) port t =
      (Casper.Blocks.LoOscFamily.outputAt
        (Casper.Blocks.LoOscFamily.generate (oscChild p port.lane) (images port.lane))
        (Casper.Blocks.LoOscFamily.portInputs reset) (childPort port.waveform) t).map
          (Sample.oscillator port.lane) := by
  simp [outputAt, oscillatorCircuit, generate, routing, h, oscillatorChildren,
    childOutput, sourceReset_portInputs]

theorem oscillator_output_spec (p : OscParams) (images : OscImages p) (reset : Reset)
    (port : Port) (t : Nat) :
    outputAt (oscillatorCircuit p images) (portInputs reset) port t =
      if port.lane < p.lanes then
        (Casper.Blocks.LoOscFamily.dataSpec (oscChild p port.lane)
          (images port.lane) reset port.waveform t).map (Sample.oscillator port.lane)
      else none := by
  rw [oscillatorCircuit, outputAt_eq_publicSpec]
  simp [publicSpec, oscillatorChildren, childSpec, sourceReset_portInputs]

theorem oscillator_delivery (p : OscParams) (images : OscImages p) (reset : Reset)
    (port : Port) (request : Nat) (h : port.lane < p.lanes) :
    outputAt (oscillatorCircuit p images) (portInputs reset) port (request + p.latency) =
      some (.oscillator port.lane (Casper.Blocks.LoOscFamily.sampleSpec
        (oscChild p port.lane) (images port.lane) reset port.waveform request)) := by
  rw [oscillator_output_spec]
  simp [h, Casper.Blocks.LoOscFamily.dataSpec, oscChild]

theorem oscillator_startup (p : OscParams) (images : OscImages p) (reset : Reset)
    (port : Port) (t : Nat) (h : port.lane < p.lanes) (ht : t < p.latency) :
    outputAt (oscillatorCircuit p images) (portInputs reset) port t =
      some (.oscillator port.lane
        ⟨.data (Casper.Blocks.LoOscFamily.word (oscChild p port.lane) 0), none⟩) := by
  rw [oscillator_output_spec]
  simp [h, Casper.Blocks.LoOscFamily.dataSpec, oscChild, ht]

theorem oscillator_origin (p : OscParams) (images : OscImages p) (reset : Reset)
    (port : Port) (t : Nat) (h : port.lane < p.lanes) :
    originOf (outputAt (oscillatorCircuit p images) (portInputs reset) port t) =
      if t < p.latency then none else some (port.lane, t - p.latency) := by
  rw [oscillator_output_spec]
  by_cases ht : t < p.latency <;>
    simp [h, Casper.Blocks.LoOscFamily.dataSpec, oscChild, ht, originOf,
      Casper.Blocks.LoOscFamily.sampleSpec, Casper.Blocks.SincosFamily.originOf]

/-- Lane and request clock are both identified independently of equal words.
Each named output carries precisely one occurrence of each lane-clock event. -/
theorem oscillator_unique_delivery (p : OscParams) (images : OscImages p) (reset : Reset)
    (port : Port) (lane request t : Nat) (h : port.lane < p.lanes) :
    originOf (outputAt (oscillatorCircuit p images) (portInputs reset) port t) =
      some (lane, request) ↔ port.lane = lane ∧ t = request + p.latency := by
  rw [oscillator_origin p images reset port t h]
  split <;> simp_all <;> omega

theorem oscillator_delivery_order (p : OscParams) (a b : Nat) :
    a + p.latency < b + p.latency ↔ a < b := by omega

theorem oscillator_pair_and_lane_alignment (p : OscParams) (images : OscImages p)
    (reset : Reset) (a b : Port) (t : Nat) (ha : a.lane < p.lanes) (hb : b.lane < p.lanes) :
    (originOf (outputAt (oscillatorCircuit p images) (portInputs reset) a t)).map Prod.snd =
      (originOf (outputAt (oscillatorCircuit p images) (portInputs reset) b t)).map Prod.snd := by
  rw [oscillator_origin p images reset a t ha, oscillator_origin p images reset b t hb]
  split <;> rfl

theorem oscillator_always_produces (p : OscParams) (images : OscImages p) (reset : Reset)
    (port : Port) (t : Nat) (h : port.lane < p.lanes) :
    ∃ sample, outputAt (oscillatorCircuit p images) (portInputs reset) port t = some sample := by
  rw [oscillator_output_spec]
  simp only [h, ite_true, Casper.Blocks.LoOscFamily.dataSpec]
  split <;> exact ⟨_, rfl⟩

theorem oscillator_prefix (p : OscParams) (images : OscImages p) (reset other : Reset)
    (port : Port) (t : Nat)
    (h : ∀ k, k < t - p.latency → reset k = other k) :
    outputAt (oscillatorCircuit p images) (portInputs reset) port t =
      outputAt (oscillatorCircuit p images) (portInputs other) port t := by
  by_cases hl : port.lane < p.lanes
  · rw [oscillator_output_child p images reset port t hl,
      oscillator_output_child p images other port t hl]
    congr 1
    exact Casper.Blocks.LoOscFamily.output_prefix (oscChild p port.lane)
      (images port.lane) reset other (childPort port.waveform) t h
  · simp [oscillator_output_spec, hl]

theorem oscillator_reset_does_not_flush (p : OscParams) (images : OscImages p)
    (reset other : Reset) (port : Port) (request : Nat)
    (h : ∀ k, k < request → reset k = other k) :
    outputAt (oscillatorCircuit p images) (portInputs reset) port (request + p.latency) =
      outputAt (oscillatorCircuit p images) (portInputs other) port (request + p.latency) := by
  apply oscillator_prefix
  simpa using h

theorem oscillator_reset_first_phase (p : OscParams) (images : OscImages p) (reset : Reset)
    (port : Port) (s : Nat) (hl : port.lane < p.lanes) (h : reset s = true) :
    outputAt (oscillatorCircuit p images) (portInputs reset) port (s + 1 + p.latency) =
      some (.oscillator port.lane
        ⟨.data (Casper.Blocks.LoOscFamily.word (oscChild p port.lane)
          (images port.lane port.waveform
            (Casper.Blocks.LoOscFamily.counterAddress p.width (p.start port.lane)
              p.step (fun _ => true) 0)).val), some (s + 1)⟩) := by
  rw [oscillator_output_child p images reset port _ hl]
  have hp : childPort port.waveform = Casper.Blocks.LoOscFamily.waveformPort port.waveform := by
    cases port.waveform <;> rfl
  simpa only [oscChild, hp, Option.map_some] using
    congrArg (Option.map (Sample.oscillator port.lane))
      (Casper.Blocks.LoOscFamily.reset_first_phase (oscChild p port.lane)
        (images port.lane) reset port.waveform s h)

/-- All counter states and every physically present ROM register stage follow
the actual child interpreters. The last stage is the routed parent output. -/
theorem oscillator_complete_state (p : OscParams) (images : OscImages p) (reset : Reset)
    (lane : Nat) (hl : lane < p.lanes) :
    (∀ t, Casper.Blocks.LoOscFamily.counter p.width (p.start lane) p.step reset t =
      Casper.Blocks.LoOscFamily.phaseSpec p.width (p.start lane) p.step reset t) ∧
    (∀ w stage, stage ≤ p.latency → ∀ t,
      Casper.Blocks.LoOscFamily.romStage (oscChild p lane) (images lane) reset w stage t =
      Casper.Blocks.LoOscFamily.stageSpec (oscChild p lane) (images lane) reset w stage t) ∧
    (∀ w stage, stage < p.latency →
      Casper.Blocks.LoOscFamily.romStage (oscChild p lane) (images lane) reset w (stage + 1) 0 =
        some ⟨.data (Casper.Blocks.LoOscFamily.word (oscChild p lane) 0), none⟩) ∧
    (∀ w stage, stage < p.latency → ∀ t,
      Casper.Blocks.LoOscFamily.romStage (oscChild p lane) (images lane) reset w (stage + 1) (t + 1) =
      Casper.Blocks.LoOscFamily.romStage (oscChild p lane) (images lane) reset w stage t) ∧
    (∀ w t, (Casper.Blocks.LoOscFamily.romStage (oscChild p lane) (images lane)
      reset w p.latency t).map (Sample.oscillator lane) =
        outputAt (oscillatorCircuit p images) (portInputs reset) ⟨lane, w⟩ t) := by
  refine ⟨Casper.Blocks.LoOscFamily.counter_eq_phaseSpec _ _ _ _,
    fun w stage _ t => Casper.Blocks.LoOscFamily.romStage_eq_stageSpec _ _ _ w stage t,
    fun w stage _ => Casper.Blocks.LoOscFamily.romStage_initial _ _ _ w stage,
    fun w stage _ t => Casper.Blocks.LoOscFamily.romStage_transition _ _ _ w stage t, ?_⟩
  intro w t
  rw [oscillator_output_child p images reset ⟨lane, w⟩ t hl]
  have hp : childPort w = Casper.Blocks.LoOscFamily.waveformPort w := by
    cases w <;> rfl
  simpa only [oscChild, hp] using
    congrArg (Option.map (Sample.oscillator lane))
      (Casper.Blocks.LoOscFamily.romStage_terminal_output (oscChild p lane)
        (images lane) reset w t)

theorem oscillator_word_width (p : OscParams) (images : OscImages p) (reset : Reset)
    (lane : Nat) (w : Waveform) (request : Nat) :
    (images lane w (Casper.Blocks.LoOscFamily.specAddress p.width (p.start lane)
      p.step reset request)).val < 2 ^ p.bitWidth :=
  Casper.Blocks.LoOscFamily.resolved_word_fits (oscChild p lane) (images lane) reset w request

theorem oscillator_word_format (p : OscParams) (lane bits : Nat) :
    (Casper.Blocks.LoOscFamily.word (oscChild p lane) bits).width = p.bitWidth ∧
    (Casper.Blocks.LoOscFamily.word (oscChild p lane) bits).binaryPoint = (p.bitWidth : Int) - 1 ∧
    (Casper.Blocks.LoOscFamily.word (oscChild p lane) bits).signed = true :=
  Casper.Blocks.LoOscFamily.word_format (oscChild p lane) bits

/-- The source contains no public enable/valid/ready pin. Only the sync port
can affect oscillator state; arbitrary other Boolean inputs are irrelevant. -/
theorem oscillator_ignored_inputs (p : OscParams) (images : OscImages p)
    (ins other : Inputs) (h : ins 1 = other 1) (port : Port) (t : Nat) :
    outputAt (oscillatorCircuit p images) ins port t =
      outputAt (oscillatorCircuit p images) other port t := by
  simp only [oscillatorCircuit, outputAt_eq_publicSpec, sourceReset, h]

end Casper.Dds

namespace Casper.Dds
namespace Simulink
open Casper.Simulink

def inputs (reset : Bool) : Ports := ⟨Empty, Empty.elim, reset⟩

def childTy (w : Waveform) : Child → Casper.HW.Ty
  | .constant _ r => match w with | .sine => r.sin.ty | .cosine => r.cos.ty
  | .oscillator c _ => signedTy c.bitWidth (c.bitWidth - 1 : Int)
  | .emptyOscillator => packed 0

def outputs (n : Nat) (reset : Bool) (children : Nat → Child) : Ports :=
  ⟨Fin n × Waveform, fun i => childTy i.2 (children i.1), reset⟩

def bits : Option Sample → Nat
  | some (.constant _ _ v) => v.bits
  | some (.oscillator _ ⟨.data v, _⟩) => v.bits
  | _ => 0

/-- In oscillator mode use lane zero's sine request as the alignment marker. -/
def frame (n : Nat) (reset : Bool) (children : Nat → Child) (x : Stream (inputs reset))
    (y : Port → Option Sample) : PortFrame (outputs n reset children) :=
  ⟨fun i => BitVec.ofNat _ (bits (y ⟨i.1, i.2⟩)),
    ((originOf (y ⟨0, .sine⟩)).map fun e => (x e.2).sync).getD false⟩

def block (n : Nat) (reset : Bool) (children : Nat → Child) :
    SimulinkBlock (inputs reset) (outputs n reset children) :=
  ⟨fun x t => frame n reset children x (fun p =>
    outputAt (generate n (if reset then some 1 else none) children) (portInputs (pulses x)) p t)⟩

theorem spec (n : Nat) (reset : Bool) (children : Nat → Child) :
    Spec (block n reset children) (fun x t => frame n reset children x (fun p =>
      publicSpec n children (sourceReset (if reset then some 1 else none)
        (portInputs (pulses x))) p t)) := by
  intro x
  funext t
  exact congrArg (frame n reset children x) (funext fun p =>
    (complete_contract n _ children (portInputs (pulses x))).1 p t)

theorem sync (p : OscParams) (images : OscImages p) (h : 0 < p.lanes) :
    SyncContract (block p.lanes true (oscillatorChildren p images)) p.latency := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  change ((originOf (outputAt (oscillatorCircuit p images) (portInputs (pulses x))
    ⟨0, .sine⟩ t)).map fun e => (x e.2).sync).getD false = _
  rw [oscillator_origin p images _ _ t h]
  unfold shift
  repeat (first | split | rfl | omega)

end Simulink
end Casper.Dds
