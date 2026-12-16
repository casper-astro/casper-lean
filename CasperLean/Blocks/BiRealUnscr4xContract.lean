import CasperLean.Core.Ports
import CasperLean.Blocks.BiRealUnscr4xCircuit
import CasperLean.Blocks.BiRealUnscr4xDelayBridge

/-! Independent public wire/history specification and its compositional proof.
Child contracts appear as conclusions. No contract, correctness oracle, desired
event permutation or output-side service assumption is an input to the theorem. -/
namespace Casper.BiRealUnscr4x

def halfBramConfig (c : Config) : Casper.DelayBram.Config :=
  ⟨halfSize c.raw, delayBramLatency c.raw, false, asynchronous c.raw⟩

theorem half_size_positive (r : RawConfig) : 0 < halfSize r := by
  exact Nat.two_pow_pos _

/-- Parent success discharges the BRAM child domain, rather than asking a
caller to assume a child output equation. -/
theorem parent_bram_obligation (c : Config) (hu : usesBram c.raw = true) :
    Casper.DelayBram.HasOutput (halfBramConfig c) := by
  have hc := selected_bram_domain c.raw hu
  have hp := half_size_positive c.raw
  refine ⟨?_, hc.2, hc.1, c.domain.delayBound⟩
  change (0 : Int) < (halfSize c.raw : Int)
  exact_mod_cast hp

theorem parent_bram_execution_bridge (c : Config) (hu : usesBram c.raw = true)
    (ty : Casper.HW.Ty) (data : Nat → Nat) (en : Nat → Bool)
    (T t : Nat) (ht : t ≤ T) :
    Casper.DelayBram.sample
      (Casper.DelayBram.execute (halfBramConfig c)
        (Casper.DelayBram.streamInputs ty data en T) T) 0 t =
      some ⟨ty, Controls.holdDelay (halfSize c.raw) 0
        (Casper.DelayBram.service (halfBramConfig c) en) data t⟩ := by
  simpa [halfBramConfig] using
    delay_bram_execution_bridge (halfBramConfig c) (parent_bram_obligation c hu)
      ty data en T t ht

theorem parent_srl_execution_bridge (c : Config) (data : Nat → Nat)
    (en : Nat → Bool) (t : Nat) :
    Controls.holdDelay (halfSize c.raw - 1) 0 en
      (Controls.holdDelay 1 0 en data) t =
    Controls.holdDelay (halfSize c.raw) 0 en data t := by
  rw [Controls.holdDelay_composition]
  have hp := half_size_positive c.raw
  congr 1
  omega

def muxSelected (c : Config) (f : FrontWires) (d q : Nat → Nat)
    (k : Stream) (t : Nat) : Nat :=
  if k.val = 0 then (if q t = halfSize c.raw then d t else reorderBits c f.even 0 t)
  else if k.val = 1 then (if q t = 0 then reorderBits c f.even 0 t else d t)
  else if k.val = 2 then (if q t = 0 then d t else reorderBits c f.even 0 t)
  else (if q t = halfSize c.raw then reorderBits c f.even 0 t else d t)

def muxSpecification (c : Config) (f : FrontWires) (d q : Nat → Nat)
    (k : Stream) (t : Nat) : Nat :=
  if 1 ≤ t then muxSelected c f d q k (t - 1) else 0

def arithmeticSpecification (c : Config) (a b : Nat → Nat) (t : Nat) : Nat × Nat :=
  if childLatency c ≤ t then
    hilbertPairSpec c.hilbert (a (t - childLatency c)) (b (t - childLatency c))
  else (0, 0)

def syncSpecification (c : Config) (f : FrontWires) (h : HilbertWires) (t : Nat) : Bool :=
  let shifted := Controls.tapSpec (syncPipelineLatency c.raw).toNat false
    (fun s => (f.even.output s).syncOut)
  if 52 < halfSize c.raw then
    Controls.syncCountdownSpec (halfSize c.raw) shifted (halfEnable c h) t
  else Controls.holdSpec (halfSize c.raw) false (halfEnable c h) shifted t

/-- Independent `d3..d6` register specification: the four output-reorder lanes
pass through one enabled register stated with the declarative `holdSpec`
history, not the executable `holdDelay` used by `mirrorInputs`. -/
def mirrorInputsSpec (c : Config) (d : DelayWires) (h : HilbertWires)
    (r : Casper.ReorderFamily.WireTrace) : CasperLean.MirrorSpectrumFull.Inputs :=
  { sync := d.sync, en := h.enable,
    direct := fun t k => directBus d h k t,
    reordered := fun t k => Controls.holdSpec 1 0 (reverseEnable c r)
      (reorderBits c r k.val) t }

theorem mirrorInputs_reordered_correct (c : Config) (d : DelayWires) (h : HilbertWires)
    (r : Casper.ReorderFamily.WireTrace) (t : Nat) (k : Stream) :
    (mirrorInputs c d h r).reordered t k = (mirrorInputsSpec c d h r).reordered t k := by
  change Controls.holdDelay 1 0 (reverseEnable c r) (reorderBits c r k.val) t =
    Controls.holdSpec 1 0 (reverseEnable c r) (reorderBits c r k.val) t
  exact Controls.holdDelay_correct 1 0 (reverseEnable c r) (reorderBits c r k.val) t

theorem mirrorInputs_eq_spec (c : Config) (d : DelayWires) (h : HilbertWires)
    (r : Casper.ReorderFamily.WireTrace) :
    mirrorInputs c d h r = mirrorInputsSpec c d h r := by
  unfold mirrorInputs mirrorInputsSpec
  congr 1
  funext t k
  exact Controls.holdDelay_correct 1 0 (reverseEnable c r) (reorderBits c r k.val) t

structure SourceContract (c : Config) (x : Inputs) (w : Wires) : Prop where
  evenChild : Casper.ReorderFamily.TraceContract c.even (reorderInput c x false)
    (zeroMemory c) w.front.even
  oddChild : Casper.ReorderFamily.TraceContract c.odd (reorderInput c x true)
    (zeroMemory c) w.front.odd
  oddRegister : ∀ t, w.muxes.oddDelay t =
    Controls.holdSpec 1 0 (oddEnable c w.front) (reorderBits c w.front.odd 0) t
  counterHistory : ∀ t, w.muxes.count t = Controls.counterSpec c.raw.fftSize.toNat
    (counterReset c w.front) (counterEnable c w.front) t
  registeredMuxes : ∀ t k, w.muxes.mux t k =
    muxSpecification c w.front w.muxes.oddDelay w.muxes.count k t
  firstHilbert : ∀ t, w.hilberts.first t = arithmeticSpecification c
    (fun s => w.muxes.mux s 0) (fun s => w.muxes.mux s 1) t
  secondHilbert : ∀ t, w.hilberts.second t = arithmeticSpecification c
    (fun s => w.muxes.mux s 2) (fun s => w.muxes.mux s 3) t
  miscLatency : ∀ t, w.hilberts.misc t = Controls.tapSpec (1 + childLatency c) false
    (fun s => (w.front.even.output s).valid) t
  enableFanout : ∀ t, w.hilberts.enable t = Controls.tapSpec 1 false w.hilberts.misc t
  firstFanout : ∀ t, w.hilberts.firstFanout t =
    if asynchronous c.raw then Controls.tapSpec 1 (0, 0) w.hilberts.first t
    else w.hilberts.first t
  secondFanout : ∀ t, w.hilberts.secondFanout t =
    if asynchronous c.raw then Controls.tapSpec 1 (0, 0) w.hilberts.second t
    else w.hilberts.second t
  halfFrameDelay : ∀ t, w.delays.first t = Controls.holdSpec (halfSize c.raw) (0, 0)
    (halfEnable c w.hilberts) w.hilberts.firstFanout t
  syncHistory : ∀ t, w.delays.unqualifiedSync t = syncSpecification c w.front w.hilberts t
  syncQualification : ∀ t, w.delays.sync t =
    if asynchronous c.raw then w.delays.unqualifiedSync t && w.hilberts.enable t
    else w.delays.unqualifiedSync t
  outputReorder : Casper.ReorderFamily.TraceContract c.output
    (reverseInput c w.delays w.hilberts) (zeroMemory c) w.reverse
  publicOutputs : ∀ t, w.outputs t = CasperLean.MirrorSpectrumFull.specification c.mirror
    (mirrorWidths c) (mirrorInputsSpec c w.delays w.hilberts w.reverse) t

theorem runMux_correct (c : Config) (f : FrontWires) (d q : Nat → Nat)
    (k : Stream) (t : Nat) :
    runMux c f d q (muxPath k) t = muxSpecification c f d q k t := by
  rcases k with ⟨k, hk⟩
  have casesK : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases casesK with h | h | h | h <;> subst k <;>
    simp [runMux, muxPath, Controls.tap_correct, Controls.tapSpec,
      selector, readOperand, muxSpecification, muxSelected] <;>
    split_ifs <;> rfl

theorem arithmeticPipe_correct (c : Config) (a b : Nat → Nat) (t : Nat) :
    arithmeticPipe c a b t = arithmeticSpecification c a b t := by
  unfold arithmeticPipe
  rw [Controls.tap_composition]
  simp [Controls.tap_correct, Controls.tapSpec, childLatency, arithmeticSpecification,
    hilbert_pair_contract]
  rfl

theorem delayedSync_correct (c : Config) (f : FrontWires) (h : HilbertWires) (t : Nat) :
    delayedSync c f h t = syncSpecification c f h t := by
  have hs : shiftedSync c f = Controls.tapSpec (syncPipelineLatency c.raw).toNat false
      (fun s => (f.even.output s).syncOut) := by
    funext s
    exact Controls.tap_correct _ _ _ _
  unfold delayedSync syncSpecification
  split <;> simp [hs, Controls.syncCountdown_correct, Controls.holdDelay_correct]

/-- All clocks and all input histories, including simultaneous sync/enable,
arbitrary stalls, startup, retriggering, and every supported child configuration. -/
theorem complete_contract (c : Config) (x : Inputs) :
    SourceContract c x (execute c x) := by
  constructor
  · exact Casper.ReorderFamily.circuit_refines_source _ _ _
  · exact Casper.ReorderFamily.circuit_refines_source _ _ _
  · intro t
    exact Controls.holdDelay_correct _ _ _ _ _
  · intro t
    exact Controls.counter_correct _ _ _ _
  · intro t k
    exact runMux_correct _ _ _ _ _ _
  · intro t
    exact arithmeticPipe_correct _ _ _ _
  · intro t
    exact arithmeticPipe_correct _ _ _ _
  · intro t
    change Controls.tap (childLatency c) false
      (Controls.tap 1 false (fun s => ((front c x).even.output s).valid)) t = _
    rw [Controls.tap_composition, Controls.tap_correct]
    rfl
  · intro t
    exact Controls.tap_correct _ _ _ _
  · intro t
    change (if asynchronous c.raw then Controls.tap 1 (0, 0) _ else _) t = _
    cases ha : asynchronous c.raw <;> simp [ha, Controls.tap_correct] <;> rfl
  · intro t
    change (if asynchronous c.raw then Controls.tap 1 (0, 0) _ else _) t = _
    cases ha : asynchronous c.raw <;> simp [ha, Controls.tap_correct] <;> rfl
  · intro t
    exact Controls.holdDelay_correct _ _ _ _ _
  · intro t
    exact delayedSync_correct _ _ _ _
  · intro t
    rfl
  · exact Casper.ReorderFamily.circuit_refines_source _ _ _
  · intro t
    rw [← mirrorInputs_eq_spec]
    exact CasperLean.MirrorSpectrumFull.complete_contract _ (child_obligations c).2.2.2.2 _ _ _

theorem run_public_contract (c : Config) (x : Inputs) (t : Nat) :
    run c x t = CasperLean.MirrorSpectrumFull.specification c.mirror (mirrorWidths c)
      (mirrorInputs c (execute c x).delays (execute c x).hilberts (execute c x).reverse) t := by
  rw [mirrorInputs_eq_spec]
  exact (complete_contract c x).publicOutputs t

theorem empty_has_no_public_outputs (r : RawConfig) (x : Inputs) (t : Nat)
    (hc : r.cached = false) (hm : r.maskMatches = true)
    (hz : r.fftSize = 0 ∨ r.nInputs = 0) : runResolved r x t = .empty := by
  simp [runResolved, empty_priority r hc hm hz]

theorem front_valid (c : Config) (x : Inputs) (t : Nat) :
    ((front c x).even.output t).valid =
      Controls.tap (Casper.ReorderFamily.outputDelay c.even) false (inputEnable c x) t := by
  rw [Controls.tap_correct]
  have hv := Casper.ReorderFamily.public_valid_exact c.even (reorderInput c x false) (zeroMemory c) t
  change ((front c x).even.output t).valid =
    Casper.ReorderFamily.clockDelay false (Casper.ReorderFamily.outputDelay c.even)
      (inputEnable c x) t at hv
  by_cases hd : Casper.ReorderFamily.outputDelay c.even ≤ t
  · have hn : ¬ t < Casper.ReorderFamily.outputDelay c.even := by omega
    simpa [Controls.tapSpec, Casper.ReorderFamily.clockDelay, hd, hn] using hv
  · have hl : t < Casper.ReorderFamily.outputDelay c.even := by omega
    simpa [Controls.tapSpec, Casper.ReorderFamily.clockDelay, hd, hl] using hv

def enableLatency (c : Config) : Nat :=
  Casper.ReorderFamily.outputDelay c.even + 1 + childLatency c + 1
def validLatency (c : Config) : Nat := enableLatency c + c.mirror.totalLatency

theorem enable_history (c : Config) (x : Inputs) (t : Nat) :
    (execute c x).hilberts.enable t = Controls.tap (enableLatency c) false (inputEnable c x) t := by
  change Controls.tap 1 false (Controls.tap (childLatency c) false
    (Controls.tap 1 false (fun s => ((front c x).even.output s).valid))) t = _
  have hf : (fun s => ((front c x).even.output s).valid) =
      Controls.tap (Casper.ReorderFamily.outputDelay c.even) false (inputEnable c x) :=
    funext (front_valid c x)
  rw [hf, Controls.tap_composition, Controls.tap_composition, Controls.tap_composition]
  simp [enableLatency, Nat.add_assoc]

/-- Exact wall-clock validity age; no output-correctness or service hypothesis. -/
theorem valid_timing (c : Config) (x : Inputs) (t : Nat) :
    (run c x t).valid = if c.mirror.async then
      some (Controls.tapSpec (validLatency c) false (inputEnable c x) t) else none := by
  change (CasperLean.MirrorSpectrumFull.run c.mirror (mirrorWidths c)
    (mirrorInputs c (execute c x).delays (execute c x).hilberts (execute c x).reverse) t).valid = _
  rw [CasperLean.MirrorSpectrumFull.valid_timing _ (child_obligations c).2.2.2.2]
  have he : (mirrorInputs c (execute c x).delays (execute c x).hilberts
      (execute c x).reverse).en = Controls.tap (enableLatency c) false (inputEnable c x) :=
    funext (enable_history c x)
  rw [he]
  have ht := Controls.tap_composition (enableLatency c) c.mirror.totalLatency false (inputEnable c x) t
  rw [Controls.tap_correct] at ht
  have h := congrArg (fun b => if c.mirror.async then some b else none) ht
  simp only [Controls.tap_correct, Controls.tapSpec, validLatency] at h ⊢
  exact h

/-- Public sync follows the exact source countdown/shift history and the
mirror clock pipeline. Front reorder marker semantics remain in SourceContract;
no fixed-latency sync assumption is imposed on that stateful child. -/
theorem sync_timing (c : Config) (x : Inputs) (t : Nat) :
    (run c x t).sync = Controls.tapSpec c.mirror.totalLatency false
      (fun s => if asynchronous c.raw then
        syncSpecification c (execute c x).front (execute c x).hilberts s &&
          (execute c x).hilberts.enable s
        else syncSpecification c (execute c x).front (execute c x).hilberts s) t := by
  have hs (s : Nat) : (execute c x).delays.sync s =
      (if asynchronous c.raw then
        syncSpecification c (execute c x).front (execute c x).hilberts s &&
          (execute c x).hilberts.enable s
       else syncSpecification c (execute c x).front (execute c x).hilberts s) := by
    rw [(complete_contract c x).syncQualification s]
    simp only [(complete_contract c x).syncHistory s]
  change (CasperLean.MirrorSpectrumFull.run c.mirror (mirrorWidths c)
    (mirrorInputs c (execute c x).delays (execute c x).hilberts
      (execute c x).reverse) t).sync = _
  rw [CasperLean.MirrorSpectrumFull.sync_timing _ (child_obligations c).2.2.2.2]
  change (if c.mirror.totalLatency ≤ t then
    (execute c x).delays.sync (t - c.mirror.totalLatency) else false) = _
  by_cases ht : c.mirror.totalLatency ≤ t
  · simp only [Controls.tapSpec, ht, ite_true]
    exact hs _
  · simp [Controls.tapSpec, ht]

theorem productive_history (c : Config) (x : Inputs) (s : Nat) :
    (run c x (s + validLatency c)).valid =
      (if c.mirror.async then some (inputEnable c x s) else none) ∧
    ∀ k t, ∃ bits, ((run c x t).data k).value = .ok bits ∧ bits < 2 ^ c.mirror.totalWidth := by
  constructor
  · simp [valid_timing, Controls.tapSpec]
  · intro k t
    exact CasperLean.MirrorSpectrumFull.every_clock_produces _ (child_obligations c).2.2.2.2 _ _ _ _

theorem output_event_origin (c : Config) (x : Inputs) (k : Stream) (t : Nat)
    (o : CasperLean.MirrorSpectrumFull.Origin)
    (ho : ((run c x t).data k).origin = some o) :
    o.stream = k ∧ ((o.side = .direct ∧ t = o.clock + c.mirror.totalLatency) ∨
      (o.side = .reordered ∧ t = o.clock + c.mirror.reorderLatency)) :=
  CasperLean.MirrorSpectrumFull.event_origin _ (child_obligations c).2.2.2.2 _ _ _ _ _ ho

theorem final_mux_no_duplication (c : Config) (x : Inputs) (i j : Stream) (t u : Nat)
    (o : CasperLean.MirrorSpectrumFull.Origin)
    (ht : ((run c x t).data i).origin = some o)
    (hu : ((run c x u).data j).origin = some o) : t = u ∧ i = j :=
  CasperLean.MirrorSpectrumFull.no_duplication _ (child_obligations c).2.2.2.2 _ _ _ _ _ _ _ ht hu

/-! ## Universal generated-graph completeness (Pilot Gate G1 §9.2)

These theorems constrain the actual node and wire lists used by `generatedGraph`.
They do not assume a desired output or obtain their node inventory from edges.
The direct finite proofs have two cases (synchronous and asynchronous), and thus
cover every lane count, numerical format, FFT length and delay backend accepted
by `Config` without testing only selected numerical configurations.
-/

theorem generated_nodes_exact (r : RawConfig) (node : GraphNode) :
    node ∈ generatedNodes r ↔ NodeRequired r node := by
  cases ha : asynchronous r <;> cases node <;>
    simp [generatedNodes, commonGraphNodes, asyncGraphNodes, syncGraphNodes, NodeRequired, ha]

theorem generated_graph_counts (r : RawConfig) :
    (generatedNodes r).length = (if asynchronous r then 54 else 40) ∧
    (generatedWires r).length = (if asynchronous r then 91 else 61) := by
  cases ha : asynchronous r <;>
    simp [generatedNodes, generatedWires, commonGraphNodes, asyncGraphNodes,
      syncGraphNodes, commonGraphWires, asyncGraphWires, syncGraphWires, ha]

theorem generated_nodes_nodup (r : RawConfig) : (generatedNodes r).Nodup := by
  cases ha : asynchronous r <;> simp only [generatedNodes, ha] <;> decide

theorem generated_wire_endpoints (r : RawConfig) :
    ∀ w ∈ generatedWires r, w.source ∈ generatedNodes r ∧
      w.target ∈ generatedNodes r ∧ w.PortsValid r := by
  cases ha : asynchronous r <;>
    simp only [generatedWires, generatedNodes, GraphWire.PortsValid,
      graphInputArity, graphOutputArity, ha] <;> decide

/-- Every real input pin, including reset, enable and misc sidebands, has a
driver present in the generated graph. Zero-input cells are covered separately
by `generated_nodes_exact`, so this implication does not certify them vacuously. -/
theorem generated_input_drivers (r : RawConfig) :
    ∀ node ∈ generatedNodes r, ∀ port ∈ List.range (graphInputArity r node),
      ∃ w ∈ generatedWires r, w.target = node ∧ w.targetPort = port + 1 := by
  cases ha : asynchronous r <;>
    simp only [generatedNodes, generatedWires, graphInputArity, ha] <;> decide +kernel

/-- The source assigns exactly one driver to each input pin. -/
theorem generated_unique_drivers (r : RawConfig) :
    (generatedWires r).Pairwise (fun a b => a.target ≠ b.target ∨
      a.targetPort ≠ b.targetPort) := by
  cases ha : asynchronous r <;> simp only [generatedWires, ha] <;> decide

theorem generated_public_output_drivers (r : RawConfig) :
    ∀ output ∈ outputPorts r, ∃ node,
      publicOutputNode output.1 = some node ∧ node ∈ generatedNodes r ∧
      GraphNode.mirror_spectrum ∈ generatedNodes r ∧ node ≠ .mirror_spectrum ∧
      (⟨.mirror_spectrum, output.2, node, 1⟩ : GraphWire) ∈ generatedWires r := by
  have concrete : ∀ output ∈ outputPorts r,
      let node := (publicOutputNode output.1).getD .sync_out
      publicOutputNode output.1 = some node ∧ node ∈ generatedNodes r ∧
      GraphNode.mirror_spectrum ∈ generatedNodes r ∧ node ≠ .mirror_spectrum ∧
      (⟨.mirror_spectrum, output.2, node, 1⟩ : GraphWire) ∈ generatedWires r := by
    cases ha : asynchronous r <;>
      simp only [outputPorts, generatedNodes, generatedWires, ha] <;> decide
  intro output ho
  exact ⟨_, concrete output ho⟩

theorem public_output_drivers (r : RawConfig) (name : String) (port : Nat)
    (hp : (name, port) ∈ outputPorts r) :
    ∃ node, publicOutputNode name = some node ∧ node ∈ generatedNodes r ∧
      GraphNode.mirror_spectrum ∈ generatedNodes r ∧ node ≠ .mirror_spectrum ∧
      (⟨.mirror_spectrum, port, node, 1⟩ : GraphWire) ∈ generatedWires r :=
  generated_public_output_drivers r (name, port) hp

/-- Each public output has a nonempty, concrete graph route from a public
input, not merely a driver name or a reflexive output-to-output path. -/
theorem public_output_paths (r : RawConfig) :
    ∀ output ∈ outputPorts r,
      (publicOutputPath r output.1).head? = some (publicOutputOrigin output.1) ∧
      (publicOutputPath r output.1).getLast? = publicOutputNode output.1 ∧
      2 ≤ (publicOutputPath r output.1).length ∧
      graphNodeName (publicOutputOrigin output.1) ∈ (inputPorts r).map Prod.fst ∧
      PathConnected r (publicOutputPath r output.1) := by
  cases ha : asynchronous r <;>
    simp only [outputPorts, inputPorts, publicOutputPath, PathConnected, generatedWires, ha] <;>
    decide +kernel

/-- Actual enabled-mode fanout endpoints, including the output-valid producer.
This explicit list strengthens the universal input-driver theorem with the
source's concrete sideband producers. -/
theorem enabled_sideband_drivers (r : RawConfig) (ha : asynchronous r = true) :
    ∀ w ∈ ([⟨.en, 1, .reorder_even, 2⟩, ⟨.en, 1, .reorder_odd, 2⟩,
      ⟨.reorder_even, 2, .count, 2⟩, ⟨.reorder_odd, 2, .d0, 2⟩,
      ⟨.d1, 1, .hilbert0, 3⟩, ⟨.d1, 1, .hilbert1, 3⟩,
      ⟨.den0, 1, .sync_delay, 2⟩, ⟨.den1, 1, .l1, 2⟩,
      ⟨.den2, 1, .delay0, 2⟩, ⟨.den3, 1, .delay1, 2⟩,
      ⟨.den4, 1, .mirror_spectrum, 10⟩, ⟨.den5, 1, .reorder_out, 2⟩,
      ⟨.reorder_out, 2, .d3, 2⟩, ⟨.reorder_out, 2, .d4, 2⟩,
      ⟨.reorder_out, 2, .d5, 2⟩, ⟨.reorder_out, 2, .d6, 2⟩,
      ⟨.mirror_spectrum, 6, .dvalid, 1⟩] : List GraphWire),
      w ∈ generatedWires r := by
  simp only [generatedWires, ha]
  decide

/-- The mux interpreter reads the same selector and operand ports as the
generated graph and uses each source mux's one-clock register. -/
theorem generated_mux_execution_bridge (r : RawConfig) (k : Stream) :
    graphMuxNode k ∈ generatedNodes r ∧
    generatedLatency r (graphMuxNode k) = some (muxPath k).register ∧
    (⟨graphCompareNode (muxPath k).compare, 1, graphMuxNode k, 1⟩ : GraphWire)
      ∈ generatedWires r ∧
    (⟨graphOperandNode (muxPath k).low, graphOperandPort (muxPath k).low,
      graphMuxNode k, 2⟩ : GraphWire) ∈ generatedWires r ∧
    (⟨graphOperandNode (muxPath k).high, graphOperandPort (muxPath k).high,
      graphMuxNode k, 3⟩ : GraphWire) ∈ generatedWires r := by
  fin_cases k <;> cases ha : asynchronous r <;>
    simp [generatedNodes, generatedWires, commonGraphNodes, asyncGraphNodes,
      syncGraphNodes, commonGraphWires, asyncGraphWires, syncGraphWires,
      graphMuxNode, graphCompareNode, graphOperandNode, graphOperandPort,
      generatedLatency, muxPath, ha]

/-- Positive child parameter claims mention present, named subsystem instances
and the configurations actually consumed by the executable child interpreters. -/
theorem generated_child_parameters (c : Config) :
    (GraphNode.reorder_even ∈ generatedNodes c.raw ∧
      generatedReorder c.raw .reorder_even = some (reorderRaw c.raw .even) ∧
      Casper.ReorderFamily.resolve (reorderRaw c.raw .even) = .ready c.even) ∧
    (GraphNode.reorder_odd ∈ generatedNodes c.raw ∧
      generatedReorder c.raw .reorder_odd = some (reorderRaw c.raw .odd) ∧
      Casper.ReorderFamily.resolve (reorderRaw c.raw .odd) = .ready c.odd) ∧
    (GraphNode.reorder_out ∈ generatedNodes c.raw ∧
      generatedReorder c.raw .reorder_out = some (reorderRaw c.raw .output) ∧
      Casper.ReorderFamily.resolve (reorderRaw c.raw .output) = .ready c.output) ∧
    (GraphNode.hilbert0 ∈ generatedNodes c.raw ∧ GraphNode.hilbert1 ∈ generatedNodes c.raw ∧
      generatedHilbert c.raw .hilbert0 = some (hilbertRaw c.raw) ∧
      generatedHilbert c.raw .hilbert1 = some (hilbertRaw c.raw) ∧
      Casper.Blocks.HilbertFamily.resolve (hilbertRaw c.raw) = .circuit c.hilbert) ∧
    (GraphNode.mirror_spectrum ∈ generatedNodes c.raw ∧
      generatedMirror c.raw .mirror_spectrum = some (mirrorRaw c.raw) ∧
      CasperLean.MirrorSpectrumFull.resolve (mirrorRaw c.raw) = .ok (some c.mirror)) := by
  have mem (node : GraphNode) (h : NodeRequired c.raw node) : node ∈ generatedNodes c.raw :=
    (generated_nodes_exact c.raw node).mpr h
  exact ⟨⟨mem .reorder_even trivial, rfl, c.evenResolved⟩,
    ⟨mem .reorder_odd trivial, rfl, c.oddResolved⟩,
    ⟨mem .reorder_out trivial, rfl, c.outputResolved⟩,
    ⟨mem .hilbert0 trivial, mem .hilbert1 trivial, rfl, rfl, c.hilbertResolved⟩,
    ⟨mem .mirror_spectrum trivial, rfl, c.mirrorResolved⟩⟩

theorem generated_delay_parameters (r : RawConfig) :
    GraphNode.delay0 ∈ generatedNodes r ∧ GraphNode.delay1 ∈ generatedNodes r ∧
    generatedDelay r .delay0 = some
      ⟨if usesBram r then .bram else .srl, halfSize r,
        if usesBram r then some (delayBramLatency r) else none, asynchronous r⟩ ∧
    generatedDelay r .delay1 = generatedDelay r .delay0 ∧
    GraphNode.d2 ∈ generatedNodes r ∧ generatedLatency r .d2 = some (syncPipelineLatency r) := by
  exact ⟨(generated_nodes_exact r .delay0).mpr trivial,
    (generated_nodes_exact r .delay1).mpr trivial, rfl, rfl,
    (generated_nodes_exact r .d2).mpr trivial, rfl⟩

theorem generated_bram_latency_forwarded (r : RawConfig) (hb : usesBram r = true) :
    GraphNode.delay0 ∈ generatedNodes r ∧ GraphNode.delay1 ∈ generatedNodes r ∧
    generatedDelay r .delay0 = some ⟨.bram, halfSize r, some r.bramLatency, asynchronous r⟩ ∧
    generatedDelay r .delay1 = some ⟨.bram, halfSize r, some r.bramLatency, asynchronous r⟩ := by
  refine ⟨(generated_nodes_exact r .delay0).mpr trivial,
    (generated_nodes_exact r .delay1).mpr trivial, ?_, ?_⟩ <;>
    simp [generatedDelay, hb, delayBramLatency]

theorem generated_mirror_binary_point (c : Config) :
    GraphNode.mirror_spectrum ∈ generatedNodes c.raw ∧
    ∃ child, generatedMirror c.raw .mirror_spectrum = some child ∧
      child.binPtIn = effectivePoint c.raw ∧
      CasperLean.MirrorSpectrumFull.resolve child = .ok (some c.mirror) := by
  exact ⟨(generated_nodes_exact c.raw .mirror_spectrum).mpr trivial,
    mirrorRaw c.raw, rfl, rfl, c.mirrorResolved⟩

theorem static_sync_nodes_exact (enabled : Bool) (node : StaticSyncNode) :
    node ∈ staticSyncNodes enabled ↔ staticSyncRequired enabled node := by
  cases enabled <;> cases node <;>
    simp [staticSyncNodes, staticSyncCommonNodes, staticSyncRequired]

theorem static_sync_graph_counts (enabled : Bool) :
    (staticSyncNodes enabled).length = (if enabled then 17 else 13) ∧
    (staticSyncWires enabled).length = (if enabled then 17 else 13) := by
  cases enabled <;> decide

theorem static_sync_wire_endpoints (enabled : Bool) :
    ∀ w ∈ staticSyncWires enabled, w.source ∈ staticSyncNodes enabled ∧
      w.target ∈ staticSyncNodes enabled ∧ w.PortsValid := by
  cases enabled <;> simp only [StaticSyncWire.PortsValid] <;> decide

theorem static_sync_input_drivers (enabled : Bool) :
    ∀ node ∈ staticSyncNodes enabled, ∀ port ∈ List.range (staticSyncInputArity node),
      ∃ w ∈ staticSyncWires enabled, w.target = node ∧ w.targetPort = port + 1 := by
  cases enabled <;> decide +kernel

theorem static_sync_unique_drivers (enabled : Bool) :
    (staticSyncWires enabled).Pairwise
      (fun a b => a.target ≠ b.target ∨ a.targetPort ≠ b.targetPort) := by
  cases enabled <;> decide

/-- All of the static child warnings are required zero-port cells. They are
certified independently of wire endpoints and cannot disappear vacuously. -/
theorem static_sync_zero_port_cells (enabled : Bool) (node : StaticSyncNode) :
    (node ∈ staticSyncNodes enabled ∧ staticSyncInputArity node = 0 ∧
      staticSyncOutputArity node = 0) ↔
    (node = .warningLogical ∨ node = .warningRelational ∨
      (enabled = true ∧ node = .warningLogical1)) := by
  cases enabled <;> cases node <;>
    simp [staticSyncNodes, staticSyncCommonNodes, staticSyncInputArity, staticSyncOutputArity]

theorem static_sync_output_driver (enabled : Bool) :
    StaticSyncNode.mux ∈ staticSyncNodes enabled ∧
    StaticSyncNode.output ∈ staticSyncNodes enabled ∧
    (⟨.mux, 1, .output, 1⟩ : StaticSyncWire) ∈ staticSyncWires enabled ∧
    staticSyncPathConnected enabled [.input, .counter, .equal, .mux, .output] := by
  cases enabled <;> simp only [staticSyncPathConnected] <;> decide +kernel

structure StaticSyncStructuralContract (r : RawConfig) : Prop where
  selectedBackend : generatedDelay r .sync_delay =
    some ⟨.syncCounter, halfSize r, none, asynchronous r⟩
  exactNodes : ∀ node, node ∈ nestedSyncNodes r ↔ staticSyncRequired (asynchronous r) node
  validWires : ∀ w ∈ nestedSyncWires r,
    w.source ∈ nestedSyncNodes r ∧ w.target ∈ nestedSyncNodes r ∧ w.PortsValid
  everyInputDriven : ∀ node ∈ nestedSyncNodes r,
    ∀ port ∈ List.range (staticSyncInputArity node), ∃ w ∈ nestedSyncWires r,
      w.target = node ∧ w.targetPort = port + 1
  uniqueDrivers : (nestedSyncWires r).Pairwise
    (fun a b => a.target ≠ b.target ∨ a.targetPort ≠ b.targetPort)
  exactZeroPortCells : ∀ node,
    (node ∈ nestedSyncNodes r ∧ staticSyncInputArity node = 0 ∧ staticSyncOutputArity node = 0) ↔
    (node = .warningLogical ∨ node = .warningRelational ∨
      (asynchronous r = true ∧ node = .warningLogical1))
  outputDriven : StaticSyncNode.mux ∈ nestedSyncNodes r ∧
    StaticSyncNode.output ∈ nestedSyncNodes r ∧
    (⟨.mux, 1, .output, 1⟩ : StaticSyncWire) ∈ nestedSyncWires r ∧
    staticSyncPathConnected (asynchronous r) [.input, .counter, .equal, .mux, .output]

/-- Every legal parent configuration that chooses the static long-sync child
inherits its full graph, including the otherwise disconnected Warning cells. -/
theorem long_sync_structural_contract (c : Config) (hl : 52 < halfSize c.raw) :
    StaticSyncStructuralContract c.raw := by
  constructor
  · simp [generatedDelay, hl]
  · simpa only [nestedSyncNodes, hl, ite_true] using static_sync_nodes_exact (asynchronous c.raw)
  · simpa only [nestedSyncNodes, nestedSyncWires, hl, ite_true] using
      static_sync_wire_endpoints (asynchronous c.raw)
  · simpa only [nestedSyncNodes, nestedSyncWires, hl, ite_true] using
      static_sync_input_drivers (asynchronous c.raw)
  · simpa only [nestedSyncWires, hl, ite_true] using
      static_sync_unique_drivers (asynchronous c.raw)
  · simpa only [nestedSyncNodes, hl, ite_true] using
      static_sync_zero_port_cells (asynchronous c.raw)
  · simpa only [nestedSyncNodes, nestedSyncWires, hl, ite_true] using
      static_sync_output_driver (asynchronous c.raw)

structure GeneratedStructuralContract (c : Config) : Prop where
  exactNodes : ∀ node, node ∈ (generatedGraph c).nodes ↔ NodeRequired c.raw node
  validWires : ∀ w ∈ (generatedGraph c).wires,
    w.source ∈ (generatedGraph c).nodes ∧ w.target ∈ (generatedGraph c).nodes ∧
    w.PortsValid c.raw
  everyInputDriven : ∀ node ∈ (generatedGraph c).nodes,
    ∀ port ∈ List.range (graphInputArity c.raw node), ∃ w ∈ (generatedGraph c).wires,
      w.target = node ∧ w.targetPort = port + 1
  uniqueDrivers : (generatedGraph c).wires.Pairwise
    (fun a b => a.target ≠ b.target ∨ a.targetPort ≠ b.targetPort)
  publicOutputsDriven : ∀ output ∈ outputPorts c.raw, ∃ node,
    publicOutputNode output.1 = some node ∧ node ∈ (generatedGraph c).nodes ∧
    GraphNode.mirror_spectrum ∈ (generatedGraph c).nodes ∧ node ≠ .mirror_spectrum ∧
    (⟨.mirror_spectrum, output.2, node, 1⟩ : GraphWire) ∈ (generatedGraph c).wires
  publicInputPaths : ∀ output ∈ outputPorts c.raw,
    (publicOutputPath c.raw output.1).head? = some (publicOutputOrigin output.1) ∧
    (publicOutputPath c.raw output.1).getLast? = publicOutputNode output.1 ∧
    2 ≤ (publicOutputPath c.raw output.1).length ∧
    graphNodeName (publicOutputOrigin output.1) ∈ (inputPorts c.raw).map Prod.fst ∧
    PathConnected c.raw (publicOutputPath c.raw output.1)
  longSync : 52 < halfSize c.raw → StaticSyncStructuralContract c.raw

theorem complete_structural_contract (c : Config) : GeneratedStructuralContract c :=
  ⟨generated_nodes_exact c.raw, generated_wire_endpoints c.raw,
    generated_input_drivers c.raw, generated_unique_drivers c.raw,
    generated_public_output_drivers c.raw, public_output_paths c.raw,
    long_sync_structural_contract c⟩

/-- The nested mirror graph proves its complete node/port graph and paths from
its public inputs to each output. The parent drivers above connect those
output ports to the top-level outputs without relying on opaque output values. -/
theorem mirror_structural_composition (c : Config) :
    (∀ w ∈ (CasperLean.MirrorSpectrumFull.compile c.mirror).wires,
      w.source ∈ (CasperLean.MirrorSpectrumFull.compile c.mirror).nodes ∧
      w.target ∈ (CasperLean.MirrorSpectrumFull.compile c.mirror).nodes ∧
      CasperLean.MirrorSpectrumFull.WirePresent c.mirror w) ∧
    (∀ name port, (name, port) ∈ (CasperLean.MirrorSpectrumFull.compile c.mirror).outputPorts →
      ∃ output input driver,
        CasperLean.MirrorSpectrumFull.publicOutputNode name = some output ∧ input ≠ output ∧
        CasperLean.MirrorSpectrumFull.wire driver output ∈
          (CasperLean.MirrorSpectrumFull.compile c.mirror).wires ∧
        CasperLean.MirrorSpectrumFull.WireReachable
          (CasperLean.MirrorSpectrumFull.compile c.mirror).wires input output) :=
  CasperLean.MirrorSpectrumFull.complete_structural_contract c.mirror
    (CasperLean.MirrorSpectrumFull.resolve_valid _ _ c.mirrorResolved)

theorem structural_and_semantic_contract (c : Config) (x : Inputs) :
    GeneratedStructuralContract c ∧ SourceContract c x (execute c x) :=
  ⟨complete_structural_contract c, complete_contract c x⟩

end Casper.BiRealUnscr4x


namespace Casper.BiRealUnscr4x
namespace Simulink
open Casper.Simulink

variable (c : Config)

def inputs : Ports :=
  join (bus Bool (packed (busWidth c))) (bus (PLift (asynchronous c.raw = true)) flagTy)

/-- The four public paths and their control pins are the mirror's actual outputs. -/
def outputs : Ports := CasperLean.MirrorSpectrumFull.Simulink.outputs c.mirror

def encode (x : Casper.Simulink.Stream (inputs c)) : Inputs :=
  { sync := pulses x
    en := fun t => if h : asynchronous c.raw then (x t).data (.inr ⟨h⟩) != 0 else true
    even := fun t => ((x t).data (.inl false)).toNat
    odd := fun t => ((x t).data (.inl true)).toNat }

def decode := CasperLean.MirrorSpectrumFull.Simulink.decode c.mirror

def block : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x => decode c ∘ run c (encode c x)⟩

theorem spec (x : Casper.Simulink.Stream (inputs c)) :
    ∃ w, SourceContract c (encode c x) w ∧
      (block c).run x = decode c ∘ w.outputs :=
  ⟨_, complete_contract c (encode c x), rfl⟩

end Simulink
end Casper.BiRealUnscr4x
