import CasperLean.Blocks.BusAddsubFamilyInvariants
import CasperLean.Blocks.BusAddsubFamilyComposition
import CasperLean.Blocks.BusAddsubFamilyConfigProofs
import CasperLean.Blocks.BusAddsubFamilyProductivity
import CasperLean.Core.Ports

/-!
Public generated-family results. Success of the actual resolved initializer
discharges all internal routing, format and nonempty-lane obligations; callers
do not supply a separate circuit-correctness or child-refinement hypothesis.
-/
namespace Casper.BusAddsubFamily

theorem generated_lane_arithmetic_width (raw : Params) (c : Config)
    (hg : resolveConfig raw = .generated c) (lane : Lane) (hl : lane ∈ c.lanes) :
    arithmeticWidth (laneArithmetic c lane) = lane.out.width := by
  cases hf : c.floatingPoint with
  | false => simp [laneArithmetic, hf, arithmeticWidth, fixedFormat]
  | true =>
      have hv := (resolveConfig_wellFormed raw c hg).floating hf lane hl
      simp only [laneArithmetic, hf, ↓reduceIte, arithmeticWidth, FloatFormat.width]
      omega

/-- Concatenation exposes exactly the widths selected by the initializer,
including the Full-precision floating branch, rather than arbitrary bank widths. -/
theorem generated_output_widths (raw : Params) (c : Config)
    (hg : resolveConfig raw = .generated c) :
    (compileCircuit c).outWidths = c.lanes.map (fun lane => lane.out.width) := by
  simp only [Circuit.outWidths, compileCircuit, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro lane hl
  exact generated_lane_arithmetic_width raw c hg lane hl

theorem generated_circuit_nonempty (raw : Params) (c : Config)
    (hg : resolveConfig raw = .generated c) : (compileCircuit c).lanes ≠ [] := by
  have hp := generated_lanes_nonempty raw c hg
  intro he
  have hz := congrArg List.length he
  simp only [compile_lane_count, List.length_nil] at hz
  omega

/-- Complete source-order circuit contract for every successful resolved family
configuration and every clock of every input/enable history. The only premise
identifies which actual resolver branch produced the configuration. -/
theorem generated_circuit_contract (raw : Params) (c : Config)
    (hg : resolveConfig raw = .generated c) (i : Inputs) (t : Nat) :
    ConfigWellFormed c ∧ 0 < c.lanes.length ∧
      (compileCircuit c).outWidths = c.lanes.map (fun lane => lane.out.width) ∧
      PublicContract (compileCircuit c) i t (runCircuit (compileCircuit c) i t) := by
  exact ⟨resolveConfig_wellFormed raw c hg, generated_lanes_nonempty raw c hg,
    generated_output_widths raw c hg,
    runCircuit_contract _ i t (generated_circuit_nonempty raw c hg)⟩

theorem generated_circuit_origin (raw : Params) (c : Config)
    (hg : resolveConfig raw = .generated c) (i : Inputs) (t s : Nat)
    (horigin : dataOrigin (compileCircuit c) i t = some s) :
    (runCircuit (compileCircuit c) i t).data = evalBus (compileCircuit c) (circuitInput i s) :=
  runCircuit_origin _ i t s (generated_circuit_nonempty raw c hg) horigin

/-- Numerical output for the precise contributing event is governed by the
independent lane contracts, not just by an equality to the executable evaluator. -/
theorem generated_origin_numerical_contract (raw : Params) (c : Config)
    (hg : resolveConfig raw = .generated c) (i : Inputs) (t s : Nat)
    (horigin : dataOrigin (compileCircuit c) i t = some s) :
    BusNumericalContract (compileCircuit c) (circuitInput i s)
      (runCircuit (compileCircuit c) i t).data := by
  rw [generated_circuit_origin raw c hg i t s horigin]
  exact evalBus_contract _ _

theorem generated_circuit_progress (raw : Params) (c : Config)
    (hg : resolveConfig raw = .generated c) (i : Inputs) (s : Nat)
    (hservice : (circuitEnable (compileCircuit c) i) s = true) :
    ∃ t, dataOrigin (compileCircuit c) i t = some s ∧
      BusNumericalContract (compileCircuit c) (circuitInput i s)
        (runCircuit (compileCircuit c) i t).data := by
  obtain ⟨t, ho, hd⟩ := runCircuit_eventual_delivery (compileCircuit c) i s
    (generated_circuit_nonempty raw c hg) hservice
  refine ⟨t, ho, ?_⟩
  rw [hd]
  exact evalBus_contract _ _

/-- Wrap, saturation and floating configurations deliver a present numerical
word for every present admitted source sample at the fixed delay. These
premises concern only configuration, source inputs and enable history. -/
theorem generated_present_progress (raw : Params) (c : Config)
    (hg : resolveConfig raw = .generated c) (i : Inputs) (s a b : Nat)
    (hmodes : NoFlagArithmetic (compileCircuit c))
    (ha : i.a s = some a) (hb : i.b s = some b)
    (hservice : (circuitEnable (compileCircuit c) i) s = true) :
    ∃ t word, dataOrigin (compileCircuit c) i t = some s ∧
      (runCircuit (compileCircuit c) i t).data = some word ∧
      BusNumericalContract (compileCircuit c) (some a, some b) (some word) :=
  runCircuit_present_progress _ i s a b (generated_circuit_nonempty raw c hg)
    hmodes ha hb hservice

/-- The source bussifier forces unsigned, binary-point-zero output metadata.
The width is the exact sum of the generated lane widths. -/
def publicOutputFormat (c : Config) : FixedFormat :=
  ⟨Packing.width (c.lanes.map fun lane => lane.out.width), false, 0⟩

theorem generated_public_output_format (raw : Params) (c : Config)
    (hg : resolveConfig raw = .generated c) (i : Inputs) (t word : Nat)
    (hword : (runCircuit (compileCircuit c) i t).data = some word) :
    word < 2 ^ (publicOutputFormat c).width ∧
      (publicOutputFormat c).signed = false ∧ (publicOutputFormat c).bp = 0 := by
  have hb := runCircuit_output_bound (compileCircuit c) i t word hword
  rw [Circuit.outputWidth, generated_output_widths raw c hg] at hb
  exact ⟨hb, rfl, rfl⟩

/-- Exact behavior of a continuously enabled generated configuration. -/
theorem generated_continuous_delivery (raw : Params) (c : Config)
    (hg : resolveConfig raw = .generated c) (i : Inputs) (s : Nat)
    (he : circuitEnable (compileCircuit c) i = fun _ => true) :
    (runCircuit (compileCircuit c) i (s + (c.latency + 2 * c.pipeline))).data =
      evalBus (compileCircuit c) (circuitInput i s) :=
  runCircuit_continuous_delivery _ i s (generated_circuit_nonempty raw c hg) he

end Casper.BusAddsubFamily

namespace Casper.BusAddsubFamily
namespace Simulink
open Casper.Simulink Casper.HW

variable (c : Config) (miscTy : Ty)

def sidebands : Ports :=
  join (bus (Fin c.misc.toNat) miscTy) (bus (Fin c.async.toNat) flagTy)

def inputs : Ports :=
  let g := compileCircuit c
  { join (single (packed g.aWidths.sum))
      (join (single (packed g.bWidths.sum)) (sidebands c miscTy)) with hasSync := !c.async }

def outputs : Ports :=
  { join (single (packed (compileCircuit c).outputWidth)) (sidebands c miscTy)
    with hasSync := !c.async }

def encode (x : Stream (inputs c miscTy)) : Inputs :=
  ⟨fun t => some ((x t).data (.inl ())).toNat,
   fun t => some ((x t).data (.inr (.inl ()))).toNat,
   fun t => if h : 0 < c.misc.toNat then
     some ((x t).data (.inr (.inr (.inl ⟨0, h⟩)))).toNat else none,
   fun t => if h : 0 < c.async.toNat then
     ((x t).data (.inr (.inr (.inr ⟨0, h⟩)))).toNat == 1 else true⟩

def decode (x : Stream (inputs c miscTy)) (t : Nat) (y : Outputs) :
    PortFrame (outputs c miscTy) :=
  ⟨fun i => BitVec.ofNat _ (Sum.elim (fun _ => y.data.getD 0)
    (Sum.elim (fun _ => y.misc.getD 0) (fun _ => (y.valid.getD false).toNat)) i),
    ((dataOrigin (compileCircuit c) (encode c miscTy x) t).map (pulses x)).getD false⟩

def block : SimulinkBlock (inputs c miscTy) (outputs c miscTy) :=
  ⟨fun x t => decode c miscTy x t (runCircuit (compileCircuit c) (encode c miscTy x) t)⟩

theorem spec (raw : Params) (hg : resolveConfig raw = .generated c)
    (x : Stream (inputs c miscTy)) (t : Nat) :
    ∃ y, PublicContract (compileCircuit c) (encode c miscTy x) t y ∧
      (block c miscTy).run x t = decode c miscTy x t y :=
  ⟨_, (generated_circuit_contract raw c hg (encode c miscTy x) t).2.2.2, rfl⟩

theorem sync (h : c.async = false) :
    SyncContract (block c miscTy) (totalDelay (compileCircuit c)) := by
  have hs : (!c.async) = true := by simp [h]
  refine ⟨hs, hs, fun x => ?_⟩
  funext t
  change (!c.async && ((dataOrigin (compileCircuit c) (encode c miscTy x) t).map
    (pulses x)).getD false) = _
  rw [hs, Bool.true_and, data_origin_contract]
  unfold shift totalDelay
  split
  · rw [History.eventTimes_succ]
    simp [circuitEnable, compileCircuit, h]
  · rfl

end Simulink
end Casper.BusAddsubFamily
