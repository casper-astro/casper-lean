import CasperLean.Blocks.MixerModel
import CasperLean.Core.Ports

/-!
# Mixer executable refinement and full request adapter

The main refinement uses the accepted DDS proof, executable word-delay
refinement (`din_delay<i>` and `dds_coefficient_delay<port>`), and the actual
mixer-owned `Rcmult.generate true` Netlist.run proof (covering both
combinational `mult_latency = 0` and pipelined `mult_latency > 0`), not an
assumed child contract. Outer `none` denotes an upfront-rejected request; inner
`none` is optional modeled absence at a real port.
-/

namespace Casper.Mixer

/-- `CASPER-274` positive contract: at `mult_latency = 0`, mixer-owned `rcmult`
executes combinational `Mult0_comb`/`Mult1_comb` and delivers immediate products
of the aligned data and aligned coefficient streams. -/
theorem multiplier_combinational (c : Resolved) (ins : Inputs) (lane : Nat)
    (component : Component) (t : Nat) (hL : c.latency = 0) :
    multiplierOutput c ins lane component t =
      (alignedDataSpec c ins lane t).bind (fun d =>
        (alignedCoefficientSpec c ins lane (waveform component) t).bind (fun k =>
          some (Casper.Rcmult.product (childConfig c lane component) d k))) := by
  have hcomb := Casper.Rcmult.combinational_sample (c.realConfig lane) (c.imagConfig lane)
    (multiplierInputs c ins lane t) t t (Nat.le_refl t)
  have hsam := Casper.Rcmult.streamInputs_samples (alignedDataAt c ins lane)
    (alignedCoefficientAt c ins lane .sine) (alignedCoefficientAt c ins lane .cosine)
    t t (Nat.le_refl t)
  have hd : alignedDataAt c ins lane t = alignedDataSpec c ins lane t :=
    alignedData_refinement c ins lane t
  have hs : alignedCoefficientAt c ins lane .sine t =
      alignedCoefficientSpec c ins lane .sine t :=
    alignedCoefficient_refinement c ins lane .sine t
  have hc : alignedCoefficientAt c ins lane .cosine t =
      alignedCoefficientSpec c ins lane .cosine t :=
    alignedCoefficient_refinement c ins lane .cosine t
  unfold multiplierOutput
  rw [hL]
  cases component with
  | real =>
      simpa only [outputIndex, childConfig, waveform, multiplierInputs, hsam.1, hsam.2.2,
        hd, hc] using hcomb.1
  | imag =>
      simpa only [outputIndex, childConfig, waveform, multiplierInputs, hsam.1, hsam.2.1,
        hd, hs] using hcomb.2

theorem multiplier_refinement (c : Resolved) (ins : Inputs) (lane : Nat)
    (component : Component) (t : Nat) (hL : 0 < c.latency) :
    multiplierOutput c ins lane component t =
      Casper.Rcmult.streamLane c.latency (childConfig c lane component)
        (alignedDataSpec c ins lane)
        (alignedCoefficientSpec c ins lane (waveform component)) t := by
  have hd : alignedDataAt c ins lane = alignedDataSpec c ins lane := by
    funext k; exact alignedData_refinement c ins lane k
  have hc : ∀ w, alignedCoefficientAt c ins lane w = alignedCoefficientSpec c ins lane w := by
    intro w; funext k; exact alignedCoefficient_refinement c ins lane w k
  have hgen : Casper.Rcmult.generate true c.latency (c.realConfig lane) (c.imagConfig lane) =
      Casper.Rcmult.machine c.latency (c.realConfig lane) (c.imagConfig lane) := by
    simp [Casper.Rcmult.generate, show c.latency ≠ 0 by omega]
  have hr := Casper.Rcmult.stream_contract c.latency hL
    (c.realConfig lane) (c.imagConfig lane) (alignedDataAt c ins lane)
    (alignedCoefficientAt c ins lane .sine) (alignedCoefficientAt c ins lane .cosine)
    t t (Nat.le_refl t)
  unfold multiplierOutput
  rw [hgen]
  cases component with
  | real => simpa [multiplierInputs, outputIndex, childConfig, waveform, hd, hc] using hr.1
  | imag => simpa [multiplierInputs, outputIndex, childConfig, waveform, hd, hc] using hr.2

/-- Principal pointwise bridge for all configurations (including `mult_latency = 0`
combinational mode and all `dataDelay`/`coeffDelay` alignment settings), all
lanes, all output kinds, all optional data histories, arbitrary sync, and every
natural clock. -/
theorem outputAt_eq_publicSpec (c : Resolved) (ins : Inputs) (port : Port) (t : Nat) :
    outputAt (generate c) ins port t = publicSpec c ins port t := by
  cases port with
  | sync => simp [outputAt, generate, routing, publicSpec, sync_refinement]
  | data lane component =>
      by_cases hl : lane < c.lanes
      · by_cases hL : c.latency = 0
        · simp [outputAt, generate, routing, publicSpec, laneSpec, hl, hL,
            multiplier_combinational c ins lane component t hL]
        · have hp : 0 < c.latency := by omega
          simp [outputAt, generate, routing, publicSpec, laneSpec, hl, hL,
            multiplier_refinement c ins lane component t hp]
      · simp [outputAt, generate, routing, publicSpec, hl]

theorem run_eq_specRun (c : Resolved) (ins : Inputs) (horizon : Nat) :
    run (generate c) ins horizon = specRun c ins horizon := by
  have h : outputAt (generate c) ins = publicSpec c ins := by
    funext port t
    exact outputAt_eq_publicSpec c ins port t
  simp only [run, specRun, h]
  rfl

theorem run_shape (g : Circuit) (ins : Inputs) (horizon : Nat) :
    (run g ins horizon).map (fun row => (row.1, row.2.length)) =
      g.ports.map (fun port => (port, horizon + 1)) := by
  simp [run, List.map_map, Function.comp_def]

theorem run_prefix (g : Circuit) (ins : Inputs) (short long : Nat) (h : short ≤ long) :
    run g ins short = (run g ins long).map
      (fun row => (row.1, row.2.take (short + 1))) := by
  simp [run, List.map_map, Function.comp_def, ← List.map_take, List.take_range,
    Nat.min_eq_left (Nat.succ_le_succ h)]

theorem complete_contract (c : Resolved) (ins : Inputs) :
    (∀ port t, outputAt (generate c) ins port t = publicSpec c ins port t) ∧
    (∀ horizon, run (generate c) ins horizon = specRun c ins horizon) ∧
    (∀ horizon, (run (generate c) ins horizon).length = 2 * c.lanes + 1) ∧
    (∀ horizon, (run (generate c) ins horizon).map (fun row => (row.1, row.2.length)) =
      (publicPorts c.lanes).map (fun port => (port, horizon + 1))) := by
  refine ⟨outputAt_eq_publicSpec c ins, run_eq_specRun c ins, ?_, ?_⟩
  · intro horizon
    simp [run, generate, publicPorts_length]
  · intro horizon
    exact run_shape (generate c) ins horizon

theorem empty_complete_contract (ins : Inputs) :
    (∀ port t, outputAt emptyCircuit ins port t = none) ∧
    (∀ horizon, run emptyCircuit ins horizon = []) ∧ emptyCircuit.ports = [] := by
  refine ⟨?_, ?_, rfl⟩
  · intro port t; rfl
  · intro horizon; rfl

structure ResolvedData (p : Request) where
  dds : Casper.Dds.ResolvedData (ddsRequest p)
  realConfig : Nat → ChildConfig
  imagConfig : Nat → ChildConfig

def constantConfig (p : Request) (data : ResolvedData p) : Resolved :=
  { lanes := laneCount p, latency := multiplierLatency p
    dataDelay := 0, coeffDelay := 0, ddsSync := none
    children := Casper.Dds.constantChildren (Casper.Dds.constantParams (ddsRequest p))
      data.dds.constants
    realConfig := data.realConfig, imagConfig := data.imagConfig }

def oscillatorConfig (p : Request) (data : ResolvedData p)
    (h : Casper.Dds.OscillatorDomain (ddsRequest p)) : Resolved :=
  { lanes := laneCount p, latency := multiplierLatency p
    dataDelay := dataDelay p, coeffDelay := coeffDelay p, ddsSync := some 1
    children := Casper.Dds.oscillatorChildren
      (Casper.Dds.oscillatorParams (ddsRequest p) h) (data.dds.images h)
    realConfig := data.realConfig, imagConfig := data.imagConfig }

/-- Construction is source-ordered. Upfront-rejected requests assemble no
circuit (`none`), distinct from the valid `nstreams = 0` empty circuit. -/
def assemble (p : Request) (data : ResolvedData p) : Option Circuit :=
  match h : resolve p with
  | .emptyEarly => some emptyCircuit
  | .rejected _ => none
  | .constants => some (generate (constantConfig p data))
  | .oscillators =>
      some (generate (oscillatorConfig p data (oscillator_resolution_facts p h).2.2.2.2.2.2.2.2.2.1))

def requestSpec (p : Request) (data : ResolvedData p) (ins : Inputs)
    (port : Port) (t : Nat) : Option (Option Value) :=
  match h : resolve p with
  | .emptyEarly => some none
  | .rejected _ => none
  | .constants => some (publicSpec (constantConfig p data) ins port t)
  | .oscillators =>
      some (publicSpec (oscillatorConfig p data (oscillator_resolution_facts p h).2.2.2.2.2.2.2.2.2.1)
        ins port t)

/-- Total request-to-execution theorem, including the successful empty case,
every upfront-rejected request, and every resolved constant/oscillator circuit
(including `mult_latency = 0` and arbitrary valid `bram_latency`). -/
theorem resolve_executable_contract (p : Request) (data : ResolvedData p)
    (ins : Inputs) (port : Port) (t : Nat) :
    (assemble p data).map (fun g => outputAt g ins port t) =
      requestSpec p data ins port t := by
  unfold assemble requestSpec
  split
  · rfl
  · rfl
  · simp only [Option.map_some, outputAt_eq_publicSpec]
  · simp only [Option.map_some, outputAt_eq_publicSpec]

theorem resolved_constant_assembly (p : Request) (data : ResolvedData p)
    (h : resolve p = .constants) :
    assemble p data = some (generate (constantConfig p data)) := by
  unfold assemble; split <;> simp_all

theorem resolved_oscillator_assembly (p : Request) (data : ResolvedData p)
    (h : Casper.Dds.OscillatorDomain (ddsRequest p)) (hr : resolve p = .oscillators) :
    assemble p data = some (generate (oscillatorConfig p data h)) := by
  unfold assemble; split <;> simp_all

theorem empty_assembly (p : Request) (data : ResolvedData p) (hz : p.nstreams = 0) :
    assemble p data = some emptyCircuit := by
  have he := (empty_priority p hz).2.1
  unfold assemble; split <;> simp_all

theorem rejected_unassembled (p : Request) (data : ResolvedData p) (err : ValidationError)
    (h : resolve p = .rejected err) (ins : Inputs) (port : Port) (t : Nat) :
    assemble p data = none ∧ requestSpec p data ins port t = none := by
  constructor
  · unfold assemble; split <;> simp_all
  · unfold requestSpec; split <;> simp_all

/-- `CASPER-215` positive contract: positive-stream zero-width requests are
rejected upfront with no assembled parent and no observation specification. -/
theorem zero_width_no_drawing (p : Request) (data : ResolvedData p)
    (hn : 0 < p.nstreams) (hb : p.nBits ≤ 0) (ins : Inputs) (port : Port) (t : Nat) :
    resolve p = .rejected .nonpositiveBits ∧ assemble p data = none ∧
      requestSpec p data ins port t = none := by
  have hr := (zero_width_rejected p hn hb).2
  exact ⟨hr, rejected_unassembled p data .nonpositiveBits hr ins port t⟩

theorem dds_constant_composition (p : Request) (data : ResolvedData p) :
    ddsCircuit (constantConfig p data) =
      Casper.Dds.constantCircuit (Casper.Dds.constantParams (ddsRequest p))
        data.dds.constants := rfl

theorem dds_oscillator_composition (p : Request) (data : ResolvedData p)
    (h : Casper.Dds.OscillatorDomain (ddsRequest p)) :
    ddsCircuit (oscillatorConfig p data h) =
      Casper.Dds.oscillatorCircuit (Casper.Dds.oscillatorParams (ddsRequest p) h)
        (data.dds.images h) := rfl

/-- `CASPER-275` positive contract (replaces retired `fixed_dds_latency`):
the resolved DDS oscillator latency equals the user's `bram_latency` rather than
being hardcoded to `2`. -/
theorem oscillator_dds_latency (p : Request) (h : Casper.Dds.OscillatorDomain (ddsRequest p)) :
    (Casper.Dds.oscillatorParams (ddsRequest p) h).latency = bramLatencyNat p := by
  have hf := (Casper.Dds.oscillator_resolved_fields (ddsRequest p) h 0).2.2.1
  have hpos := h.2.2
  change ((Casper.Dds.oscillatorParams (ddsRequest p) h).latency : Int) = p.bramLatency at hf
  unfold bramLatencyNat
  omega

theorem constant_coefficient (p : Request) (data : ResolvedData p) (ins : Inputs)
    (lane t : Nat) (w : Waveform) (hl : lane < laneCount p) (hw : p.nBits ≠ 0) :
    coefficientAt (constantConfig p data) ins lane w t =
      some (Casper.Dds.constantValue (data.dds.constants lane) w) := by
  unfold coefficientAt
  rw [dds_constant_composition, Casper.Dds.constant_output]
  have hguard : lane < (Casper.Dds.constantParams (ddsRequest p)).lanes ∧
      (Casper.Dds.constantParams (ddsRequest p)).nBits ≠ 0 := ⟨hl, hw⟩
  simp [hguard.1, hguard.2, sampleWord]

theorem oscillator_coefficient (p : Request) (data : ResolvedData p) (ins : Inputs)
    (h : Casper.Dds.OscillatorDomain (ddsRequest p)) (lane t : Nat)
    (w : Waveform) (hl : lane < laneCount p) :
    coefficientAt (oscillatorConfig p data h) ins lane w t =
      if t < bramLatencyNat p then some (wordTV (Casper.Blocks.LoOscFamily.word
        (Casper.Dds.oscChild (Casper.Dds.oscillatorParams (ddsRequest p) h) lane) 0))
      else (some (Casper.Dds.Sample.oscillator lane
        (Casper.Blocks.LoOscFamily.sampleSpec
          (Casper.Dds.oscChild (Casper.Dds.oscillatorParams (ddsRequest p) h) lane)
          (data.dds.images h lane) ins.sync w (t - bramLatencyNat p)))).bind sampleWord := by
  unfold coefficientAt
  rw [dds_oscillator_composition, Casper.Dds.oscillator_output_spec]
  have hlanes : lane < (Casper.Dds.oscillatorParams (ddsRequest p) h).lanes := hl
  simp only [hlanes, ↓reduceIte]
  have hlatency :
      (Casper.Dds.oscChild (Casper.Dds.oscillatorParams (ddsRequest p) h) lane).latency =
        bramLatencyNat p := oscillator_dds_latency p h
  by_cases ht : t < bramLatencyNat p <;>
    simp [Casper.Blocks.LoOscFamily.dataSpec, hlatency, ht, sampleWord]

/-- `CASPER-275` exact aligned coefficient contract: after `dds_coefficient_delay`
(depth `max(0, 2 - bram_latency)`), the coefficient arriving at `rcmult` at
clock `t` is startup zero for `t < dataDelay p + 2` and the exact oscillator
sample requested at `t - (dataDelay p + 2)` for `dataDelay p + 2 ≤ t`, for EVERY
valid `bram_latency ≥ 1`. -/
theorem aligned_oscillator_coefficient (p : Request) (data : ResolvedData p) (ins : Inputs)
    (hr : resolve p = .oscillators) (h : Casper.Dds.OscillatorDomain (ddsRequest p))
    (lane t : Nat) (w : Waveform) (hl : lane < laneCount p) :
    alignedCoefficientAt (oscillatorConfig p data h) ins lane w t =
      if t < dataDelay p + 2 then some (wordTV (Casper.Blocks.LoOscFamily.word
        (Casper.Dds.oscChild (Casper.Dds.oscillatorParams (ddsRequest p) h) lane) 0))
      else some (wordTV (Casper.Blocks.LoOscFamily.word
        (Casper.Dds.oscChild (Casper.Dds.oscillatorParams (ddsRequest p) h) lane)
        (data.dds.images h lane w
          (Casper.Blocks.LoOscFamily.specAddress
            (Casper.Dds.oscillatorParams (ddsRequest p) h).width
            ((Casper.Dds.oscillatorParams (ddsRequest p) h).start lane)
            (Casper.Dds.oscillatorParams (ddsRequest p) h).step
            ins.sync (t - (dataDelay p + 2)))).val)) := by
  have halign := phase_data_alignment_invariant p hr
  have hsum : bramLatencyNat p + coeffDelay p = dataDelay p + 2 := halign.1
  have hbl_pos : 0 < p.bramLatency := (oscillator_resolution_facts p hr).2.2.2.2.2.2.1
  have hbl_nat : 0 < bramLatencyNat p := by unfold bramLatencyNat; omega
  have hzero_bits :
      { wordTV (Casper.Blocks.LoOscFamily.word
          (Casper.Dds.oscChild (Casper.Dds.oscillatorParams (ddsRequest p) h) lane) 0)
        with bits := 0 } =
        wordTV (Casper.Blocks.LoOscFamily.word
          (Casper.Dds.oscChild (Casper.Dds.oscillatorParams (ddsRequest p) h) lane) 0) := by
    simp [wordTV, Casper.Blocks.LoOscFamily.word]
  unfold alignedCoefficientAt
  rw [wordDelay_refinement]
  change wordDelaySpec (coeffDelay p) (coefficientAt (oscillatorConfig p data h) ins lane w) t = _
  unfold wordDelaySpec
  rw [oscillator_coefficient p data ins h lane t w hl]
  by_cases hc : coeffDelay p ≤ t
  · have hnow : (if t < bramLatencyNat p then
        some (wordTV (Casper.Blocks.LoOscFamily.word
          (Casper.Dds.oscChild (Casper.Dds.oscillatorParams (ddsRequest p) h) lane) 0))
      else (some (Casper.Dds.Sample.oscillator lane
        (Casper.Blocks.LoOscFamily.sampleSpec
          (Casper.Dds.oscChild (Casper.Dds.oscillatorParams (ddsRequest p) h) lane)
          (data.dds.images h lane) ins.sync w (t - bramLatencyNat p)))).bind sampleWord).isSome = true := by
      split <;> simp [Casper.Blocks.LoOscFamily.sampleSpec, sampleWord]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hnow
    rw [hv]
    simp only [hc, ↓reduceIte]
    change coefficientAt (oscillatorConfig p data h) ins lane w (t - coeffDelay p) = _
    rw [oscillator_coefficient p data ins h lane (t - coeffDelay p) w hl]
    by_cases ht : t < dataDelay p + 2
    · have ht' : t - coeffDelay p < bramLatencyNat p := by omega
      simp [ht, ht']
    · have ht' : ¬ t - coeffDelay p < bramLatencyNat p := by omega
      have hsub : t - coeffDelay p - bramLatencyNat p = t - (dataDelay p + 2) := by omega
      simp [ht, ht', hsub, Casper.Blocks.LoOscFamily.sampleSpec, sampleWord, Casper.Dds.oscChild]
  · have ht : t < dataDelay p + 2 := by omega
    have hnow : (if t < bramLatencyNat p then
        some (wordTV (Casper.Blocks.LoOscFamily.word
          (Casper.Dds.oscChild (Casper.Dds.oscillatorParams (ddsRequest p) h) lane) 0))
      else (some (Casper.Dds.Sample.oscillator lane
        (Casper.Blocks.LoOscFamily.sampleSpec
          (Casper.Dds.oscChild (Casper.Dds.oscillatorParams (ddsRequest p) h) lane)
          (data.dds.images h lane) ins.sync w (t - bramLatencyNat p)))).bind sampleWord) =
      some (wordTV (Casper.Blocks.LoOscFamily.word
        (Casper.Dds.oscChild (Casper.Dds.oscillatorParams (ddsRequest p) h) lane)
        (if t < bramLatencyNat p then 0 else
          (data.dds.images h lane w
            (Casper.Blocks.LoOscFamily.specAddress
              (Casper.Dds.oscillatorParams (ddsRequest p) h).width
              ((Casper.Dds.oscillatorParams (ddsRequest p) h).start lane)
              (Casper.Dds.oscillatorParams (ddsRequest p) h).step
              ins.sync (t - bramLatencyNat p))).val))) := by
      split <;> simp [Casper.Blocks.LoOscFamily.sampleSpec, sampleWord, Casper.Dds.oscChild]
    rw [hnow]
    simp only [hc, ↓reduceIte, ht]
    simp [wordTV, Casper.Blocks.LoOscFamily.word]

/-- Parent multiplier readout is the accepted initialized operational history
machine for `0 < c.latency`, including current-presence gating and typed startup
zero. This is an equivalence to the actual seven-node Netlist.run used by
`multiplierOutput`. -/
theorem multiplier_operational_state (c : Resolved) (ins : Inputs) (lane : Nat)
    (component : Component) (t : Nat) (hL : 0 < c.latency) :
    multiplierOutput c ins lane component t =
      Casper.Rcmult.operationalOutput c.latency hL
        (childConfig c lane component) (multiplierInputs c ins lane t)
        (coefficientIndex component) t := by
  have hgen : Casper.Rcmult.generate true c.latency (c.realConfig lane) (c.imagConfig lane) =
      Casper.Rcmult.machine c.latency (c.realConfig lane) (c.imagConfig lane) := by
    simp [Casper.Rcmult.generate, show c.latency ≠ 0 by omega]
  have hs := Casper.Rcmult.machine_operational_state c.latency hL
    (c.realConfig lane) (c.imagConfig lane)
    (multiplierInputs c ins lane t) t t (Nat.le_refl t)
  unfold multiplierOutput
  rw [hgen]
  cases component with
  | real =>
      simpa only [outputIndex, childConfig, coefficientIndex] using hs.1
  | imag =>
      simpa only [outputIndex, childConfig, coefficientIndex] using hs.2

def multiplierState (c : Resolved) (ins : Inputs) (lane : Nat)
    (component : Component) (horizon time : Nat) :
    Fin c.latency → Option Casper.Rcmult.InputEvent :=
  Casper.Rcmult.operationalState c.latency (multiplierInputs c ins lane horizon)
    (coefficientIndex component) time

theorem multiplier_state_initial (c : Resolved) (ins : Inputs) (lane : Nat)
    (component : Component) (horizon : Nat) :
    multiplierState c ins lane component horizon 0 = fun _ => none := rfl

theorem multiplier_state_transition (c : Resolved) (ins : Inputs) (lane : Nat)
    (component : Component) (horizon time : Nat) :
    multiplierState c ins lane component horizon (time + 1) =
      Casper.Rcmult.shiftState c.latency
        (Casper.Rcmult.eventAt (multiplierInputs c ins lane horizon)
          (coefficientIndex component) time)
        (multiplierState c ins lane component horizon time) := rfl

theorem multiplier_state_closed (c : Resolved) (ins : Inputs) (lane : Nat)
    (component : Component) (horizon time : Nat) :
    multiplierState c ins lane component horizon time =
      Casper.Rcmult.historyState c.latency (multiplierInputs c ins lane horizon)
        (coefficientIndex component) time :=
  Casper.Rcmult.operationalState_eq_history c.latency
    (multiplierInputs c ins lane horizon) (coefficientIndex component) time

theorem multiplier_state_terminal (c : Resolved) (ins : Inputs) (lane : Nat)
    (component : Component) (horizon time : Nat)
    (hL : 0 < c.latency) (ht : c.latency ≤ time) :
    multiplierState c ins lane component horizon time
      ⟨c.latency - 1, by omega⟩ =
      Casper.Rcmult.eventAt (multiplierInputs c ins lane horizon)
        (coefficientIndex component) (time - c.latency) :=
  Casper.Rcmult.operational_mature c.latency hL
    (multiplierInputs c ins lane horizon) (coefficientIndex component) time ht

end Casper.Mixer

namespace Casper.Mixer
namespace Simulink
open Casper.Simulink

open Casper.HW

def inputs (c : Resolved) (ty : Fin c.lanes → Ty) : Ports :=
  ⟨Fin c.lanes, ty, true⟩

def outputs (c : Resolved) (ty : Fin c.lanes → Ty) : Ports :=
  ⟨Fin c.lanes × Component, fun i =>
    let coeff := Dds.Simulink.childTy (waveform i.2) (c.children i.1)
    (Rcmult.product (childConfig c i.1 i.2) ⟨ty i.1, 0⟩ ⟨coeff, 0⟩).ty, true⟩

def encode {c : Resolved} {ty : Fin c.lanes → Ty} (x : Stream (inputs c ty)) : Inputs :=
  ⟨pulses x, fun i t => if h : i < c.lanes then some ((x t).tv ⟨i, h⟩) else none⟩

def frame (c : Resolved) (ty : Fin c.lanes → Ty) (y : Port → Option Value) :
    PortFrame (outputs c ty) :=
  ⟨fun i => match y (.data i.1 i.2) with
    | some (.data v) => BitVec.ofNat _ v.bits
    | _ => 0,
   match y .sync with
    | some (.sync b) => b
    | _ => false⟩

def block (c : Resolved) (ty : Fin c.lanes → Ty) : SimulinkBlock (inputs c ty) (outputs c ty) :=
  ⟨fun x t => frame c ty (fun p => outputAt (generate c) (encode x) p t)⟩

theorem spec (c : Resolved) (ty : Fin c.lanes → Ty) :
    Spec (block c ty) (fun x t => frame c ty (fun p => publicSpec c (encode x) p t)) := by
  intro x
  funext t
  exact congrArg (frame c ty) (funext fun p => (complete_contract c (encode x)).1 p t)

theorem sync (c : Resolved) (ty : Fin c.lanes → Ty) :
    SyncContract (block c ty) c.syncLatency := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec c ty x]
  funext t
  change syncSpec c.syncLatency (pulses x) t = _
  unfold syncSpec shift
  repeat (first | split | rfl | omega)

end Simulink
end Casper.Mixer
