import CasperLean.Blocks.MixerContract

/-!
# Mixer values, timing, input-event identity and progress

All observations below concern the generated executable composition across both
combinational (`mult_latency = 0`, `CASPER-274`) and pipelined (`mult_latency > 0`)
multiplier configurations and arbitrary `dataDelay`/`coeffDelay` alignment stages
(`CASPER-275`). Service conditions concern source data presence and finite child
descriptors. No enable, compression, reset flush or backpressure is invented.
-/

namespace Casper.Mixer

open Casper.HW Casper.Fixed

def observedWord : Option Value → Option TV
  | some (.data word) => some word
  | _ => none

theorem sync_exact_latency (c : Resolved) (ins : Inputs) (n : Nat) :
    outputAt (generate c) ins .sync (n + c.syncLatency) = some (.sync (ins.sync n)) := by
  rw [outputAt_eq_publicSpec]
  simp [publicSpec, syncSpec]

theorem sync_startup_zero (c : Resolved) (ins : Inputs) (t : Nat)
    (ht : t < c.syncLatency) :
    outputAt (generate c) ins .sync t = some (.sync false) := by
  rw [outputAt_eq_publicSpec]
  simp [publicSpec, syncSpec, ht]

theorem output_startup_typed_zero (c : Resolved) (ins : Inputs)
    (lane : Nat) (component : Component) (t : Nat)
    (hl : lane < c.lanes) (ht : t < c.latency) (data coefficient : TV)
    (hd : alignedDataSpec c ins lane t = some data)
    (hc : alignedCoefficientSpec c ins lane (waveform component) t = some coefficient) :
    outputAt (generate c) ins (.data lane component) t =
      some (.data { Casper.Rcmult.product (childConfig c lane component)
        data coefficient with bits := 0 }) := by
  rw [outputAt_eq_publicSpec]
  simp [publicSpec, laneSpec, hl, show c.latency ≠ 0 by omega, Casper.Rcmult.streamLane,
    hd, hc, show ¬ c.latency ≤ t by omega]

/-- `CASPER-274` combinational delivery: when `c.latency = 0`, every aligned
input event at clock `n` is delivered immediately at clock `n` with zero
startup cycles; when `c.dataDelay = 0` as well, `sync_out` is a direct wire. -/
theorem combinational_output_delivery (c : Resolved) (ins : Inputs)
    (lane : Nat) (component : Component) (n : Nat)
    (hl : lane < c.lanes) (hL : c.latency = 0)
    (data coefficient : TV)
    (hd : alignedDataSpec c ins lane n = some data)
    (hc : alignedCoefficientSpec c ins lane (waveform component) n = some coefficient) :
    outputAt (generate c) ins (.data lane component) n =
      some (.data (Casper.Rcmult.product (childConfig c lane component) data coefficient)) ∧
    (c.dataDelay = 0 → outputAt (generate c) ins .sync n = some (.sync (ins.sync n))) := by
  constructor
  · rw [outputAt_eq_publicSpec]
    simp [publicSpec, laneSpec, hl, hL, hd, hc]
  · intro hdd
    rw [outputAt_eq_publicSpec]
    simp [publicSpec, Resolved.syncLatency, syncSpec, hL, hdd]

/-- Unified delivery for every nonnegative multiplier latency (`c.latency = 0`
combinational and `0 < c.latency` pipelined) and arbitrary `dataDelay`/`coeffDelay`. -/
theorem output_delivery (c : Resolved) (ins : Inputs)
    (lane : Nat) (component : Component) (n : Nat)
    (hl : lane < c.lanes)
    (data coefficient nowData nowCoefficient : TV)
    (hd : alignedDataSpec c ins lane n = some data)
    (hc : alignedCoefficientSpec c ins lane (waveform component) n = some coefficient)
    (hnd : alignedDataSpec c ins lane (n + c.latency) = some nowData)
    (hnc : alignedCoefficientSpec c ins lane (waveform component) (n + c.latency) =
      some nowCoefficient) :
    outputAt (generate c) ins (.data lane component) (n + c.latency) =
      some (.data (Casper.Rcmult.product (childConfig c lane component) data coefficient)) := by
  rw [outputAt_eq_publicSpec]
  by_cases hL : c.latency = 0
  · simp [publicSpec, laneSpec, hl, hL, hd, hc]
  · simp [publicSpec, laneSpec, hl, hL, Casper.Rcmult.streamLane, hd, hc, hnd, hnc]

theorem output_current_data_hole (c : Resolved) (ins : Inputs)
    (lane : Nat) (component : Component) (t : Nat)
    (hd : alignedDataSpec c ins lane t = none) :
    outputAt (generate c) ins (.data lane component) t = none := by
  rw [outputAt_eq_publicSpec]
  by_cases hl : lane < c.lanes
  · by_cases hL : c.latency = 0 <;>
      simp [publicSpec, laneSpec, hl, hL, Casper.Rcmult.streamLane, hd]
  · simp [publicSpec, hl]

theorem output_current_coefficient_hole (c : Resolved) (ins : Inputs)
    (lane : Nat) (component : Component) (t : Nat)
    (hc : alignedCoefficientSpec c ins lane (waveform component) t = none) :
    outputAt (generate c) ins (.data lane component) t = none := by
  rw [outputAt_eq_publicSpec]
  by_cases hl : lane < c.lanes
  · cases hd : alignedDataSpec c ins lane t <;> by_cases hL : c.latency = 0 <;>
      simp [publicSpec, laneSpec, hl, hL, Casper.Rcmult.streamLane, hd, hc]
  · simp [publicSpec, hl]

theorem output_past_data_hole (c : Resolved) (ins : Inputs)
    (lane : Nat) (component : Component) (n : Nat)
    (hd : alignedDataSpec c ins lane n = none) :
    outputAt (generate c) ins (.data lane component) (n + c.latency) = none := by
  rw [outputAt_eq_publicSpec]
  by_cases hl : lane < c.lanes
  · by_cases hL : c.latency = 0
    · simp [publicSpec, laneSpec, hl, hL, hd]
    · cases hn : alignedDataSpec c ins lane (n + c.latency) <;>
        cases hc : alignedCoefficientSpec c ins lane (waveform component) (n + c.latency) <;>
        simp [publicSpec, laneSpec, hl, hL, Casper.Rcmult.streamLane, hn, hc, hd]
  · simp [publicSpec, hl]

theorem output_past_coefficient_hole (c : Resolved) (ins : Inputs)
    (lane : Nat) (component : Component) (n : Nat)
    (hc : alignedCoefficientSpec c ins lane (waveform component) n = none) :
    outputAt (generate c) ins (.data lane component) (n + c.latency) = none := by
  rw [outputAt_eq_publicSpec]
  by_cases hl : lane < c.lanes
  · by_cases hL : c.latency = 0
    · cases hd : alignedDataSpec c ins lane n <;> simp [publicSpec, laneSpec, hl, hL, hd, hc]
    · cases hn : alignedDataSpec c ins lane (n + c.latency) <;>
        cases hb : alignedCoefficientSpec c ins lane (waveform component) (n + c.latency) <;>
        cases hd : alignedDataSpec c ins lane n <;>
        simp [publicSpec, laneSpec, hl, hL, Casper.Rcmult.streamLane, hn, hb, hd, hc]
  · simp [publicSpec, hl]

/-- Ghost event identity at the `rcmult` boundary, independent of payload
equality. It is proof instrumentation and is not a physical output sideband. -/
structure Event where
  lane : Nat
  clock : Nat
  data : TV
  coefficient : TV
  deriving DecidableEq, Repr

def inputEvent (c : Resolved) (ins : Inputs) (lane : Nat)
    (component : Component) (n : Nat) : Option Event := do
  let data ← alignedDataSpec c ins lane n
  let coefficient ← alignedCoefficientSpec c ins lane (waveform component) n
  pure ⟨lane, n, data, coefficient⟩

/-- Mature provenance follows clock slots (including `c.latency = 0` immediate
delivery and `0 < c.latency` delayed delivery with current-presence gating).
Startup zeros (`t < c.latency`) have no contributing event. -/
def deliveredEvent (c : Resolved) (ins : Inputs) (lane : Nat)
    (component : Component) (t : Nat) : Option Event :=
  if lane < c.lanes then do
    let _ ← alignedDataSpec c ins lane t
    let _ ← alignedCoefficientSpec c ins lane (waveform component) t
    if c.latency ≤ t then inputEvent c ins lane component (t - c.latency) else none
  else none

theorem input_event_identity (c : Resolved) (ins : Inputs) (lane : Nat)
    (component : Component) (n : Nat) (e : Event)
    (he : inputEvent c ins lane component n = some e) :
    e.lane = lane ∧ e.clock = n := by
  cases hd : alignedDataSpec c ins lane n with
  | none => simp [inputEvent, hd] at he
  | some data =>
      cases hc : alignedCoefficientSpec c ins lane (waveform component) n with
      | none => simp [inputEvent, hd, hc] at he
      | some coefficient =>
          have h : (⟨lane, n, data, coefficient⟩ : Event) = e := by
            simpa [inputEvent, hd, hc] using he
          rw [← h]
          exact ⟨rfl, rfl⟩

theorem mature_output_provenance (c : Resolved) (ins : Inputs)
    (lane : Nat) (component : Component) (t : Nat) (ht : c.latency ≤ t) :
    outputAt (generate c) ins (.data lane component) t =
      (deliveredEvent c ins lane component t).map (fun e =>
        .data (Casper.Rcmult.product (childConfig c lane component) e.data e.coefficient)) := by
  rw [outputAt_eq_publicSpec]
  by_cases hl : lane < c.lanes
  · by_cases hL : c.latency = 0
    · cases hd : alignedDataSpec c ins lane t <;>
        cases hc : alignedCoefficientSpec c ins lane (waveform component) t <;>
        simp [publicSpec, laneSpec, deliveredEvent, inputEvent, hl, hL, hd, hc]
    · simp [publicSpec, laneSpec, deliveredEvent, inputEvent, Casper.Rcmult.streamLane,
        hl, hL, ht]
  · simp [publicSpec, deliveredEvent, hl]

theorem delivered_event_origin (c : Resolved) (ins : Inputs)
    (lane : Nat) (component : Component) (t : Nat) (e : Event)
    (he : deliveredEvent c ins lane component t = some e) :
    lane < c.lanes ∧ c.latency ≤ t ∧ e.lane = lane ∧ e.clock + c.latency = t := by
  by_cases hl : lane < c.lanes
  · cases hd : alignedDataSpec c ins lane t with
    | none => simp [deliveredEvent, hl, hd] at he
    | some data =>
        cases hc : alignedCoefficientSpec c ins lane (waveform component) t with
        | none => simp [deliveredEvent, hl, hd, hc] at he
        | some coefficient =>
            by_cases ht : c.latency ≤ t
            · have hp : inputEvent c ins lane component (t - c.latency) = some e := by
                simpa [deliveredEvent, hl, hd, hc, ht] using he
              have hi := input_event_identity c ins lane component (t - c.latency) e hp
              exact ⟨hl, ht, hi.1, by omega⟩
            · simp [deliveredEvent, hl, hd, hc, ht] at he
  · simp [deliveredEvent, hl] at he

/-- Equal data words cannot conceal duplication. At a fixed component,
repeating an input lane/clock identity forces the same output lane and clock. -/
theorem no_duplication (c : Resolved) (ins : Inputs) (component : Component)
    (lane other t u : Nat) (e f : Event)
    (he : deliveredEvent c ins lane component t = some e)
    (hf : deliveredEvent c ins other component u = some f)
    (hid : e.lane = f.lane ∧ e.clock = f.clock) : lane = other ∧ t = u := by
  have ht := delivered_event_origin c ins lane component t e he
  have hu := delivered_event_origin c ins other component u f hf
  constructor <;> omega

theorem no_reordering (c : Resolved) (ins : Inputs) (component : Component)
    (lane t u : Nat) (e f : Event)
    (he : deliveredEvent c ins lane component t = some e)
    (hf : deliveredEvent c ins lane component u = some f) (htu : t < u) :
    e.clock < f.clock := by
  have ht := delivered_event_origin c ins lane component t e he
  have hu := delivered_event_origin c ins lane component u f hf
  omega

theorem component_alignment (c : Resolved) (ins : Inputs) (lane t : Nat)
    (e f : Event) (he : deliveredEvent c ins lane .real t = some e)
    (hf : deliveredEvent c ins lane .imag t = some f) :
    e.lane = f.lane ∧ e.clock = f.clock := by
  have hr := delivered_event_origin c ins lane .real t e he
  have hi := delivered_event_origin c ins lane .imag t f hf
  constructor <;> omega

theorem event_delivery_under_service (c : Resolved) (ins : Inputs)
    (lane : Nat) (component : Component) (n : Nat)
    (hl : lane < c.lanes)
    (data coefficient nowData nowCoefficient : TV)
    (hd : alignedDataSpec c ins lane n = some data)
    (hc : alignedCoefficientSpec c ins lane (waveform component) n = some coefficient)
    (hnd : alignedDataSpec c ins lane (n + c.latency) = some nowData)
    (hnc : alignedCoefficientSpec c ins lane (waveform component) (n + c.latency) =
      some nowCoefficient) :
    deliveredEvent c ins lane component (n + c.latency) =
      some ⟨lane, n, data, coefficient⟩ := by
  simp [deliveredEvent, inputEvent, hl, hd, hc, hnd, hnc]

/-- A concrete descriptor condition, not an output-behavior premise. Every
nonempty source-resolved DDS child satisfies it. -/
def ChildReady : Casper.Dds.Child → Prop
  | .constant request _ => request.nBits ≠ 0
  | .oscillator _ _ => True
  | .emptyOscillator => False

theorem coefficient_presence (c : Resolved) (ins : Inputs) (lane : Nat)
    (w : Waveform) (t : Nat) (hl : lane < c.lanes)
    (hr : ChildReady (c.children lane)) :
    ∃ coefficient, coefficientSpec c ins lane w t = some coefficient := by
  cases hh : c.children lane with
  | constant request resolved =>
      have hb : request.nBits ≠ 0 := by simpa [ChildReady, hh] using hr
      cases w <;>
        simp [coefficientSpec, Casper.Dds.publicSpec, Casper.Dds.childSpec,
          hh, hl, hb, sampleWord]
  | oscillator config images =>
      by_cases ht : t < config.latency <;>
        simp [coefficientSpec, Casper.Dds.publicSpec, Casper.Dds.childSpec,
          hh, hl, Casper.Blocks.LoOscFamily.dataSpec,
          Casper.Blocks.LoOscFamily.sampleSpec, ht, sampleWord]
  | emptyOscillator => simp [ChildReady, hh] at hr

theorem aligned_data_presence (c : Resolved) (ins : Inputs) (lane t : Nat)
    (hservice : ∀ n, ∃ data, ins.data lane n = some data) :
    ∃ data, alignedDataSpec c ins lane t = some data := by
  obtain ⟨now, hnow⟩ := hservice t
  obtain ⟨prev, hprev⟩ := hservice (t - c.dataDelay)
  unfold alignedDataSpec wordDelaySpec
  rw [hnow]
  by_cases ht : c.dataDelay ≤ t
  · exact ⟨prev, by simp [ht, hprev]⟩
  · exact ⟨{ now with bits := 0 }, by simp [ht]⟩

theorem aligned_coefficient_presence (c : Resolved) (ins : Inputs) (lane : Nat)
    (w : Waveform) (t : Nat) (hl : lane < c.lanes)
    (hr : ChildReady (c.children lane)) :
    ∃ coefficient, alignedCoefficientSpec c ins lane w t = some coefficient := by
  obtain ⟨now, hnow⟩ := coefficient_presence c ins lane w t hl hr
  obtain ⟨prev, hprev⟩ := coefficient_presence c ins lane w (t - c.coeffDelay) hl hr
  unfold alignedCoefficientSpec wordDelaySpec
  rw [hnow]
  by_cases ht : c.coeffDelay ≤ t
  · exact ⟨prev, by simp [ht, hprev]⟩
  · exact ⟨{ now with bits := 0 }, by simp [ht]⟩

/-- Under total data service, every aligned input event has an actual output
exactly `c.latency` clocks later (including `c.latency = 0` combinational mode
and all `dataDelay`/`coeffDelay` alignment settings). -/
theorem no_loss_under_input_service (c : Resolved) (ins : Inputs)
    (lane : Nat) (component : Component) (hl : lane < c.lanes)
    (hr : ChildReady (c.children lane))
    (hservice : ∀ n, ∃ data, ins.data lane n = some data) (n : Nat) :
    ∃ e, e.lane = lane ∧ e.clock = n ∧
      deliveredEvent c ins lane component (n + c.latency) = some e ∧
      outputAt (generate c) ins (.data lane component) (n + c.latency) =
        some (.data (Casper.Rcmult.product (childConfig c lane component)
          e.data e.coefficient)) := by
  obtain ⟨data, hd⟩ := aligned_data_presence c ins lane n hservice
  obtain ⟨nowData, hnd⟩ := aligned_data_presence c ins lane (n + c.latency) hservice
  obtain ⟨coefficient, hc⟩ :=
    aligned_coefficient_presence c ins lane (waveform component) n hl hr
  obtain ⟨nowCoefficient, hnc⟩ :=
    aligned_coefficient_presence c ins lane (waveform component) (n + c.latency) hl hr
  refine ⟨⟨lane, n, data, coefficient⟩, rfl, rfl, ?_, ?_⟩
  · exact event_delivery_under_service c ins lane component n hl
      data coefficient nowData nowCoefficient hd hc hnd hnc
  · exact output_delivery c ins lane component n hl
      data coefficient nowData nowCoefficient hd hc hnd hnc

theorem source_constant_ready (p : Request) (data : ResolvedData p)
    (hr : resolve p = .constants) :
    (constantConfig p data).latency = multiplierLatency p ∧
      ∀ lane, ChildReady ((constantConfig p data).children lane) := by
  have hf := constant_resolution_facts p hr
  refine ⟨rfl, fun _ => ?_⟩
  change p.nBits ≠ 0
  have hb := hf.2.1; omega

theorem source_oscillator_ready (p : Request) (data : ResolvedData p)
    (hd : Casper.Dds.OscillatorDomain (ddsRequest p))
    (_hr : resolve p = .oscillators) :
    (oscillatorConfig p data hd).latency = multiplierLatency p ∧
      ∀ lane, ChildReady ((oscillatorConfig p data hd).children lane) :=
  ⟨rfl, fun _ => trivial⟩

/-- Every active resolver branch (including `mult_latency = 0`) assembles a real
productive child composition. -/
theorem active_source_ready (p : Request) (data : ResolvedData p)
    (hr : resolve p = .constants ∨ resolve p = .oscillators) :
    ∃ c, assemble p data = some (generate c) ∧
      c.lanes = laneCount p ∧ c.latency = multiplierLatency p ∧
      c.syncLatency = syncLatency p ∧ ∀ lane, ChildReady (c.children lane) := by
  rcases hr with hr | hr
  · have hstep := (constant_resolution_facts p hr).2.2.2.2.2.2.2.2.1
    have hdd : dataDelay p = 0 := (constant_delays_zero p hstep).1
    exact ⟨constantConfig p data, resolved_constant_assembly p data hr,
      rfl, rfl, by simp [Resolved.syncLatency, constantConfig, syncLatency, hdd],
      (source_constant_ready p data hr).2⟩
  · have hd := (oscillator_resolution_facts p hr).2.2.2.2.2.2.2.2.2.1
    exact ⟨oscillatorConfig p data hd, resolved_oscillator_assembly p data hd hr,
      rfl, rfl, rfl, (source_oscillator_ready p data hd hr).2⟩

/-- Source-level progress for every active integer request (including
`mult_latency = 0` and all valid `bram_latency`), all inherited multiplier
modes, all lanes and arbitrary sync histories. -/
theorem source_no_loss_under_input_service (p : Request) (data : ResolvedData p)
    (ins : Inputs) (hr : resolve p = .constants ∨ resolve p = .oscillators)
    (lane : Nat) (component : Component) (hl : lane < laneCount p)
    (hservice : ∀ n, ∃ datum, ins.data lane n = some datum) (n : Nat) :
    ∃ g word, assemble p data = some g ∧
      outputAt g ins (.data lane component) (n + multiplierLatency p) = some (.data word) := by
  obtain ⟨c, ha, hlanes, hlatency, _, hready⟩ := active_source_ready p data hr
  have hlc : lane < c.lanes := by simpa only [hlanes] using hl
  obtain ⟨e, _, _, _, hout⟩ :=
    no_loss_under_input_service c ins lane component hlc (hready lane) hservice n
  refine ⟨generate c, Casper.Rcmult.product (childConfig c lane component)
    e.data e.coefficient, ha, ?_⟩
  simpa only [hlatency] using hout

/-- Exact decoded integer contract for every child precision and all
signedness, binary-point, rounding and overflow combinations (including
`c.latency = 0`). -/
theorem output_integer_contract (c : Resolved) (ins : Inputs)
    (lane : Nat) (component : Component) (n : Nat)
    (hl : lane < c.lanes)
    (data coefficient nowData nowCoefficient : TV)
    (hdf : Casper.Rcmult.Canonical data) (hcf : Casper.Rcmult.Canonical coefficient)
    (hd : alignedDataSpec c ins lane n = some data)
    (hc : alignedCoefficientSpec c ins lane (waveform component) n = some coefficient)
    (hnd : alignedDataSpec c ins lane (n + c.latency) = some nowData)
    (hnc : alignedCoefficientSpec c ins lane (waveform component) (n + c.latency) =
      some nowCoefficient) :
    (observedWord (outputAt (generate c) ins (.data lane component)
      (n + c.latency))).map TV.val =
      some (Casper.Rcmult.integerSpec (childConfig c lane component) data coefficient) := by
  rw [output_delivery c ins lane component n hl
    data coefficient nowData nowCoefficient hd hc hnd hnc]
  simp [observedWord, Casper.Rcmult.product_integerSpec _ _ _ hdf hcf]

theorem output_full_decode (c : Resolved) (ins : Inputs)
    (lane : Nat) (component : Component) (n : Nat)
    (hl : lane < c.lanes)
    (hm : (childConfig c lane component).precision = .full)
    (data coefficient nowData nowCoefficient : TV)
    (hdf : Casper.Rcmult.Canonical data) (hcf : Casper.Rcmult.Canonical coefficient)
    (hd : alignedDataSpec c ins lane n = some data)
    (hc : alignedCoefficientSpec c ins lane (waveform component) n = some coefficient)
    (hnd : alignedDataSpec c ins lane (n + c.latency) = some nowData)
    (hnc : alignedCoefficientSpec c ins lane (waveform component) (n + c.latency) =
      some nowCoefficient) :
    (observedWord (outputAt (generate c) ins (.data lane component)
      (n + c.latency))).map Casper.Rcmult.decode =
      some (Casper.Rcmult.decode data * Casper.Rcmult.decode coefficient) := by
  rw [output_delivery c ins lane component n hl
    data coefficient nowData nowCoefficient hd hc hnd hnc]
  simp [observedWord, Casper.Rcmult.product_full_decode _ hm _ _ hdf hcf]

/-- User precision has a total numerical formula without canonical-input
premises: exact requantization to binary point two and selected 8-bit fit. -/
theorem output_user_decode (c : Resolved) (ins : Inputs)
    (lane : Nat) (component : Component) (n : Nat)
    (hl : lane < c.lanes)
    (a : Arith) (q : Quant) (o : Ovf)
    (hm : (childConfig c lane component).precision = .user a q o)
    (data coefficient nowData nowCoefficient : TV)
    (hd : alignedDataSpec c ins lane n = some data)
    (hc : alignedCoefficientSpec c ins lane (waveform component) n = some coefficient)
    (hnd : alignedDataSpec c ins lane (n + c.latency) = some nowData)
    (hnc : alignedCoefficientSpec c ins lane (waveform component) (n + c.latency) =
      some nowCoefficient) :
    (observedWord (outputAt (generate c) ins (.data lane component)
      (n + c.latency))).map Casper.Rcmult.decode =
      some ((fit o (a = .signed) 8
        (requant q (data.val * coefficient.val) (data.ty.bp + coefficient.ty.bp) 2) : Rat) / 4) := by
  rw [output_delivery c ins lane component n hl
    data coefficient nowData nowCoefficient hd hc hnd hnc]
  simp [observedWord, Casper.Rcmult.product_user_decode _ a q o hm]

def productFormat (child : ChildConfig) (data coefficient : TV) : Ty :=
  match child.precision with
  | .full =>
      { w := data.ty.w + coefficient.ty.w
        arith := if data.ty.arith = .signed ∨ coefficient.ty.arith = .signed
          then .signed else .unsigned
        bp := data.ty.bp + coefficient.ty.bp }
  | .user a _ _ => { w := 8, arith := a, bp := 2 }

theorem product_format_exact (child : ChildConfig) (data coefficient : TV) :
    (Casper.Rcmult.product child data coefficient).ty = productFormat child data coefficient := by
  cases h : child.precision <;>
    simp [Casper.Rcmult.product, Casper.Rcmult.fullProduct,
      Casper.Rcmult.userProduct, productFormat, h]

theorem output_format_and_encoding (c : Resolved) (ins : Inputs)
    (lane : Nat) (component : Component) (n : Nat)
    (hl : lane < c.lanes)
    (data coefficient nowData nowCoefficient : TV)
    (hd : alignedDataSpec c ins lane n = some data)
    (hc : alignedCoefficientSpec c ins lane (waveform component) n = some coefficient)
    (hnd : alignedDataSpec c ins lane (n + c.latency) = some nowData)
    (hnc : alignedCoefficientSpec c ins lane (waveform component) (n + c.latency) =
      some nowCoefficient) :
    ∃ word,
      outputAt (generate c) ins (.data lane component) (n + c.latency) = some (.data word) ∧
      word.ty = productFormat (childConfig c lane component) data coefficient ∧
      word.bits < 2 ^ word.ty.w ∧ word.ty.bool = false := by
  refine ⟨Casper.Rcmult.product (childConfig c lane component) data coefficient,
    output_delivery c ins lane component n hl data coefficient nowData nowCoefficient
      hd hc hnd hnc, product_format_exact _ _ _, ?_, ?_⟩
  · exact Casper.Rcmult.product_bits_lt _ _ _
  · exact Casper.Rcmult.product_notBool _ _ _

def unitConstant (width : Nat) : Casper.LoConst.ConstantData :=
  ⟨{ w := width, arith := .unsigned, bp := 0 }, 1⟩

def unitConstants (width : Nat) : Casper.LoConst.Resolved :=
  ⟨unitConstant width, unitConstant width⟩

theorem unit_constant_value (width : Nat) (hw : 0 < width) :
    Casper.LoConst.value (unitConstant width) = Casper.Rcmult.unitWord width := by
  have hp : (1 : Int) < (2 : Int) ^ width := by
    exact_mod_cast Nat.one_lt_two_pow (Nat.ne_of_gt hw)
  have hc : Casper.LoConst.code (unitConstant width) = 1 := by
    apply Casper.LoConst.in_range_exact
    · simp [Casper.LoConst.lower, Casper.LoConst.isSigned, unitConstant]
    · simp only [Casper.LoConst.upper, Casper.LoConst.isSigned, unitConstant]
      simp
      omega
  have hb : Casper.LoConst.bits (unitConstant width) = 1 := by
    change (Casper.LoConst.code (unitConstant width) % (2 : Int) ^ width).toNat = 1
    rw [hc, Int.emod_eq_of_lt (by decide) hp]
    rfl
  change (⟨(unitConstant width).ty, Casper.LoConst.bits (unitConstant width)⟩ : TV) = _
  rw [hb]
  rfl

def unitConfig (lanes latency width : Nat) (realConfig imagConfig : Nat → ChildConfig) :
    Resolved :=
  { lanes := lanes, latency := latency, dataDelay := 0, coeffDelay := 0, ddsSync := none
    children := fun _ => .constant ⟨width, "resolved-unit-witness"⟩ (unitConstants width)
    realConfig := realConfig, imagConfig := imagConfig }

def unitInputs (width : Nat) (sync : Nat → Bool) : Inputs :=
  ⟨sync, fun _ _ => some (Casper.Rcmult.unitWord width)⟩

theorem unit_coefficient (lanes latency width : Nat)
    (realConfig imagConfig : Nat → ChildConfig) (sync : Nat → Bool)
    (lane : Nat) (w : Waveform) (t : Nat) (hl : lane < lanes) (hw : 0 < width) :
    coefficientSpec (unitConfig lanes latency width realConfig imagConfig)
      (unitInputs width sync) lane w t = some (Casper.Rcmult.unitWord width) := by
  have hw0 : width ≠ 0 := Nat.ne_of_gt hw
  cases w <;>
    simp [coefficientSpec, Casper.Dds.publicSpec, Casper.Dds.childSpec,
      unitConfig, unitConstants, sampleWord, hl, hw0, unit_constant_value width hw]

/-- Every positive lane count and width, every nonnegative latency (including
`0`), every pair of child precisions and every arbitrary sync history has
nonzero mature output. -/
theorem resolved_nonzero_productive_witness (lanes latency width : Nat)
    (realConfig imagConfig : Nat → ChildConfig) (sync : Nat → Bool)
    (lane : Nat) (component : Component) (n : Nat)
    (hl : lane < lanes) (hw : 0 < width) :
    ∃ word,
      outputAt (generate (unitConfig lanes latency width realConfig imagConfig))
        (unitInputs width sync) (.data lane component) (n + latency) = some (.data word) ∧
      word.val ≠ 0 := by
  let c := unitConfig lanes latency width realConfig imagConfig
  let ins := unitInputs width sync
  let u := Casper.Rcmult.unitWord width
  refine ⟨Casper.Rcmult.product (childConfig c lane component) u u, ?_, ?_⟩
  · apply output_delivery c ins lane component n hl u u u u
    · simp [alignedDataSpec, wordDelaySpec, c, unitConfig, ins, unitInputs, u]
    · change wordDelaySpec 0 (coefficientSpec c ins lane (waveform component)) n = some u
      rw [wordDelaySpec_zero]
      exact unit_coefficient lanes latency width realConfig imagConfig sync lane (waveform component) n hl hw
    · simp [alignedDataSpec, wordDelaySpec, c, unitConfig, ins, unitInputs, u]
    · change wordDelaySpec 0 (coefficientSpec c ins lane (waveform component)) (n + latency) = some u
      rw [wordDelaySpec_zero]
      exact unit_coefficient lanes latency width realConfig imagConfig sync lane (waveform component)
        (n + latency) hl hw
  · exact Casper.Rcmult.product_unit_nonzero width hw _

def signWitnessWord : TV := ⟨{ w := 4, arith := .signed, bp := 0 }, 3⟩

def signWitnessConfig : Resolved :=
  { lanes := 1, latency := 1, dataDelay := 0, coeffDelay := 0, ddsSync := none
    children := fun _ => .constant ⟨4, "resolved-sign-and-port-witness"⟩
      ⟨⟨{ w := 4, arith := .signed, bp := 3 }, -2⟩,
       ⟨{ w := 4, arith := .signed, bp := 3 }, 3⟩⟩
    realConfig := fun _ => {}, imagConfig := fun _ => {} }

def combSignWitnessConfig : Resolved :=
  { signWitnessConfig with latency := 0 }

def signWitnessInputs : Inputs :=
  ⟨fun _ => false, fun _ _ => some signWitnessWord⟩

def holeWitnessInputs : Inputs :=
  ⟨fun _ => false, fun _ t => if t = 1 then none else some signWitnessWord⟩

theorem sign_witness_coefficients (t : Nat) :
    coefficientSpec signWitnessConfig signWitnessInputs 0 .sine t =
      some ⟨{ w := 4, arith := .signed, bp := 3 }, 14⟩ ∧
    coefficientSpec signWitnessConfig signWitnessInputs 0 .cosine t =
      some ⟨{ w := 4, arith := .signed, bp := 3 }, 3⟩ := by
  constructor <;> rfl

theorem resolved_sign_port_witness :
    outputAt (generate signWitnessConfig) signWitnessInputs (.data 0 .real) 0 =
      some (.data ⟨{ w := 8, arith := .signed, bp := 3 }, 0⟩) ∧
    outputAt (generate signWitnessConfig) signWitnessInputs (.data 0 .real) 1 =
      some (.data ⟨{ w := 8, arith := .signed, bp := 3 }, 9⟩) ∧
    outputAt (generate signWitnessConfig) signWitnessInputs (.data 0 .imag) 1 =
      some (.data ⟨{ w := 8, arith := .signed, bp := 3 }, 250⟩) ∧
    (observedWord (outputAt (generate signWitnessConfig) signWitnessInputs
      (.data 0 .real) 1)).map TV.val = some 9 ∧
    (observedWord (outputAt (generate signWitnessConfig) signWitnessInputs
      (.data 0 .imag) 1)).map TV.val = some (-6) := by
  simp only [outputAt_eq_publicSpec]
  decide

/-- `CASPER-274` concrete combinational (`mult_latency = 0`) sign/port witness:
real is +9/8 and imag is -6/8 immediately at clock `0`, with direct `sync_out`. -/
theorem combinational_sign_witness :
    outputAt (generate combSignWitnessConfig) signWitnessInputs (.data 0 .real) 0 =
      some (.data ⟨{ w := 8, arith := .signed, bp := 3 }, 9⟩) ∧
    outputAt (generate combSignWitnessConfig) signWitnessInputs (.data 0 .imag) 0 =
      some (.data ⟨{ w := 8, arith := .signed, bp := 3 }, 250⟩) ∧
    (observedWord (outputAt (generate combSignWitnessConfig) signWitnessInputs
      (.data 0 .real) 0)).map TV.val = some 9 ∧
    (observedWord (outputAt (generate combSignWitnessConfig) signWitnessInputs
      (.data 0 .imag) 0)).map TV.val = some (-6) ∧
    outputAt (generate combSignWitnessConfig) ⟨fun t => t = 0, fun _ _ => some signWitnessWord⟩
      .sync 0 = some (.sync true) := by
  simp only [outputAt_eq_publicSpec]
  decide

theorem current_presence_counterexample :
    inputEvent signWitnessConfig holeWitnessInputs 0 .real 0 =
      some ⟨0, 0, signWitnessWord, ⟨{ w := 4, arith := .signed, bp := 3 }, 3⟩⟩ ∧
    outputAt (generate signWitnessConfig) holeWitnessInputs (.data 0 .real) 1 = none ∧
    deliveredEvent signWitnessConfig holeWitnessInputs 0 .real 1 = none ∧
    outputAt (generate signWitnessConfig) holeWitnessInputs (.data 0 .real) 2 = none ∧
    outputAt (generate signWitnessConfig) holeWitnessInputs (.data 0 .real) 3 =
      some (.data ⟨{ w := 8, arith := .signed, bp := 3 }, 9⟩) := by
  simp only [outputAt_eq_publicSpec]
  decide

theorem suppressed_event_is_never_retimed (t : Nat) :
    deliveredEvent signWitnessConfig holeWitnessInputs 0 .real t ≠
      some ⟨0, 0, signWitnessWord, ⟨{ w := 4, arith := .signed, bp := 3 }, 3⟩⟩ := by
  intro h
  have origin := delivered_event_origin signWitnessConfig holeWitnessInputs 0 .real t
    ⟨0, 0, signWitnessWord, ⟨{ w := 4, arith := .signed, bp := 3 }, 3⟩⟩ h
  have ht : t = 1 := by simpa [signWitnessConfig] using origin.2.2.2.symm
  subst t
  have absent : deliveredEvent signWitnessConfig holeWitnessInputs 0 .real 1 = none := by
    decide
  rw [absent] at h
  cases h

end Casper.Mixer
