import CasperLean.Core.Ports
import CasperLean.Blocks.RedPitayaAdcModel
import CasperLean.Blocks.RedPitayaAdcSource
import CasperLean.Blocks.RedPitayaAdcControl

/-! Public composition theorems for the Red Pitaya ADC family. -/
namespace Casper.RedPitayaAdc

theorem numerical_family_contract (w : Width) (x : Channels (Word w)) :
    signed w (convertChannels w x).i = numericalSpec w x.i ∧
    signed w (convertChannels w x).q = numericalSpec w x.q ∧
    unpackI (pack w (convertChannels w x)) = (convert w x.i).val ∧
    unpackQ (pack w (convertChannels w x)) = (convert w x.q).val ∧
    pack w (convertChannels w x) < 4294967296 ∧
    (-(half w : Int) ≤ signed w (convertChannels w x).i ∧
       signed w (convertChannels w x).i < (half w : Int)) ∧
    (-(half w : Int) ≤ signed w (convertChannels w x).q ∧
       signed w (convertChannels w x).q < (half w : Int)) := by
  exact ⟨conversion_exact w x.i, conversion_exact w x.q,
    (packing_exact w (convertChannels w x)).1,
    (packing_exact w (convertChannels w x)).2,
    packing_32bit w (convertChannels w x), conversion_range w x.i, conversion_range w x.q⟩

def hardwareEvents (w : Width) (events : List (Control.Event (Channels (Word w)))) :
    List (Control.Event (Channels (Word w))) :=
  events.map (Control.mapEvent (convertChannels w))

def hardwareRun (w : Width) (events : List (Control.Event (Channels (Word w)))) :
    Control.State (Channels (Word w)) := Control.run (hardwareEvents w events)

def hardwareHistory (w : Width) (events : List (Control.Event (Channels (Word w)))) :
    Control.History (Channels (Word w)) := Control.history (hardwareEvents w events)

/-- The same source schedule with a 32-bit packed payload injected before the FIFO. -/
def packedHardwareRun (w : Width) (events : List (Control.Event (Channels (Word w)))) :
    Control.State Nat :=
  Control.run ((hardwareEvents w events).map (Control.mapEvent (pack w)))

theorem packed_hardware_correspondence (w : Width)
    (events : List (Control.Event (Channels (Word w)))) :
    packedHardwareRun w events = Control.mapState (pack w) (hardwareRun w events) :=
  Control.run_map (pack w) (hardwareEvents w events)

theorem packed_history_correspondence (w : Width)
    (events : List (Control.Event (Channels (Word w)))) :
    Control.history ((hardwareEvents w events).map (Control.mapEvent (pack w))) =
      Control.mapHistory (pack w) (hardwareHistory w events) :=
  Control.history_map (pack w) (hardwareEvents w events)

/-- Independent reset synchronizer/count specification over raw input events.
It tracks only the two reset stages and the count; it does not execute the ADC
controller, FIFO, payload conversion, or read-control implementation. -/
def adcCountFromSync (sync : Control.ResetSync) (count : Nat) : List (Control.Event α) → Nat
  | [] => count
  | e :: es => adcCountFromSync
      (Control.resetSyncStep sync e.adcReset e.adc.isSome)
      (if e.adcReset || sync.hi then 0 else if e.adc.isSome then count + 1 else count) es

/-- Active ADC edges from the initialized `11` reset synchronizer. Raw reset
reassertions restart both release stages before counting active edges again. -/
def adcCountFrom (count : Nat) (events : List (Control.Event α)) : Nat :=
  adcCountFromSync {} count events

/-- The two HDL ADC reset inputs are distinct at the interface. DSP reset has
its own raw input; either ADC reset also asserts the DSP reset synchronizer. -/
structure InterfaceEvent (w : Width) where
  adc : Option (Channels (Word w)) := none
  dsp : Bool := false
  adcResetIn : Bool := false
  adcResetIn2 : Bool := false
  dspReset : Bool := false

def resolveInterfaceEvent (e : InterfaceEvent w) : Control.Event (Channels (Word w)) where
  adc := e.adc
  dsp := e.dsp
  adcReset := e.adcResetIn || e.adcResetIn2
  dspReset := e.dspReset

def interfaceRun (w : Width) (events : List (InterfaceEvent w)) :
    Control.State (Channels (Word w)) := hardwareRun w (events.map resolveInterfaceEvent)

theorem interface_adc_reset (e : InterfaceEvent w) :
    (resolveInterfaceEvent e).adcReset = true ↔
      e.adcResetIn = true ∨ e.adcResetIn2 = true := by
  simp [resolveInterfaceEvent]

theorem interface_reset_domains (e : InterfaceEvent w) :
    (resolveInterfaceEvent e).dspReset = e.dspReset ∧
    (resolveInterfaceEvent e).adc = e.adc ∧
    (resolveInterfaceEvent e).dsp = e.dsp := ⟨rfl, rfl, rfl⟩

/-- Both raw ADC reset inputs assert both synchronizers, while DSP_RST_IN
asserts only the DSP synchronizer. Each release uses its own stored stage. -/
theorem interface_effective_reset_domains (s : Control.State (Channels (Word w)))
    (e : InterfaceEvent w) :
    Control.adcReset s (resolveInterfaceEvent e) =
      (e.adcResetIn || e.adcResetIn2 || s.adcSync.hi) ∧
    Control.dspReset s (resolveInterfaceEvent e) =
      (e.adcResetIn || e.adcResetIn2 || e.dspReset || s.dspSync.hi) := ⟨rfl, rfl⟩

theorem interface_adc_reset_priority (w : Width)
    (s : Control.State (Channels (Word w))) (e : InterfaceEvent w)
    (h : e.adcResetIn = true ∨ e.adcResetIn2 = true) :
    Control.acceptedWrite s (Control.mapEvent (convertChannels w) (resolveInterfaceEvent e)) = none ∧
    Control.acceptedRead s (Control.mapEvent (convertChannels w) (resolveInterfaceEvent e)) = none ∧
    (Control.step s (Control.mapEvent (convertChannels w) (resolveInterfaceEvent e))).queue = [] ∧
    (Control.step s (Control.mapEvent (convertChannels w) (resolveInterfaceEvent e))).dout = none := by
  apply Control.adc_reset_no_transfers
  exact (interface_adc_reset e).2 h

theorem interface_adc_reset_clears_valid (w : Width)
    (s : Control.State (Channels (Word w))) (e : InterfaceEvent w)
    (h : e.adcResetIn = true ∨ e.adcResetIn2 = true) :
    (Control.step s (Control.mapEvent (convertChannels w) (resolveInterfaceEvent e))).valid = false ∧
    (Control.step s (Control.mapEvent (convertChannels w) (resolveInterfaceEvent e))).rdEn = false := by
  have hc := Control.adc_reset_clears_valid s
    (Control.mapEvent (convertChannels w) (resolveInterfaceEvent e)) ((interface_adc_reset e).2 h)
  exact ⟨hc.1, hc.2.1⟩

structure HardwareOutput (w : Width) where
  valid : Bool
  data : Channels (Word w)
  origin : Option Nat
  stabilizer : Bool

def resetWords (w : Width) : Channels (Word w) := ⟨zeroWord w, zeroWord w⟩

/-- Ghost absence is realized as reset-zero data, separately from public valid. -/
def observeHardware (w : Width) (s : Control.State (Channels (Word w))) : HardwareOutput w where
  valid := s.valid
  data := (s.dout.map Control.Capture.payload).getD (resetWords w)
  origin := s.dout.map Control.Capture.event
  stabilizer := true

theorem hardware_run_correspondence (w : Width)
    (events : List (Control.Event (Channels (Word w)))) :
    hardwareRun w events = Control.mapState (convertChannels w) (Control.run events) :=
  Control.run_map (convertChannels w) events

theorem controller_age (s : Control.State α) (h : Control.History α)
    (events : List (Control.Event α)) :
    (Control.runFrom s h events).1.age = adcCountFromSync s.adcSync s.age events := by
  induction events generalizing s h with
  | nil => rfl
  | cons e es ih =>
    exact ih (Control.step s e) (Control.record h s e)

theorem hardware_age (w : Width) (events : List (Control.Event (Channels (Word w)))) :
    (hardwareRun w events).age = adcCountFrom 0 events := by
  rw [hardware_run_correspondence]
  change (Control.run events).age = adcCountFrom 0 events
  exact controller_age Control.initial {} events

theorem hardware_adc_timing (w : Width) (events : List (Control.Event (Channels (Word w)))) :
    (hardwareRun w events).counter = adcCountFrom 0 events % 32 ∧
    (hardwareRun w events).armed = decide (17 ≤ adcCountFrom 0 events) := by
  have h : Control.AdcConsistent (hardwareRun w events) :=
    (Control.run_invariants (hardwareEvents w events)).2.1
  simpa only [Control.AdcConsistent, hardware_age] using h

theorem hardware_observation (w : Width) (s : Control.State (Channels (Word w))) :
    (observeHardware w s).valid = s.valid ∧
    (observeHardware w s).origin = s.dout.map Control.Capture.event ∧
    (observeHardware w s).stabilizer = true := ⟨rfl, rfl, rfl⟩

theorem hardware_reset_data (w : Width) (s : Control.State (Channels (Word w)))
    (h : s.dout = none) : (observeHardware w s).data = resetWords w := by
  simp [observeHardware, h]

theorem hardware_present_data (w : Width) (s : Control.State (Channels (Word w)))
    (c : Control.Capture (Channels (Word w))) (h : s.dout = some c) :
    (observeHardware w s).data = c.payload ∧ (observeHardware w s).origin = some c.event := by
  simp [observeHardware, h]

theorem hardware_initial (w : Width) :
    hardwareRun w [] = Control.initial ∧
    (observeHardware w (hardwareRun w [])).valid = false ∧
    (observeHardware w (hardwareRun w [])).data = resetWords w ∧
    (observeHardware w (hardwareRun w [])).origin = none := ⟨rfl, rfl, rfl, rfl⟩

/-- The initialized formal state is the data/control reset image, not an
assertion about physical power-on values before the two reset domains act. -/
theorem both_resets_public_image (w : Width) (s : Control.State (Channels (Word w))) :
    observeHardware w (Control.step s { adcReset := true, dspReset := true }) =
      ⟨false, resetWords w, none, true⟩ := by
  simp [observeHardware, Control.step, Control.nextValid, Control.nextDout, Control.dspReset]

theorem startup_suppresses_write (events : List (Control.Event α)) (e : Control.Event α)
    (h : (Control.run events).age < 17) : Control.acceptedWrite (Control.run events) e = none := by
  have ha := (Control.run_invariants events).2.1.2
  have hn : ¬ 17 ≤ (Control.run events).age := by omega
  have hf : (Control.run events).armed = false := by simpa [hn] using ha
  simp [Control.acceptedWrite, hf]

/-- A delivered payload is linked to its raw input event before numerical decoding. -/
theorem delivered_numerical (w : Width)
    (events : List (Control.Event (Channels (Word w))))
    (c : Control.Capture (Channels (Word w))) (h : (hardwareRun w events).dout = some c) :
    ∃ raw : Channels (Word w), Control.sourceAt events c.event = some raw ∧
      c.payload = convertChannels w raw ∧
      signed w c.payload.i = (half w : Int) - 1 - (raw.i.val : Int) ∧
      signed w c.payload.q = (half w : Int) - 1 - (raw.q.val : Int) := by
  have ho := Control.delivered_origin (hardwareEvents w events) c h
  rw [hardwareEvents, Control.sourceAt_map] at ho
  cases ha : Control.sourceAt events c.event with
  | none => simp [ha] at ho
  | some raw =>
    have hp : convertChannels w raw = c.payload := by simpa [ha] using ho
    refine ⟨raw, rfl, hp.symm, ?_, ?_⟩
    · rw [← hp]
      exact conversion_exact w raw.i
    · rw [← hp]
      exact conversion_exact w raw.q

/-- Independent relational public contract over raw input events and an observed
state/history. Its clauses do not call the hardware implementation or converter:
they state capacity, input-derived timing, chronological conservation, strict
event identity, and exact signed source arithmetic. -/
structure HardwareContract (w : Width) (events : List (Control.Event (Channels (Word w))))
    (s : Control.State (Channels (Word w))) (h : Control.History (Channels (Word w))) : Prop where
  bounded : Control.Bounded s
  adc : Control.AdcConsistent s
  edgeCount : s.age = adcCountFrom 0 events
  conserved : Control.Conserves s h
  identity : Control.IdentityContract s h
  writtenUnique : (h.written.map Control.Capture.event).Nodup
  readUnique : (h.read.map Control.Capture.event).Nodup
  delivered : ∀ c, s.dout = some c →
    ∃ raw, Control.sourceAt events c.event = some raw ∧
      signed w c.payload.i = (half w : Int) - 1 - (raw.i.val : Int) ∧
      signed w c.payload.q = (half w : Int) - 1 - (raw.q.val : Int)
  validDout : Control.ValidDout s

/-- Full arbitrary-history contract for the numerical/controller/FIFO composition. -/
theorem complete_contract (w : Width) (events : List (Control.Event (Channels (Word w)))) :
    HardwareContract w events (hardwareRun w events) (hardwareHistory w events) := by
  have hi := Control.run_invariants (hardwareEvents w events)
  have hu := Control.run_no_duplicate_source (hardwareEvents w events)
  refine ⟨hi.1, hi.2.1, hardware_age w events, hi.2.2,
    Control.run_identity (hardwareEvents w events), hu.1, hu.2, ?_,
    Control.run_valid_dout (hardwareEvents w events)⟩
  intro c hc
  obtain ⟨raw, ho, _, hi, hq⟩ := delivered_numerical w events c hc
  exact ⟨raw, ho, hi, hq⟩

/-- Independent per-edge write-admission and public-valid contract. Every
effective-reset-free, armed ADC edge below capacity must accept and enqueue the old
capture; every other edge writes nothing. Public valid is characterized from
raw event fields, old reset stages and old registers. An unsuccessful read
holds `dout`; an empty DSP read cannot assert valid. -/
structure ControlContract (s : Control.State α) (e : Control.Event α) : Prop where
  admitted : ∀ x c, e.adc = some x → Control.adcReset s e = false → s.armed = true →
    s.queue.length < Control.capacity → s.capture = some c →
    Control.acceptedWrite s e = some c ∧ c ∈ (Control.step s e).queue
  rejected : e.adc = none ∨ Control.adcReset s e = true ∨ s.armed = false ∨
    Control.capacity ≤ s.queue.length → Control.acceptedWrite s e = none
  valid : (Control.step s e).valid = true ↔ Control.dspReset s e = false ∧
    ((e.dsp = true ∧ s.rdEn = true ∧ s.queue.isEmpty = false) ∨
      (e.dsp = false ∧ s.valid = true))
  holdsDout : e.adcReset = false → Control.acceptedRead s e = none →
    (Control.step s e).dout = s.dout
  synchronized :
    (Control.step s e).adcSync = Control.resetSyncStep s.adcSync e.adcReset e.adc.isSome ∧
    (Control.step s e).dspSync = Control.resetSyncStep s.dspSync (e.adcReset || e.dspReset) e.dsp
  successfulRead : e.dsp = true →
    ((Control.step s e).valid = true ↔
      Control.dspReset s e = false ∧ (Control.acceptedRead s e).isSome = true)
  rawReset : e.adcReset = true →
    (Control.step s e).valid = false ∧ (Control.step s e).rdEn = false ∧
    (Control.step s e).dout = none ∧ (Control.step s e).queue = []

theorem control_contract (s : Control.State α) (e : Control.Event α) :
    ControlContract s e :=
  ⟨fun x c ha hr harm hroom hc =>
      ⟨(Control.write_admitted_queue s e x c ha hr harm hroom hc).1,
        Control.write_admitted_mem s e x c ha hr harm hroom hc⟩,
    Control.write_rejected s e, Control.valid_iff s e, Control.no_read_holds_dout s e,
    Control.reset_sync_recurrence s e, Control.valid_on_dsp_iff_successful_read s e,
    Control.adc_reset_clears_valid s e⟩

/-- Every reachable hardware state obeys the per-edge admission/valid contract. -/
theorem hardware_control_contract (w : Width)
    (events : List (Control.Event (Channels (Word w))))
    (e : Control.Event (Channels (Word w))) :
    ControlContract (hardwareRun w events) (Control.mapEvent (convertChannels w) e) :=
  control_contract (hardwareRun w events) (Control.mapEvent (convertChannels w) e)

/-- Productive writes from raw input timing: after at least seventeen active ADC edges
since the latest reset-synchronizer release, a reset-free ADC edge with room enqueues the capture. -/
theorem hardware_write_admission (w : Width)
    (events : List (Control.Event (Channels (Word w))))
    (e : Control.Event (Channels (Word w))) (x : Channels (Word w))
    (c : Control.Capture (Channels (Word w)))
    (hcount : 17 ≤ adcCountFrom 0 events) (ha : e.adc = some x)
    (hr : Control.adcReset (hardwareRun w events) e = false)
    (hroom : (hardwareRun w events).queue.length < Control.capacity)
    (hc : (hardwareRun w events).capture = some c) :
    c ∈ (Control.step (hardwareRun w events) (Control.mapEvent (convertChannels w) e)).queue := by
  have harm : (hardwareRun w events).armed = true := by
    rw [(hardware_adc_timing w events).2]
    simp [hcount]
  exact ((control_contract (hardwareRun w events) (Control.mapEvent (convertChannels w) e)).admitted
    (convertChannels w x) c (by simp [Control.mapEvent, ha]) hr harm hroom hc).2

theorem interface_contract (w : Width) (events : List (InterfaceEvent w)) :
    HardwareContract w (events.map resolveInterfaceEvent) (interfaceRun w events)
      (hardwareHistory w (events.map resolveInterfaceEvent)) :=
  complete_contract w (events.map resolveInterfaceEvent)

theorem controller_append (s : Control.State α) (h : Control.History α)
    (before after : List (Control.Event α)) :
    Control.runFrom s h (before ++ after) =
      Control.runFrom (Control.runFrom s h before).1 (Control.runFrom s h before).2 after := by
  induction before generalizing s h with
  | nil => rfl
  | cons e es ih => exact ih (Control.step s e) (Control.record h s e)

theorem hardware_append (w : Width) (before after : List (Control.Event (Channels (Word w)))) :
    hardwareRun w (before ++ after) =
      (Control.runFrom (hardwareRun w before) (hardwareHistory w before)
        (hardwareEvents w after)).1 := by
  unfold hardwareRun hardwareHistory Control.run Control.history hardwareEvents
  rw [List.map_append, controller_append]

def hardwareStream (w : Width) (events : Nat → Control.Event (Channels (Word w))) (n : Nat) :
    Control.State (Channels (Word w)) := hardwareRun w ((List.range n).map events)

/-- Any finite-prefix result extends consistently, so the contract has no fixed horizon. -/
theorem hardware_stream_step (w : Width) (events : Nat → Control.Event (Channels (Word w))) (n : Nat) :
    hardwareStream w events (n + 1) =
      Control.step (hardwareStream w events n) (Control.mapEvent (convertChannels w) (events n)) := by
  simp only [hardwareStream, List.range_succ, List.map_append, List.map_singleton]
  rw [hardware_append]
  rfl

theorem hardware_stream_contract (w : Width) (events : Nat → Control.Event (Channels (Word w))) (n : Nat) :
    HardwareContract w ((List.range n).map events)
      (hardwareStream w events n) (hardwareHistory w ((List.range n).map events)) :=
  complete_contract w ((List.range n).map events)

/-- Both public widths admit a nonzero productive capture from the reset state. -/
theorem hardware_productive (w : Width) :
    ∃ raw : Channels (Word w),
      (hardwareRun w (List.replicate 20 (Control.adcEvent raw))).queue =
        [⟨18, convertChannels w raw⟩] ∧
      signed w (convertChannels w raw).i = (half w : Int) - 1 ∧
      signed w (convertChannels w raw).q = -(half w : Int) := by
  refine ⟨⟨zeroWord w, topWord w⟩, ?_, ?_, ?_⟩
  · have h := (Control.startup_first_write (convertChannels w (Channels.mk (zeroWord w) (topWord w)))).2.2
    simpa [hardwareRun, hardwareEvents, List.map_replicate, Control.mapEvent, Control.adcEvent] using h
  · exact zero_input_is_positive_full_scale w
  · exact top_input_is_negative_full_scale w

end Casper.RedPitayaAdc

namespace Casper.RedPitayaAdc
namespace Simulink
open Casper.Simulink

inductive InPin where
  | adcEdge | dspEdge | adcReset | dspReset | i | q

inductive OutPin where
  | valid | i | q

def inputs (w : Width) : Ports :=
  ⟨InPin, fun | .i | .q => unsignedTy (width w) | _ => flagTy, false⟩

def outputs (w : Width) : Ports :=
  ⟨OutPin, fun | .valid => flagTy | _ => signedTy (width w), false⟩

def event (w : Width) (x : PortFrame (inputs w)) : Control.Event (Channels (Word w)) where
  adc := if (x.data .adcEdge).getLsbD 0 then
    some ⟨⟨(x.data .i).toNat, (x.data .i).isLt⟩, ⟨(x.data .q).toNat, (x.data .q).isLt⟩⟩
    else none
  dsp := (x.data .dspEdge).getLsbD 0
  adcReset := (x.data .adcReset).getLsbD 0
  dspReset := (x.data .dspReset).getLsbD 0

def frame (w : Width) (s : Control.State (Channels (Word w))) : PortFrame (outputs w) where
  data
    | .valid => BitVec.ofBool s.valid
    | .i => BitVec.ofNat _ ((s.dout.map fun d => d.payload.i.val).getD 0)
    | .q => BitVec.ofNat _ ((s.dout.map fun d => d.payload.q.val).getD 0)
  pulse := false

def block (w : Width) : SimulinkBlock (inputs w) (outputs w) :=
  ⟨fun x t => frame w (hardwareStream w (event w ∘ x) (t + 1))⟩

theorem spec (w : Width) (x : Stream (inputs w)) (t : Nat) :
    let events := (List.range (t + 1)).map (event w ∘ x)
    ∃ s, (block w).run x t = frame w s ∧ HardwareContract w events s (hardwareHistory w events) :=
  ⟨_, rfl, hardware_stream_contract w (event w ∘ x) (t + 1)⟩

end Simulink
end Casper.RedPitayaAdc
