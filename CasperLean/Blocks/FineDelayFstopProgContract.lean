import CasperLean.Core.Ports
import CasperLean.Blocks.FineDelayFstopProgSemantics
import CasperLean.Blocks.FineDelayFstopProgDrawing

/-! Complete resolved-family contract.  The public entry point `execute` uses
the primitive-composed control machine and six bank pipeline interpreter.
`contractSignals` uses independent event-history/control formulas, and the
sample formula does not call `execute`, `pipelineRun`, or `Control.run`. -/
namespace Casper.Blocks.FineDelayFstopProg

def controlConfig (c : Config) (lane : Nat) : Control.Config :=
  { channelBits := channelBits c
    frameBits := frameBits c
    cycleBits := c.fftCycleBits
    thetaBits := c.thetaBits
    stride := c.lanes
    laneStart := lane
    terminal := c.terminal
    rateBinPt := c.rateBinPt }

structure Input (c : Config) where
  control : Control.Input
  data : Fin c.lanes → Option ComplexWord

structure Output (c : Config) where
  sync : Bool
  data : Fin c.lanes → Option (Event ComplexWord)

/-- Standard 2F-bit public input adapter.  The width-aware adapter below also
covers other inherited source widths.  Every bit pattern of this width is kept. -/
structure PackedInput (c : Config) where
  control : Control.Input
  data : Fin c.lanes → Option (Fin (modulus (2 * c.fftBits)))

structure PackedOutput (c : Config) where
  sync : Bool
  data : Fin c.lanes → Option (Event Nat)

/-- The inherited source input is wide enough for each F-bit slice.  The two
slices may overlap; there is no source requirement that its total width be 2F. -/
def ResolvedInputWidths (c : Config) (widths : Fin c.lanes → Nat) : Prop :=
  ∀ lane, c.fftBits ≤ widths lane

theorem resolved_widths_uniform (c : Config) :
    ResolvedInputWidths c (fun _ => 2 * c.fftBits) := by
  intro lane
  change c.fftBits ≤ 2 * c.fftBits
  omega

/-- Each lane can have its own resolved inherited input-word width. -/
structure ResolvedPackedInput (c : Config) (widths : Fin c.lanes → Nat) where
  control : Control.Input
  data : (lane : Fin c.lanes) → Option (Fin (modulus (widths lane)))

def resolvedUnpackInput (c : Config) (widths : Fin c.lanes → Nat)
    (u : ResolvedPackedInput c widths) : Input c :=
  ⟨u.control, fun lane => (u.data lane).map
    (fun w => unpackWithWidth c.fftBits (widths lane) w.val)⟩

def unpackInput (c : Config) (u : PackedInput c) : Input c :=
  ⟨u.control, fun lane => (u.data lane).map (fun w => unpack c.fftBits w.val)⟩

def executionSignals (c : Config) (u : Nat → Control.Input) (lane : Nat) : Signals :=
  { fraction := fun t => word c.thetaBits (rescale
      ((Control.run (controlConfig c lane) u t).fractReg *
        Int.ofNat (Control.run (controlConfig c lane) u t).channel) c.fractionBinPt)
    fringe := fun t => (Control.run (controlConfig c lane) u t).fringe }

def contractSignals (c : Config) (u : Nat → Control.Input) (lane : Nat) : Signals :=
  { fraction := fun t => word c.thetaBits (rescale
      (Control.fractSpec u t * Int.ofNat (Control.channelSpec (controlConfig c lane) u t))
      c.fractionBinPt)
    fringe := Control.fringeSpec (controlConfig c lane) u }

theorem control_signal_refinement (c : Config) (u : Nat → Control.Input) (lane : Nat) :
    executionSignals c u lane = contractSignals c u lane := by
  unfold executionSignals contractSignals
  congr 1
  · funext t
    rw [Control.run_fractReg, Control.run_channel]
  · funext t
    exact Control.run_fringe _ _ _

/-- Executable specialized represented-circuit interpreter.  It is not an
unproved claim about the repository's generic Netlist.run scheduler. -/
def execute (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (u : Nat → Input c) (t : Nat) : Output c :=
  { sync := Control.syncOutput (fun k => (u k).control.sync) t
    data := fun lane => pipelineOutput c (pipelineRun c table
      (executionSignals c (fun k => (u k).control) lane.val) lane.val
      (fun k => (u k).data lane) t) }

def executePacked (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (u : Nat → PackedInput c) (t : Nat) : PackedOutput c :=
  { sync := (execute c table (fun k => unpackInput c (u k)) t).sync
    data := fun lane => ((execute c table (fun k => unpackInput c (u k)) t).data lane).map
      (Event.map (pack c.fftBits)) }

/-- Width-aware public adapter for the source's inherited input ports. -/
def executeResolvedPacked (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (widths : Fin c.lanes → Nat) (u : Nat → ResolvedPackedInput c widths)
    (t : Nat) : PackedOutput c :=
  { sync := (execute c table (fun k => resolvedUnpackInput c widths (u k)) t).sync
    data := fun lane =>
      ((execute c table (fun k => resolvedUnpackInput c widths (u k)) t).data lane).map
        (Event.map (pack c.fftBits)) }

theorem resolved_uniform_adapter (c : Config)
    (table : Table c.thetaBits c.sineCosBits) (u : Nat → PackedInput c) (t : Nat) :
    executeResolvedPacked c table (fun _ => 2 * c.fftBits)
      (fun k => ⟨(u k).control, (u k).data⟩) t = executePacked c table u t := by
  simp only [executeResolvedPacked, executePacked, resolvedUnpackInput,
    unpackInput, unpackWithWidth_uniform]

/-- Every lane, every table, every legal input history and every clock. -/
theorem family_contract (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (u : Nat → Input c) (lane : Fin c.lanes) (t : Nat) :
    (execute c table u t).data lane = sampleContract c table
      (contractSignals c (fun k => (u k).control) lane.val) lane.val
      (fun k => (u k).data lane) t := by
  change pipelineOutput c (pipelineRun c table
    (executionSignals c (fun k => (u k).control) lane.val) lane.val
    (fun k => (u k).data lane) t) = _
  rw [pipeline_full_contract, control_signal_refinement]

theorem output_delivery (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (u : Nat → Input c) (lane : Fin c.lanes) (j : Nat) :
    (execute c table u (j + 9)).data lane = ((u j).data lane).map
      (fun w => ⟨j, lane.val,
        sampleValue c table (contractSignals c (fun k => (u k).control) lane.val) j w⟩) := by
  rw [family_contract]
  simp [sampleContract]

/-- Refinement all the way from the packed data port to the packed result port;
real is high, imaginary is low, and the result's binary point is zero. -/
theorem packed_output_contract (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (u : Nat → PackedInput c) (lane : Fin c.lanes) (j : Nat) :
    (executePacked c table u (j + 9)).data lane = ((u j).data lane).map
      (fun w => ⟨j, lane.val, pack c.fftBits
        (sampleValue c table (contractSignals c (fun k => (u k).control) lane.val) j
          (unpack c.fftBits w.val))⟩) := by
  dsimp only [executePacked]
  rw [output_delivery]
  simp [unpackInput, Option.map_map, Function.comp_def, Event.map]

theorem packed_output_width (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (u : Nat → PackedInput c) (lane : Fin c.lanes) (t : Nat) (e : Event Nat)
    (he : (executePacked c table u t).data lane = some e) :
    e.payload < modulus (2 * c.fftBits) := by
  unfold executePacked at he
  cases hx : (execute c table (fun k => unpackInput c (u k)) t).data lane with
  | none => simp [hx] at he
  | some x =>
    simp [hx] at he
    subst e
    exact packed_width _ _

/-- Every resolved inherited width and every input history use the actual
upper/lower source slices.  The formula also defines total arithmetic for W<F;
source extraction correspondence is restricted by ResolvedInputWidths. -/
theorem resolved_packed_output_contract (c : Config)
    (table : Table c.thetaBits c.sineCosBits) (widths : Fin c.lanes → Nat)
    (u : Nat → ResolvedPackedInput c widths) (lane : Fin c.lanes) (j : Nat) :
    (executeResolvedPacked c table widths u (j + 9)).data lane = ((u j).data lane).map
      (fun w => ⟨j, lane.val, pack c.fftBits
        (sampleValue c table (contractSignals c (fun k => (u k).control) lane.val) j
          (unpackWithWidth c.fftBits (widths lane) w.val))⟩) := by
  dsimp only [executeResolvedPacked]
  rw [output_delivery]
  simp [resolvedUnpackInput, Option.map_map, Function.comp_def, Event.map]

theorem resolved_packed_output_width (c : Config)
    (table : Table c.thetaBits c.sineCosBits) (widths : Fin c.lanes → Nat)
    (u : Nat → ResolvedPackedInput c widths) (lane : Fin c.lanes) (t : Nat)
    (e : Event Nat) (he : (executeResolvedPacked c table widths u t).data lane = some e) :
    e.payload < modulus (2 * c.fftBits) := by
  unfold executeResolvedPacked at he
  cases hx : (execute c table (fun k => resolvedUnpackInput c widths (u k)) t).data lane with
  | none => simp [hx] at he
  | some x =>
    simp [hx] at he
    subst e
    exact packed_width _ _

theorem resolved_packed_output_presence (c : Config)
    (table : Table c.thetaBits c.sineCosBits) (widths : Fin c.lanes → Nat)
    (u : Nat → ResolvedPackedInput c widths) (lane : Fin c.lanes) (j : Nat) :
    ((executeResolvedPacked c table widths u (j + 9)).data lane).isSome =
      ((u j).data lane).isSome := by
  rw [resolved_packed_output_contract]
  simp

theorem startup_absent (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (u : Nat → Input c) (lane : Fin c.lanes) (t : Nat) (ht : t < 9) :
    (execute c table u t).data lane = none := by
  rw [family_contract]
  simp [sampleContract, show ¬ 9 ≤ t by omega]

theorem output_presence (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (u : Nat → Input c) (lane : Fin c.lanes) (j : Nat) :
    ((execute c table u (j + 9)).data lane).isSome = ((u j).data lane).isSome := by
  rw [output_delivery]
  simp

theorem output_identity (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (u : Nat → Input c) (lane : Fin c.lanes) (t : Nat) (e : Event ComplexWord)
    (he : (execute c table u t).data lane = some e) :
    9 ≤ t ∧ e.clock = t - 9 ∧ e.lane = lane.val := by
  rw [family_contract] at he
  unfold sampleContract at he
  split at he
  · rename_i ht
    cases hx : (u (t - 9)).data lane with
    | none => simp [hx] at he
    | some w =>
      simp [hx] at he
      subst e
      exact ⟨ht, rfl, rfl⟩
  · simp at he

/-- Tags prevent equal payloads from hiding a lost or duplicated input event. -/
theorem no_duplication (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (u : Nat → Input c) (a b : Fin c.lanes) (t s : Nat)
    (x y : Event ComplexWord)
    (hx : (execute c table u t).data a = some x)
    (hy : (execute c table u s).data b = some y)
    (hc : x.clock = y.clock) (hl : x.lane = y.lane) : t = s ∧ a = b := by
  obtain ⟨ht, hxt, hxa⟩ := output_identity c table u a t x hx
  obtain ⟨hs, hys, hyb⟩ := output_identity c table u b s y hy
  constructor
  · omega
  · apply Fin.ext
    omega

theorem no_reordering (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (u : Nat → Input c) (lane : Fin c.lanes) (t s : Nat)
    (x y : Event ComplexWord)
    (hx : (execute c table u t).data lane = some x)
    (hy : (execute c table u s).data lane = some y)
    (hts : t < s) : x.clock < y.clock := by
  obtain ⟨ht, hxt, _⟩ := output_identity c table u lane t x hx
  obtain ⟨hs, hys, _⟩ := output_identity c table u lane s y hy
  omega

theorem exact_output_widths (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (u : Nat → Input c) (lane : Fin c.lanes) (t : Nat) (e : Event ComplexWord)
    (he : (execute c table u t).data lane = some e) :
    e.payload.re < modulus c.fftBits ∧ e.payload.im < modulus c.fftBits := by
  rw [family_contract] at he
  unfold sampleContract at he
  split at he
  · cases hx : (u (t - 9)).data lane with
    | none => simp [hx] at he
    | some w =>
      simp [hx] at he
      subst e
      exact conversion_width _ _ _
  · simp at he

/-- Output production requires only an input event, never an output-side
correctness or fairness hypothesis.  Every present input is delivered in nine clocks. -/
theorem progress (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (u : Nat → Input c) (lane : Fin c.lanes) (j : Nat) (w : ComplexWord)
    (h : (u j).data lane = some w) :
    ∃ e, (execute c table u (j + 9)).data lane = some e ∧
      e.clock = j ∧ e.lane = lane.val := by
  rw [output_delivery, h]
  simp

def InfiniteInput (c : Config) (u : Nat → Input c) (lane : Fin c.lanes) : Prop :=
  ∀ bound, ∃ j, bound ≤ j ∧ ((u j).data lane).isSome = true

theorem unbounded_progress (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (u : Nat → Input c) (lane : Fin c.lanes) (h : InfiniteInput c u lane) :
    ∀ bound, ∃ t, bound ≤ t ∧ ((execute c table u t).data lane).isSome = true := by
  intro bound
  obtain ⟨j, hj, hp⟩ := h bound
  refine ⟨j + 9, by omega, ?_⟩
  rw [output_presence]
  exact hp

def productiveHistory (c : Config) (w : ComplexWord) : Nat → Input c :=
  fun _ => ⟨Control.quietInput, fun _ => some w⟩

theorem productive_witness (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (lane : Fin c.lanes) (w : ComplexWord) :
    InfiniteInput c (productiveHistory c w) lane ∧
    ∀ j, ∃ e, (execute c table (productiveHistory c w) (j + 9)).data lane = some e ∧
      e.clock = j ∧ e.lane = lane.val := by
  constructor
  · intro bound
    exact ⟨bound, Nat.le_refl _, rfl⟩
  · intro j
    exact progress c table (productiveHistory c w) lane j w rfl

def outputVector (c : Config) (o : Output c) : List (Option (Event ComplexWord)) :=
  List.ofFn o.data

theorem output_shape (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (u : Nat → Input c) (t : Nat) :
    (outputVector c (execute c table u t)).length = c.lanes := by
  simp [outputVector]

theorem empty_configuration (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (u : Nat → Input c) (t : Nat) (hn : c.lanes = 0) :
    outputVector c (execute c table u t) = [] := by
  apply List.eq_nil_of_length_eq_zero
  rw [output_shape, hn]

def runPrefix (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (u : Nat → Input c) (horizon : Nat) : List (Output c) :=
  (List.range horizon).map (execute c table u)

theorem run_length (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (u : Nat → Input c) (horizon : Nat) :
    (runPrefix c table u horizon).length = horizon := by simp [runPrefix]

theorem run_prefix_consistency (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (u : Nat → Input c) (small large : Nat) (h : small ≤ large) :
    (runPrefix c table u large).take small = runPrefix c table u small := by
  simp [runPrefix, ← List.map_take, List.take_range, Nat.min_eq_left h]

/-- Sync uses a retriggerable counter.  This public clause is deliberately
separate from the always-advancing nine-cycle data path. -/
theorem sync_contract (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (u : Nat → Input c) (t : Nat) :
    (execute c table u t).sync = true ↔
      ∃ k, Control.latest (fun j => (u j).control.sync) t = some k ∧ t = k + 9 := by
  exact Control.sync_output_identity _ _

theorem resolved_packed_sync_contract (c : Config)
    (table : Table c.thetaBits c.sineCosBits) (widths : Fin c.lanes → Nat)
    (u : Nat → ResolvedPackedInput c widths) (t : Nat) :
    (executeResolvedPacked c table widths u t).sync = true ↔
      ∃ k, Control.latest (fun j => (u j).control.sync) t = some k ∧ t = k + 9 := by
  exact Control.sync_output_identity _ _

/-- Complete public interface theorem, including synchronization and all lanes. -/
theorem complete_contract (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (u : Nat → Input c) (t : Nat) :
    ((execute c table u t).sync = true ↔
      ∃ k, Control.latest (fun j => (u j).control.sync) t = some k ∧ t = k + 9) ∧
    (∀ lane, (execute c table u t).data lane = sampleContract c table
      (contractSignals c (fun k => (u k).control) lane.val) lane.val
      (fun k => (u k).data lane) t) ∧
    (outputVector c (execute c table u t)).length = c.lanes := by
  exact ⟨sync_contract c table u t, fun lane => family_contract c table u lane t,
    output_shape c table u t⟩

/-! Concrete witnesses distinguish sign, floor rounding, wrapping and timing. -/
def witnessConfig : Config := ⟨2, 8, 4, 3, 3, 3, 0, 0, 3⟩

def witnessTable : Table 3 3 where
  sine := fun _ => ⟨1, by decide⟩
  cosine := fun _ => ⟨2, by decide⟩

theorem positive_sine_witness :
    convert 4 3 (complexProduct ⟨4, 0⟩ ⟨2, 1⟩) = ⟨2, 1⟩ := by decide

theorem floor_and_wrap_witness : convert 4 3 ⟨-1, 65⟩ = ⟨15, 0⟩ := by decide

theorem imaginary_lane_sign_witness :
    convert 4 3 (complexProduct ⟨0, 4⟩ ⟨2, 1⟩) = ⟨15, 2⟩ := by decide

theorem nine_clock_witness :
    ((execute witnessConfig witnessTable (productiveHistory witnessConfig ⟨4, 0⟩) 9).data
      ⟨0, by decide⟩) = some ⟨0, 0, ⟨2, 1⟩⟩ := by
  rw [output_delivery witnessConfig witnessTable (productiveHistory witnessConfig ⟨4, 0⟩)
    ⟨0, by decide⟩ 0]
  decide

theorem eight_clock_absence :
    ((execute witnessConfig witnessTable (productiveHistory witnessConfig ⟨4, 0⟩) 8).data
      ⟨0, by decide⟩) = none := by
  exact startup_absent _ _ _ _ _ (by decide)

/-! Distinguishing source boundary and control witnesses.  Insert in the
outer family namespace after the contract definitions. -/

/-- At every accepted power-of-two geometry the executable counters wrap
at the FFT and per-lane frame length, including immediately after sync. -/
theorem validated_counter_contract (a b f t s cycle lane clock : Nat) (u : Nat → Control.Input) :
    let c := integralConfig (2^a) (2^b) f t s cycle
    let state := Control.run (controlConfig c lane) u clock
    let age := Control.age (Control.syncHistory u) clock
    state.channel = (lane + age * 2^a) % (2^a * 2^b) ∧
    state.frame = age % 2^b ∧ (controlConfig c lane).terminal = 2^b - 1 := by
  have hw := exact_counter_widths a b f t s cycle
  simp only [Control.run_channel, Control.run_frame, Control.channelSpec, Control.frameSpec,
    controlConfig, hw.1, hw.2.1, Control.modulus, Nat.pow_add]
  exact ⟨rfl,trivial,rfl⟩

def singletonConfig : Config := integralConfig 1 1 1 1 1 1

/-- Model-only singleton arithmetic. The geometry validator rejects this pair. -/
theorem singleton_width_witness :
    channelBits singletonConfig = 0 ∧ frameBits singletonConfig = 0 ∧
    Control.channelSpec (controlConfig singletonConfig 0) Control.quietHistory 0 = 0 ∧
    Control.channelSpec (controlConfig singletonConfig 0) Control.quietHistory 1 = 0 ∧
    Control.frameSpec (controlConfig singletonConfig 0) Control.quietHistory 1 = 0 := by decide

def changingLoadHistory (t : Nat) : Control.Input :=
  { Control.quietInput with sync := decide (t = 0), thetaFs := if t = 0 then 3 else 7 }

/-- The load request is delayed but its data input is live. -/
theorem unlatched_theta_data_witness :
    (Control.run Control.witnessConfig changingLoadHistory 2).fringe = 7 ∧
    (changingLoadHistory 0).thetaFs = 3 := by decide

def displacedFringeSignals : Signals := { fraction := fun _ => 0, fringe := fun t => t }

/-- Replacing the source's fringe[j+1] by fringe[j] changes this phase. -/
theorem fringe_alignment_witness :
    samplePhase witnessConfig displacedFringeSignals 0 = 1 ∧
    phaseSum witnessConfig.thetaBits (displacedFringeSignals.fraction 0)
      (displacedFringeSignals.fringe 0) = 0 := by decide

end Casper.Blocks.FineDelayFstopProg

namespace Casper.Blocks.FineDelayFstopProg
namespace Simulink
open Casper.Simulink

inductive Pin (n : Nat)
  | thetaFract | thetaFs | fftFs | enThetaFs | data (lane : Fin n)

variable (c : Config) (fractionBits rateBits : Nat)

def inputs : Ports :=
  ⟨Pin c.lanes, (fun
    | .thetaFract => signedTy fractionBits c.fractionBinPt
    | .thetaFs => signedTy c.thetaBits
    | .fftFs => signedTy rateBits c.rateBinPt
    | .enThetaFs => flagTy
    | .data _ => packed (2 * c.fftBits)), true⟩

def outputs : Ports := bus (Fin c.lanes) (packed (2 * c.fftBits))

def encode (x : Stream (inputs c fractionBits rateBits)) (t : Nat) : Input c :=
  { control := { sync := (x t).sync
                 thetaFract := ((x t).data Pin.thetaFract).toInt
                 thetaFs := ((x t).data Pin.thetaFs).toInt
                 fftFs := ((x t).data Pin.fftFs).toInt
                 enThetaFs := ((x t).data Pin.enThetaFs).getLsbD 0 }
    data := fun i => some (unpack c.fftBits ((x t).data (Pin.data i)).toNat) }

def decode (y : Output c) : PortFrame (outputs c) :=
  ⟨fun i => BitVec.ofNat _ (((y.data i).map (fun e => pack c.fftBits e.payload)).getD 0),
    y.sync⟩

variable (table : Table c.thetaBits c.sineCosBits)

def block : SimulinkBlock (inputs c fractionBits rateBits) (outputs c) :=
  ⟨fun x t => decode c (execute c table (encode c fractionBits rateBits x) t)⟩

/-- The nine-clock payload pipeline shares a retriggerable sync counter. -/
theorem spec : Spec (block c fractionBits rateBits table) (fun x t =>
    let u := encode c fractionBits rateBits x
    decode c ⟨decide (Control.syncSpec (pulses x) t = 1), fun i =>
      sampleContract c table (contractSignals c (fun k => (u k).control) i.val)
        i.val (fun k => (u k).data i) t⟩) := by
  intro x
  funext t
  let u := encode c fractionBits rateBits x
  apply congrArg (decode c)
  have hs : (execute c table u t).sync = decide (Control.syncSpec (pulses x) t = 1) := by
    change decide (Control.syncRun (pulses x) t = 1) = _
    rw [Control.sync_contract]
  have hd := funext (fun i => family_contract c table u i t)
  rw [← hs, ← hd]

end Simulink
end Casper.Blocks.FineDelayFstopProg
