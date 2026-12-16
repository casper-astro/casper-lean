import CasperLean.Core.Ports
import CasperLean.Blocks.VlaDts

/-! Independent public specification of every resolved SLX simulation mode. -/
namespace Casper.Blocks.VlaDts

/-- Public value/metadata formula, independent of the graph, primitive
interpreter, gateway conversion and execution functions. -/
def publicSpec (c : Config) (p : OutputPort) : Word :=
  { format := { width := match p with | .frame => c.frameWidth | _ => 12
                signed := false, binaryPoint := 0, samplePeriod := 1 }
    bits := 0 }

theorem gateway_zero (w : Nat) :
    gatewayConvert w 0 = ⟨⟨w, false, 0, 1⟩, 0⟩ := by
  simp [gatewayConvert, gatewayFormat]

/-- Every reachable child is evaluated from the actual graph; no correctness
assumption about a child or the output is used. -/
theorem all_output_nodes (c : Config) (rst : Bool) (p : OutputPort) :
    runGraph c rst (.constant p) = some (.integer 0) ∧
    runGraph c rst (.gateway p) = some (.word (publicSpec c p)) ∧
    runGraph c rst (.output p) = some (.word (publicSpec c p)) := by
  cases p <;>
    simp [runGraph, circuit, resetNodes, outputPorts, outputBranch, evalNode,
      writeValue, evalPrimitive, outputWidth, gateway_zero,
      publicSpec, List.foldl]

theorem reset_nodes (c : Config) (rst : Bool) :
    runGraph c rst .rst = some (.boolean rst) ∧
    runGraph c rst .assertRst = some (.boolean rst) ∧
    runGraph c rst .gatewayRst = some (.boolean rst) ∧
    runGraph c rst .terminator = none := by
  simp [runGraph, circuit, resetNodes, outputPorts, outputBranch, evalNode,
    writeValue, evalPrimitive, List.foldl]

/-- Principal refinement for all widths, connectors, master/slave choices,
integer labels and Boolean resets, at every one of the six public ports. -/
theorem family_contract (c : Config) (rst : Bool) (p : OutputPort) :
    runOutput c rst p = some (publicSpec c p) := by
  simp [runOutput, (all_output_nodes c rst p).2.2]

theorem output_metadata (c : Config) (rst : Bool) (p : OutputPort)
    (w : Word) (h : runOutput c rst p = some w) :
    w.bits = 0 ∧ w.format.width = outputWidth c p ∧
    w.format.signed = false ∧ w.format.binaryPoint = 0 ∧ w.format.samplePeriod = 1 := by
  rw [family_contract] at h
  cases Option.some.inj h
  cases p <;> simp [publicSpec, outputWidth]

theorem canonical_output (c : Config) (p : OutputPort) :
    (publicSpec c p).bits < 2 ^ (publicSpec c p).format.width := by
  exact Nat.two_pow_pos _

theorem reset_isolation (c : Config) (a b : Bool) (p : OutputPort) :
    runOutput c a p = runOutput c b p := by rw [family_contract, family_contract]

theorem configuration_isolation (a b : Config) (hw : a.frameWidth = b.frameWidth)
    (ra rb : Bool) (p : OutputPort) : runOutput a ra p = runOutput b rb p := by
  rw [family_contract, family_contract]
  cases p <;> simp [publicSpec, hw]

theorem stream_contract (config : Nat → Config) (reset : Nat → Bool)
    (event : Nat) (port : OutputPort) :
    runStream config reset event port =
      some ⟨event, port, publicSpec (config event) port⟩ := by
  simp [runStream, family_contract]

theorem productive (config : Nat → Config) (reset : Nat → Bool)
    (event : Nat) (port : OutputPort) :
    ∃ o, runStream config reset event port = some o ∧
      o.event = event ∧ o.port = port :=
  ⟨_, stream_contract config reset event port, rfl, rfl⟩

theorem observation_origin (config : Nat → Config) (reset : Nat → Bool)
    (event : Nat) (port : OutputPort) (o : Observation)
    (h : runStream config reset event port = some o) :
    o.event = event ∧ o.port = port := by
  rw [stream_contract] at h
  cases Option.some.inj h
  exact ⟨rfl, rfl⟩

/-- Equal zero payloads cannot conceal a changed event/port identity. The
identity is a model observation, not an extra physical output sideband. -/
theorem no_event_or_port_duplication (config : Nat → Config) (reset : Nat → Bool)
    (t u : Nat) (p q : OutputPort) (o : Observation)
    (ht : runStream config reset t p = some o)
    (hu : runStream config reset u q = some o) : t = u ∧ p = q := by
  obtain ⟨htime, hp⟩ := observation_origin config reset t p o ht
  obtain ⟨utime, hq⟩ := observation_origin config reset u q o hu
  exact ⟨htime.symm.trans utime, hp.symm.trans hq⟩

theorem event_order (config : Nat → Config) (reset : Nat → Bool)
    (t u : Nat) (p q : OutputPort) (a b : Observation)
    (ha : runStream config reset t p = some a)
    (hb : runStream config reset u q = some b) : a.event < b.event ↔ t < u := by
  rw [(observation_origin config reset t p a ha).1,
      (observation_origin config reset u q b hb).1]

theorem prefix_contract (config : Nat → Config) (reset : Nat → Bool)
    (count : Nat) (port : OutputPort) :
    runPrefix config reset count port = (List.range count).map
      (fun t => some (Observation.mk t port (publicSpec (config t) port))) := by
  simp [runPrefix, stream_contract]

theorem prefix_length (config : Nat → Config) (reset : Nat → Bool)
    (count : Nat) (port : OutputPort) : (runPrefix config reset count port).length = count := by
  simp [runPrefix]

theorem prefix_consistency (config : Nat → Config) (reset : Nat → Bool)
    (n m : Nat) (h : n ≤ m) (port : OutputPort) :
    (runPrefix config reset m port).take n = runPrefix config reset n port := by
  simp only [runPrefix, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem current_event_locality (a b : Nat → Config) (ra rb : Nat → Bool)
    (t : Nat) (p : OutputPort) (h : (a t).frameWidth = (b t).frameWidth) :
    runStream a ra t p = runStream b rb t p := by
  simp only [runStream, configuration_isolation (a t) (b t) h (ra t) (rb t) p]

theorem stateless_step (s : State) (c : Config) (rst : Bool) :
    step s c rst = (initialState, fun p => some (publicSpec c p)) := by
  cases s
  exact congrArg (Prod.mk ()) (funext (family_contract c rst))

/-- Complete resolved-width and mask-choice partition, including the total
zero-width extension and every signed integer exponent class. -/
theorem configurations_exhaustive (c : Config) :
    (c.parameters.connector = .qsfp ∨ c.parameters.connector = .firefly0 ∨
      c.parameters.connector = .firefly1) ∧
    (c.parameters.isMaster = false ∨ c.parameters.isMaster = true) ∧
    (c.frameWidth = 0 ∨ 0 < c.frameWidth) ∧
    (c.parameters.muxBits < 0 ∨
      (0 ≤ c.parameters.muxBits ∧ c.parameters.muxBits ≤ 9) ∨
      9 < c.parameters.muxBits) := by
  constructor
  · cases c.parameters.connector <;> simp
  constructor
  · cases c.parameters.isMaster <;> simp
  omega

theorem integer_width_sound (m : Int) (w : Nat)
    (h : resolveIntegerWidth m = some w) : IntegralWidth m w := by
  cases m with
  | ofNat n =>
    by_cases hn : n ≤ 9
    · have casesN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
          n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
      rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp_all [resolveIntegerWidth, IntegralWidth, widthNumerator, widthDenominator] <;>
        first | omega | (subst_vars; decide)
    · simp [resolveIntegerWidth, hn] at h
  | negSucc n =>
    simp only [resolveIntegerWidth, Option.some.injEq] at h
    subst w
    exact ⟨Nat.mul_pos (by decide) (Nat.two_pow_pos _), by simp [widthNumerator, widthDenominator]⟩

theorem nonintegral_positive_exponent (n w : Nat) (hn : 9 < n) :
    ¬ IntegralWidth (.ofNat n) w := by
  rintro ⟨hw, heq⟩
  simp only [widthNumerator, widthDenominator] at heq
  by_cases hten : n = 10
  · subst n
    change 1536 = w * 1024 at heq
    omega
  · have hn11 : 11 ≤ n := by omega
    have hp : 2048 ≤ 2 ^ n := calc
      2048 = 2 ^ 11 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn11
    have hmul : 2 ^ n ≤ w * 2 ^ n := by
      have h := Nat.mul_le_mul_right (2 ^ n) hw
      simpa using h
    omega

theorem integer_width_complete (m : Int) (w : Nat) :
    resolveIntegerWidth m = some w ↔ IntegralWidth m w := by
  constructor
  · exact integer_width_sound m w
  · intro hw
    cases m with
    | ofNat n =>
      by_cases hn : n ≤ 9
      · have casesN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
            n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
        rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp_all [IntegralWidth, widthNumerator, widthDenominator, resolveIntegerWidth] <;> omega
      · exact False.elim (nonintegral_positive_exponent n w (by omega) hw)
    | negSucc n =>
      simpa [IntegralWidth, widthNumerator, widthDenominator, resolveIntegerWidth] using hw.2

theorem integer_resolution_partition (m : Int) :
    (∃ w, resolveIntegerWidth m = some w) ↔ m ≤ 9 := by
  cases m with
  | ofNat n => simp [resolveIntegerWidth]; omega
  | negSucc n =>
    exact ⟨fun _ => Int.le_of_lt (Int.lt_of_lt_of_le (Int.negSucc_lt_zero n) (by decide)),
      fun _ => ⟨_, rfl⟩⟩

theorem negative_width_witness (n : Nat) :
    resolveIntegerWidth (.negSucc n) = some (1536 * 2 ^ (n + 1)) ∧
    IntegralWidth (.negSucc n) (1536 * 2 ^ (n + 1)) :=
  ⟨rfl, integer_width_sound _ _ rfl⟩

theorem integer_family_contract (p : Parameters) (c : Config)
    (h : resolveInteger p = some c) (rst : Bool) (port : OutputPort) :
    c.parameters = p ∧ IntegralWidth p.muxBits c.frameWidth ∧
    runOutput c rst port = some (publicSpec c port) := by
  unfold resolveInteger at h
  cases hw : resolveIntegerWidth p.muxBits with
  | none => simp [hw] at h
  | some w =>
    simp [hw] at h
    cases h
    exact ⟨rfl, integer_width_sound _ _ hw, family_contract _ _ _⟩

/-- Parameterized useful operation for every connector, master/slave mode and
positive resolved width, under an arbitrary unbounded reset history. -/
theorem useful_operation (p : Parameters) (w : Nat) (hw : 0 < w)
    (reset : Nat → Bool) (t : Nat) (port : OutputPort) :
    ∃ o, runStream (fun _ => ⟨p, w⟩) reset t port = some o ∧
      o.event = t ∧ o.port = port ∧ 0 < o.value.format.width ∧ o.value.bits = 0 := by
  refine ⟨⟨t, port, publicSpec ⟨p, w⟩ port⟩, stream_contract _ _ _ _, rfl, rfl, ?_, rfl⟩
  cases port <;> simp [publicSpec, hw]

theorem default_startup (rst : Bool) :
    runOutput defaultConfig rst .frame = some ⟨⟨384, false, 0, 1⟩, 0⟩ ∧
    runOutput defaultConfig rst .locked = some ⟨⟨12, false, 0, 1⟩, 0⟩ := by
  simp [family_contract, publicSpec, defaultConfig]

theorem boundary_widths :
    resolveIntegerWidth (-1) = some 3072 ∧
    resolveIntegerWidth 0 = some 1536 ∧
    resolveIntegerWidth 2 = some 384 ∧
    resolveIntegerWidth 9 = some 3 ∧ resolveIntegerWidth 10 = none := by decide

theorem zero_width_extension (p : Parameters) (rst : Bool) :
    runOutput ⟨p, 0⟩ rst .frame = some ⟨⟨0, false, 0, 1⟩, 0⟩ := by
  simp [family_contract, publicSpec]

/-! ## Complete circuit identity and fixed hardware-control contracts -/

def circuitSpec : List Node :=
  [⟨.rst, .input, []⟩, ⟨.assertRst, .assertBoolean, [.rst]⟩,
   ⟨.gatewayRst, .gatewayOut, [.assertRst]⟩, ⟨.terminator, .terminate, [.gatewayRst]⟩,
   ⟨.constant .frame, .constantZero, []⟩, ⟨.gateway .frame, .gatewayIn .frame, [.constant .frame]⟩,
   ⟨.output .frame, .output, [.gateway .frame]⟩,
   ⟨.constant .index, .constantZero, []⟩, ⟨.gateway .index, .gatewayIn .index, [.constant .index]⟩,
   ⟨.output .index, .output, [.gateway .index]⟩,
   ⟨.constant .oneSec, .constantZero, []⟩, ⟨.gateway .oneSec, .gatewayIn .oneSec, [.constant .oneSec]⟩,
   ⟨.output .oneSec, .output, [.gateway .oneSec]⟩,
   ⟨.constant .tenSec, .constantZero, []⟩, ⟨.gateway .tenSec, .gatewayIn .tenSec, [.constant .tenSec]⟩,
   ⟨.output .tenSec, .output, [.gateway .tenSec]⟩,
   ⟨.constant .locked, .constantZero, []⟩, ⟨.gateway .locked, .gatewayIn .locked, [.constant .locked]⟩,
   ⟨.output .locked, .output, [.gateway .locked]⟩,
   ⟨.constant .sync, .constantZero, []⟩, ⟨.gateway .sync, .gatewayIn .sync, [.constant .sync]⟩,
   ⟨.output .sync, .output, [.gateway .sync]⟩]

def circuitWires : List (NodeId × NodeId) :=
  circuit.flatMap (fun n => n.inputs.map (fun source => (source, n.id)))

def circuitWiresSpec : List (NodeId × NodeId) :=
  [(.rst, .assertRst), (.assertRst, .gatewayRst), (.gatewayRst, .terminator),
   (.constant .frame, .gateway .frame), (.gateway .frame, .output .frame),
   (.constant .index, .gateway .index), (.gateway .index, .output .index),
   (.constant .oneSec, .gateway .oneSec), (.gateway .oneSec, .output .oneSec),
   (.constant .tenSec, .gateway .tenSec), (.gateway .tenSec, .output .tenSec),
   (.constant .locked, .gateway .locked), (.gateway .locked, .output .locked),
   (.constant .sync, .gateway .sync), (.gateway .sync, .output .sync)]

theorem full_graph_contract : circuit = circuitSpec ∧ circuitWires = circuitWiresSpec := by decide

theorem circuit_nodes_unique : (circuit.map Node.id).Nodup := by decide

theorem circuit_wires_unique : circuitWires.Nodup := by decide

theorem circuit_node_complete (id : NodeId) : id ∈ circuit.map Node.id := by
  cases id <;>
    first | decide | (rename_i p; cases p <;> decide)

theorem circuit_wire_endpoints (source target : NodeId) (_h : (source, target) ∈ circuitWires) :
    source ∈ circuit.map Node.id ∧ target ∈ circuit.map Node.id :=
  ⟨circuit_node_complete source, circuit_node_complete target⟩

namespace Hardware

theorem reset_pipe_release (s : ResetPipe) :
    resetPipeStep s true = assertedPipe ∧
    resetPipeStep assertedPipe false = ⟨false, true⟩ ∧
    resetPipeStep (resetPipeStep assertedPipe false) false = releasedPipe := by
  simp [resetPipeStep, assertedPipe, releasedPipe]

/-- All twelve lanes use the same exact independent per-lane equation. -/
theorem bitslip_lane_contract (s : SlipState) (request : Lanes) (l : Lane) :
    slipStrobe s request l = (!s.reset.far && request l && !(s.previous l)) ∧
    bitslipSignal s request l =
      (!s.reset.far && (s.delayed l || (request l && !(s.previous l)))) := by
  cases h : s.reset.far <;> simp [slipStrobe, bitslipSignal, h]

theorem bitslip_reset_mask (s : SlipState) (request : Lanes) :
    bitslipSignal (slipAssertReset s) request = lowLanes := by
  funext l
  simp [bitslipSignal, slipAssertReset, assertedPipe, lowLanes]

theorem bitslip_tracks_during_reset (s : SlipState) (request : Lanes) :
    (slipStep s true request).previous = request ∧
    (slipStep s true request).delayed = lowLanes := by simp [slipStep]

/-- A held input cannot create a fresh slide on either reset-release edge. -/
theorem bitslip_held_reset_release (s : SlipState) (request : Lanes) :
    bitslipSignal (slipStep (slipAssertReset s) false request) request = lowLanes ∧
    bitslipSignal (slipStep (slipStep (slipAssertReset s) false request) false request)
      request = lowLanes := by
  constructor <;> funext l <;>
    simp [bitslipSignal, slipStep, slipAssertReset, slipStrobe, resetPipeStep,
      assertedPipe, lowLanes]

/-- A fresh rising edge is visible immediately and in the delayed stage,
then disappears while the input remains high; no lane is truncated to bit zero. -/
theorem bitslip_two_cycle_stretch (s : SlipState) (request : Lanes) (l : Lane)
    (released : s.reset = releasedPipe) (before : s.previous l = false)
    (rising : request l = true) :
    bitslipSignal s request l = true ∧
    bitslipSignal (slipStep s false request) request l = true ∧
    bitslipSignal (slipStep (slipStep s false request) false request) request l = false := by
  simp [bitslipSignal, slipStrobe, slipStep, resetPipeStep, released, releasedPipe,
    before, rising]

theorem bitslip_lane_isolation (a b : SlipState) (ia ib : Lanes) (l : Lane)
    (hr : a.reset = b.reset) (hp : a.previous l = b.previous l)
    (hd : a.delayed l = b.delayed l) (hi : ia l = ib l) :
    bitslipSignal a ia l = bitslipSignal b ib l := by
  simp [bitslipSignal, slipStrobe, hr, hp, hd, hi]

theorem faux_lock_condition (s : ReceiveState) (l : Lane) :
    fauxLock s l = true ↔ s.reset.far = false ∧ ∀ b, s.history l b = false := by
  simp [fauxLock]

theorem faux_lock_reset (s : ReceiveState) : fauxLock (receiveAssertReset s) = lowLanes := by
  funext l
  simp [fauxLock, receiveAssertReset, assertedPipe, lowLanes]

theorem logical_lock_reordering (s : ReceiveState) (slips locks : Lanes)
    (selection : Lane → Lane) (l : Lane) :
    (receiveStep s false slips locks selection).reordered l =
      (if s.reset.far then false else locks (selection l)) := by
  simp only [receiveStep, Bool.false_or]
  cases s.reset.far <;> simp [lowLanes]

theorem receive_reset_clears_reordering (s : ReceiveState) (slips locks : Lanes)
    (selection : Lane → Lane) :
    (receiveStep s true slips locks selection).reordered = lowLanes := by simp [receiveStep]

theorem lock_sampling_contract (s : UserState) (rst : Bool) (input : Lanes) (l : Lane) :
    (userStep s rst input).metaLock l = (if rst || s.reset.far then false else input l) ∧
    locked (userStep s rst input) l = (if rst || s.reset.far then false else s.metaLock l) := by
  cases rst <;> cases h : s.reset.far <;> simp [userStep, locked, h, lowLanes]

theorem locked_reset (s : UserState) (input : Lanes) :
    locked (userAssertReset s) = lowLanes ∧ locked (userStep s true input) = lowLanes := by
  simp [locked, userAssertReset, userStep]

/-- The public port is the second user-clock register, sampling the reordered
logical-lane vector. It is neither a constant nor the raw GTY lock vector. -/
theorem locked_two_user_edges (s : UserState) (first second : Lanes)
    (released : s.reset = releasedPipe) :
    locked (userStep (userStep s false first) false second) = first := by
  simp [locked, userStep, resetPipeStep, released, releasedPipe]

theorem locked_release_phase (s : UserState) (a b c d : Lanes) :
    locked (userStep (userAssertReset s) false a) = lowLanes ∧
    locked (userStep (userStep (userAssertReset s) false a) false b) = lowLanes ∧
    locked (userStep (userStep (userStep (userAssertReset s) false a) false b) false c) = lowLanes ∧
    locked (userStep (userStep (userStep (userStep (userAssertReset s) false a)
      false b) false c) false d) = c := by
  simp [locked, userStep, userAssertReset, resetPipeStep, assertedPipe]

/-- Complete independent per-event control relation, expressed directly from
old registers. Register assignments from different clock domains do not mix. -/
def ControlContract (s : ControlState) (event : ControlEvent) (out : ControlState) : Prop :=
  match event with
  | .reset true =>
      out.resetAsserted = true ∧ out.receive.reset = assertedPipe ∧
      out.receive.history = s.receive.history ∧ out.receive.reordered = lowLanes ∧
      out.slip.reset = assertedPipe ∧ out.slip.previous = s.slip.previous ∧
      out.slip.delayed = s.slip.delayed ∧ out.user.reset = assertedPipe ∧
      out.user.metaLock = lowLanes ∧ out.user.syncLock = lowLanes
  | .reset false => out = { s with resetAsserted := false }
  | .receiveEdge slips locks selection =>
      out.resetAsserted = s.resetAsserted ∧ out.user = s.user ∧
      out.receive.reset = (if s.resetAsserted then assertedPipe else ⟨false, s.receive.reset.near⟩) ∧
      (∀ l b, out.receive.history l b =
        if h : b.val = 0 then slips l else s.receive.history l ⟨b.val - 1, by have := b.isLt; omega⟩) ∧
      out.receive.reordered = (if s.resetAsserted || s.receive.reset.far then lowLanes
        else fun l => locks (selection l)) ∧
      out.slip.reset = (if s.resetAsserted then assertedPipe else ⟨false, s.slip.reset.near⟩) ∧
      out.slip.previous = slips ∧
      (∀ l, out.slip.delayed l =
        if s.resetAsserted || s.slip.reset.far then false else slips l && !(s.slip.previous l))
  | .userEdge =>
      out.resetAsserted = s.resetAsserted ∧ out.receive = s.receive ∧ out.slip = s.slip ∧
      out.user.reset = (if s.resetAsserted then assertedPipe else ⟨false, s.user.reset.near⟩) ∧
      out.user.metaLock = (if s.resetAsserted || s.user.reset.far then lowLanes else s.receive.reordered) ∧
      out.user.syncLock = (if s.resetAsserted || s.user.reset.far then lowLanes else s.user.metaLock)
  | .bothEdges slips locks selection =>
      out.resetAsserted = s.resetAsserted ∧
      out.receive.reset = (if s.resetAsserted then assertedPipe else ⟨false, s.receive.reset.near⟩) ∧
      (∀ l b, out.receive.history l b =
        if h : b.val = 0 then slips l else s.receive.history l ⟨b.val - 1, by have := b.isLt; omega⟩) ∧
      out.receive.reordered = (if s.resetAsserted || s.receive.reset.far then lowLanes
        else fun l => locks (selection l)) ∧
      out.slip.reset = (if s.resetAsserted then assertedPipe else ⟨false, s.slip.reset.near⟩) ∧
      out.slip.previous = slips ∧
      (∀ l, out.slip.delayed l =
        if s.resetAsserted || s.slip.reset.far then false else slips l && !(s.slip.previous l)) ∧
      out.user.reset = (if s.resetAsserted then assertedPipe else ⟨false, s.user.reset.near⟩) ∧
      out.user.metaLock = (if s.resetAsserted || s.user.reset.far then lowLanes else s.receive.reordered) ∧
      out.user.syncLock = (if s.resetAsserted || s.user.reset.far then lowLanes else s.user.metaLock)

theorem control_contract (s : ControlState) (event : ControlEvent) :
    ControlContract s event (controlStep s event) := by
  cases event with
  | reset b => cases b <;> simp [ControlContract, controlStep, receiveAssertReset,
      slipAssertReset, userAssertReset]
  | receiveEdge slips locks selection =>
      cases hr : s.resetAsserted <;> cases hs : s.slip.reset.far <;>
        simp [ControlContract, controlStep, receiveStep, slipStep, resetPipeStep,
          shiftHistory, slipStrobe, lowLanes, hr, hs]
  | userEdge => simp [ControlContract, controlStep, userStep, resetPipeStep]
  | bothEdges slips locks selection =>
      cases hr : s.resetAsserted <;> cases hs : s.slip.reset.far <;>
        simp [ControlContract, controlStep, receiveStep, slipStep, userStep, resetPipeStep,
          shiftHistory, slipStrobe, lowLanes, hr, hs]

/-- Composition through the actual reordered wire, after source-domain reset
release and two user sampling edges. -/
theorem composed_logical_lock_delivery (s : ControlState) (slips locks : Lanes)
    (selection : Lane → Lane) (notReset : s.resetAsserted = false)
    (rxReady : s.receive.reset.far = false) (userReady : s.user.reset = releasedPipe) :
    locked (runControl s [.receiveEdge slips locks selection, .userEdge, .userEdge]).user =
      fun l => locks (selection l) := by
  simp [runControl, controlStep, receiveStep, userStep, locked, resetPipeStep,
    notReset, rxReady, userReady, releasedPipe]

end Hardware

namespace Hardware

theorem concat_low {a b : Nat} (high : Bits a) (low : Bits b) (i : Fin b) :
    concatBits high low ⟨i.val, by have := i.isLt; omega⟩ = low i := by
  simp [concatBits, i.isLt]

theorem concat_high {a b : Nat} (high : Bits a) (low : Bits b) (i : Fin a) :
    concatBits high low ⟨b + i.val, by have := i.isLt; omega⟩ = high i := by
  have hn : ¬ b + i.val < b := by omega
  simp [concatBits, hn]

theorem fifo_chunk_data {width : Nat} (pad : Nat) (data : Bits width)
    (flags : Sidebands) (i : Fin width) :
    fifoChunk pad data flags ⟨i.val, by have := i.isLt; omega⟩ = data i :=
  concat_low _ _ i

theorem fifo_chunk_flag {width : Nat} (pad : Nat) (data : Bits width)
    (flags : Sidebands) (i : Fin 4) :
    fifoChunk pad data flags ⟨width + i.val, by have := i.isLt; omega⟩ = flagBits flags i := by
  unfold fifoChunk
  have hi := i.isLt
  rw [concat_high _ data (⟨i.val, by omega⟩ : Fin (pad + 4))]
  exact concat_low _ _ i

theorem fifo_chunk_padding {width pad : Nat} (data : Bits width)
    (flags : Sidebands) (i : Fin pad) :
    fifoChunk pad data flags ⟨width + (4 + i.val), by have := i.isLt; omega⟩ = false := by
  unfold fifoChunk
  have hi := i.isLt
  rw [concat_high _ data (⟨4 + i.val, by omega⟩ : Fin (pad + 4))]
  exact concat_high _ _ i

/-- Exact low and high 72-bit fields of the repaired concatenation. -/
theorem half_width_fields (data : Bits 128) (flags : Sidebands) (i : Fin 72) :
    halfWidthPack data flags ⟨i.val, by have := i.isLt; omega⟩ =
      fifoChunk 4 (sliceBits data 64 64 (by decide)) flags i ∧
    halfWidthPack data flags ⟨72 + i.val, by have := i.isLt; omega⟩ =
      fifoChunk 4 (sliceBits data 0 64 (by decide)) flags i :=
  ⟨concat_low _ _ i, concat_high _ _ i⟩

/-- Independent exhaustive obligation for all 144 bits: both 64-bit payloads,
all duplicated sidebands, and all eight padding zeros. -/
def HalfWidthPacking (data : Bits 128) (flags : Sidebands) (out : Bits 144) : Prop :=
  (∀ i : Fin 64, out ⟨i.val, by have := i.isLt; omega⟩ =
      data ⟨64 + i.val, by have := i.isLt; omega⟩ ∧
    out ⟨72 + i.val, by have := i.isLt; omega⟩ = data ⟨i.val, by have := i.isLt; omega⟩) ∧
  (∀ i : Fin 4, out ⟨64 + i.val, by have := i.isLt; omega⟩ = flagBits flags i ∧
    out ⟨136 + i.val, by have := i.isLt; omega⟩ = flagBits flags i) ∧
  (∀ i : Fin 4, out ⟨68 + i.val, by have := i.isLt; omega⟩ = false ∧
    out ⟨140 + i.val, by have := i.isLt; omega⟩ = false)

theorem half_width_packing_contract (data : Bits 128) (flags : Sidebands) :
    HalfWidthPacking data flags (halfWidthPack data flags) := by
  constructor
  · intro i
    have hi := i.isLt
    constructor
    · rw [(half_width_fields data flags ⟨i.val, by omega⟩).1]
      simpa [sliceBits] using fifo_chunk_data 4 (sliceBits data 64 64 (by decide)) flags i
    · rw [(half_width_fields data flags ⟨i.val, by omega⟩).2]
      simpa [sliceBits] using fifo_chunk_data 4 (sliceBits data 0 64 (by decide)) flags i
  constructor
  · intro i
    have hi := i.isLt
    constructor
    · rw [(half_width_fields data flags ⟨64 + i.val, by omega⟩).1]
      exact fifo_chunk_flag 4 _ flags i
    · have he : 136 + i.val = 72 + (64 + i.val) := by omega
      simp only [he]
      rw [(half_width_fields data flags ⟨64 + i.val, by omega⟩).2]
      exact fifo_chunk_flag 4 _ flags i
  · intro i
    have hi := i.isLt
    constructor
    · rw [(half_width_fields data flags ⟨68 + i.val, by omega⟩).1]
      simpa [← Nat.add_assoc] using fifo_chunk_padding (sliceBits data 64 64 (by decide)) flags i
    · have he : 140 + i.val = 72 + (68 + i.val) := by omega
      simp only [he]
      rw [(half_width_fields data flags ⟨68 + i.val, by omega⟩).2]
      simpa [← Nat.add_assoc] using fifo_chunk_padding (sliceBits data 0 64 (by decide)) flags i

end Hardware

namespace Hardware

/-- The four 36-bit fields in low-to-high FIFO order. -/
theorem quarter_width_fields (data : Bits 128) (flags : Sidebands) (i : Fin 36) :
    quarterWidthPack data flags ⟨i.val, by have := i.isLt; omega⟩ =
      fifoChunk 0 (sliceBits data 96 32 (by decide)) flags i ∧
    quarterWidthPack data flags ⟨36 + i.val, by have := i.isLt; omega⟩ =
      fifoChunk 0 (sliceBits data 64 32 (by decide)) flags i ∧
    quarterWidthPack data flags ⟨72 + i.val, by have := i.isLt; omega⟩ =
      fifoChunk 0 (sliceBits data 32 32 (by decide)) flags i ∧
    quarterWidthPack data flags ⟨108 + i.val, by have := i.isLt; omega⟩ =
      fifoChunk 0 (sliceBits data 0 32 (by decide)) flags i := by
  have hi := i.isLt
  unfold quarterWidthPack
  constructor
  · rw [concat_low _ _ (⟨i.val, by omega⟩ : Fin 108)]
    rw [concat_low _ _ (⟨i.val, by omega⟩ : Fin 72)]
    exact concat_low _ _ i
  constructor
  · rw [concat_low _ _ (⟨36 + i.val, by omega⟩ : Fin 108)]
    rw [concat_low _ _ (⟨36 + i.val, by omega⟩ : Fin 72)]
    exact concat_high _ _ i
  constructor
  · rw [concat_low _ _ (⟨72 + i.val, by omega⟩ : Fin 108)]
    exact concat_high _ _ i
  · exact concat_high _ _ i

/-- Independent complete bit obligation for the admitted 144-to-36 layout. -/
def QuarterWidthPacking (data : Bits 128) (flags : Sidebands) (out : Bits 144) : Prop :=
  (∀ i : Fin 32,
    out ⟨i.val, by have := i.isLt; omega⟩ = data ⟨96 + i.val, by have := i.isLt; omega⟩ ∧
    out ⟨36 + i.val, by have := i.isLt; omega⟩ = data ⟨64 + i.val, by have := i.isLt; omega⟩ ∧
    out ⟨72 + i.val, by have := i.isLt; omega⟩ = data ⟨32 + i.val, by have := i.isLt; omega⟩ ∧
    out ⟨108 + i.val, by have := i.isLt; omega⟩ = data ⟨i.val, by have := i.isLt; omega⟩) ∧
  (∀ i : Fin 4,
    out ⟨32 + i.val, by have := i.isLt; omega⟩ = flagBits flags i ∧
    out ⟨68 + i.val, by have := i.isLt; omega⟩ = flagBits flags i ∧
    out ⟨104 + i.val, by have := i.isLt; omega⟩ = flagBits flags i ∧
    out ⟨140 + i.val, by have := i.isLt; omega⟩ = flagBits flags i)

theorem quarter_width_packing_contract (data : Bits 128) (flags : Sidebands) :
    QuarterWidthPacking data flags (quarterWidthPack data flags) := by
  constructor
  · intro i
    have hi := i.isLt
    have h := quarter_width_fields data flags ⟨i.val, by omega⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h.1]
      simpa [sliceBits] using fifo_chunk_data 0 (sliceBits data 96 32 (by decide)) flags i
    · rw [h.2.1]
      simpa [sliceBits] using fifo_chunk_data 0 (sliceBits data 64 32 (by decide)) flags i
    · rw [h.2.2.1]
      simpa [sliceBits] using fifo_chunk_data 0 (sliceBits data 32 32 (by decide)) flags i
    · rw [h.2.2.2]
      simpa [sliceBits] using fifo_chunk_data 0 (sliceBits data 0 32 (by decide)) flags i
  · intro i
    have hi := i.isLt
    have h := quarter_width_fields data flags ⟨32 + i.val, by omega⟩
    have h68 : 68 + i.val = 36 + (32 + i.val) := by omega
    have h104 : 104 + i.val = 72 + (32 + i.val) := by omega
    have h140 : 140 + i.val = 108 + (32 + i.val) := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h.1]
      exact fifo_chunk_flag 0 _ flags i
    · simp only [h68]
      rw [h.2.1]
      exact fifo_chunk_flag 0 _ flags i
    · simp only [h104]
      rw [h.2.2.1]
      exact fifo_chunk_flag 0 _ flags i
    · simp only [h140]
      rw [h.2.2.2]
      exact fifo_chunk_flag 0 _ flags i

theorem run_control_append (s : ControlState) (events : List ControlEvent) (event : ControlEvent) :
    runControl s (events ++ [event]) = controlStep (runControl s events) event := by
  simp [runControl, List.foldl_append]

theorem control_history_contract (s : ControlState) (events : List ControlEvent) (event : ControlEvent) :
    ControlContract (runControl s events) event (runControl s (events ++ [event])) := by
  rw [run_control_append]
  exact control_contract _ _

theorem composed_reset_contract (s : ControlState) (request : Lanes) :
    locked (controlStep s (.reset true)).user = lowLanes ∧
    fauxLock (controlStep s (.reset true)).receive = lowLanes ∧
    bitslipSignal (controlStep s (.reset true)).slip request = lowLanes :=
  ⟨(locked_reset s.user request).1, faux_lock_reset s.receive,
    bitslip_reset_mask s.slip request⟩

end Hardware

namespace Hardware

/-- Coincident clock edges sample the old reordered wire in the first user
register, even though the receive register also updates at that event. -/
theorem coincident_edges_use_old_reordered (s : ControlState) (slips locks : Lanes)
    (selection : Lane → Lane) (notReset : s.resetAsserted = false)
    (rxReady : s.receive.reset.far = false) (userReady : s.user.reset.far = false) :
    (controlStep s (.bothEdges slips locks selection)).user.metaLock = s.receive.reordered ∧
    locked (controlStep s (.bothEdges slips locks selection)).user = s.user.metaLock ∧
    (controlStep s (.bothEdges slips locks selection)).receive.reordered =
      (fun l => locks (selection l)) := by
  simp [controlStep, userStep, receiveStep, locked, notReset, rxReady, userReady]

/-- Both active-high consumers sample the same inverted deformatter-resync bit. -/
theorem active_low_resync_contract (s : ControlState) (defResync locks : Lanes)
    (selection : Lane → Lane) (l : Lane) :
    (receiveFromResync s defResync locks selection).slip.previous l = !(defResync l) ∧
    (receiveFromResync s defResync locks selection).receive.history l 0 = !(defResync l) ∧
    (bothFromResync s defResync locks selection).slip.previous l = !(defResync l) ∧
    (bothFromResync s defResync locks selection).receive.history l 0 = !(defResync l) := by
  simp [receiveFromResync, bothFromResync, controlStep, receiveStep, slipStep,
    shiftHistory, activeLowSlips]

end Hardware

end Casper.Blocks.VlaDts


namespace Casper.Blocks.VlaDts
namespace Simulink
open Casper.Simulink

def inputs : Ports := noSync (single flagTy)

def outputs (c : Config) : Ports := ⟨OutputPort, fun p => unsignedTy (outputWidth c p), false⟩

def readReset (x : PortFrame inputs) : Bool := (x.data ()).getLsbD 0

def encode (c : Config) (p : OutputPort) (o : Option Word) : BitVec (outputWidth c p) :=
  BitVec.ofNat _ ((o.map Word.bits).getD 0)

/-- The simulation drawing drives a typed zero on each output gateway. -/
def block (c : Config) : SimulinkBlock inputs (outputs c) :=
  ⟨fun x t => ⟨fun p => encode c p (runOutput c (readReset (x t)) p), false⟩⟩

theorem spec (c : Config) (x : Stream inputs) (t : Nat) (p : OutputPort) :
    ((block c).run x t).data p = encode c p (some (publicSpec c p)) :=
  congrArg (encode c p) (family_contract c (readReset (x t)) p)

end Simulink
end Casper.Blocks.VlaDts
