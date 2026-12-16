import CasperLean.Blocks.RfdcPlanner

/-! Stateless represented simulation wiring. Values are already resolved at the
gateway type boundary. No raw Simulink rounding, sample-rate, RF conversion,
vendor latency, or realization of conflicting block requests is asserted. -/
namespace Casper.Blocks.Rfdc

def endpointKey (s : Stream) : Direction × Nat × Nat := (s.direction, s.tile, s.lane)

def streamName (s : Stream) : String :=
  (match s.direction with | .adc => "m" | .dac => "s") ++
    toString s.tile ++ toString s.lane ++ "_axis_tdata"

structure DataNames where
  input : String
  gateway : String
  output : String
  deriving DecidableEq

def dataNames (base : String) (s : Stream) : DataNames :=
  match s.direction with
  | .adc => ⟨streamName s ++ "_sim", base ++ "_" ++ streamName s, streamName s⟩
  | .dac => ⟨streamName s, base ++ "_" ++ streamName s, streamName s ++ "_sim"⟩

theorem adc_names (base : String) (s : Stream) (h : s.direction = .adc) :
    (dataNames base s).input = streamName s ++ "_sim" ∧
    (dataNames base s).output = streamName s ∧
    (dataNames base s).gateway = base ++ "_" ++ streamName s := by simp [dataNames, h]

theorem dac_names (base : String) (s : Stream) (h : s.direction = .dac) :
    (dataNames base s).input = streamName s ∧
    (dataNames base s).output = streamName s ++ "_sim" ∧
    (dataNames base s).gateway = base ++ "_" ++ streamName s := by simp [dataNames, h]

def sliceSuffix (arch : Architecture) (slice : Nat) : String :=
  match arch with
  | .quad => toString slice
  | .dual => if slice = 0 then "_01" else "_23"

def statusGatewayName (base : String) (arch : Architecture) (tile slice : Nat)
    (suffix : String) : String :=
  base ++ "_adc" ++ toString tile ++ sliceSuffix arch slice ++ "_" ++ suffix

def controlGatewayName (base : String) (arch : Architecture) (tile slice : Nat)
    (suffix : String) : String :=
  base ++ "_adc" ++ toString tile ++
    (if arch = .dual ∧ suffix = "pl_event" then toString slice else sliceSuffix arch slice) ++
    "_" ++ suffix

def statusNames (base : String) (p : Platform) (c : Config) (tile : Nat) : List String :=
  ((enabledAdcSlices p c tile).flatMap fun a =>
    (statusSuffixes p.generation).map (statusGatewayName base p.adcArchitecture tile a)) ++
    if mtsSuffixEnabled p c then [base ++ "_adc" ++ toString tile ++ "_sync_out"] else []

def controlNames (base : String) (p : Platform) (c : Config) (tile : Nat) : List String :=
  ((enabledAdcSlices p c tile).flatMap fun a =>
    (controlSuffixes p.generation).map (controlGatewayName base p.adcArchitecture tile a)) ++
    if mtsSuffixEnabled p c then [base ++ "_adc" ++ toString tile ++ "_sysref_gate"] else []

theorem flat_map_map_length {α β γ : Type} (xs : List α) (ys : List β)
    (f : α → β → γ) :
    (xs.flatMap fun a => ys.map (f a)).length = ys.length * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change ((ys.map (f x)) ++ xs.flatMap (fun a => ys.map (f a))).length =
      ys.length * (xs.length + 1)
    rw [List.length_append, List.length_map, ih]
    simp [Nat.mul_add, Nat.add_comm]

theorem rts_named_widths (base : String) (p : Platform) (c : Config) (tile n : Nat) :
    (statusNames base p c tile).length = (rtsBundle p c n tile).statusWidth ∧
    (controlNames base p c tile).length = (rtsBundle p c n tile).controlWidth := by
  simp only [statusNames, controlNames, List.length_append, flat_map_map_length, rtsBundle]
  cases h : mtsSuffixEnabled p c <;> simp [h]

theorem dual_status_grouping (base : String) (tile : Nat) (suffix : String) :
    statusGatewayName base .dual tile 0 suffix =
      base ++ "_adc" ++ toString tile ++ "_01" ++ "_" ++ suffix ∧
    statusGatewayName base .dual tile 1 suffix =
      base ++ "_adc" ++ toString tile ++ "_23" ++ "_" ++ suffix := by
  simp [statusGatewayName, sliceSuffix]

theorem dual_pl_event_uses_slice (base : String) (tile slice : Nat) :
    controlGatewayName base .dual tile slice "pl_event" =
      base ++ "_adc" ++ toString tile ++ toString slice ++ "_" ++ "pl_event" := by
  simp [controlGatewayName]

/-- Requested bus_expand Slice parameters. Inherited Slice mode stays external. -/
def controlSliceRequest (position : Nat) : Int × Nat × Nat × Bool :=
  (-(Int.ofNat position), 1, 0, true)

theorem control_slice_parameters (i : Nat) :
    controlSliceRequest i = (-(Int.ofNat i), 1, 0, true) := by rfl

/-- Request-list well-formedness is distinct from MATLAB block realization. -/
def WellFormedPlan (p : Plan) : Prop :=
  ((p.adc ++ p.dac).map (fun q => streamName q.stream)).Nodup ∧
  (p.adc.map NumberedPort.number ++ p.rts.map RtsBundle.port ++
    p.dac.map NumberedPort.number).Nodup

structure Observation (α : Type) where
  source : Nat
  clock : Nat
  value : α
  deriving DecidableEq

/-- Each represented wire includes both source event identity and payload. -/
inductive DataExpr where
  | inport (source : Nat)
  | gatewayIn (input : DataExpr)
  | gatewayOut (input : DataExpr)
  | outport (input : DataExpr)
  deriving DecidableEq

def evalData {α : Type} (input : Nat → Nat → α) (clock : Nat) : DataExpr → Observation α
  | .inport source => ⟨source, clock, input source clock⟩
  | .gatewayIn e => evalData input clock e
  | .gatewayOut e => evalData input clock e
  | .outport e => evalData input clock e

def dataPath (direction : Direction) (source : Nat) : DataExpr :=
  match direction with
  | .adc => .outport (.gatewayIn (.inport source))
  | .dac => .outport (.gatewayOut (.inport source))

/-- Public specification does not evaluate a circuit expression. -/
def WireContract {α : Type} (input : Nat → Nat → α) (source clock : Nat)
    (observed : Observation α) : Prop :=
  observed.source = source ∧ observed.clock = clock ∧ observed.value = input source clock

theorem data_path_contract {α : Type} (input : Nat → Nat → α)
    (direction : Direction) (source clock : Nat) :
    WireContract input source clock (evalData input clock (dataPath direction source)) := by
  cases direction <;> simp [WireContract, dataPath, evalData]

theorem data_path_exact {α : Type} (input : Nat → Nat → α)
    (direction : Direction) (source clock : Nat) :
    evalData input clock (dataPath direction source) = ⟨source, clock, input source clock⟩ := by
  cases direction <;> rfl

def simulate {α : Type} (input : Nat → Nat → α) (clock : Nat)
    (paths : List (Direction × Nat)) : List (Observation α) :=
  paths.map fun path => evalData input clock (dataPath path.1 path.2)

def trace {α : Type} (input : Nat → Nat → α) (paths : List (Direction × Nat))
    (length : Nat) : List (List (Observation α)) :=
  (List.range length).map fun clock => simulate input clock paths

theorem simulation_contract {α : Type} (input : Nat → Nat → α) (clock : Nat)
    (paths : List (Direction × Nat)) :
    simulate input clock paths = paths.map (fun path => ⟨path.2, clock, input path.2 clock⟩) := by
  simp [simulate, data_path_exact]

/-- Every arbitrary finite prefix is exact, hence operation has no bounded horizon. -/
theorem trace_contract {α : Type} (input : Nat → Nat → α)
    (paths : List (Direction × Nat)) (n : Nat) :
    trace input paths n = (List.range n).map (fun clock =>
      paths.map (fun path => ⟨path.2, clock, input path.2 clock⟩)) := by
  simp [trace, simulation_contract]

theorem source_order_preserved {α : Type} (input : Nat → Nat → α) (clock : Nat)
    (paths : List (Direction × Nat)) :
    (simulate input clock paths).map Observation.source = paths.map Prod.snd := by
  simp [simulation_contract, List.map_map]

theorem no_added_loss_or_duplication {α : Type} (input : Nat → Nat → α) (clock : Nat)
    (paths : List (Direction × Nat)) :
    (simulate input clock paths).length = paths.length := by simp [simulate]

theorem zero_latency {α : Type} (input : Nat → Nat → α)
    (direction : Direction) (source clock : Nat) :
    (evalData input clock (dataPath direction source)).clock = clock := by
  simp [data_path_exact]

theorem word_preservation (width : Nat) (input : Nat → Nat → BitVec width)
    (direction : Direction) (source clock : Nat) :
    (evalData input clock (dataPath direction source)).value.toNat =
      (input source clock).toNat := by simp [data_path_exact]

theorem productive_every_clock {α : Type} (input : Nat → Nat → α)
    (direction : Direction) (source : Nat) :
    ∀ clock, ∃ observed, evalData input clock (dataPath direction source) = observed ∧
      WireContract input source clock observed := by
  intro clock
  exact ⟨_, rfl, data_path_contract input direction source clock⟩

inductive StatusExpr where
  | ground
  | boolGateway (input : StatusExpr)
  deriving DecidableEq

def evalStatus : StatusExpr → Bool
  | .ground => false
  | .boolGateway e => evalStatus e

def statusCircuit (names : List String) : List StatusExpr :=
  names.map fun _ => .boolGateway .ground

def packBooleanBus : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) * 2 ^ bs.length + packBooleanBus bs

theorem status_bits_grounded (names : List String) :
    (statusCircuit names).map evalStatus = List.replicate names.length false := by
  induction names with
  | nil => rfl
  | cons x xs ih =>
    change false :: (statusCircuit xs).map evalStatus =
      false :: List.replicate xs.length false
    rw [ih]

theorem zero_bus_pack (n : Nat) : packBooleanBus (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, packBooleanBus, ih]

theorem realtime_status_contract (base : String) (p : Platform) (c : Config) (tile : Nat) :
    packBooleanBus ((statusCircuit (statusNames base p c tile)).map evalStatus) = 0 := by
  rw [status_bits_grounded, zero_bus_pack]

def terminateControl (_bit : Bool) : Unit := ()

theorem control_noninterference (a b : Bool) : terminateControl a = terminateControl b := by rfl

theorem controls_cannot_change_data {α : Type} (input : Nat → Nat → α)
    (direction : Direction) (source clock : Nat) (controls₁ controls₂ : List Bool) :
    (evalData input clock (dataPath direction source), controls₁.map terminateControl) =
      (evalData input clock (dataPath direction source), controls₂.map terminateControl) ↔
      controls₁.length = controls₂.length := by
  simp only [Prod.mk.injEq, true_and]
  constructor
  · intro h
    have hlen := congrArg List.length h
    simpa using hlen
  · intro h
    have aux : ∀ xs : List Bool, xs.map terminateControl = List.replicate xs.length () := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [terminateControl, ih, List.replicate_succ]
    rw [aux, aux, h]


/-- Distinct request occurrences can name the same source endpoint. -/
theorem alias_dual_is_not_unique :
    ¬ ([⟨Direction.adc, 0, 0, 0, 128⟩, ⟨Direction.adc, 0, 0, 1, 128⟩,
        ⟨Direction.adc, 0, 1, 1, 128⟩].map endpointKey).Nodup := by decide

theorem mixed_realtime_is_well_formed :
    WellFormedPlan
      ⟨[⟨1, ⟨.adc, 0, 0, 0, 128⟩⟩], [⟨0, 3, 4, 2⟩],
       [⟨2, ⟨.dac, 0, 0, 0, 128⟩⟩]⟩ := by
  unfold WellFormedPlan
  decide

theorem productive_adc_is_well_formed (samples : Int) :
    WellFormedPlan (oneAdcExpected samples) := by
  simp [WellFormedPlan, oneAdcExpected, endpointKey]

theorem productive_dac_is_well_formed (samples : Int) :
    WellFormedPlan (oneDacExpected samples) := by
  simp [WellFormedPlan, oneDacExpected, endpointKey]

theorem event_identity_distinguishes_clocks {α : Type} (input : Nat → Nat → α)
    (d : Direction) (source t u : Nat) (h : t ≠ u) :
    evalData input t (dataPath d source) ≠ evalData input u (dataPath d source) := by
  intro heq
  have hc := congrArg Observation.clock heq
  exact h (by simpa [data_path_exact] using hc)

theorem event_identity_distinguishes_sources {α : Type} (input : Nat → Nat → α)
    (d e : Direction) (i j clock : Nat) (h : i ≠ j) :
    evalData input clock (dataPath d i) ≠ evalData input clock (dataPath e j) := by
  intro heq
  have hi := congrArg Observation.source heq
  exact h (by simpa [data_path_exact] using hi)


/-- Exact data-path bridge from generated requests to the expression interpreter. -/
def planPaths (plan : Plan) : List (Direction × Nat) :=
  (plan.adc ++ plan.dac).map fun port => (port.stream.direction, port.number)

structure PlanObservation (α : Type) where
  data : List (Observation α)
  statuses : List (Nat × List Bool)
  deriving DecidableEq

def statusBits (width : Nat) : List Bool :=
  (List.replicate width (StatusExpr.boolGateway .ground)).map evalStatus

theorem status_bits_contract (width : Nat) : statusBits width = List.replicate width false := by
  induction width with
  | zero => rfl
  | succ width ih =>
    change false :: statusBits width = false :: List.replicate width false
    rw [ih]

def simulatePlan {α : Type} (input : Nat → Nat → α)
    (_controls : Nat → Nat → List Bool) (clock : Nat) (plan : Plan) : PlanObservation α :=
  ⟨simulate input clock (planPaths plan),
   plan.rts.map fun r => (r.port, statusBits r.statusWidth)⟩

/-- Public plan observations describe values, source event IDs, time and every RTS bit. -/
def PlanSimulationContract {α : Type} (input : Nat → Nat → α) (clock : Nat)
    (plan : Plan) (out : PlanObservation α) : Prop :=
  out.data = (plan.adc ++ plan.dac).map
      (fun port => ⟨port.number, clock, input port.number clock⟩) ∧
  out.statuses = plan.rts.map (fun r => (r.port, List.replicate r.statusWidth false))

theorem plan_simulation_contract {α : Type} (input : Nat → Nat → α)
    (controls : Nat → Nat → List Bool) (clock : Nat) (plan : Plan) :
    PlanSimulationContract input clock plan (simulatePlan input controls clock plan) := by
  simp [PlanSimulationContract, simulatePlan, planPaths, simulation_contract,
    List.map_map, Function.comp_def, status_bits_contract]

theorem plan_controls_noninterference {α : Type} (input : Nat → Nat → α)
    (first second : Nat → Nat → List Bool) (clock : Nat) (plan : Plan) :
    simulatePlan input first clock plan = simulatePlan input second clock plan := by rfl

theorem plan_trace_contract {α : Type} (input : Nat → Nat → α)
    (controls : Nat → Nat → List Bool) (plan : Plan) (n : Nat) :
    ∀ clock ∈ List.range n,
      PlanSimulationContract input clock plan (simulatePlan input controls clock plan) := by
  intro clock _
  exact plan_simulation_contract input controls clock plan

/-- Unconditional composite theorem: every generated outcome satisfies the wire contract. -/
theorem mask_simulation_contract {α : Type} (request : Request) (input : Nat → Nat → α)
    (controls : Nat → Nat → List Bool) :
    MaskContract request (runMask request) ∧
    ∀ plan, runMask request = .generated plan → ∀ clock,
      PlanSimulationContract input clock plan (simulatePlan input controls clock plan) := by
  refine ⟨mask_contract request, ?_⟩
  intro plan _ clock
  exact plan_simulation_contract input controls clock plan

theorem no_duplicate_events {α : Type} (input : Nat → Nat → α) (clock : Nat)
    (paths : List (Direction × Nat)) (h : (paths.map Prod.snd).Nodup) :
    ((simulate input clock paths).map Observation.source).Nodup := by
  rw [source_order_preserved]
  exact h

/-- Typed input words carry their actual width; width validity is separate from naming. -/
structure TypedWord where
  width : Nat
  bits : BitVec width

def InputCompatible (plan : Plan) (input : Nat → Nat → TypedWord) : Prop :=
  ∀ port ∈ plan.adc, ∀ clock,
    Int.ofNat (input port.number clock).width = port.stream.width ∧
      0 < (input port.number clock).width

theorem typed_plan_word_contract (plan : Plan) (input : Nat → Nat → TypedWord)
    (compatible : InputCompatible plan input) (port : NumberedPort)
    (member : port ∈ plan.adc) (clock : Nat) :
    let observed := evalData input clock (dataPath port.stream.direction port.number)
    Int.ofNat observed.value.width = port.stream.width ∧
      0 < observed.value.width ∧
      observed.value.bits.toNat = (input port.number clock).bits.toNat := by
  dsimp only
  rw [data_path_exact]
  exact ⟨(compatible port member clock).1, (compatible port member clock).2, rfl⟩

theorem invalid_width_has_no_typed_domain (width : Int) (h : width ≤ 0) :
    ¬ ∃ w : Nat, 0 < w ∧ Int.ofNat w = width := by
  intro ⟨w, hp, he⟩
  change (w : Int) = width at he
  omega

theorem compatible_productive_witness (samples : Nat) (positive : 0 < samples) :
    ∃ input : Nat → Nat → TypedWord, InputCompatible (oneAdcExpected (Int.ofNat samples)) input := by
  refine ⟨fun _ _ => ⟨16 * samples, 0⟩, ?_⟩
  intro port member clock
  simp only [oneAdcExpected, List.mem_cons, List.not_mem_nil, or_false] at member
  subst port
  constructor
  · simp
  · change 0 < 16 * samples
    omega

theorem alias_dual_names_are_not_unique :
    ¬ ([⟨Direction.adc, 0, 0, 0, 128⟩, ⟨Direction.adc, 0, 0, 1, 128⟩,
        ⟨Direction.adc, 0, 1, 1, 128⟩].map streamName).Nodup := by decide

/-- Named top-level bus ports, distinct from their per-field gateway names. -/
def rtsPortNames (tile : Nat) : String × String :=
  ("adc" ++ toString tile ++ "_rts_in", "adc" ++ toString tile ++ "_rts_out")

theorem rts_port_names_and_position (p : Platform) (c : Config) (adcs : List Stream)
    (r : RtsBundle) (h : r ∈ (connectPlan p c adcs).rts) :
    (rtsPortNames r.tile).1 = "adc" ++ toString r.tile ++ "_rts_in" ∧
    (rtsPortNames r.tile).2 = "adc" ++ toString r.tile ++ "_rts_out" ∧
    1 + adcs.length + (dacStreams p c).length ≤ r.port := by
  exact ⟨rfl, rfl, rts_after_all_data p c adcs r h⟩

theorem tile0_rts_port_names : rtsPortNames 0 = ("adc0_rts_in", "adc0_rts_out") := by decide

end Casper.Blocks.Rfdc
