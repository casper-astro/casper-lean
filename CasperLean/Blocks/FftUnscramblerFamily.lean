import CasperLean.Core.Ports
import CasperLean.Blocks.FftUnscramblerConfig
import CasperLean.Blocks.FftUnscramblerStructure
import CasperLean.Blocks.FftUnscramblerContract
import CasperLean.Blocks.FftUnscramblerService
import CasperLean.Blocks.ReorderFamilyOrder
import CasperLean.Blocks.ReorderFamilyFeedback
import CasperLean.Blocks.ReorderFamilyShape

/-!
Total resolved parent API. Callback no-ops retain their reason rather than
pretending that the initializer returns a freshly empty circuit. Known child
obstructions retain the complete source-resolution outcome. Executable traces
are produced only for ready children, and the principal refinement discharges
the two internal child semantics without a child-correctness hypothesis.

At `xzackli/mlib_devel@6989d899`, this family composes with resealed `reorder`
(`CASPER-061` map write forwarding, `CASPER-062` signed two's-complement
`initial_map`, `CASPER-343` latency/delay ceiling guards, `CASPER-361`
deduplicated `current_map` port implementations) and resealed
`square_transposer` (`CASPER-335` collision-free `Mux%d_%d` names).
-/

namespace Casper.FftUnscrambler

def circuitConfig (p : Parameters) (synchronousEnable : Bool)
    (child : Casper.ReorderFamily.Resolved) : CircuitConfig :=
  { logLanes := p.logLanes.toNat, streams := p.streams.toNat,
    wordWidth := 2 * (componentWidth p).toNat, async := p.async,
    synchronousEnable := synchronousEnable, reorder := child }

def resolveCircuit (ctx : Context) (p : Parameters) (synchronousEnable : Bool) :
    Except CallbackResult CircuitConfig :=
  match callback ctx p with
  | .redraw (.children _ (.ready child)) => .ok (circuitConfig p synchronousEnable child)
  | reason => .error reason

def runFamily (ctx : Context) (p : Parameters) (synchronousEnable : Bool)
    (input : Input) (vendorInitial : Nat → Casper.ReorderFamily.LaneData) (time : Nat) :
    Except CallbackResult Output :=
  match resolveCircuit ctx p synchronousEnable with
  | .error reason => .error reason
  | .ok c => .ok (runAt c input vendorInitial time)

/-- Every ready source configuration is connected to the independently stated
clock/wire history contract, at every physical clock and arbitrary input history. -/
theorem resolved_family_contract (ctx : Context) (p : Parameters) (synchronousEnable : Bool)
    (input : Input) (vendorInitial : Nat → Casper.ReorderFamily.LaneData)
    (c : CircuitConfig) (ready : resolveCircuit ctx p synchronousEnable = .ok c) :
    (∀ time, runFamily ctx p synchronousEnable input vendorInitial time =
      .ok (runAt c input vendorInitial time)) ∧
    TraceContract c input vendorInitial (transposerAt c input)
      (Casper.ReorderFamily.executionWires c.reorder (reorderInput c input) vendorInitial)
      (runAt c input vendorInitial) := by
  constructor
  · intro time
    simp [runFamily, ready]
  · exact circuit_refines_source c input vendorInitial

/-- Every unsuccessful/no-op callback result remains visible for all clocks. -/
theorem inactive_family_contract (ctx : Context) (p : Parameters) (synchronousEnable : Bool)
    (input : Input) (vendorInitial : Nat → Casper.ReorderFamily.LaneData)
    (reason : CallbackResult)
    (inactive : resolveCircuit ctx p synchronousEnable = .error reason) (time : Nat) :
    runFamily ctx p synchronousEnable input vendorInitial time = .error reason := by
  simp [runFamily, inactive]

theorem family_execution_partition (ctx : Context) (p : Parameters) (synchronousEnable : Bool) :
    (∃ reason, resolveCircuit ctx p synchronousEnable = .error reason) ∨
    (∃ c, resolveCircuit ctx p synchronousEnable = .ok c) := by
  cases h : resolveCircuit ctx p synchronousEnable with
  | error reason => exact Or.inl ⟨reason, rfl⟩
  | ok c => exact Or.inr ⟨c, rfl⟩

theorem zero_never_executes (p : Parameters) (synchronousEnable : Bool) :
    resolveCircuit { suppliedFFTSize := some 0 } p synchronousEnable = .error .zeroNoop := by
  simp [resolveCircuit, callback]

theorem source_parent_guard_before_execution (p : Parameters) (synchronousEnable : Bool)
    (h : ¬ ParentValid p) :
    resolveCircuit {} p synchronousEnable = .error .parentError := by
  simp [resolveCircuit, callback, h]

/-- Reorder parameter translation retains every behavior-changing parent field. -/
theorem child_arguments (p : Parameters) :
    (reorderParameters p).map = sourceMap p ∧
    (reorderParameters p).nBits = componentWidth p * p.streams * 2 ∧
    (reorderParameters p).nInputs = (2 ^ p.logLanes.toNat : Nat) ∧
    (reorderParameters p).bramLatency = p.bramLatency ∧
    (reorderParameters p).mapLatency = mapLatency p ∧
    (reorderParameters p).fanoutLatency = fanoutLatency p ∧
    (reorderParameters p).bramMap = bramMap p ∧
    (reorderParameters p).doubleBuffer = 0 ∧
    (reorderParameters p).softwareControlled = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A successful child resolution retains the exact parent-supplied raw fields. -/
theorem child_ready_raw (raw : Casper.ReorderFamily.RawConfig)
    (child : Casper.ReorderFamily.Resolved)
    (ready : Casper.ReorderFamily.resolve raw = .ready child) : child.raw = raw := by
  unfold Casper.ReorderFamily.resolve at ready
  cases planned : Casper.ReorderFamily.planRaw raw with
  | empty => simp only [planned] at ready; cases ready
  | sourceError error => simp only [planned] at ready; cases ready
  | emitted childPlan =>
    simp only [planned] at ready
    have childEq := (Casper.ReorderFamily.resolvePlan_emission childPlan child ready).1
    obtain ⟨_, _, _, _, _, _, _, hchoose⟩ := Casper.ReorderFamily.planRaw_emitted raw childPlan planned
    obtain ⟨order, _, hafter, _⟩ := Casper.ReorderFamily.chooseOrder_plan raw childPlan hchoose
    have planEq := (Casper.ReorderFamily.afterOrder_plan raw order childPlan hafter).1
    rw [childEq, planEq]
    rfl

theorem child_ready_single_buffer (raw : Casper.ReorderFamily.RawConfig)
    (child : Casper.ReorderFamily.Resolved)
    (ready : Casper.ReorderFamily.resolve raw = .ready child)
    (single : raw.doubleBuffer = 0) (fixedMap : raw.softwareControlled = false) :
    child.mode ≠ .doubleBuffer := by
  have wf := (Casper.ReorderFamily.resolve_wellFormed raw child ready).1
  rcases wf with ⟨_, _, _, _, _, _, modeEq, _⟩
  rw [child_ready_raw raw child ready] at modeEq
  have effective : Casper.ReorderFamily.effectiveDoubleBuffer raw = 0 := by
    simp [Casper.ReorderFamily.effectiveDoubleBuffer, single, fixedMap]
  intro double
  have hmode : Casper.ReorderFamily.modeOf 0 child.order = .doubleBuffer := by
    simpa [effective] using modeEq.symm.trans double
  unfold Casper.ReorderFamily.modeOf at hmode
  split at hmode
  · cases hmode
  · simp only [beq_self_eq_true, ite_true] at hmode
    split at hmode <;> cases hmode

theorem callback_redraw_source (ctx : Context) (p : Parameters) (result : Plan)
    (source : callback ctx p = .redraw result) : plan p = result := by
  unfold callback at source
  split at source
  · cases source
  · split at source
    · cases source
    · split at source
      · cases source
      · split at source
        · cases source
        · split at source
          · cases source
          · split at source
            · cases source
            · split at source
              · cases source
              · exact CallbackResult.redraw.inj source

theorem plan_children_source (p q : Parameters) (child : Casper.ReorderFamily.Resolution)
    (source : plan p = .children q child) :
    q = p ∧ GuardPassed p ∧ PositiveGeometry p ∧
      Casper.ReorderFamily.resolve (reorderParameters p) = child := by
  unfold plan at source
  split at source
  · cases source
  · rename_i hv
    have hv' : ParentValid p := Decidable.of_not_not hv
    split at source
    · cases source
    · rename_i hw
      have fields := Plan.children.inj source
      rcases hv' with ⟨hF, hm, hs, h2m, hlt, hcf⟩
      exact ⟨fields.1.symm, ⟨hF, hm, hs, h2m, hlt, hcf⟩,
        ⟨hm, hs, by omega, h2m⟩, fields.2⟩

/-- Successful parent resolution supplies its guard, positive geometry, exact
child resolution, and circuit dimensions; none is a caller precondition. -/
theorem resolveCircuit_source (ctx : Context) (p : Parameters) (synchronousEnable : Bool)
    (c : CircuitConfig) (ready : resolveCircuit ctx p synchronousEnable = .ok c) :
    GuardPassed p ∧ PositiveGeometry p ∧
      Casper.ReorderFamily.resolve (reorderParameters p) = .ready c.reorder ∧
      c = circuitConfig p synchronousEnable c.reorder := by
  unfold resolveCircuit at ready
  cases observed : callback ctx p with
  | libraryNoop => simp only [observed] at ready; cases ready
  | zeroNoop => simp only [observed] at ready; cases ready
  | obsoleteBlockError => simp only [observed] at ready; cases ready
  | maskError => simp only [observed] at ready; cases ready
  | parentError => simp only [observed] at ready; cases ready
  | cacheError => simp only [observed] at ready; cases ready
  | cacheNoop => simp only [observed] at ready; cases ready
  | redraw result =>
    simp only [observed] at ready
    cases result with
    | parentError => cases ready
    | boundary reason => cases ready
    | children q childResult =>
      cases childResult with
      | empty => cases ready
      | sourceError error => cases ready
      | boundary reason childPlan => cases ready
      | ready child =>
        have fields := plan_children_source p q (.ready child)
          (callback_redraw_source ctx p _ observed)
        have configEq : circuitConfig p synchronousEnable child = c := Except.ok.inj ready
        subst c
        exact ⟨fields.2.1, fields.2.2.1, fields.2.2.2, rfl⟩

theorem circuitConfig_compatible (p : Parameters) (synchronousEnable : Bool)
    (child : Casper.ReorderFamily.Resolved) (geometry : PositiveGeometry p)
    (ready : Casper.ReorderFamily.resolve (reorderParameters p) = .ready child) :
    ConfigCompatible (circuitConfig p synchronousEnable child) := by
  have wf := (Casper.ReorderFamily.resolve_wellFormed (reorderParameters p) child ready).1
  rcases wf with ⟨_, _, _, _, _, _, _, _, lanes, _⟩
  have rawEq := child_ready_raw (reorderParameters p) child ready
  rw [rawEq] at lanes
  constructor
  · change child.lanes = 2 ^ p.logLanes.toNat
    change child.lanes = 2 ^ p.logLanes.toNat at lanes
    exact lanes
  · change child.raw.nBits.toNat = (2 * (componentWidth p).toNat) * p.streams.toNat
    rw [rawEq]
    change (componentWidth p * p.streams * 2).toNat =
      (2 * (componentWidth p).toNat) * p.streams.toNat
    rcases geometry with ⟨_, streamPositive, widthPositive, _⟩
    have widthCast : Int.ofNat (componentWidth p).toNat = componentWidth p :=
      Int.toNat_of_nonneg (by omega)
    have streamCast : Int.ofNat p.streams.toNat = p.streams :=
      Int.toNat_of_nonneg (by omega)
    have product : (componentWidth p * p.streams * 2).toNat =
        (componentWidth p).toNat * p.streams.toNat * 2 := by
      rw [← widthCast, ← streamCast]
      rfl
    rw [product]
    simp [Nat.mul_comm, Nat.mul_left_comm]

/-- Parent readiness discharges all wiring compatibility and child-mode facts. -/
theorem resolved_family_source (ctx : Context) (p : Parameters) (synchronousEnable : Bool)
    (c : CircuitConfig) (ready : resolveCircuit ctx p synchronousEnable = .ok c) :
    c.reorder.raw = reorderParameters p ∧ ConfigCompatible c ∧
      c.reorder.mode ≠ .doubleBuffer ∧
      Casper.ReorderFamily.resolve (reorderParameters p) = .ready c.reorder := by
  obtain ⟨_, geometry, childReady, configEq⟩ := resolveCircuit_source ctx p synchronousEnable c ready
  refine ⟨child_ready_raw _ _ childReady, ?_,
    child_ready_single_buffer _ _ childReady rfl rfl, childReady⟩
  have compatible := circuitConfig_compatible p synchronousEnable c.reorder geometry childReady
  rw [← configEq] at compatible
  exact compatible

/-! The scalar normal form retains every integral complex-word width, including
the odd widths produced by positive half-integral component-width expressions. -/

def scalarCircuitConfig (p : ScalarParameters) (synchronousEnable : Bool)
    (child : Casper.ReorderFamily.Resolved) : CircuitConfig :=
  { logLanes := p.logLanes.toNat, streams := p.streams.toNat,
    wordWidth := p.wordWidth.toNat, async := p.async,
    synchronousEnable := synchronousEnable, reorder := child }

inductive ScalarCallbackResult where
  | libraryNoop
  | zeroNoop
  | obsoleteBlockError
  | maskError
  | parentError
  | cacheError
  | cacheNoop
  | redraw (result : ScalarPlan)
  deriving DecidableEq, Repr

def scalarCallback (ctx : Context) (p : ScalarParameters) : ScalarCallbackResult :=
  if ctx.inLibrary then .libraryNoop
  else if ctx.suppliedFFTSize = some 0 then .zeroNoop
  else if !ctx.hasStreamsField then .obsoleteBlockError
  else if !ctx.maskMatches then .maskError
  else if ¬ ScalarParentValid p then .parentError
  else if ctx.sameStateError then .cacheError
  else if ctx.cacheHit then .cacheNoop
  else .redraw (scalarPlan p)

def resolveScalarCircuit (ctx : Context) (p : ScalarParameters) (synchronousEnable : Bool) :
    Except ScalarCallbackResult CircuitConfig :=
  match scalarCallback ctx p with
  | .redraw (.children (.ready child)) => .ok (scalarCircuitConfig p synchronousEnable child)
  | reason => .error reason

def runScalarFamily (ctx : Context) (p : ScalarParameters) (synchronousEnable : Bool)
    (input : Input) (vendorInitial : Nat → Casper.ReorderFamily.LaneData) (time : Nat) :
    Except ScalarCallbackResult Output :=
  match resolveScalarCircuit ctx p synchronousEnable with
  | .error reason => .error reason
  | .ok c => .ok (runAt c input vendorInitial time)

def ScalarPositiveGeometry (p : ScalarParameters) : Prop :=
  0 < p.logLanes ∧ 0 < p.streams ∧ 0 < p.wordWidth ∧ 2 * p.logLanes ≤ p.fftSize

theorem scalar_callback_redraw_source (ctx : Context) (p : ScalarParameters) (result : ScalarPlan)
    (source : scalarCallback ctx p = .redraw result) : scalarPlan p = result := by
  unfold scalarCallback at source
  split at source
  · cases source
  · split at source
    · cases source
    · split at source
      · cases source
      · split at source
        · cases source
        · split at source
          · cases source
          · split at source
            · cases source
            · split at source
              · cases source
              · exact ScalarCallbackResult.redraw.inj source

theorem scalar_plan_children_source (p : ScalarParameters)
    (child : Casper.ReorderFamily.Resolution) (source : scalarPlan p = .children child) :
    ScalarParentValid p ∧ ScalarPositiveGeometry p ∧
      Casper.ReorderFamily.resolve (scalarReorderParameters p) = child := by
  unfold scalarPlan at source
  split at source
  · cases source
  · rename_i hv
    have hv' : ScalarParentValid p := Decidable.of_not_not hv
    split at source
    · cases source
    · rename_i hw
      rcases hv' with ⟨hF, hm, hs, h2m, hlt⟩
      exact ⟨⟨hF, hm, hs, h2m, hlt⟩, ⟨hm, hs, by omega, h2m⟩,
        ScalarPlan.children.inj source⟩

theorem resolveScalarCircuit_source (ctx : Context) (p : ScalarParameters)
    (synchronousEnable : Bool) (c : CircuitConfig)
    (ready : resolveScalarCircuit ctx p synchronousEnable = .ok c) :
    ScalarParentValid p ∧ ScalarPositiveGeometry p ∧
      Casper.ReorderFamily.resolve (scalarReorderParameters p) = .ready c.reorder ∧
      c = scalarCircuitConfig p synchronousEnable c.reorder := by
  unfold resolveScalarCircuit at ready
  cases observed : scalarCallback ctx p with
  | libraryNoop => simp only [observed] at ready; cases ready
  | zeroNoop => simp only [observed] at ready; cases ready
  | obsoleteBlockError => simp only [observed] at ready; cases ready
  | maskError => simp only [observed] at ready; cases ready
  | parentError => simp only [observed] at ready; cases ready
  | cacheError => simp only [observed] at ready; cases ready
  | cacheNoop => simp only [observed] at ready; cases ready
  | redraw result =>
    simp only [observed] at ready
    cases result with
    | parentError => cases ready
    | boundary reason => cases ready
    | children childResult =>
      cases childResult with
      | empty => cases ready
      | sourceError error => cases ready
      | boundary reason childPlan => cases ready
      | ready child =>
        have fields := scalar_plan_children_source p (.ready child)
          (scalar_callback_redraw_source ctx p _ observed)
        have configEq : scalarCircuitConfig p synchronousEnable child = c := Except.ok.inj ready
        subst c
        exact ⟨fields.1, fields.2.1, fields.2.2, rfl⟩

theorem scalarCircuitConfig_compatible (p : ScalarParameters) (synchronousEnable : Bool)
    (child : Casper.ReorderFamily.Resolved) (geometry : ScalarPositiveGeometry p)
    (ready : Casper.ReorderFamily.resolve (scalarReorderParameters p) = .ready child) :
    ConfigCompatible (scalarCircuitConfig p synchronousEnable child) := by
  have wf := (Casper.ReorderFamily.resolve_wellFormed (scalarReorderParameters p) child ready).1
  rcases wf with ⟨_, _, _, _, _, _, _, _, lanes, _⟩
  have rawEq := child_ready_raw (scalarReorderParameters p) child ready
  rw [rawEq] at lanes
  constructor
  · change child.lanes = 2 ^ p.logLanes.toNat
    change child.lanes = 2 ^ p.logLanes.toNat at lanes
    exact lanes
  · change child.raw.nBits.toNat = p.wordWidth.toNat * p.streams.toNat
    rw [rawEq]
    change (p.wordWidth * p.streams).toNat = p.wordWidth.toNat * p.streams.toNat
    rcases geometry with ⟨_, streamPositive, widthPositive, _⟩
    have widthCast : Int.ofNat p.wordWidth.toNat = p.wordWidth :=
      Int.toNat_of_nonneg (by omega)
    have streamCast : Int.ofNat p.streams.toNat = p.streams :=
      Int.toNat_of_nonneg (by omega)
    rw [← widthCast, ← streamCast]
    rfl

theorem resolved_scalar_family_source (ctx : Context) (p : ScalarParameters)
    (synchronousEnable : Bool) (c : CircuitConfig)
    (ready : resolveScalarCircuit ctx p synchronousEnable = .ok c) :
    c.reorder.raw = scalarReorderParameters p ∧ ConfigCompatible c ∧
      c.reorder.mode ≠ .doubleBuffer ∧
      Casper.ReorderFamily.resolve (scalarReorderParameters p) = .ready c.reorder := by
  obtain ⟨_, geometry, childReady, configEq⟩ := resolveScalarCircuit_source ctx p synchronousEnable c ready
  refine ⟨child_ready_raw _ _ childReady, ?_,
    child_ready_single_buffer _ _ childReady rfl rfl, childReady⟩
  have compatible := scalarCircuitConfig_compatible p synchronousEnable c.reorder geometry childReady
  rw [← configEq] at compatible
  exact compatible

theorem normalize_circuit_config (p : Parameters) (synchronousEnable : Bool)
    (child : Casper.ReorderFamily.Resolved) :
    scalarCircuitConfig (normalizeParameters p) synchronousEnable child =
      circuitConfig p synchronousEnable child := by
  have width : (2 * componentWidth p).toNat = 2 * (componentWidth p).toNat := by omega
  simp [scalarCircuitConfig, circuitConfig, normalizeParameters, width]

theorem resolved_scalar_family_contract (ctx : Context) (p : ScalarParameters)
    (synchronousEnable : Bool) (input : Input)
    (vendorInitial : Nat → Casper.ReorderFamily.LaneData) (c : CircuitConfig)
    (ready : resolveScalarCircuit ctx p synchronousEnable = .ok c) :
    (∀ time, runScalarFamily ctx p synchronousEnable input vendorInitial time =
      .ok (runAt c input vendorInitial time)) ∧
    TraceContract c input vendorInitial (transposerAt c input)
      (Casper.ReorderFamily.executionWires c.reorder (reorderInput c input) vendorInitial)
      (runAt c input vendorInitial) := by
  constructor
  · intro time
    simp [runScalarFamily, ready]
  · exact circuit_refines_source c input vendorInitial

theorem inactive_scalar_family_contract (ctx : Context) (p : ScalarParameters)
    (synchronousEnable : Bool) (input : Input)
    (vendorInitial : Nat → Casper.ReorderFamily.LaneData) (reason : ScalarCallbackResult)
    (inactive : resolveScalarCircuit ctx p synchronousEnable = .error reason) (time : Nat) :
    runScalarFamily ctx p synchronousEnable input vendorInitial time = .error reason := by
  simp [runScalarFamily, inactive]

theorem scalar_family_execution_partition (ctx : Context) (p : ScalarParameters)
    (synchronousEnable : Bool) :
    (∃ reason, resolveScalarCircuit ctx p synchronousEnable = .error reason) ∨
    (∃ c, resolveScalarCircuit ctx p synchronousEnable = .ok c) := by
  cases h : resolveScalarCircuit ctx p synchronousEnable with
  | error reason => exact Or.inl ⟨reason, rfl⟩
  | ok c => exact Or.inr ⟨c, rfl⟩

/-- Full-rate identity operation quantifies arbitrary data and reset histories. -/
def FullRateDelivery (c : CircuitConfig) : Prop :=
  ∀ (input : Input) (initial : Nat → Casper.ReorderFamily.LaneData),
    (∀ time, input.enable time = true) →
    (c.async = false → c.synchronousEnable = true) →
    ∀ (event stream : Nat) (lane : Fin (laneCount c)), stream < c.streams →
      ∃ time outputLane, outputLane < laneCount c ∧
        originalEvent c input initial time stream outputLane = some ⟨event, stream, lane.val⟩ ∧
        publicLane c input initial time stream outputLane =
          (⟨input.data event stream lane.val % radix (complexWidth c), complexWidth c, false, 0⟩ :
            Casper.ReorderFamily.Word) ∧ (reorderAt c input initial time).valid = true

/-- An input-side constant reset/service experiment gives exact event identities
and payloads on every lane after finite startup in both nonidentity drawings. -/
def ResetServiceProduction (c : CircuitConfig) : Prop :=
  ∀ (data : Nat → Nat → Nat → Nat) (initial : Nat → Casper.ReorderFamily.LaneData),
    (c.async = false → c.synchronousEnable = true) →
    ∃ cutoff, ∀ time, cutoff ≤ time → ∀ stream, stream < c.streams →
      ∀ lane : Fin (laneCount c),
      let sourceClock := time - c.reorder.readLatency - 1 -
        Casper.ReorderFamily.dataWriteDelay c.reorder - resetLaneDelay c lane.val
      let sourceLane := Casper.Blocks.SquareTransposer.negResidue (laneCount c) lane.val
      originalEvent c (constantService data) initial time stream lane.val =
        some ⟨sourceClock, stream, sourceLane⟩ ∧
      publicLane c (constantService data) initial time stream lane.val =
        (⟨data sourceClock stream sourceLane % radix (complexWidth c),
          complexWidth c, false, 0⟩ : Casper.ReorderFamily.Word) ∧
      (reorderAt c (constantService data) initial time).valid = true

def UsefulModeContract (c : CircuitConfig) : Prop :=
  (c.reorder.mode = .identity ∧ FullRateDelivery c) ∨
    ((c.reorder.mode = .inplaceTwo ∨ c.reorder.mode = .inplaceGeneral) ∧
      ResetServiceProduction c)

theorem child_ready_useful_modes (c : CircuitConfig) (raw : Casper.ReorderFamily.RawConfig)
    (ready : Casper.ReorderFamily.resolve raw = .ready c.reorder)
    (compatible : ConfigCompatible c) (single : c.reorder.mode ≠ .doubleBuffer) :
    UsefulModeContract c := by
  by_cases identity : c.reorder.mode = .identity
  · apply Or.inl
    refine ⟨identity, ?_⟩
    intro input initial enabled constant event stream lane streamBound
    exact identity_full_rate_every_input c raw input initial compatible ready identity
      enabled constant event stream lane streamBound
  · apply Or.inr
    have modes : c.reorder.mode = .inplaceTwo ∨ c.reorder.mode = .inplaceGeneral := by
      rcases Casper.ReorderFamily.mode_partition c.reorder.mode with h | h | h | h
      · exact False.elim (identity h)
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (single h)
    refine ⟨modes, ?_⟩
    intro data initial constant
    have wf := (Casper.ReorderFamily.resolve_wellFormed raw c.reorder ready).1
    rcases wf with ⟨_, hpow, _, _, _, _, _, _, _, _, _, hbits, _⟩
    have size : 2 ≤ Casper.ReorderFamily.frameLength c.reorder := by
      rw [← hpow]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ c.reorder.mapBits from hbits.resolve_left identity)
    exact nonidentity_constant_service_productive c data initial compatible size identity single constant

/-- Every ready integer instance has an exact source contract and a productive
service result for its actual mode. All configuration premises are discharged. -/
theorem resolved_family_complete (ctx : Context) (p : Parameters) (synchronousEnable : Bool)
    (input : Input) (vendorInitial : Nat → Casper.ReorderFamily.LaneData)
    (c : CircuitConfig) (ready : resolveCircuit ctx p synchronousEnable = .ok c) :
    c.reorder.raw = reorderParameters p ∧ ConfigCompatible c ∧
      UsefulModeContract c ∧
      TraceContract c input vendorInitial (transposerAt c input)
        (Casper.ReorderFamily.executionWires c.reorder (reorderInput c input) vendorInitial)
        (runAt c input vendorInitial) := by
  obtain ⟨rawEq, compatible, single, childReady⟩ := resolved_family_source ctx p synchronousEnable c ready
  exact ⟨rawEq, compatible, child_ready_useful_modes c _ childReady compatible single,
    circuit_refines_source c input vendorInitial⟩

/-- The scalar normal form has the same all-history and mode-specific results,
without excluding odd word widths or either evaluated map-storage decision. -/
theorem resolved_scalar_family_complete (ctx : Context) (p : ScalarParameters)
    (synchronousEnable : Bool) (input : Input)
    (vendorInitial : Nat → Casper.ReorderFamily.LaneData) (c : CircuitConfig)
    (ready : resolveScalarCircuit ctx p synchronousEnable = .ok c) :
    c.reorder.raw = scalarReorderParameters p ∧ ConfigCompatible c ∧
      UsefulModeContract c ∧
      TraceContract c input vendorInitial (transposerAt c input)
        (Casper.ReorderFamily.executionWires c.reorder (reorderInput c input) vendorInitial)
        (runAt c input vendorInitial) := by
  obtain ⟨rawEq, compatible, single, childReady⟩ :=
    resolved_scalar_family_source ctx p synchronousEnable c ready
  exact ⟨rawEq, compatible, child_ready_useful_modes c _ childReady compatible single,
    circuit_refines_source c input vendorInitial⟩

/-! ## Inherited resealed `reorder` positive contracts (`CASPER-061`, `CASPER-062`, `CASPER-343`, `CASPER-361`) -/

/-- CASPER-061 positive contract: for every ready `fft_unscrambler` circuit and every
input/stall history, `reorder`'s `forward_map_writes` cascade delivers the exact
latest write to `current_map` without read-before-write hazards. -/
theorem resolved_family_map_forwarding_exact (ctx : Context) (p : Parameters)
    (synchronousEnable : Bool) (input : Input)
    (vendorInitial : Nat → Casper.ReorderFamily.LaneData)
    (c : CircuitConfig) (_ready : resolveCircuit ctx p synchronousEnable = .ok c)
    (time : Nat) (ht : c.reorder.mapLatency ≤ time) :
    Casper.ReorderFamily.sourceForwardedMap c.reorder
        (Casper.ReorderFamily.executionWires c.reorder (reorderInput c input) vendorInitial) time =
      (Casper.ReorderFamily.historyCell (Casper.ReorderFamily.initialMapMemory c.reorder)
        (fun k => (Casper.ReorderFamily.actualSample c.reorder (reorderInput c input) vendorInitial k).mapWrite)
        (time + 1)
        (Casper.ReorderFamily.clockDelay 0 (c.reorder.mapLatency + 1)
          (Casper.ReorderFamily.executionWires c.reorder (reorderInput c input) vendorInitial).low time %
          Casper.ReorderFamily.frameLength c.reorder)).value :=
  Casper.ReorderFamily.sourceForwardedMap_eq_latest c.reorder (reorderInput c input) vendorInitial time ht

/-- CASPER-062 positive contract: for every ready nonidentity `fft_unscrambler` circuit,
`reorder`'s signed two's-complement `initial_map` packs the exact identity permutation
`address` for every `0 <= address < frameLength`, retiring signed saturation. -/
theorem resolved_family_signed_initial_map (ctx : Context) (p : Parameters)
    (synchronousEnable : Bool) (c : CircuitConfig)
    (ready : resolveCircuit ctx p synchronousEnable = .ok c)
    (hnonid : c.reorder.mode ≠ .identity)
    (address : Nat) (hlt : address < Casper.ReorderFamily.frameLength c.reorder) :
    (Casper.ReorderFamily.initialMapMemory c.reorder address).value = address := by
  obtain ⟨_, _, _, childReady⟩ := resolved_family_source ctx p synchronousEnable c ready
  have wf := (Casper.ReorderFamily.resolve_wellFormed (reorderParameters p) c.reorder childReady).1
  rcases wf with ⟨_, hpow, _, _, _, _, _, _, _, _, _, hbits, _⟩
  have hpos : 0 < c.reorder.mapBits := by
    rcases hbits with hid | hpos
    · exact False.elim (hnonid hid)
    · exact hpos
  exact Casper.ReorderFamily.initial_map_identity c.reorder hpos hpow address hlt

/-- CASPER-343 positive contract: parent passes exact `bram_latency`, `map_latency`,
and `fanout_latency` to `reorder`, which rejects negative or overflowing (`> int32 max`)
latencies via `ReorderFamily.resolve`. -/
theorem resolved_family_latency_guards :
    plan { fftSize := 6, logLanes := 2, bramLatency := -1 } =
      .children { fftSize := 6, logLanes := 2, bramLatency := -1 }
        (.sourceError .badBramLatency) ∧
    plan { fftSize := 6, logLanes := 2, bramLatency := 2147483648 } =
      .children { fftSize := 6, logLanes := 2, bramLatency := 2147483648 }
        (.sourceError .badBramLatency) := by
  decide +kernel

/-- CASPER-361 positive contract: `reorder`'s `current_map` RAM configures
`addra_implementation` once (`"core"`) and `addrb_implementation` once (`"behavioral"`). -/
theorem resolved_family_current_map_implementations (c : CircuitConfig) :
    (Casper.ReorderFamily.currentMapParams c.reorder).filter (fun kv => kv.1 == "addra_implementation") =
      [("addra_implementation", "core")] ∧
    (Casper.ReorderFamily.currentMapParams c.reorder).filter (fun kv => kv.1 == "addrb_implementation") =
      [("addrb_implementation", "behavioral")] :=
  let h := Casper.ReorderFamily.current_map_port_implementations_exact c.reorder
  ⟨h.1, h.2.1⟩

/-! ## Ready-circuit reachability -/

def readyChild (p : Parameters) (order : Nat) : Casper.ReorderFamily.Resolved :=
  Casper.ReorderFamily.resolveEmission
    (Casper.ReorderFamily.makeRawPlan (reorderParameters p) order)

theorem ready_of_plans (p : Parameters) (child : Casper.ReorderFamily.Resolved)
    (synchronousEnable : Bool)
    (hvalid : ParentValid p) (hscalarValid : ScalarParentValid (normalizeParameters p))
    (planned : plan p = .children p (.ready child))
    (scalarPlanned : scalarPlan (normalizeParameters p) = .children (.ready child)) :
    resolveCircuit {} p synchronousEnable = .ok (circuitConfig p synchronousEnable child) ∧
    resolveScalarCircuit {} (normalizeParameters p) synchronousEnable =
      .ok (scalarCircuitConfig (normalizeParameters p) synchronousEnable child) := by
  constructor
  · simp [resolveCircuit, callback, hvalid, planned]
  · simp [resolveScalarCircuit, scalarCallback, hscalarValid, scalarPlanned]

theorem mode_ready_reachable (p : Parameters) (child : Casper.ReorderFamily.Resolved)
    (mode : Casper.ReorderFamily.Mode)
    (hvalid : ParentValid p) (hscalarValid : ScalarParentValid (normalizeParameters p))
    (planned : plan p = .children p (.ready child))
    (scalarPlanned : scalarPlan (normalizeParameters p) = .children (.ready child))
    (childMode : child.mode = mode) (synchronousEnable : Bool) :
    (∃ c, resolveCircuit {} p synchronousEnable = .ok c ∧
      c.reorder.mode = mode ∧ c.async = p.async ∧ c.synchronousEnable = synchronousEnable) ∧
    (∃ c, resolveScalarCircuit {} (normalizeParameters p) synchronousEnable = .ok c ∧
      c.reorder.mode = mode ∧ c.async = p.async ∧ c.synchronousEnable = synchronousEnable) := by
  obtain ⟨ready, scalarReady⟩ :=
    ready_of_plans p child synchronousEnable hvalid hscalarValid planned scalarPlanned
  exact ⟨⟨_, ready, childMode, rfl, rfl⟩, ⟨_, scalarReady, childMode, rfl, rfl⟩⟩

theorem identity_ready_plans (async : Bool) :
    ParentValid { fftSize := 6, logLanes := 3, async := async } ∧
    ScalarParentValid (normalizeParameters { fftSize := 6, logLanes := 3, async := async }) ∧
    plan { fftSize := 6, logLanes := 3, async := async } =
      .children { fftSize := 6, logLanes := 3, async := async }
        (.ready (readyChild { fftSize := 6, logLanes := 3 } 1)) ∧
    scalarPlan (normalizeParameters { fftSize := 6, logLanes := 3, async := async }) =
      .children (.ready (readyChild { fftSize := 6, logLanes := 3 } 1)) ∧
    (readyChild { fftSize := 6, logLanes := 3 } 1).mode = .identity := by
  cases async <;> decide +kernel

/-- F = 6, m = 3 (F = 2m) resolves to a ready identity-mode circuit, integer and scalar. -/
theorem identity_mode_ready_reachable (async synchronousEnable : Bool) :
    (∃ c, resolveCircuit {} { fftSize := 6, logLanes := 3, async := async } synchronousEnable = .ok c ∧
      c.reorder.mode = .identity ∧ c.async = async ∧ c.synchronousEnable = synchronousEnable) ∧
    (∃ c, resolveScalarCircuit {} (normalizeParameters { fftSize := 6, logLanes := 3, async := async })
        synchronousEnable = .ok c ∧
      c.reorder.mode = .identity ∧ c.async = async ∧ c.synchronousEnable = synchronousEnable) := by
  obtain ⟨hv, hsv, planned, scalarPlanned, mode⟩ := identity_ready_plans async
  exact mode_ready_reachable _ _ _ hv hsv planned scalarPlanned mode synchronousEnable

theorem order_two_ready_plans (async : Bool) :
    ParentValid { fftSize := 6, logLanes := 2, async := async } ∧
    ScalarParentValid (normalizeParameters { fftSize := 6, logLanes := 2, async := async }) ∧
    plan { fftSize := 6, logLanes := 2, async := async } =
      .children { fftSize := 6, logLanes := 2, async := async }
        (.ready (readyChild { fftSize := 6, logLanes := 2 } 2)) ∧
    scalarPlan (normalizeParameters { fftSize := 6, logLanes := 2, async := async }) =
      .children (.ready (readyChild { fftSize := 6, logLanes := 2 } 2)) ∧
    (readyChild { fftSize := 6, logLanes := 2 } 2).mode = .inplaceTwo := by
  cases async <;> decide +kernel

/-- F = 6, m = 2 (F = 3m) resolves to a ready order-two in-place circuit, integer and scalar. -/
theorem order_two_mode_ready_reachable (async synchronousEnable : Bool) :
    (∃ c, resolveCircuit {} { fftSize := 6, logLanes := 2, async := async } synchronousEnable = .ok c ∧
      c.reorder.mode = .inplaceTwo ∧ c.async = async ∧ c.synchronousEnable = synchronousEnable) ∧
    (∃ c, resolveScalarCircuit {} (normalizeParameters { fftSize := 6, logLanes := 2, async := async })
        synchronousEnable = .ok c ∧
      c.reorder.mode = .inplaceTwo ∧ c.async = async ∧ c.synchronousEnable = synchronousEnable) := by
  obtain ⟨hv, hsv, planned, scalarPlanned, mode⟩ := order_two_ready_plans async
  exact mode_ready_reachable _ _ _ hv hsv planned scalarPlanned mode synchronousEnable

theorem general_ready_plans (async : Bool) :
    ParentValid { fftSize := 4, logLanes := 1, async := async } ∧
    ScalarParentValid (normalizeParameters { fftSize := 4, logLanes := 1, async := async }) ∧
    plan { fftSize := 4, logLanes := 1, async := async } =
      .children { fftSize := 4, logLanes := 1, async := async }
        (.ready (readyChild { fftSize := 4, logLanes := 1 } 3)) ∧
    scalarPlan (normalizeParameters { fftSize := 4, logLanes := 1, async := async }) =
      .children (.ready (readyChild { fftSize := 4, logLanes := 1 } 3)) ∧
    (readyChild { fftSize := 4, logLanes := 1 } 3).mode = .inplaceGeneral := by
  cases async <;> decide +kernel

/-- F = 4, m = 1 (stride-two map of order three) resolves to a ready general in-place circuit. -/
theorem general_mode_ready_reachable (async synchronousEnable : Bool) :
    (∃ c, resolveCircuit {} { fftSize := 4, logLanes := 1, async := async } synchronousEnable = .ok c ∧
      c.reorder.mode = .inplaceGeneral ∧ c.async = async ∧ c.synchronousEnable = synchronousEnable) ∧
    (∃ c, resolveScalarCircuit {} (normalizeParameters { fftSize := 4, logLanes := 1, async := async })
        synchronousEnable = .ok c ∧
      c.reorder.mode = .inplaceGeneral ∧ c.async = async ∧ c.synchronousEnable = synchronousEnable) := by
  obtain ⟨hv, hsv, planned, scalarPlanned, mode⟩ := general_ready_plans async
  exact mode_ready_reachable _ _ _ hv hsv planned scalarPlanned mode synchronousEnable

/-! ## Permuting progress in the synchronous drawing -/

theorem resolved_synchronous_quiet_progress (ctx : Context) (p : Parameters) (c : CircuitConfig)
    (ready : resolveCircuit ctx p true = .ok c) (async : p.async = false) (input : Input)
    (quiet : ∀ time, input.sync time = false)
    (initial : Nat → Casper.ReorderFamily.LaneData) :
    (c.reorder.mode = .inplaceTwo → ∀ event, ∃ time,
      (reorderAt c input initial time).origin = some event ∧
      (reorderAt c input initial time).data =
        (List.range c.reorder.lanes).map
          (Casper.ReorderFamily.encodeLanes c.reorder (reorderInput c input event).data) ∧
      (reorderAt c input initial time).valid = true) ∧
    (c.reorder.mode = .inplaceGeneral → ∀ later,
      let time := Casper.ReorderFamily.frameLength c.reorder +
        Casper.ReorderFamily.outputDelay c.reorder + later
      ∃ event, (reorderInput c input event).en = true ∧
        (reorderAt c input initial time).origin = some event ∧
        (reorderAt c input initial time).data =
          (List.range c.reorder.lanes).map
            (Casper.ReorderFamily.encodeLanes c.reorder (reorderInput c input event).data) ∧
        (reorderAt c input initial time).valid = true) := by
  obtain ⟨_, _, childReady, configEq⟩ := resolveCircuit_source ctx p true c ready
  have cAsync : c.async = false := by
    have fieldEq := congrArg CircuitConfig.async configEq
    exact fieldEq.trans async
  have cSync : c.synchronousEnable = true := by
    have fieldEq := congrArg CircuitConfig.synchronousEnable configEq
    exact fieldEq
  exact ⟨fun mode event => synchronous_quiet_order_two_every_event c _ childReady mode cAsync cSync
      input quiet initial event,
    fun mode later => synchronous_quiet_general_production c _ childReady mode cAsync cSync
      input quiet initial later⟩

theorem resolved_scalar_synchronous_quiet_progress (ctx : Context) (p : ScalarParameters)
    (c : CircuitConfig) (ready : resolveScalarCircuit ctx p true = .ok c)
    (async : p.async = false) (input : Input)
    (quiet : ∀ time, input.sync time = false)
    (initial : Nat → Casper.ReorderFamily.LaneData) :
    (c.reorder.mode = .inplaceTwo → ∀ event, ∃ time,
      (reorderAt c input initial time).origin = some event ∧
      (reorderAt c input initial time).data =
        (List.range c.reorder.lanes).map
          (Casper.ReorderFamily.encodeLanes c.reorder (reorderInput c input event).data) ∧
      (reorderAt c input initial time).valid = true) ∧
    (c.reorder.mode = .inplaceGeneral → ∀ later,
      let time := Casper.ReorderFamily.frameLength c.reorder +
        Casper.ReorderFamily.outputDelay c.reorder + later
      ∃ event, (reorderInput c input event).en = true ∧
        (reorderAt c input initial time).origin = some event ∧
        (reorderAt c input initial time).data =
          (List.range c.reorder.lanes).map
            (Casper.ReorderFamily.encodeLanes c.reorder (reorderInput c input event).data) ∧
        (reorderAt c input initial time).valid = true) := by
  obtain ⟨_, _, childReady, configEq⟩ := resolveScalarCircuit_source ctx p true c ready
  have cAsync : c.async = false := by
    have fieldEq := congrArg CircuitConfig.async configEq
    exact fieldEq.trans async
  have cSync : c.synchronousEnable = true := by
    have fieldEq := congrArg CircuitConfig.synchronousEnable configEq
    exact fieldEq
  exact ⟨fun mode event => synchronous_quiet_order_two_every_event c _ childReady mode cAsync cSync
      input quiet initial event,
    fun mode later => synchronous_quiet_general_production c _ childReady mode cAsync cSync
      input quiet initial later⟩

end Casper.FftUnscrambler

namespace Casper.FftUnscrambler
namespace Simulink
open Casper.Simulink

variable (c : CircuitConfig) (initial : Nat → ReorderFamily.LaneData)

def inputs : Ports :=
  join (bus (Grid c.streams (laneCount c)) (packed (complexWidth c)))
    (bus (PLift (c.async = true)) flagTy)

def outputs := inputs

def encode (x : Casper.Simulink.Stream (inputs c)) : Input :=
  { data := fun t => gridAt ⟨fun i => (x t).data (.inl i), (x t).sync⟩
      (m := c.streams) (n := laneCount c) (w := complexWidth c)
    sync := pulses x
    enable := fun t => if h : c.async then (x t).data (.inr ⟨h⟩) != 0 else true }

def decode (y : Output) : PortFrame (outputs c) :=
  ⟨fun i => BitVec.ofNat _ (Sum.elim (fun j : Grid c.streams (laneCount c) =>
      (y.data[j.1.val * laneCount c + j.2.val]?.map ReorderFamily.Word.bits).getD 0)
    (fun _ => (y.valid.getD false).toNat) i), y.sync⟩

def block : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x => decode c ∘ runAt c (encode c x) initial⟩

theorem spec (ctx : Context) (p : Parameters) (en : Bool)
    (ready : resolveCircuit ctx p en = .ok c) (x : Casper.Simulink.Stream (inputs c)) :
    ∃ transposed reordered y, TraceContract c (encode c x) initial transposed reordered y ∧
      (block c initial).run x = decode c ∘ y :=
  ⟨_, _, _, (resolved_family_complete ctx p en (encode c x) initial c ready).2.2.2, rfl⟩

end Simulink
end Casper.FftUnscrambler
