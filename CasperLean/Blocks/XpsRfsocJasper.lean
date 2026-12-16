import CasperLean.Blocks.XpsRfsoc
import CasperLean.Core.Ports

/-!
Source-derived request semantics for `jasper_library/yellow_blocks/xsg.py`
at xzackli/mlib_devel `399af2dbf3766648359443b6389f79f72bb1368b`.

These are configuration and top-construction requests, not oscillating clocks.
The clock input is the result of an explicit float conversion. Other payloads
are arbitrary. The MATLAB expression evaluator and board child run externally.
The requests to `add_signal`, `assign_signal`, and `YellowBlock.make_block` are
the bridge endpoint. Actual Python dictionary/API execution is external.
-/

namespace Casper.Blocks.XpsRfsoc.Jasper

universe u

/-- A dictionary lookup model. Unknown exported values retain their identity in
`α`; textual fields (notably the replaced tag) use the left summand. Key order
is immaterial to xsg's copy-and-one-key-update operation. -/
abbrev Parameters (α : Type u) := String → Option (String ⊕ α)

structure Config (α : Type u) where
  clkRate : Float
  clkSrc : String
  platformName : String
  platformHandle : α
  parameters : Parameters α

structure InitState (α : Type u) where
  userClkRate : Option Float
  rfdcClkLabel : Option (String ⊕ α)
  requires : List String
  provides : List String

inductive InitOp (α : Type u) where
  | setRate (rate : Float)
  | setLabel (label : Option (String ⊕ α))
  | require (name : String)
  | provide (name : String)

def applyInit {α : Type u} (op : InitOp α) (s : InitState α) : InitState α :=
  match op with
  | .setRate value => { s with userClkRate := some value }
  | .setLabel value => { s with rfdcClkLabel := value }
  | .require name => { s with requires := s.requires ++ [name] }
  | .provide name => { s with provides := s.provides ++ [name] }

def runInit {α : Type u} : List (InitOp α) → InitState α → InitState α
  | [], s => s
  | op :: rest, s => runInit rest (applyInit op s)

/-- Each instruction corresponds to one statement of xsg.initialize, in order. -/
def initializeProgram {α : Type u} (c : Config α) : List (InitOp α) :=
  [.setRate c.clkRate, .setLabel (c.parameters "rfdc_clk_label"),
   .require c.clkSrc, .require (c.clkSrc ++ "90"),
   .require (c.clkSrc ++ "180"), .require (c.clkSrc ++ "270"),
   .provide "user_clk", .provide "user_clk90",
   .provide "user_clk180", .provide "user_clk270"]

def initializeXsg {α : Type u} (c : Config α) (s : InitState α) : InitState α :=
  runInit (initializeProgram c) s

/-- Independent postcondition: old list prefixes are preserved and the rate is
copied exactly. No premise restricts the resolved payload or prior lists. -/
def InitSpec {α : Type u} (c : Config α) (before after : InitState α) : Prop :=
  after.userClkRate = some c.clkRate ∧
  after.rfdcClkLabel = c.parameters "rfdc_clk_label" ∧
  after.requires = before.requires ++
    [c.clkSrc, c.clkSrc ++ "90", c.clkSrc ++ "180", c.clkSrc ++ "270"] ∧
  after.provides = before.provides ++
    ["user_clk", "user_clk90", "user_clk180", "user_clk270"]

theorem initialize_contract {α : Type u} (c : Config α) (s : InitState α) :
    InitSpec c s (initializeXsg c s) := by
  simp [InitSpec, initializeXsg, initializeProgram, runInit, applyInit, List.append_assoc]

/-- Read the block dictionary, convert the rate first, and publish the label
or its absence. A missing key or failed conversion makes no platform request.
The conversion oracle returns data only, never an interpreter correctness fact. -/
def initializeFromBlock {α : Type u} (asFloat : String ⊕ α → Option Float)
    (c : Config α) (s : InitState α) : Option (InitState α) :=
  match (c.parameters "clk_rate").bind asFloat with
  | none => none
  | some rate => some (initializeXsg { c with clkRate := rate } s)

theorem configure_platform_clock {α : Type u} (asFloat : String ⊕ α → Option Float)
    (c : Config α) (s : InitState α) (raw : String ⊕ α) (rate : Float)
    (found : c.parameters "clk_rate" = some raw) (converted : asFloat raw = some rate) :
    ∃ after, initializeFromBlock asFloat c s = some after ∧
      after.userClkRate = some rate ∧ after.rfdcClkLabel = c.parameters "rfdc_clk_label" ∧
      InitSpec { c with clkRate := rate } s after := by
  let next := { c with clkRate := rate }
  have h := initialize_contract next s
  exact ⟨initializeXsg next s, by simp [initializeFromBlock, found, converted, next],
    h.1, h.2.1, h⟩

theorem invalid_rate_aborts {α : Type u} (asFloat : String ⊕ α → Option Float)
    (c : Config α) (s : InitState α)
    (bad : (c.parameters "clk_rate").bind asFloat = none) :
    initializeFromBlock asFloat c s = none := by
  simp [initializeFromBlock, bad]

theorem runInit_append {α : Type u} (first second : List (InitOp α))
    (s : InitState α) :
    runInit (first ++ second) s = runInit second (runInit first s) := by
  induction first generalizing s with
  | nil => rfl
  | cons op rest ih => simpa [runInit] using ih (applyInit op s)

theorem initialize_counts {α : Type u} (c : Config α) (s : InitState α) :
    (initializeXsg c s).requires.length = s.requires.length + 4 ∧
    (initializeXsg c s).provides.length = s.provides.length + 4 := by
  have h := initialize_contract c s
  simp [h.2.2.1, h.2.2.2]

/-- Repeated method calls preserve the same append behavior; they do not dedup
requirements or silently replace an existing prefix. -/
def initializeMany {α : Type u} : List (Config α) → InitState α → InitState α
  | [], s => s
  | c :: rest, s => initializeMany rest (initializeXsg c s)

def requiredBy {α : Type u} (cs : List (Config α)) : List String :=
  cs.flatMap fun c =>
    [c.clkSrc, c.clkSrc ++ "90", c.clkSrc ++ "180", c.clkSrc ++ "270"]

def providedBy {α : Type u} (cs : List (Config α)) : List String :=
  cs.flatMap fun _ => ["user_clk", "user_clk90", "user_clk180", "user_clk270"]

def lastRate {α : Type u} : List (Config α) → Option Float → Option Float
  | [], previous => previous
  | c :: rest, _ => lastRate rest (some c.clkRate)

def lastLabel {α : Type u} : List (Config α) → Option (String ⊕ α) → Option (String ⊕ α)
  | [], previous => previous
  | c :: rest, _ => lastLabel rest (c.parameters "rfdc_clk_label")

theorem initializeMany_contract {α : Type u} (cs : List (Config α))
    (s : InitState α) :
    (initializeMany cs s).requires = s.requires ++ requiredBy cs ∧
    (initializeMany cs s).provides = s.provides ++ providedBy cs ∧
    (initializeMany cs s).userClkRate = lastRate cs s.userClkRate ∧
    (initializeMany cs s).rfdcClkLabel = lastLabel cs s.rfdcClkLabel := by
  induction cs generalizing s with
  | nil => simp [initializeMany, requiredBy, providedBy, lastRate, lastLabel]
  | cons c rest ih =>
    have hs := initialize_contract c s
    have hr := ih (initializeXsg c s)
    constructor
    · simpa [initializeMany, requiredBy, hs.2.2.1, List.append_assoc] using hr.1
    constructor
    · simpa [initializeMany, providedBy, hs.2.2.2, List.append_assoc] using hr.2.1
    · simpa [initializeMany, lastRate, lastLabel, hs.1, hs.2.1] using hr.2.2

theorem initializeMany_append {α : Type u} (first second : List (Config α))
    (s : InitState α) :
    initializeMany (first ++ second) s =
      initializeMany second (initializeMany first s) := by
  induction first generalizing s with
  | nil => rfl
  | cons c rest ih => simpa [initializeMany] using ih (initializeXsg c s)

structure ChildRequest (α : Type u) where
  parameters : Parameters α
  platformName : String
  platformHandle : α

structure ChildState (α : Type u) where
  scratch : Parameters α
  children : List (ChildRequest α)

inductive ChildInstr where
  | copyBlock
  | replaceTag
  | makeBlock

def retag {α : Type u} (parameters : Parameters α) (platformName : String) :
    Parameters α :=
  fun key => if key = "tag" then some (.inl ("xps:" ++ platformName)) else parameters key

def applyChild {α : Type u} (c : Config α) (op : ChildInstr)
    (s : ChildState α) : ChildState α :=
  match op with
  | .copyBlock => { s with scratch := c.parameters }
  | .replaceTag => { s with scratch := retag s.scratch c.platformName }
  | .makeBlock =>
    { s with children := s.children ++ [⟨s.scratch, c.platformName, c.platformHandle⟩] }

def runChildren {α : Type u} (c : Config α) :
    List ChildInstr → ChildState α → ChildState α
  | [], s => s
  | op :: rest, s => runChildren c rest (applyChild c op s)

def genChildrenProgram : List ChildInstr :=
  [.copyBlock, .replaceTag, .makeBlock]

def genChildren {α : Type u} (c : Config α) : List (ChildRequest α) :=
  (runChildren c genChildrenProgram ⟨fun _ => none, []⟩).children

/-- Independent total dictionary contract for the sole child request. -/
def ChildrenSpec {α : Type u} (c : Config α)
    (children : List (ChildRequest α)) : Prop :=
  ∃ child, children = [child] ∧ child.platformName = c.platformName ∧
    child.platformHandle = c.platformHandle ∧
    child.parameters "tag" = some (.inl ("xps:" ++ c.platformName)) ∧
    ∀ key, key ≠ "tag" → child.parameters key = c.parameters key

theorem genChildren_contract {α : Type u} (c : Config α) :
    ChildrenSpec c (genChildren c) := by
  refine ⟨⟨retag c.parameters c.platformName, c.platformName, c.platformHandle⟩,
    ?_, rfl, rfl, ?_, ?_⟩
  · rfl
  · simp [retag]
  · intro key h
    simp [retag, h]

theorem child_preserves_other_fields {α : Type u} (c : Config α) (key : String)
    (h : key ≠ "tag") :
    (genChildren c).map (fun child => child.parameters key) = [c.parameters key] := by
  simp [genChildren, genChildrenProgram, runChildren, applyChild, retag, h]

theorem one_child_for_every_config {α : Type u} (c : Config α) :
    (genChildren c).length = 1 := by
  rfl

theorem child_platform_identity {α : Type u} (c : Config α) :
    (genChildren c).map ChildRequest.platformHandle = [c.platformHandle] := by
  rfl

theorem child_copy_is_independent {α : Type u} (c : Config α)
    (scratch : Parameters α) :
    (runChildren c genChildrenProgram ⟨scratch, []⟩).children = genChildren c := by
  rfl

inductive Phase where
  | zero | ninety | oneEighty | twoSeventy
  deriving DecidableEq

def phaseIndex : Phase → Nat
  | .zero => 0
  | .ninety => 1
  | .oneEighty => 2
  | .twoSeventy => 3

def phaseSuffix : Phase → String
  | .zero => ""
  | .ninety => "90"
  | .oneEighty => "180"
  | .twoSeventy => "270"

def userClock : Phase → String
  | .zero => "user_clk"
  | .ninety => "user_clk90"
  | .oneEighty => "user_clk180"
  | .twoSeventy => "user_clk270"

def sourceClock (source : String) : Phase → String
  | .zero => source
  | .ninety => source ++ "90"
  | .oneEighty => source ++ "180"
  | .twoSeventy => source ++ "270"

structure Route where
  phase : Phase
  destination : String
  source : String

def phaseRoutes (source : String) : List Route :=
  [⟨.zero, "user_clk", source⟩,
   ⟨.ninety, "user_clk90", source ++ "90"⟩,
   ⟨.oneEighty, "user_clk180", source ++ "180"⟩,
   ⟨.twoSeventy, "user_clk270", source ++ "270"⟩]

theorem phase_routes_exact (source : String) :
    (phaseRoutes source).map Route.phase =
      [.zero, .ninety, .oneEighty, .twoSeventy] ∧
    ((phaseRoutes source).map Route.phase).Nodup ∧
    (phaseRoutes source).length = 4 := by
  constructor
  · rfl
  constructor
  · change ([Phase.zero, .ninety, .oneEighty, .twoSeventy] : List Phase).Nodup
    decide
  · rfl

theorem phase_route_identity (source : String) (phase : Phase) :
    (phaseRoutes source)[phaseIndex phase]? =
      some ⟨phase, userClock phase, sourceClock source phase⟩ := by
  cases phase <;> rfl

inductive TopOp where
  | addSignal (name keepAttribute : String)
  | assignSignal (destination source : String)
  deriving DecidableEq

structure TopState where
  signals : List (String × String)
  assignments : List (String × String)
  calls : List TopOp

def applyTop (op : TopOp) (s : TopState) : TopState :=
  match op with
  | .addSignal name keep =>
    { s with signals := s.signals ++ [(name, keep)], calls := s.calls ++ [op] }
  | .assignSignal destination source =>
    { s with assignments := s.assignments ++ [(destination, source)], calls := s.calls ++ [op] }

def runTop : List TopOp → TopState → TopState
  | [], s => s
  | op :: rest, s => runTop rest (applyTop op s)

/-- Includes both source calls to add_signal(sys_clk). Deduplication by the
external top object is deliberately not asserted. The attribute value includes
the quote characters in the Python literal `'"true"'`. -/
def modifyTopProgram (platform source : String) : List TopOp :=
  [.addSignal "sys_clk" "\"true\"",
   .addSignal "user_clk" "\"true\"",
   .addSignal "user_clk90" "\"true\"",
   .addSignal "user_clk180" "\"true\"",
   .addSignal "user_clk270" "\"true\"",
   .assignSignal "user_clk" source,
   .assignSignal "user_clk90" (source ++ "90"),
   .assignSignal "user_clk180" (source ++ "180"),
   .assignSignal "user_clk270" (source ++ "270")] ++
  (if platform = "red_pitaya" ∧ (source = "sys_clk" ∨ source = "adc_clk") then
     [.addSignal "user_rst" "",
      .assignSignal "user_rst" (if source = "sys_clk" then "sys_rst" else "adc_rst")]
   else []) ++
  [.addSignal "sys_clk" "\"true\""]

def modifyTop {α : Type u} (c : Config α) (s : TopState) : TopState :=
  runTop (modifyTopProgram c.platformName c.clkSrc) s

/-- An independent relational contract states all lists and the full call
ordering directly, without invoking the program or interpreter. -/
def resetRoute (platform source : String) : Option String :=
  if platform ≠ "red_pitaya" then none
  else if source = "adc_clk" then some "adc_rst"
  else if source = "sys_clk" then some "sys_rst"
  else none

def TopSpec (platform source : String) (before after : TopState) : Prop :=
  after.signals = before.signals ++
    [("sys_clk", "\"true\""), ("user_clk", "\"true\""),
     ("user_clk90", "\"true\""), ("user_clk180", "\"true\""),
     ("user_clk270", "\"true\"")] ++
     (resetRoute platform source).toList.map (fun _ => ("user_rst", "")) ++
     [("sys_clk", "\"true\"")] ∧
  after.assignments = before.assignments ++
    [("user_clk", source), ("user_clk90", source ++ "90"),
     ("user_clk180", source ++ "180"), ("user_clk270", source ++ "270")] ++
    (resetRoute platform source).toList.map (fun rst => ("user_rst", rst)) ∧
  after.calls = before.calls ++
    [.addSignal "sys_clk" "\"true\"",
     .addSignal "user_clk" "\"true\"", .addSignal "user_clk90" "\"true\"",
     .addSignal "user_clk180" "\"true\"", .addSignal "user_clk270" "\"true\"",
     .assignSignal "user_clk" source,
     .assignSignal "user_clk90" (source ++ "90"),
     .assignSignal "user_clk180" (source ++ "180"),
     .assignSignal "user_clk270" (source ++ "270")] ++
    (resetRoute platform source).toList.flatMap
      (fun rst => [.addSignal "user_rst" "", .assignSignal "user_rst" rst]) ++
    [.addSignal "sys_clk" "\"true\""]

theorem modifyTop_contract {α : Type u} (c : Config α) (s : TopState) :
    TopSpec c.platformName c.clkSrc s (modifyTop c s) := by
  by_cases hp : c.platformName = "red_pitaya" <;>
    by_cases hs : c.clkSrc = "sys_clk" <;> by_cases ha : c.clkSrc = "adc_clk" <;>
    simp_all [TopSpec, resetRoute, modifyTop, modifyTopProgram, runTop, applyTop, List.append_assoc]

theorem runTop_append (first second : List TopOp) (s : TopState) :
    runTop (first ++ second) s = runTop second (runTop first s) := by
  induction first generalizing s with
  | nil => rfl
  | cons op rest ih => simpa [runTop] using ih (applyTop op s)

theorem runTop_call_log (ops : List TopOp) (s : TopState) :
    (runTop ops s).calls = s.calls ++ ops := by
  induction ops generalizing s with
  | nil => simp [runTop]
  | cons op rest ih =>
    rw [runTop, ih]
    cases op <;> simp [applyTop, List.append_assoc]

theorem top_counts {α : Type u} (c : Config α) (s : TopState) :
    let n := (resetRoute c.platformName c.clkSrc).toList.length
    (modifyTop c s).signals.length = s.signals.length + 6 + n ∧
    (modifyTop c s).assignments.length = s.assignments.length + 4 + n ∧
    (modifyTop c s).calls.length = s.calls.length + 10 + 2 * n := by
  have h := modifyTop_contract c s
  cases hr : resetRoute c.platformName c.clkSrc <;>
    simp [h.1, h.2.1, h.2.2, hr, Nat.add_assoc]

theorem routes_match_assignments {α : Type u} (c : Config α) (s : TopState) :
    (modifyTop c s).assignments =
      s.assignments ++ (phaseRoutes c.clkSrc).map
        (fun route => (route.destination, route.source)) ++
      (resetRoute c.platformName c.clkSrc).toList.map (fun rst => ("user_rst", rst)) := by
  simpa [phaseRoutes] using (modifyTop_contract c s).2.1

theorem assignment_identity {α : Type u} (c : Config α) (phase : Phase) :
    (modifyTop c ⟨[], [], []⟩).assignments[phaseIndex phase]? =
      some (userClock phase, sourceClock c.clkSrc phase) := by
  rw [routes_match_assignments]
  cases phase <;> simp [phaseRoutes, phaseIndex, userClock, sourceClock]

theorem duplicate_sys_clk_witness (source : String) :
    (modifyTopProgram "rfsoc4x2" source)[0]? = some (.addSignal "sys_clk" "\"true\"") ∧
    (modifyTopProgram "rfsoc4x2" source)[9]? = some (.addSignal "sys_clk" "\"true\"") ∧
    0 ≠ (9 : Nat) := by
  simp [modifyTopProgram]

theorem reset_request_partition :
    resetRoute "red_pitaya" "sys_clk" = some "sys_rst" ∧
    resetRoute "red_pitaya" "adc_clk" = some "adc_rst" ∧
    (∀ board : Hardware, ∀ src, resetRoute board.jasperName src = none) := by
  refine ⟨by decide, by decide, ?_⟩
  intro board src
  cases board <;> simp [Hardware.jasperName, resetRoute]

/-- Whole resolved Jasper layer: no desired behavior is assumed, and all
initial requirement/provision/top-call prefixes may be arbitrary. -/
theorem family_contract {α : Type u} (c : Config α) (init : InitState α)
    (top : TopState) :
    InitSpec c init (initializeXsg c init) ∧
    ChildrenSpec c (genChildren c) ∧
    TopSpec c.platformName c.clkSrc top (modifyTop c top) := by
  exact ⟨initialize_contract c init, genChildren_contract c, modifyTop_contract c top⟩

/-- Specialize the resolved payload model to already converted clock rates.
The passed values do not claim to evaluate mask expressions. -/
def menuResolvedConfig (board : Hardware) (tool : SynthesisTool)
    (userRate : Float) (plRate period : String) : Config (String ⊕ Float) :=
  { clkRate := userRate
    clkSrc := "adc_clk"
    platformName := board.jasperName
    platformHandle := .inl board.jasperName
    parameters := fun key =>
      if key = "hw_sys" then some (.inl board.maskValue)
      else if key = "clk_src" then some (.inl "adc_clk")
      else if key = "clk_rate" then some (.inr (.inr userRate))
      else if key = "pl_clk_rate" then some (.inr (.inl plRate))
      else if key = "sample_period" then some (.inr (.inl period))
      else if key = "synthesis_tool" then some (.inl tool.maskValue)
      else if key = "tag" then some (.inl "xps:xsg")
      else none }

theorem menu_useful_witness (board : Hardware) (tool : SynthesisTool)
    (userRate : Float) (plRate period : String) :
    let c := menuResolvedConfig board tool userRate plRate period
    (initializeXsg c ⟨none, none, [], []⟩).userClkRate = some userRate ∧
    (genChildren c).length = 1 ∧
    (modifyTop c ⟨[], [], []⟩).assignments =
      [("user_clk", "adc_clk"), ("user_clk90", "adc_clk90"),
       ("user_clk180", "adc_clk180"), ("user_clk270", "adc_clk270")] := by
  dsimp
  constructor
  · exact (initialize_contract _ _).1
  constructor
  · exact one_child_for_every_config _
  · simp [routes_match_assignments, menuResolvedConfig, phaseRoutes, reset_request_partition.2.2]

end Casper.Blocks.XpsRfsoc.Jasper

namespace Casper.Blocks.XpsRfsoc.Jasper
namespace Simulink

def platform : Casper.Simulink.PlatformBlock where
  family := "xps_rfsoc"
  kind := "platform"
  notes := "Initialize XSG and generate children and top-level clock requests."

theorem contract {α : Type u} (c : Config α) (init : InitState α)
    (top : TopState) :
    InitSpec c init (initializeXsg c init) ∧
    ChildrenSpec c (genChildren c) ∧
    TopSpec c.platformName c.clkSrc top (modifyTop c top) :=
  family_contract c init top

end Simulink
end Casper.Blocks.XpsRfsoc.Jasper
