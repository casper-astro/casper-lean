import Std

/-!
# Pinned source interface for xil_device

The catalog subsystem is empty. Its three mask fields describe metadata consumed
by the Python toolflow; they do not create a simulation memory or data port.
The source checker binds this transcription to the exact pinned XML and Python
snapshots. Raw MATLAB evaluation, Python object construction and raw string
splitting are external correspondence boundaries. The ownership adapter below
models the register-kind preflight on resolved string-valued maps; it does not
execute a ContextVar, mutate Python objects or establish a runtime rollback.
-/

namespace Casper.Blocks.XilDevice

inductive Kind where
  | axiGpio
  | axiQuadSpi
  deriving DecidableEq

def kindText : Kind → String
  | .axiGpio => "axi_gpio"
  | .axiQuadSpi => "axi_quad_spi"

structure Config where
  uniqueName : String
  baseAddr : Int
  memSize : Int
  kind : Kind
  fullPath : String := ""
  deriving DecidableEq

def defaultConfig (name : String) : Config :=
  { uniqueName := name, baseAddr := 1073741824, memSize := 65535, kind := .axiGpio }

def sourceRevision : String := "399af2dbf3766648359443b6389f79f72bb1368b"
def sourceRef : String := "refs/heads/m2025a"
def sourceRefKind : String := "branch"
def catalogEntry : String := "xps_library/Memory/xil_device"
def catalogSid : String := "261:266"
def libraryPath : String := "xps_library/xps_library.slx"
def sourceTag : String := "xps:xil_device"
def storedDisplayText : String := "1output:uf32.0 = 32 bits"

structure MaskParameter where
  name : String
  widget : String
  defaultText : String
  options : List String
  deriving DecidableEq

def maskParameters : List MaskParameter :=
  [{ name := "baseaddr", widget := "edit", defaultText := "1073741824", options := [] },
   { name := "memsize", widget := "edit", defaultText := "65535", options := [] },
   { name := "devtype", widget := "popup", defaultText := "axi_gpio",
     options := ["axi_gpio", "axi_quad_spi"] }]

def maskInitializer : Option String := none
def maskCallbacks : List String := []

theorem configurations_exhaustive (c : Config) :
    c.kind = .axiGpio ∨ c.kind = .axiQuadSpi := by
  cases c.kind <;> simp

theorem integer_parameter_partition (z : Int) :
    z < 0 ∨ z = 0 ∨ z = 1 ∨ 1 < z := by
  omega

theorem default_configuration (name : String) :
    (defaultConfig name).uniqueName = name ∧
    (defaultConfig name).baseAddr = 1073741824 ∧
    (defaultConfig name).memSize = 65535 ∧
    (defaultConfig name).kind = .axiGpio := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem kind_text_distinct : kindText .axiGpio ≠ kindText .axiQuadSpi := by
  decide

theorem mask_parameter_inventory :
    maskParameters.map MaskParameter.name = ["baseaddr", "memsize", "devtype"] ∧
    maskInitializer = none ∧ maskCallbacks = [] := by
  exact ⟨rfl, rfl, rfl⟩

/-! Name resolution takes already split path segments. It deliberately preserves
the uncaught slashless-path failure rather than inventing a repair. The mapping
from a Python string to these segments is outside this resolved model. -/

structure ResolvedNames where
  fullName : String
  uniqueName : String
  deriving DecidableEq

inductive NameResolution where
  | resolved (names : ResolvedNames)
  | slashlessPath
  deriving DecidableEq

def joinUnderscores : List String → String
  | [] => ""
  | [part] => part
  | first :: second :: rest => first ++ "_" ++ joinUnderscores (second :: rest)

def resolveNames (instanceId : Nat) (fullpathSegments : Option (List String)) :
    NameResolution :=
  match fullpathSegments with
  | none =>
      let fallback := "xil_device" ++ toString instanceId
      .resolved { fullName := fallback, uniqueName := fallback }
  | some [] => .slashlessPath
  | some [_] => .slashlessPath
  | some (model :: leaf :: rest) =>
      .resolved { fullName := joinUnderscores (model :: leaf :: rest),
                  uniqueName := joinUnderscores (leaf :: rest) }

theorem resolve_names_missing (instanceId : Nat) :
    resolveNames instanceId none =
      .resolved { fullName := "xil_device" ++ toString instanceId,
                  uniqueName := "xil_device" ++ toString instanceId } := by
  rfl

theorem resolve_names_empty (instanceId : Nat) :
    resolveNames instanceId (some []) = .slashlessPath := by
  rfl

theorem resolve_names_slashless (instanceId : Nat) (segment : String) :
    resolveNames instanceId (some [segment]) = .slashlessPath := by
  rfl

theorem resolve_names_qualified (instanceId : Nat) (model leaf : String)
    (rest : List String) :
    resolveNames instanceId (some (model :: leaf :: rest)) =
      .resolved { fullName := joinUnderscores (model :: leaf :: rest),
                  uniqueName := joinUnderscores (leaf :: rest) } := by
  rfl

theorem qualified_name_productive (instanceId : Nat) (model leaf : String)
    (rest : List String) :
    ∃ names, resolveNames instanceId (some (model :: leaf :: rest)) = .resolved names := by
  exact ⟨_, rfl⟩

/-! `modify_top` uses the original dictionary path when it is a nonempty
string, otherwise its current fullpath. The resolved domain includes missing
and empty strings; arbitrary nonstring truthiness is a separate Python boundary.
The optional devtype adapter covers the two legal mask kinds or a missing
attribute, without coercing another Python value into a valid mask kind. -/

def resolveFullpath (original : Option String) (shortened : String) : String :=
  match original with
  | none => shortened
  | some value => if value = "" then shortened else value

def resolvedDevtype (optionalKind : Option Kind) : Option String :=
  optionalKind.map kindText

theorem fullpath_original_preserved (original shortened : String) (h : original ≠ "") :
    resolveFullpath (some original) shortened = original := by
  simp [resolveFullpath, h]

theorem fullpath_missing_fallback (shortened : String) :
    resolveFullpath none shortened = shortened := rfl

theorem fullpath_empty_fallback (shortened : String) :
    resolveFullpath (some "") shortened = shortened := rfl

theorem fullpath_resolution_contract (original : Option String) (shortened : String) :
    (original = none ∧ resolveFullpath original shortened = shortened) ∨
    (original = some "" ∧ resolveFullpath original shortened = shortened) ∨
    (∃ value, original = some value ∧ value ≠ "" ∧ resolveFullpath original shortened = value) := by
  cases original with
  | none => simp [resolveFullpath]
  | some value =>
    by_cases h : value = ""
    · subst value
      simp [resolveFullpath]
    · exact Or.inr (Or.inr ⟨value, rfl, h, fullpath_original_preserved value shortened h⟩)

theorem devtype_present (kind : Kind) : resolvedDevtype (some kind) = some (kindText kind) := rfl

theorem devtype_missing : resolvedDevtype none = none := rfl

theorem devtype_partition (kind : Option Kind) :
    resolvedDevtype kind = none ∨ resolvedDevtype kind = some "axi_gpio" ∨
      resolvedDevtype kind = some "axi_quad_spi" := by
  cases kind with
  | none => exact Or.inl rfl
  | some k => cases k <;> simp [resolvedDevtype, kindText]

abbrev OwnerKey := String × String
abbrev OwnerMap := OwnerKey → Option String

/-- For kind `register`, `_claim_peripheral_name` uses unique_name and saved
gateway_source_path independently of whether the receiving module is top. -/
structure ClaimContext where
  stem : String
  sourcePath : String
  deriving DecidableEq, Repr

inductive OwnershipError where
  | conflict (name previous conflicting : String)
  deriving DecidableEq, Repr

structure OwnershipResult where
  owners : OwnerMap
  error : Option OwnershipError

def ClaimApplies (context : ClaimContext) (name : String) : Prop :=
  name = context.stem ∨ name.startsWith (context.stem ++ "_") = true

/-- A register claim includes both the exact stem and every underscore-prefixed child name. -/
theorem claim_applies_contract (context : ClaimContext) (name : String) :
    ClaimApplies context name ↔
      name = context.stem ∨ name.startsWith (context.stem ++ "_") = true := Iff.rfl

instance instDecidableClaimApplies (context : ClaimContext) (name : String) : Decidable (ClaimApplies context name) :=
  inferInstanceAs (Decidable (name = context.stem ∨ name.startsWith (context.stem ++ "_") = true))

/-- Resolved register-only ownership preflight. `setdefault` inserts a missing
key, preserves an existing value, and the source then rejects a different path.
This happens before the separate device duplicate check. -/
def claimRegister (scope : Option ClaimContext) (name : String) (owners : OwnerMap) :
    OwnershipResult :=
  match scope with
  | none => ⟨owners, none⟩
  | some context =>
      if ClaimApplies context name then
        match owners ("register", name) with
        | none =>
            ⟨fun key => if key = ("register", name) then some context.sourcePath else owners key, none⟩
        | some previous =>
            if previous = context.sourcePath then ⟨owners, none⟩
            else ⟨owners, some (.conflict name previous context.sourcePath)⟩
      else ⟨owners, none⟩

/-- Independent state relation: each permitted transition states the complete
owner map and error without invoking claimRegister or a device registry. -/
inductive OwnershipSpec : Option ClaimContext → String → OwnerMap → OwnershipResult → Prop where
  | inactive (name : String) (owners : OwnerMap) :
      OwnershipSpec none name owners ⟨owners, none⟩
  | outside (context : ClaimContext) (name : String) (owners : OwnerMap)
      (unowned : ¬ ClaimApplies context name) :
      OwnershipSpec (some context) name owners ⟨owners, none⟩
  | inserted (context : ClaimContext) (name : String) (owners : OwnerMap)
      (applies : ClaimApplies context name) (absent : owners ("register", name) = none) :
      OwnershipSpec (some context) name owners
        ⟨fun key => if key = ("register", name) then some context.sourcePath else owners key, none⟩
  | sameOwner (context : ClaimContext) (name : String) (owners : OwnerMap)
      (applies : ClaimApplies context name)
      (present : owners ("register", name) = some context.sourcePath) :
      OwnershipSpec (some context) name owners ⟨owners, none⟩
  | conflict (context : ClaimContext) (name previous : String) (owners : OwnerMap)
      (applies : ClaimApplies context name) (present : owners ("register", name) = some previous)
      (different : previous ≠ context.sourcePath) :
      OwnershipSpec (some context) name owners
        ⟨owners, some (.conflict name previous context.sourcePath)⟩

theorem ownership_contract (scope : Option ClaimContext) (name : String) (owners : OwnerMap) :
    OwnershipSpec scope name owners (claimRegister scope name owners) := by
  cases scope with
  | none => exact .inactive name owners
  | some context =>
    by_cases h : ClaimApplies context name
    · cases hp : owners ("register", name) with
      | none =>
        simpa [claimRegister, h, hp] using OwnershipSpec.inserted context name owners h hp
      | some previous =>
        by_cases he : previous = context.sourcePath
        · subst previous
          simpa [claimRegister, h, hp] using OwnershipSpec.sameOwner context name owners h hp
        · simpa [claimRegister, h, hp, he] using
            OwnershipSpec.conflict context name previous owners h hp he
    · simpa [claimRegister, h] using OwnershipSpec.outside context name owners h

theorem ownership_frame (scope : Option ClaimContext) (name : String) (owners : OwnerMap)
    (key : OwnerKey) (other : key ≠ ("register", name)) :
    (claimRegister scope name owners).owners key = owners key := by
  cases scope with
  | none => rfl
  | some context =>
    by_cases h : ClaimApplies context name
    · cases hp : owners ("register", name) with
      | none => simp [claimRegister, h, hp, other]
      | some previous =>
        by_cases he : previous = context.sourcePath <;> simp [claimRegister, h, hp, he]
    · simp [claimRegister, h]

theorem ownership_inactive (name : String) (owners : OwnerMap) :
    claimRegister none name owners = ⟨owners, none⟩ := rfl

theorem ownership_outside_prefix (context : ClaimContext) (name : String) (owners : OwnerMap)
    (different : name ≠ context.stem)
    (outside : name.startsWith (context.stem ++ "_") = false) :
    claimRegister (some context) name owners = ⟨owners, none⟩ := by
  simp [claimRegister, ClaimApplies, different, outside]

theorem ownership_absent_inserts (context : ClaimContext) (name : String) (owners : OwnerMap)
    (applies : ClaimApplies context name) (absent : owners ("register", name) = none) :
    (claimRegister (some context) name owners).owners ("register", name) = some context.sourcePath ∧
    (claimRegister (some context) name owners).error = none := by
  simp [claimRegister, applies, absent]

theorem ownership_same_owner (context : ClaimContext) (name : String) (owners : OwnerMap)
    (applies : ClaimApplies context name) (present : owners ("register", name) = some context.sourcePath) :
    claimRegister (some context) name owners = ⟨owners, none⟩ := by
  simp [claimRegister, applies, present]

theorem ownership_conflict (context : ClaimContext) (name previous : String) (owners : OwnerMap)
    (applies : ClaimApplies context name) (present : owners ("register", name) = some previous)
    (different : previous ≠ context.sourcePath) :
    claimRegister (some context) name owners =
      ⟨owners, some (.conflict name previous context.sourcePath)⟩ := by
  simp [claimRegister, applies, present, different]

/-- Existing entries never change, including the entry whose differing owner
causes an error. Other namespaces are covered by ownership_frame. -/
theorem ownership_preserves_existing (scope : Option ClaimContext) (name : String) (owners : OwnerMap)
    (key : OwnerKey) (previous : String) (present : owners key = some previous) :
    (claimRegister scope name owners).owners key = some previous := by
  by_cases hk : key = ("register", name)
  · subst key
    cases scope with
    | none => exact present
    | some context =>
      by_cases h : ClaimApplies context name
      · by_cases he : previous = context.sourcePath <;> simp [claimRegister, h, present, he]
      · simpa [claimRegister, h] using present
  · rw [ownership_frame scope name owners key hk]
    exact present

/-! Empty simulation graph. `PEmpty` indexes absent ports; the Bool codomain
does not assert a physical signal exists, has a width, or carries any value. -/

structure SimulationGraph where
  publicInputs : List String
  publicOutputs : List String
  nodes : List String
  wires : List (String × String)
  deriving DecidableEq

def simulationGraph (_c : Config) : SimulationGraph :=
  { publicInputs := [], publicOutputs := [], nodes := [], wires := [] }

abbrev SimulationInput := PEmpty → Bool
abbrev SimulationOutput := PEmpty → Bool

def emptyInput : SimulationInput := fun port => nomatch port
def emptyOutput : SimulationOutput := fun port => nomatch port

def simulateTick (_c : Config) (_input : SimulationInput) : SimulationOutput :=
  fun port => nomatch port

def simulateTrace (c : Config) (history : Nat → SimulationInput)
    (time : Nat) : SimulationOutput :=
  simulateTick c (history time)

theorem no_input_traffic (input : SimulationInput) : input = emptyInput := by
  funext port
  cases port

theorem no_output_traffic (output : SimulationOutput) : output = emptyOutput := by
  funext port
  cases port

theorem zero_port_contract (c : Config) :
    (simulationGraph c).publicInputs = [] ∧
    (simulationGraph c).publicOutputs = [] ∧
    (simulationGraph c).nodes = [] ∧
    (simulationGraph c).wires = [] ∧
    ∀ (history : Nat → SimulationInput) (time : Nat),
      simulateTrace c history time = emptyOutput := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro history time
  exact no_output_traffic _

theorem zero_port_finite_prefix (c : Config) (history : Nat → SimulationInput)
    (length : Nat) :
    ∀ time : Fin length, simulateTrace c history time.val = emptyOutput := by
  intro time
  exact no_output_traffic _

end Casper.Blocks.XilDevice
