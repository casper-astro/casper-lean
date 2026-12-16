import CasperLean.Blocks.VlaDtsContract
import CasperLean.Blocks.VlaDtsBackend

/-! Source topology, the unchanged recognized-gateway callback, and guarded
generation correspondence. The simulation shell remains a constant-output
component; receive lock, bitslip and FIFO projections have separate HDL contracts. -/
namespace Casper.Blocks.VlaDts

def sourceSid : NodeId → Nat
  | .rst => 1 | .assertRst => 1100 | .gatewayRst => 40 | .terminator => 25
  | .constant .frame => 13 | .constant .index => 12
  | .constant .oneSec => 1198 | .constant .tenSec => 1201
  | .constant .locked => 1204 | .constant .sync => 1207
  | .gateway .frame => 50 | .gateway .index => 55
  | .gateway .oneSec => 1199 | .gateway .tenSec => 1202
  | .gateway .locked => 1205 | .gateway .sync => 1208
  | .output .frame => 60 | .output .index => 61
  | .output .oneSec => 1200 | .output .tenSec => 1203
  | .output .locked => 1206 | .output .sync => 1209

def sourceEdges : List (Nat × Nat) :=
  circuit.flatMap (fun n => n.inputs.map (fun s => (sourceSid s, sourceSid n.id)))

theorem source_structure :
    circuit.map (fun n => sourceSid n.id) =
      [1, 1100, 40, 25, 13, 50, 60, 12, 55, 61, 1198, 1199, 1200,
       1201, 1202, 1203, 1204, 1205, 1206, 1207, 1208, 1209] ∧
    circuit.length = 22 := by decide

theorem source_wiring : sourceEdges =
    [(1, 1100), (1100, 40), (40, 25), (13, 50), (50, 60), (12, 55),
     (55, 61), (1198, 1199), (1199, 1200), (1201, 1202), (1202, 1203),
     (1204, 1205), (1205, 1206), (1207, 1208), (1208, 1209)] := by decide

theorem public_port_order : outputPorts.map outputName =
    ["frame_out", "index", "one_sec", "ten_sec", "locked", "sync"] := by decide

def sourceBlockKind : Primitive → String
  | .input => "Inport"
  | .assertBoolean => "hdlBasic/Assert"
  | .gatewayOut => "hdlBasic/Gateway Out"
  | .terminate => "Terminator"
  | .constantZero => "Constant"
  | .gatewayIn _ => "hdlBasic/Gateway In"
  | .output => "Outport"

theorem primitive_inventory :
    (circuit.filter (fun n => sourceBlockKind n.primitive == "Constant")).length = 6 ∧
    (circuit.filter (fun n => sourceBlockKind n.primitive == "hdlBasic/Gateway In")).length = 6 ∧
    (circuit.filter (fun n => sourceBlockKind n.primitive == "Outport")).length = 6 := by decide

/-- Character predicate from clear_name.m, using the literal ASCII ranges. -/
def acceptedNameChar (c : Char) : Bool :=
  let n := c.toNat
  decide ((48 ≤ n ∧ n ≤ 57) ∨ (65 ≤ n ∧ n ≤ 90) ∨ n = 95 ∨ (97 ≤ n ∧ n ≤ 122))

def sanitizeNameChar (c : Char) : Char := if acceptedNameChar c then c else '_'

/-- Repeated underscores are collapsed; initial true also removes a leading
underscore. The final reverse/drop removes the unique trailing underscore. -/
def squeezeName : Bool → List Char → List Char
  | _, [] => []
  | previousUnderscore, c :: cs =>
      if c = '_' then
        if previousUnderscore then squeezeName true cs else '_' :: squeezeName true cs
      else c :: squeezeName false cs

def clearName (s : String) : String :=
  String.ofList (((squeezeName true (s.toList.map sanitizeNameChar)).reverse.dropWhile
    (fun c => c == '_')).reverse)

/-- The anchored MATLAB test `regexp(name, '<suffix>$')` on literal suffixes,
as a structurally recursive character-list suffix test (kernel-reducible). -/
def hasSuffix (name suffix : String) : Bool :=
  suffix.toList.isSuffixOf name.toList

/-- The order is the literal elseif order in vla_dts_mask.m. -/
def classifyInput (name : String) : Option OutputPort :=
  if hasSuffix name "_frame_out" then some .frame else
  if hasSuffix name "_index" then some .index else
  if hasSuffix name "_one_sec" then some .oneSec else
  if hasSuffix name "_ten_sec" then some .tenSec else
  if hasSuffix name "_locked" then some .locked else
  if hasSuffix name "_sync" then some .sync else none

def renameInput (path name : String) : String × Option String :=
  match classifyInput name with
  | some p => (clearName (path ++ "_" ++ outputName p), none)
  | none => (name, some name)

def renameOutput (path name : String) : String × Option String :=
  if hasSuffix name "_rst" then (clearName (path ++ "_rst"), none) else (name, some name)

/-- A diagnostic represents errordlg, which leaves the unknown name unchanged
and continues scanning rather than throwing an exception. -/
def scanGateways (f : String → String × Option String) : List String → List String × List String
  | [] => ([], [])
  | name :: rest =>
      let current := f name
      let later := scanGateways f rest
      (current.1 :: later.1, current.2.toList ++ later.2)

structure MaskResult where
  gatewayIns : List String
  gatewayOuts : List String
  diagnostics : List String
  linkInactive : Bool
  attributes : String
  deriving DecidableEq

def runMask (path : String) (ins outs : List String) : MaskResult :=
  let a := scanGateways (renameInput path) ins
  let b := scanGateways (renameOutput path) outs
  ⟨a.1, b.1, a.2 ++ b.2, true, ""⟩

theorem scan_gateways_contract (f : String → String × Option String) (names : List String) :
    scanGateways f names =
      (names.map (fun n => (f n).1), names.flatMap (fun n => (f n).2.toList)) := by
  induction names with
  | nil => rfl
  | cons n ns ih => simp [scanGateways, ih]

theorem mask_rewrite_contract (path : String) (ins outs : List String) :
    runMask path ins outs =
      { gatewayIns := ins.map (fun n => (renameInput path n).1)
        gatewayOuts := outs.map (fun n => (renameOutput path n).1)
        diagnostics := ins.flatMap (fun n => (renameInput path n).2.toList) ++
          outs.flatMap (fun n => (renameOutput path n).2.toList)
        linkInactive := true, attributes := "" } := by
  simp [runMask, scan_gateways_contract]

theorem recognized_input_renamed (path name : String) (p : OutputPort)
    (h : classifyInput name = some p) :
    renameInput path name = (clearName (path ++ "_" ++ outputName p), none) := by
  simp [renameInput, h]

theorem unknown_input_preserved (path name : String)
    (h : classifyInput name = none) : renameInput path name = (name, some name) := by
  simp [renameInput, h]

theorem callback_preserves_counts (path : String) (ins outs : List String) :
    (runMask path ins outs).gatewayIns.length = ins.length ∧
    (runMask path ins outs).gatewayOuts.length = outs.length := by
  simp [mask_rewrite_contract]

theorem all_suffixes_recognized (p : OutputPort) :
    classifyInput ("old_" ++ outputName p) = some p := by cases p <;> decide

theorem unknown_gateway_continues :
    runMask "top/dts" ["unexpected", "old_frame_out", "old_locked"] ["bad", "old_rst"] =
      ⟨["unexpected", "top_dts_frame_out", "top_dts_locked"], ["bad", "top_dts_rst"],
        ["unexpected", "bad"], true, ""⟩ := by decide

/-- Both source normalizers collapse identical separator runs. The backend
normalizes path plus suffix together, as VLA's default clean_stem=False requires. -/
theorem squeeze_gateway_name_agreement (previous : Bool) (chars : List Char) :
    squeezeName previous chars = Backend.squeezeGatewayName previous chars := by
  induction chars generalizing previous with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : c = '_' <;> cases previous <;>
      simp [squeezeName, Backend.squeezeGatewayName, h, ih]

theorem gateway_name_agreement (path suffix : String) :
    clearName (path ++ "_" ++ suffix) = Backend.gatewayName path suffix := by
  have hc : sanitizeNameChar = Backend.sanitizeGatewayChar := rfl
  simp [clearName, Backend.gatewayName, Backend.clearGatewayName, hc,
    squeeze_gateway_name_agreement]

theorem recognized_input_backend_name (path name : String) (port : OutputPort)
    (recognized : classifyInput name = some port) :
    renameInput path name = (Backend.gatewayName path (outputName port), none) := by
  rw [recognized_input_renamed path name port recognized, gateway_name_agreement]

theorem recognized_reset_backend_name (path name : String) (recognized : hasSuffix name "_rst" = true) :
    renameOutput path name = (Backend.gatewayName path "rst", none) := by
  simp only [renameOutput, recognized, ↓reduceIte, Prod.mk.injEq, and_true]
  have suffix : "_" ++ "rst" = "_rst" := by decide
  simpa only [String.append_assoc, suffix] using gateway_name_agreement path "rst"

theorem repeated_underscore_gateway_agreement :
    clearName ("top__level/DTS___receiver" ++ "_frame_out") =
      "top_level_DTS_receiver_frame_out" ∧
    Backend.gatewayName "top__level/DTS___receiver" "frame_out" =
      "top_level_DTS_receiver_frame_out" := by decide

/-- This is the supported backend-generation admission, not a new MATLAB mask
check. The unchanged mask callback and SLX width expression remain broader. -/
def admitIntegerConfiguration (p : Parameters) : Option Config :=
  if p.muxBits = 2 then some ⟨p, 384⟩ else none

theorem admitted_configuration_iff (p : Parameters) (c : Config) :
    admitIntegerConfiguration p = some c ↔ p.muxBits = 2 ∧ c = ⟨p, 384⟩ := by
  by_cases h : p.muxBits = 2 <;> simp [admitIntegerConfiguration, h, eq_comm]

theorem admitted_configuration_width (p : Parameters) (c : Config)
    (admitted : admitIntegerConfiguration p = some c) :
    c.frameWidth = 384 ∧ c.parameters = p ∧ p.muxBits = 2 := by
  obtain ⟨h, rfl⟩ := (admitted_configuration_iff p c).mp admitted
  exact ⟨rfl, rfl, h⟩

theorem admitted_simulation_contract (p : Parameters) (supported : p.muxBits = 2)
    (rst : Bool) (port : OutputPort) :
    admitIntegerConfiguration p = some ⟨p, 384⟩ ∧
    resolveInteger p = some ⟨p, 384⟩ ∧
    runOutput ⟨p, 384⟩ rst port = some (publicSpec ⟨p, 384⟩ port) := by
  refine ⟨by simp [admitIntegerConfiguration, supported], ?_, family_contract _ _ _⟩
  simp [resolveInteger, resolveIntegerWidth, supported]

def backendShellParameters (p : Backend.Parameters) : Parameters :=
  { connector := match p.port with
      | .qsfpABC => .qsfp
      | .firefly0 => .firefly0
      | .firefly1 => .firefly1
    isMaster := p.isMaster
    muxBits := p.muxFactorBits }

/-- Complete guarded generation and admitted simulation composition. Errors
remain backend errors. A successful initializer supplies mux2 and hence the
384-bit shell configuration; no simulation output is a premise. The shell's
zero values are not asserted to equal live serial receiver payloads. The same
contract includes every graph node/wire, the complete stateful control event,
and all 144 bits of the legal quarter-width payload/sideband packing. -/
theorem supported_generation_contract (p : Backend.Parameters) (raw : Option Backend.DtsConfig)
    (rst : Bool) (port : OutputPort) (state : Hardware.ControlState)
    (event : Hardware.ControlEvent) (data : Hardware.Bits 128) (flags : Hardware.Sidebands) :
    Backend.GenerationSpecification p raw (Backend.planBlock p raw) ∧
    (match Backend.initializeBlock p raw with
     | .error _ => True
     | .ok _ =>
       admitIntegerConfiguration (backendShellParameters p) = some ⟨backendShellParameters p, 384⟩ ∧
       resolveInteger (backendShellParameters p) = some ⟨backendShellParameters p, 384⟩ ∧
       runOutput ⟨backendShellParameters p, 384⟩ rst port =
         some (publicSpec ⟨backendShellParameters p, 384⟩ port)) ∧
    (∀ suffix, clearName (p.gatewaySourcePath ++ "_" ++ suffix) =
      Backend.gatewayName p.gatewaySourcePath suffix) ∧
    (circuit = circuitSpec ∧ circuitWires = circuitWiresSpec) ∧
    Hardware.ControlContract state event (Hardware.controlStep state event) ∧
    Hardware.QuarterWidthPacking data flags (Hardware.quarterWidthPack data flags) := by
  refine ⟨Backend.generation_contract p raw, ?_, fun suffix => gateway_name_agreement _ suffix,
    full_graph_contract, Hardware.control_contract state event,
    Hardware.quarter_width_packing_contract data flags⟩
  cases h : Backend.initializeBlock p raw with
  | error e => trivial
  | ok out =>
    exact admitted_simulation_contract (backendShellParameters p)
      (Backend.admitted_backend_width p raw out h).2.1 rst port

end Casper.Blocks.VlaDts
