import CasperLean.Core.Ports
import CasperLean.Blocks.Xaui

/-!
Resolved gateway naming and ordered mask-callback effects for the XAUI family.
The source is xps_library/xaui_mask.m and xps_library/clear_name.m at
a56efef5066d816749dc5829c07173ad4dae4bdf. The MATLAB engine, raw expression
evaluation, and the enumeration order returned by find_system are external
boundaries: the resolved gateway lists are explicit arguments below.
-/

namespace CasperLean.Blocks.Xaui

def identifierChar (c : Char) : Bool :=
  decide (('0' ≤ c ∧ c ≤ '9') ∨ ('A' ≤ c ∧ c ≤ 'Z') ∨
    c = '_' ∨ ('a' ≤ c ∧ c ≤ 'z'))

def replaceInvalid (cs : List Char) : List Char :=
  cs.map fun c => if identifierChar c then c else '_'

def collapseSeparators : Bool → List Char → List Char
  | _, [] => []
  | previous, c :: cs =>
      if c = '_' then
        if previous then collapseSeparators true cs
        else '_' :: collapseSeparators true cs
      else c :: collapseSeparators false cs

def trimOneSeparator : List Char → List Char
  | [] => []
  | c :: cs => if c = '_' then cs else c :: cs

/-- Totalized identifier normalization. XAUI appends a nonempty suffix before
calling it; MATLAB's undefined indexing on an empty result is outside that domain. -/
def clearName (s : String) : String :=
  String.ofList (trimOneSeparator
    (trimOneSeparator (collapseSeparators false (replaceInvalid s.toList)).reverse).reverse)

/-- Character-order specification: normalization can remove separators, but
must retain every non-separator in the same order and multiplicity. -/
def eraseSeparators : List Char → List Char
  | [] => []
  | c :: cs => if c = '_' then eraseSeparators cs else c :: eraseSeparators cs

theorem eraseSeparators_append (left right : List Char) :
    eraseSeparators (left ++ right) = eraseSeparators left ++ eraseSeparators right := by
  induction left with
  | nil => rfl
  | cons c cs ih =>
      by_cases h : c = '_'
      · simp [eraseSeparators, h, ih]
      · simp [eraseSeparators, h, ih]

theorem eraseSeparators_reverse (cs : List Char) :
    eraseSeparators cs.reverse = (eraseSeparators cs).reverse := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      by_cases h : c = '_'
      · simp [List.reverse_cons, eraseSeparators_append, eraseSeparators, h, ih]
      · simp [List.reverse_cons, eraseSeparators_append, eraseSeparators, h, ih]

theorem trim_preserves_nonseparators (cs : List Char) :
    eraseSeparators (trimOneSeparator cs) = eraseSeparators cs := by
  cases cs with
  | nil => rfl
  | cons c cs =>
      by_cases h : c = '_'
      · simp [trimOneSeparator, eraseSeparators, h]
      · simp [trimOneSeparator, eraseSeparators, h]

theorem collapse_preserves_nonseparators (previous : Bool) (cs : List Char) :
    eraseSeparators (collapseSeparators previous cs) = eraseSeparators cs := by
  induction cs generalizing previous with
  | nil => rfl
  | cons c cs ih =>
      by_cases h : c = '_'
      · subst c
        cases previous <;> simp [collapseSeparators, eraseSeparators, ih]
      · simp [collapseSeparators, eraseSeparators, h, ih]

/-- `previous` records whether the immediately preceding character is '_'. -/
def SeparatorNormal : Bool → List Char → Prop
  | _, [] => True
  | previous, c :: cs =>
      (previous = true → c ≠ '_') ∧
      SeparatorNormal (if c = '_' then true else false) cs

theorem collapse_no_adjacent_separators (previous : Bool) (cs : List Char) :
    SeparatorNormal previous (collapseSeparators previous cs) := by
  induction cs generalizing previous with
  | nil => trivial
  | cons c cs ih =>
      by_cases h : c = '_'
      · subst c
        cases previous <;> simp [collapseSeparators, SeparatorNormal, ih]
      · simp [collapseSeparators, SeparatorNormal, h, ih]

theorem clearName_preserves_character_order (source : String) :
    eraseSeparators (clearName source).toList =
      eraseSeparators (replaceInvalid source.toList) := by
  simp only [clearName, String.toList_ofList]
  rw [trim_preserves_nonseparators, eraseSeparators_reverse,
    trim_preserves_nonseparators, eraseSeparators_reverse, List.reverse_reverse,
    collapse_preserves_nonseparators]

def incomingSuffixes : List String :=
  ["rx_data", "rx_outofband", "rx_empty", "rx_valid", "rx_linkdown",
   "rx_almost_full", "tx_full"]

def outgoingSuffixes : List String :=
  ["rx_get", "rx_reset", "tx_data", "tx_outofband", "tx_valid"]

/-- The callback's ordered regexp suffix tests (`suffix$`), stated on the
character lists of the resolved names so that closed instances evaluate. -/
def findGatewaySuffix (name : String) : List String → Option String
  | [] => none
  | suffix :: rest =>
      if suffix.toList.isSuffixOf name.toList then some suffix
      else findGatewaySuffix name rest

inductive CallbackOp where
  | setWidth (target : String) (bits : Nat)
  | rename (oldName newName : String)
  | diagnostic (gateway : String)
  deriving DecidableEq, Repr

def incomingGatewayOps (dataBits oobBits : Nat) (pathPrefix name : String) :
    List CallbackOp :=
  match findGatewaySuffix name incomingSuffixes with
  | none => [.diagnostic name]
  | some suffix =>
      let renameOp := CallbackOp.rename name (clearName (pathPrefix ++ "_" ++ suffix))
      if suffix = "rx_data" then [.setWidth name dataBits, renameOp]
      else if suffix = "rx_outofband" then [.setWidth name oobBits, renameOp]
      else [renameOp]

def outgoingGatewayOps (pathPrefix name : String) : List CallbackOp :=
  match findGatewaySuffix name outgoingSuffixes with
  | none => [.diagnostic name]
  | some suffix => [.rename name (clearName (pathPrefix ++ "_" ++ suffix))]

def executeIncoming (dataBits oobBits : Nat) (pathPrefix : String) :
    List String → List CallbackOp
  | [] => []
  | name :: rest => incomingGatewayOps dataBits oobBits pathPrefix name ++
      executeIncoming dataBits oobBits pathPrefix rest

def executeOutgoing (pathPrefix : String) : List String → List CallbackOp
  | [] => []
  | name :: rest => outgoingGatewayOps pathPrefix name ++ executeOutgoing pathPrefix rest

/-- Effects after demux is resolved to a popup choice. Both choices divide 64
and 8 exactly. This is not a raw MATLAB parser. -/
def executeCallback (demux : Demux) (pathPrefix : String)
    (incoming outgoing : List String) : List CallbackOp :=
  [.setWidth "convert_tx_data" (64 / demuxValue demux),
   .setWidth "convert_tx_outofband" (8 / demuxValue demux)] ++
  executeIncoming (64 / demuxValue demux) (8 / demuxValue demux) pathPrefix incoming ++
  executeOutgoing pathPrefix outgoing

theorem executeIncoming_append (dataBits oobBits : Nat) (pathPrefix : String)
    (first second : List String) :
    executeIncoming dataBits oobBits pathPrefix (first ++ second) =
      executeIncoming dataBits oobBits pathPrefix first ++
      executeIncoming dataBits oobBits pathPrefix second := by
  induction first with
  | nil => rfl
  | cons name rest ih => simp [executeIncoming, ih, List.append_assoc]

theorem executeOutgoing_append (pathPrefix : String) (first second : List String) :
    executeOutgoing pathPrefix (first ++ second) =
      executeOutgoing pathPrefix first ++ executeOutgoing pathPrefix second := by
  induction first with
  | nil => rfl
  | cons name rest ih => simp [executeOutgoing, ih, List.append_assoc]

/-- Unknown gateways produce an error dialog effect and processing continues.
No axiom asserting a successful MATLAB execution is needed. -/
theorem unknown_incoming_continues (dataBits oobBits : Nat)
    (pathPrefix name : String) (rest : List String)
    (h : findGatewaySuffix name incomingSuffixes = none) :
    executeIncoming dataBits oobBits pathPrefix (name :: rest) =
      .diagnostic name :: executeIncoming dataBits oobBits pathPrefix rest := by
  simp [executeIncoming, incomingGatewayOps, h]

theorem unknown_outgoing_continues (pathPrefix name : String) (rest : List String)
    (h : findGatewaySuffix name outgoingSuffixes = none) :
    executeOutgoing pathPrefix (name :: rest) =
      .diagnostic name :: executeOutgoing pathPrefix rest := by
  simp [executeOutgoing, outgoingGatewayOps, h]

/-- All converter updates precede all gateway effects, including diagnostics. -/
theorem callback_update_order (demux : Demux) (pathPrefix : String)
    (incoming outgoing : List String) :
    executeCallback demux pathPrefix incoming outgoing =
      .setWidth "convert_tx_data" (64 / demuxValue demux) ::
      .setWidth "convert_tx_outofband" (8 / demuxValue demux) ::
      (executeIncoming (64 / demuxValue demux) (8 / demuxValue demux) pathPrefix incoming ++
       executeOutgoing pathPrefix outgoing) := by
  simp [executeCallback]

def sourceIncomingNames : List String :=
  ["xps_library_IO_xaui_rx_almost_full", "xps_library_IO_xaui_rx_data",
   "xps_library_IO_xaui_rx_empty", "xps_library_IO_xaui_rx_linkdown",
   "xps_library_IO_xaui_rx_outofband", "xps_library_IO_xaui_rx_valid",
   "xps_library_IO_xaui_tx_full"]

def sourceOutgoingNames : List String :=
  ["xps_library_IO_xaui_rx_get", "xps_library_IO_xaui_rx_reset",
   "xps_library_IO_xaui_tx_data", "xps_library_IO_xaui_tx_outofband",
   "xps_library_IO_xaui_tx_valid"]

/-- Independent explicit callback itinerary for the archived 12 gateways. -/
def sourceCallbackContract (demux : Demux) (pathPrefix : String) : List CallbackOp :=
  [.setWidth "convert_tx_data" (64 / demuxValue demux),
   .setWidth "convert_tx_outofband" (8 / demuxValue demux),
   .rename "xps_library_IO_xaui_rx_almost_full" (clearName (pathPrefix ++ "_" ++ "rx_almost_full")),
   .setWidth "xps_library_IO_xaui_rx_data" (64 / demuxValue demux),
   .rename "xps_library_IO_xaui_rx_data" (clearName (pathPrefix ++ "_" ++ "rx_data")),
   .rename "xps_library_IO_xaui_rx_empty" (clearName (pathPrefix ++ "_" ++ "rx_empty")),
   .rename "xps_library_IO_xaui_rx_linkdown" (clearName (pathPrefix ++ "_" ++ "rx_linkdown")),
   .setWidth "xps_library_IO_xaui_rx_outofband" (8 / demuxValue demux),
   .rename "xps_library_IO_xaui_rx_outofband" (clearName (pathPrefix ++ "_" ++ "rx_outofband")),
   .rename "xps_library_IO_xaui_rx_valid" (clearName (pathPrefix ++ "_" ++ "rx_valid")),
   .rename "xps_library_IO_xaui_tx_full" (clearName (pathPrefix ++ "_" ++ "tx_full")),
   .rename "xps_library_IO_xaui_rx_get" (clearName (pathPrefix ++ "_" ++ "rx_get")),
   .rename "xps_library_IO_xaui_rx_reset" (clearName (pathPrefix ++ "_" ++ "rx_reset")),
   .rename "xps_library_IO_xaui_tx_data" (clearName (pathPrefix ++ "_" ++ "tx_data")),
   .rename "xps_library_IO_xaui_tx_outofband" (clearName (pathPrefix ++ "_" ++ "tx_outofband")),
   .rename "xps_library_IO_xaui_tx_valid" (clearName (pathPrefix ++ "_" ++ "tx_valid"))]

/-- Closed evaluation of the ordered suffix tests on the archived gateways. -/
theorem source_incoming_suffixes :
    findGatewaySuffix "xps_library_IO_xaui_rx_almost_full" incomingSuffixes =
      some "rx_almost_full" ∧
    findGatewaySuffix "xps_library_IO_xaui_rx_data" incomingSuffixes = some "rx_data" ∧
    findGatewaySuffix "xps_library_IO_xaui_rx_empty" incomingSuffixes = some "rx_empty" ∧
    findGatewaySuffix "xps_library_IO_xaui_rx_linkdown" incomingSuffixes =
      some "rx_linkdown" ∧
    findGatewaySuffix "xps_library_IO_xaui_rx_outofband" incomingSuffixes =
      some "rx_outofband" ∧
    findGatewaySuffix "xps_library_IO_xaui_rx_valid" incomingSuffixes = some "rx_valid" ∧
    findGatewaySuffix "xps_library_IO_xaui_tx_full" incomingSuffixes = some "tx_full" := by
  decide

theorem source_outgoing_suffixes :
    findGatewaySuffix "xps_library_IO_xaui_rx_get" outgoingSuffixes = some "rx_get" ∧
    findGatewaySuffix "xps_library_IO_xaui_rx_reset" outgoingSuffixes = some "rx_reset" ∧
    findGatewaySuffix "xps_library_IO_xaui_tx_data" outgoingSuffixes = some "tx_data" ∧
    findGatewaySuffix "xps_library_IO_xaui_tx_outofband" outgoingSuffixes =
      some "tx_outofband" ∧
    findGatewaySuffix "xps_library_IO_xaui_tx_valid" outgoingSuffixes = some "tx_valid" := by
  decide

theorem callback_source_complete (demux : Demux) (pathPrefix : String) :
    executeCallback demux pathPrefix sourceIncomingNames sourceOutgoingNames =
      sourceCallbackContract demux pathPrefix := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := source_incoming_suffixes
  obtain ⟨o1, o2, o3, o4, o5⟩ := source_outgoing_suffixes
  simp [executeCallback, executeIncoming, executeOutgoing, incomingGatewayOps,
    outgoingGatewayOps, sourceIncomingNames, sourceOutgoingNames, sourceCallbackContract,
    i1, i2, i3, i4, i5, i6, i7, o1, o2, o3, o4, o5]

theorem callback_source_operation_count (demux : Demux) (pathPrefix : String) :
    (executeCallback demux pathPrefix sourceIncomingNames sourceOutgoingNames).length = 16 := by
  rw [callback_source_complete]
  rfl

theorem names_path_and_separators :
    clearName "//design//xaui block___rx_data" = "design_xaui_block_rx_data" := by decide

theorem names_leading_digit_preserved : clearName "7/xaui_rx_data" = "7_xaui_rx_data" := by
  decide

theorem names_empty_prefix_productive : clearName "_rx_data" = "rx_data" := by decide

theorem names_not_injective :
    "a-b_rx_data" ≠ "a/b_rx_data" ∧
    clearName "a-b_rx_data" = clearName "a/b_rx_data" := by decide

theorem direction_mismatch_diagnostic :
    outgoingGatewayOps "design/xaui" "old_rx_data" = [.diagnostic "old_rx_data"] ∧
    incomingGatewayOps 64 8 "design/xaui" "old_tx_data" = [.diagnostic "old_tx_data"] := by
  have hOut : findGatewaySuffix "old_rx_data" outgoingSuffixes = none := by decide
  have hIn : findGatewaySuffix "old_tx_data" incomingSuffixes = none := by decide
  simp [outgoingGatewayOps, incomingGatewayOps, hOut, hIn]

theorem diagnostic_does_not_abort_witness :
    executeOutgoing "demo" ["invalid", "old_tx_valid"] =
      [.diagnostic "invalid", .rename "old_tx_valid" "demo_tx_valid"] := by
  have hInvalid : findGatewaySuffix "invalid" outgoingSuffixes = none := by decide
  have hValid : findGatewaySuffix "old_tx_valid" outgoingSuffixes = some "tx_valid" := by
    decide
  have hName : clearName "demo_tx_valid" = "demo_tx_valid" := by decide
  simp [executeOutgoing, outgoingGatewayOps, hInvalid, hValid, hName]

end CasperLean.Blocks.Xaui

namespace CasperLean.Blocks.Xaui
namespace Simulink
open Casper.Simulink

def portType : Format → Casper.HW.Ty
  | .boolean => flagTy
  | .unsigned w => unsignedTy w

def inputs (c : Config) : Ports := ⟨InputPort, portType ∘ inputFormat c, false⟩
def outputs (c : Config) : Ports := ⟨OutputPort, portType ∘ outputFormat c, false⟩

def readPins {c : Config} (x : PortFrame (inputs c)) : Inputs :=
  fun p => some (integerSample (x.data p).toNat)

/-- The graph interpreter lives in the sibling graph module. Its public
projection and the corresponding receive law travel together. -/
structure Runner where
  run : Config → (Nat → Inputs) → Nat → OutputPort → Option Int
  receive : ∀ c x t p, run c x t p = some 0

def block (runner : Runner) (c : Config) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => ⟨fun p => BitVec.ofInt _ ((runner.run c (readPins ∘ x) t p).getD 0), false⟩⟩

theorem spec (runner : Runner) (c : Config) (path : String) :
    (∀ x t p, ((block runner c).run x t).data p = 0) ∧
    executeCallback c.demux path sourceIncomingNames sourceOutgoingNames =
      sourceCallbackContract c.demux path := by
  refine ⟨fun x t p => ?_, callback_source_complete c.demux path⟩
  change BitVec.ofInt _ ((runner.run c (readPins ∘ x) t p).getD 0) = _
  rw [runner.receive c (readPins ∘ x) t p]
  simp

end Simulink
end CasperLean.Blocks.Xaui
