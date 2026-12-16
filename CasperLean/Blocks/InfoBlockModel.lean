import Std
import Init.Data.Rat.Basic
import CasperLean.Blocks.InfoBlockMetadata

/- Source-derived, executable metadata-only semantics. This is not Netlist.run:
   the source has no signal ports, children, wires, or stateful primitives.
   Literal info comments bypass MATLAB evaluation. Generic other-tag evaluation
   and num2str outcomes are explicit resolved inputs. -/
namespace Casper.InfoBlock

def sourceTag : String := "casper:info"
def maskType : String := "comment_block"
def parameterName : String := "info"
def maskEvaluate : Bool := false
def defaultInfo : String :=
  "Any information about this system\\nthat should be readable from software.\\nSee documentation."

structure Position where
  left : Rat
  top : Rat
  right : Rat
  bottom : Rat
  deriving DecidableEq, Repr

def defaultPosition : Position := ⟨40, 749, 230, 796⟩

/- The single stored mask value. Simulink's MaskValueString is not separate
   storage: it is the '|'-delimited view of the mask values, so it is derived
   below rather than stored as an independent field that could disagree. -/
structure EditorState where
  position : Position
  info : String
  deriving DecidableEq, Repr

/- MaskValueString view of the sole `info` value (one value, no delimiter added). -/
def maskValueString (s : EditorState) : String := s.info

structure TextDisplay where
  x : Rat
  y : Rat
  text : String
  deriving DecidableEq, Repr

/- MoveFcn writes `set_param(gcb, 'MaskValueString', txt)` with `txt = info`.
   Without '|', re-parsing the one-value view gives back `info` unchanged. A '|'
   in `info` is a Simulink MaskValueString delimiter: re-parsing would split the
   text into several values for a one-parameter mask, so that case is an explicit
   frontend boundary rather than a claimed preservation. -/
inductive MoveOutcome where
  | preserved (after : EditorState)
  | delimiterBoundary
  deriving DecidableEq, Repr

def move (s : EditorState) : MoveOutcome :=
  if '|' ∈ s.info.toList then .delimiterBoundary else .preserved s

/- Display drawing code reads `gcb`; that `gcb` is the drawn block and how a
   literal backslash-n renders are frontend boundaries (see the contract doc). -/
def display (s : EditorState) : TextDisplay :=
  ⟨10, (s.position.bottom - s.position.top) / 2, s.info⟩

structure SourceGraph where
  inputPorts : List String
  outputPorts : List String
  children : List String
  wires : List (String × String)
  deriving DecidableEq, Repr

def generate (_info : String) : SourceGraph :=
  { inputPorts := [], outputPorts := [], children := [], wires := [] }

inductive RuntimeError where
  | notAnEmptySubsystem
  deriving DecidableEq, Repr

/- A checked interpreter for the represented empty subsystem. Rejecting any
   nonempty drawing prevents this adapter from claiming semantics for circuits
   whose primitives are outside its domain. Samples are observations, not ports. -/
def executeTick (g : SourceGraph) : Except RuntimeError (List Unit) :=
  if g.inputPorts = [] ∧ g.outputPorts = [] ∧ g.children = [] ∧ g.wires = [] then
    .ok []
  else .error .notAnEmptySubsystem

def execute (g : SourceGraph) : Nat → Except RuntimeError (List (List Unit))
  | 0 => .ok []
  | n + 1 => do
    let sample ← executeTick g
    let tail ← execute g n
    pure (sample :: tail)

/- Whitespace in the resolved MATLAB character-vector model: HT, LF, VT,
   FF, CR, and space. Unicode strtrim and non-vector MATLAB values are explicit
   external frontend boundaries, not additional assumed validation. -/
def blankChar (c : Char) : Bool :=
  c = ' ' || c.toNat = 9 || c.toNat = 10 || c.toNat = 11 ||
    c.toNat = 12 || c.toNat = 13

def isBlank (s : String) : Bool := s.toList.all blankChar

def blankSentinel : String := "\"\""

def prepareText (s : String) : String :=
  if isBlank s then blankSentinel else s

/- Only `.chars` is reachable for `casper:info`: `get_param` on its `edit`
   parameter returns a char array. The repaired literal route bypasses generic
   preparation. `.numeric` and `.unsupported` are unreachable for this block
   and retained only for the generic helper's other-parameter branches. -/
inductive RawValue where
  | chars (text : String)
  | numeric (num2strText : String)
  | unsupported
  deriving DecidableEq, Repr

def preparedValue : RawValue → Option String
  | .chars s => some (prepareText s)
  | .numeric s => some s
  | .unsupported => none

inductive EvalOutcome where
  | failed
  | formatted (elementCount : Nat) (num2strText : String)
  deriving DecidableEq, Repr

abbrev Resolver := String → EvalOutcome

def bracketText (count : Nat) (s : String) : String :=
  if count > 1 then "[" ++ s ++ "]" else s

def collapseChars : Bool → List Char → List Char
  | _, [] => []
  | previousSpace, c :: cs =>
      if c = ' ' then
        if previousSpace then collapseChars true cs
        else c :: collapseChars true cs
      else c :: collapseChars false cs

def utf16Chars : List Char → Nat
  | [] => 0
  | c :: cs => (if c.toNat < 65536 then 1 else 2) + utf16Chars cs

def formattedChars (count : Nat) (s : String) : List Char :=
  collapseChars false (bracketText count s).toList

def selectText (original : String) : EvalOutcome → String
  | .failed => original
  | .formatted count text =>
      let candidate := formattedChars count text
      if candidate = [] ∨ utf16Chars candidate ≥ 100 then original
      else String.ofList candidate

structure GenericRequest where
  block : String
  tag : String
  value : RawValue
  deriving DecidableEq, Repr

inductive GenericError where
  | emptyTag
  | nonCharValue
  deriving DecidableEq, Repr

def genericMetadata (r : GenericRequest) (selected : String) : Metadata :=
  { block := parameterName, parentBlock := r.block, parentTag := r.tag, info := selected }

/- The retained generic helper models non-info parameters. Numeric and unsupported
   raw constructors remain outside the reachable text-only info mask domain. -/
def genericFallback (r : GenericRequest) (resolve : Resolver) :
    Except GenericError (List Metadata) :=
  match preparedValue r.value with
  | none => .error .nonCharValue
  | some prepared =>
      let selected := selectText prepared (resolve prepared)
      .ok [genericMetadata r selected]

/- The mask fixes the only parameter name to info. Source tag validation has
   priority. A reachable casper:info character value bypasses both strtrim
   blank substitution and evalin, returning exactly one unchanged literal. -/
def genericExport (r : GenericRequest) (resolve : Resolver) :
    Except GenericError (List Metadata) :=
  if r.tag = "" then .error .emptyTag
  else match r.value with
    | .chars text =>
        if r.tag = sourceTag then .ok [genericMetadata r text]
        else genericFallback r resolve
    | _ => genericFallback r resolve

end Casper.InfoBlock
