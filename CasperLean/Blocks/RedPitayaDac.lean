import Std

/-!
Source-shaped gateway interpreter and resolved mask callback for the exact
`xps_library/DACs/red_pitaya_dac` entry.  The two public popup choices are 10 and
14.  Finite fixed-point samples are exact dyadics, with arbitrary signed
numerators and arbitrary fractional precision.  No MATLAB evaluator or vendor
primitive implementation is hidden in these definitions.
-/
namespace CasperLean.RedPitayaDac

inductive Mode where
  | bits10 | bits14
  deriving DecidableEq, Repr

def bits : Mode → Nat
  | .bits10 => 10
  | .bits14 => 14

def libraryDefault : Mode := .bits10

/-- Domain adapter for the popup, not a claim that the MATLAB callback validates
arbitrary edited parameter strings. The callback below passes those through. -/
def resolveMode (n : Int) : Option Mode :=
  if n = 10 then some .bits10 else if n = 14 then some .bits14 else none

structure Sample where
  numerator : Int
  fractionalBits : Nat
  deriving DecidableEq, Repr

def scale (x : Sample) : Int := (2 : Int) ^ x.fractionalBits

/-- Truncate discards low binary places: Euclidean division by a positive
power of two rounds negative nonintegers downward, not toward zero. -/
def quantize (x : Sample) : Int := x.numerator / scale x

def convert (m : Mode) (x : Sample) : BitVec (bits m) :=
  BitVec.ofInt (bits m) (quantize x)

/-- The two Boolean converters have already resolved their input datatypes.
Both Boolean values are quantified; reset and valid do not gate the data
converters or Gateway Outs. -/
structure Inputs where
  reset : Bool
  valid : Bool
  dataI : Sample
  dataQ : Sample
  deriving DecidableEq, Repr

structure GatewayResult (m : Mode) where
  reset : Bool
  valid : Bool
  dataI : BitVec (bits m)
  dataQ : BitVec (bits m)
  deriving DecidableEq, Repr

inductive NodeId where
  | resetIn | validIn | iIn | qIn
  | resetCast | validCast | iCast | qCast
  | resetOut | validOut | iOut | qOut
  deriving DecidableEq, Repr

def sourceSid : NodeId → Nat
  | .resetIn => 2617 | .validIn => 2941 | .iIn => 2944 | .qIn => 2947
  | .resetCast => 2619 | .validCast => 2942 | .iCast => 2945 | .qCast => 2948
  | .resetOut => 2620 | .validOut => 2943 | .iOut => 2946 | .qOut => 2949

inductive Primitive where
  | resetInput | validInput | iInput | qInput
  | boolConvert | dataConvert | gateway
  deriving DecidableEq, Repr

structure Node where
  id : NodeId
  primitive : Primitive
  inputs : List NodeId
  deriving DecidableEq, Repr

def circuit : List Node :=
  [⟨.resetIn, .resetInput, []⟩, ⟨.validIn, .validInput, []⟩,
   ⟨.iIn, .iInput, []⟩, ⟨.qIn, .qInput, []⟩,
   ⟨.resetCast, .boolConvert, [.resetIn]⟩,
   ⟨.validCast, .boolConvert, [.validIn]⟩,
   ⟨.iCast, .dataConvert, [.iIn]⟩, ⟨.qCast, .dataConvert, [.qIn]⟩,
   ⟨.resetOut, .gateway, [.resetCast]⟩,
   ⟨.validOut, .gateway, [.validCast]⟩,
   ⟨.iOut, .gateway, [.iCast]⟩, ⟨.qOut, .gateway, [.qCast]⟩]

inductive Value (m : Mode) where
  | sample (x : Sample)
  | flag (x : Bool)
  | word (x : BitVec (bits m))
  deriving DecidableEq, Repr

abbrev Environment (m : Mode) := NodeId → Option (Value m)

def writeValue {m : Mode} (env : Environment m) (id : NodeId)
    (v : Option (Value m)) : Environment m :=
  fun q => if q = id then v else env q

def evalPrimitive (m : Mode) (i : Inputs) :
    Primitive → List (Option (Value m)) → Option (Value m)
  | .resetInput, [] => some (.flag i.reset)
  | .validInput, [] => some (.flag i.valid)
  | .iInput, [] => some (.sample i.dataI)
  | .qInput, [] => some (.sample i.dataQ)
  | .boolConvert, [some (.flag x)] => some (.flag x)
  | .dataConvert, [some (.sample x)] => some (.word (convert m x))
  | .gateway, [some (.flag x)] => some (.flag x)
  | .gateway, [some (.word x)] => some (.word x)
  | _, _ => none

def evalNode (m : Mode) (i : Inputs) (env : Environment m) (n : Node) : Environment m :=
  writeValue env n.id (evalPrimitive m i n.primitive (n.inputs.map env))

def runGraph (m : Mode) (i : Inputs) : Environment m :=
  circuit.foldl (evalNode m i) (fun _ => none)

/-- Evaluates all twelve source-mapped nodes; `none` signals an interpreter
sort/arity error, not HDL X or a validity bit. -/
def runGateway (m : Mode) (i : Inputs) : Option (GatewayResult m) :=
  match runGraph m i .resetOut, runGraph m i .validOut,
      runGraph m i .iOut, runGraph m i .qOut with
  | some (.flag r), some (.flag v), some (.word x), some (.word y) =>
      some ⟨r, v, x, y⟩
  | _, _, _, _ => none

structure Observation (m : Mode) where
  event : Nat
  value : GatewayResult m
  deriving DecidableEq, Repr

def runStream (m : Mode) (input : Nat → Inputs) (t : Nat) : Option (Observation m) :=
  (runGateway m (input t)).map (fun value => ⟨t, value⟩)

def runPrefix (m : Mode) (input : Nat → Inputs) (n : Nat) : List (Option (Observation m)) :=
  (List.range n).map (runStream m input)

inductive Signal where
  | reset | valid | dataI | dataQ
  deriving DecidableEq, Repr

def suffix : Signal → String
  | .reset => "dac_reset_in"
  | .valid => "dac_data_valid_in"
  | .dataI => "dac0_data_i_in"
  | .dataQ => "dac1_data_q_in"

def converterSuffix : Signal → String
  | .reset => "convert_dac_reset_in"
  | .valid => "convert_dac_data_valid_in"
  | .dataI => "convert_dac0_data_i_in"
  | .dataQ => "convert_dac1_data_q_in1"

/-- Kernel-reducible character suffix test for the callback's four literal
regular-expression suffixes. No vendor regular-expression engine is invoked. -/
def hasSuffix (name tail : String) : Bool :=
  name.toList.reverse.take tail.toList.length == tail.toList.reverse

def classifyGateway (name : String) : Option Signal :=
  if hasSuffix name (suffix .reset) then some .reset else
  if hasSuffix name (suffix .valid) then some .valid else
  if hasSuffix name (suffix .dataI) then some .dataI else
  if hasSuffix name (suffix .dataQ) then some .dataQ else none

def classifyConverter (name : String) : Option Signal :=
  if hasSuffix name (converterSuffix .dataI) then some .dataI else
  if hasSuffix name (converterSuffix .dataQ) then some .dataQ else
  if hasSuffix name (converterSuffix .valid) then some .valid else
  if hasSuffix name (converterSuffix .reset) then some .reset else none

inductive Action where
  /-- clear_name is an external MATLAB string adapter; the semantic action
  retains its exact argument, rather than pretending to evaluate MATLAB. -/
  | rename (oldName clearNameArgument : String)
  | setWidth (name widthText : String)
  deriving DecidableEq, Repr

structure CallbackResult where
  actions : List Action
  error : Option String
  deriving DecidableEq, Repr

def convertActions (width : String) : List String → CallbackResult
  | [] => ⟨[], none⟩
  | name :: rest =>
      match classifyConverter name with
      | none => ⟨[], some name⟩
      | some .dataI | some .dataQ =>
          let tail := convertActions width rest
          ⟨.setWidth name width :: tail.actions, tail.error⟩
      | some .reset | some .valid => convertActions width rest

/-- Gateway validation/renaming runs before converter validation; actions before
an error are retained. Width text is copied verbatim, without invented guards. -/
def gatewayActions (blockName width : String) (converters : List String) :
    List String → CallbackResult
  | [] => convertActions width converters
  | name :: rest =>
      match classifyGateway name with
      | none => ⟨[], some name⟩
      | some s =>
          let tail := gatewayActions blockName width converters rest
          ⟨.rename name (blockName ++ "_" ++ suffix s) :: tail.actions, tail.error⟩

def callback (blockName width : String) (gateways converters : List String) : CallbackResult :=
  gatewayActions blockName width converters gateways

def canonicalGateways : List String :=
  [suffix .dataI, suffix .dataQ, suffix .valid, suffix .reset]

def canonicalConverters : List String :=
  [converterSuffix .dataI, converterSuffix .dataQ,
   converterSuffix .valid, converterSuffix .reset]

theorem graph_shape : circuit.length = 12 ∧
    circuit.map (fun n => sourceSid n.id) =
      [2617, 2941, 2944, 2947, 2619, 2942, 2945, 2948, 2620, 2943, 2946, 2949] := by
  decide

end CasperLean.RedPitayaDac
