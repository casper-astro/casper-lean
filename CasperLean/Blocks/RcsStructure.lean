import CasperLean.Blocks.RcsPacking

/-! The named, topologically scheduled 22-node rcs circuit.  The evaluator here
is a small represented-circuit interpreter, not CasperLean.Core.Netlist.run.
Its input names and widths are checked against the pinned XML by the family
source checker.  Registers are combinational sampling endpoints in this file;
their resolved pipeline state is executed in RcsContract. -/

namespace Casper.Rcs

inductive Channel where
  | app | lib | user
  deriving DecidableEq

def channelName : Channel → String
  | .app => "app"
  | .lib => "lib"
  | .user => "user"

inductive NodeKind where
  | constant (value : Nat)
  | concat
  | mux
  | register
  deriving DecidableEq

structure InputRef where
  name : String
  width : Nat
  deriving DecidableEq

structure CircuitNode where
  name : String
  kind : NodeKind
  inputs : List InputRef
  width : Nat
  deriving DecidableEq

structure SectionNames where
  stem : String
  info : String
  mux : String
  concat : String
  register : String

def appNames : SectionNames := ⟨"app", "app_info", "Mux", "Concat", "app"⟩
def libNames : SectionNames := ⟨"lib", "app_info1", "Mux1", "Concat1", "lib"⟩

def constantNode (name : String) (width value : Nat) : CircuitNode :=
  ⟨name, .constant value, [], width⟩

def modeTimestampTag : Mode → Nat
  | .timestamp => 1
  | .git => 0
  | .svn => 0

def modeRevisionTag : Mode → Nat
  | .timestamp => 0
  | .git => 0
  | .svn => 1

def sectionNodes (n : SectionNames) (s : SectionValues) : List CircuitNode :=
  [constantNode (n.stem ++ "_rcs_type") 1 (modeRevisionTag s.mode),
   constantNode (n.stem ++ "_reserved") 1 0,
   constantNode (n.stem ++ "_dirty") 1 s.dirty.toNat,
   constantNode (n.stem ++ "_revision") 28 s.revision.toNat,
   constantNode (n.stem ++ "_timestamp") 31 (prepareTimestamp s.timestamp),
   constantNode (n.stem ++ "_type") 1 (modeTimestampTag s.mode),
   ⟨n.info, .concat,
      [⟨n.stem ++ "_rcs_type", 1⟩, ⟨n.stem ++ "_reserved", 1⟩,
       ⟨n.stem ++ "_dirty", 1⟩, ⟨n.stem ++ "_revision", 28⟩], 31⟩,
   ⟨n.mux, .mux,
      [⟨n.stem ++ "_type", 1⟩, ⟨n.info, 31⟩,
       ⟨n.stem ++ "_timestamp", 31⟩], 31⟩,
   ⟨n.concat, .concat, [⟨n.stem ++ "_type", 1⟩, ⟨n.mux, 31⟩], 32⟩,
   ⟨n.register, .register, [⟨n.concat, 32⟩], 32⟩]

def generatedGraph (c : RegisterValues) : List CircuitNode :=
  sectionNodes appNames c.app ++ sectionNodes libNames c.lib ++
  [constantNode "user_val" 32 c.user.toNat,
   ⟨"user", .register, [⟨"user_val", 32⟩], 32⟩]

abbrev CircuitEnv := List (String × Nat)

def readNode (env : CircuitEnv) (name : String) : Nat :=
  match env with
  | [] => 0
  | (key, value) :: rest => if name = key then value else readNode rest name

def concatValues (env : CircuitEnv) (ports : List InputRef) (acc : Nat := 0) : Nat :=
  match ports with
  | [] => acc
  | p :: ps => concatValues env ps (acc * 2 ^ p.width + readNode env p.name)

def evalNode (env : CircuitEnv) (node : CircuitNode) : Nat :=
  match node.kind with
  | .constant value => value
  | .concat => concatValues env node.inputs
  | .mux =>
      match node.inputs with
      | selector :: a :: b :: _ =>
          if readNode env selector.name = 0 then readNode env a.name else readNode env b.name
      | _ => 0
  | .register =>
      match node.inputs with
      | input :: _ => readNode env input.name
      | [] => 0

def executeGraph : List CircuitNode → CircuitEnv → CircuitEnv
  | [], env => env
  | node :: rest, env => executeGraph rest ((node.name, evalNode env node) :: env)

def circuitWord (c : RegisterValues) (channel : Channel) : Nat :=
  readNode (executeGraph (generatedGraph c) []) (channelName channel)

def inputsAvailable : List CircuitNode → List String → Bool
  | [], _ => true
  | node :: rest, names =>
      node.inputs.all (fun input => names.contains input.name) &&
      !(names.contains node.name) && inputsAvailable rest (node.name :: names)

def graphWires (nodes : List CircuitNode) : List (String × String × Nat) :=
  nodes.flatMap (fun node => node.inputs.zipIdx |>.map
    (fun (input, index) => (input.name, node.name, index + 1)))

def sourceWires : List (String × String × Nat) :=
  [("app_rcs_type", "app_info", 1), ("app_reserved", "app_info", 2),
   ("app_dirty", "app_info", 3), ("app_revision", "app_info", 4),
   ("app_type", "Mux", 1), ("app_info", "Mux", 2), ("app_timestamp", "Mux", 3),
   ("app_type", "Concat", 1), ("Mux", "Concat", 2), ("Concat", "app", 1),
   ("lib_rcs_type", "app_info1", 1), ("lib_reserved", "app_info1", 2),
   ("lib_dirty", "app_info1", 3), ("lib_revision", "app_info1", 4),
   ("lib_type", "Mux1", 1), ("app_info1", "Mux1", 2), ("lib_timestamp", "Mux1", 3),
   ("lib_type", "Concat1", 1), ("Mux1", "Concat1", 2), ("Concat1", "lib", 1),
   ("user_val", "user", 1)]

def publicInputNames : List String := []
def publicOutputNames : List String := []
def publicControlNames : List String := []

structure RegisterParameters where
  direction : String
  ioDelay : Nat
  fieldName : String
  width : Nat
  binaryPoint : Int
  signed : Bool
  simulationPort : Bool
  samplePeriod : Nat
  deriving DecidableEq

def sourceRegisterParameters : RegisterParameters :=
  ⟨"To Processor", 0, "reg", 32, 0, false, true, 1⟩

theorem source_structure_complete (c : RegisterValues) :
    (generatedGraph c).length = 22 ∧
    graphWires (generatedGraph c) = sourceWires ∧
    sourceWires.length = 21 ∧
    inputsAvailable (generatedGraph c) [] = true ∧
    publicInputNames = [] ∧ publicOutputNames = [] ∧ publicControlNames = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem register_parameters_complete :
    sourceRegisterParameters.direction = "To Processor" ∧
    sourceRegisterParameters.ioDelay = 0 ∧
    sourceRegisterParameters.width = 32 ∧
    sourceRegisterParameters.binaryPoint = 0 ∧
    sourceRegisterParameters.signed = false ∧
    sourceRegisterParameters.simulationPort = true ∧
    sourceRegisterParameters.fieldName = "reg" ∧
    sourceRegisterParameters.samplePeriod = 1 := by
  decide

theorem channel_names_injective (a b : Channel) : channelName a = channelName b ↔ a = b := by
  cases a <;> cases b <;> simp [channelName]

theorem graph_word_complete (c : RegisterValues) (channel : Channel) :
    circuitWord c channel =
      (match channel with
      | .app => evalSection c.app
      | .lib => evalSection c.lib
      | .user => c.user.toNat) := by
  have htimestamp (m : Mode) : modeTimestampTag m = timestampTag m := by
    cases m <;> rfl
  have hrevision (m : Mode) : modeRevisionTag m = revisionType m := by
    cases m <;> rfl
  cases channel <;>
    simp [circuitWord, channelName, generatedGraph, sectionNodes, appNames, libNames,
      constantNode, executeGraph, evalNode, readNode, concatValues,
      evalSection, evalRevisionPayload, concatBits, mux2, htimestamp, hrevision]

end Casper.Rcs
