import CasperLean.Blocks.GpioBidirStructure

namespace Casper.GpioBidir

/- A four-state, strength-free digital abstraction.  `floating` is a physical
   high-impedance level in this model; it is not an absent Lean sample. -/
inductive Logic where
  | zero | one | floating | unknown
  deriving DecidableEq

abbrev Bus (w : Nat) := Fin w → Logic

def logicOfBool (b : Bool) : Logic := if b then .one else .zero

def resolve (internal external : Logic) : Logic :=
  match internal, external with
  | .floating, b => b
  | a, .floating => a
  | .zero, .zero => .zero
  | .one, .one => .one
  | _, _ => .unknown

def triState (direction data : Logic) : Logic :=
  match direction with
  | .zero => data
  | .one => .floating
  | .floating => .unknown
  | .unknown => .unknown

def constantBus (w : Nat) (level : Logic) : Bus w := fun _ => level

def driveBus {w : Nat} (direction : Logic) (data : Bus w) : Bus w :=
  fun i => triState direction (data i)

def resolveBus {w : Nat} (internal external : Bus w) : Bus w :=
  fun i => resolve (internal i) (external i)

theorem resolve_floating_left (a : Logic) : resolve .floating a = a := by
  cases a <;> rfl

theorem resolve_floating_right (a : Logic) : resolve a .floating = a := by
  cases a <;> rfl

theorem resolve_commutative (a b : Logic) : resolve a b = resolve b a := by
  cases a <;> cases b <;> rfl

theorem release_receives_external {w : Nat} (data external : Bus w) :
    resolveBus (driveBus .one data) external = external := by
  funext i
  exact resolve_floating_left (external i)

theorem uncontended_drive {w : Nat} (data : Bus w) :
    resolveBus (driveBus .zero data) (constantBus w .floating) = data := by
  funext i
  exact resolve_floating_right (data i)

theorem opposite_drives_contend :
    resolve .zero .one = .unknown ∧ resolve .one .zero = .unknown := by
  constructor <;> rfl

/- Input metadata is retained to state exactly what Reinterpret erases. -/
structure RawSample where
  width : Nat
  bits : BitVec width
  signed : Bool
  binaryPoint : Int

def reinterpretSample (x : RawSample) : RawSample :=
  { x with signed := false, binaryPoint := 0 }

def convertWord (w : Nat) (x : RawSample) : BitVec w :=
  BitVec.ofNat w x.bits.toNat

def wordBus {w : Nat} (x : BitVec w) : Bus w :=
  fun i => logicOfBool (x.getLsbD i.val)

def convertBus (w : Nat) (x : RawSample) : Bus w := wordBus (convertWord w x)

theorem reinterpret_preserves_bits (x : RawSample) :
    (reinterpretSample x).width = x.width ∧
    (reinterpretSample x).bits = x.bits ∧
    (reinterpretSample x).signed = false ∧
    (reinterpretSample x).binaryPoint = 0 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem metadata_erased (w : Nat) (x : RawSample) (signed : Bool) (point : Int) :
    convertWord w { x with signed := signed, binaryPoint := point } =
      convertWord w x := rfl

theorem reinterpret_conversion (w : Nat) (x : RawSample) :
    convertBus w (reinterpretSample x) = convertBus w x := rfl

theorem numerical_modulo (w : Nat) (x : RawSample) :
    (convertWord w x).toNat = x.bits.toNat % (2 ^ w) := by
  simp [convertWord]

theorem numerical_no_wrap (w : Nat) (x : RawSample) (h : x.bits.toNat < 2 ^ w) :
    (convertWord w x).toNat = x.bits.toNat := by
  rw [numerical_modulo]
  exact Nat.mod_eq_of_lt h

theorem numerical_bit (w : Nat) (x : RawSample) (i : Fin w) :
    convertBus w x i = logicOfBool ((BitVec.ofNat w x.bits.toNat).getLsbD i.val) := rfl

structure Input where
  din : RawSample
  inNotOut : Bool

/- CASPER does not initialize these registers.  Every four-state startup is
   represented.  Event tags begin absent because no public input edge has run. -/
structure Initial (w : Nat) where
  tx : Bus w
  direction : Logic
  rx : Bus w

structure State (w : Nat) where
  tx : Bus w
  direction : Logic
  rx : Bus w
  txEvent : Option Nat
  directionEvent : Option Nat
  rxEvent : Option Nat
  rxTxEvent : Option Nat
  rxDirectionEvent : Option Nat

def initialState {w : Nat} (initial : Initial w) : State w :=
  ⟨initial.tx, initial.direction, initial.rx, none, none, none, none, none⟩

/- A released internal driver contributes no transmitted-data event to the
   sampled pad.  Direction and pad-sampling events remain independently tagged. -/
def activeDataEvent (direction : Logic) (event : Option Nat) : Option Nat :=
  if direction = .one then none else event

/- `absent` only denotes an ill-typed or unconnected interpreter edge.  Source
   data paths are proved present below; physical X and Z use Logic explicitly. -/
inductive Signal (w : Nat) where
  | raw (sample : RawSample)
  | bus (value : Bus w)
  | control (value : Logic)
  | absent

def reinterpretSignal {w : Nat} : Signal w → Signal w
  | .raw x => .raw (reinterpretSample x)
  | .control x => .control x
  | _ => .absent

def signalBus {w : Nat} : Signal w → Bus w
  | .bus x => x
  | _ => constantBus w .unknown

def signalControl {w : Nat} : Signal w → Logic
  | .control x => x
  | _ => .unknown

def signalConverted {w : Nat} : Signal w → Bus w
  | .raw x => convertBus w x
  | _ => constantBus w .unknown

/- A fuel-bounded evaluator for the represented graph.  The fixed fuel 8 in
   circuitStep exceeds the longest source combinational path.  Register
   primitives expose old state; they do not recursively evaluate their input. -/
def evalNode (c : Circuit) (s : State c.width) (input : Input) :
    Nat → Node → Signal c.width
  | 0, _ => .absent
  | fuel + 1, node =>
    let incoming := match c.driver node with
      | none => Signal.absent
      | some parent => evalNode c s input fuel parent
    match c.primitive node with
    | .publicInput =>
      if node = .din then .raw input.din
      else if node = .direction then .control (logicOfBool input.inNotOut)
      else .absent
    | .reinterpret => reinterpretSignal incoming
    | .unsignedConvert => .bus s.tx
    | .booleanConvert => .control s.direction
    | .gatewayOut => incoming
    | .gatewayIn => .bus s.rx
    | .publicOutput => incoming

def incomingSignal (c : Circuit) (s : State c.width) (input : Input)
    (node : Node) : Signal c.width :=
  match c.driver node with
  | none => .absent
  | some parent => evalNode c s input 8 parent

def loadData (c : Circuit) (s : State c.width) (input : Input) : Bus c.width :=
  if c.dataLatency = 1 ∧ c.dataUnsigned = true ∧ c.dataBinaryPoint = 0 ∧
      c.dataWrap = true ∧ c.reinterpretBits = true then
    signalConverted (incomingSignal c s input .convertData)
  else constantBus c.width .unknown

def loadDirection (c : Circuit) (s : State c.width) (input : Input) : Logic :=
  if c.directionLatency = 1 ∧ c.globalDirection = true then
    signalControl (incomingSignal c s input .convertDirection)
  else .unknown

def samplePad (c : Circuit) (s : State c.width) (input : Input)
    (external : Bus c.width) : Bus c.width :=
  resolveBus
    (driveBus (signalControl (evalNode c s input 8 .gatewayDirection))
      (signalBus (evalNode c s input 8 .gatewayData))) external

def loadReceive (c : Circuit) (s : State c.width) (input : Input)
    (external : Bus c.width) : Bus c.width :=
  if c.receiveLatency = 1 ∧ c.sampleEveryEdge = true ∧
      c.hasReset = false ∧ c.hasEnablePort = false then
    samplePad c s input external
  else constantBus c.width .unknown

def circuitStep (c : Circuit) (s : State c.width) (input : Input)
    (external : Bus c.width) (edge : Nat) : State c.width :=
  ⟨loadData c s input, loadDirection c s input, loadReceive c s input external,
    some edge, some edge, some edge,
    activeDataEvent (signalControl (evalNode c s input 8 .gatewayDirection)) s.txEvent,
    s.directionEvent⟩

theorem source_graph_values (w : Nat) (s : State w) (input : Input) :
    evalNode (sourceCircuit w) s input 8 .gatewayData = .bus s.tx ∧
    evalNode (sourceCircuit w) s input 8 .gatewayDirection = .control s.direction ∧
    evalNode (sourceCircuit w) s input 8 .dout = .bus s.rx ∧
    incomingSignal (sourceCircuit w) s input .convertData =
      .raw (reinterpretSample input.din) ∧
    incomingSignal (sourceCircuit w) s input .convertDirection =
      .control (logicOfBool input.inNotOut) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem source_step (w : Nat) (s : State w) (input : Input)
    (external : Bus w) (edge : Nat) :
    circuitStep (sourceCircuit w) s input external edge =
      ⟨convertBus w input.din, logicOfBool input.inNotOut,
        resolveBus (driveBus s.direction s.tx) external,
        some edge, some edge, some edge, activeDataEvent s.direction s.txEvent,
        s.directionEvent⟩ := rfl

def run {w : Nat} (initial : Initial w) (inputs : Nat → Input)
    (external : Nat → Bus w) : Nat → State w
  | 0 => initialState initial
  | edge + 1 => circuitStep (sourceCircuit w) (run initial inputs external edge)
      (inputs edge) (external edge) edge

/- Only positive, dimension-matched configurations enter the represented
   digital circuit. Invalid widths and mismatched dimensions are hard errors. -/
inductive ConfiguredResult (w : Nat) where
  | executed (state : State w)
  | rejected (error : BackendError)

def runConfigured (c : Config) (initial : Initial c.bitwidth.toNat)
    (inputs : Nat → Input) (external : Nat → Bus c.bitwidth.toNat) (edge : Nat) :
    ConfiguredResult c.bitwidth.toNat :=
  match backendPlan c with
  | .error error => .rejected error
  | .ok _ => .executed (run initial inputs external edge)

structure Output (w : Nat) where
  dout : Bus w
  drive : Bus w
  pad : Bus w
  dinGateway : Bus w
  directionGateway : Logic
  dataEvent : Option Nat
  directionEvent : Option Nat
  sampleEvent : Option Nat
  sampledDataEvent : Option Nat
  sampledDirectionEvent : Option Nat

def observe {w : Nat} (s : State w) (external : Bus w) : Output w :=
  ⟨s.rx, driveBus s.direction s.tx,
    resolveBus (driveBus s.direction s.tx) external, s.tx, s.direction,
    s.txEvent, s.directionEvent, s.rxEvent, s.rxTxEvent, s.rxDirectionEvent⟩

theorem run_initial {w : Nat} (initial : Initial w) (inputs : Nat → Input)
    (external : Nat → Bus w) : run initial inputs external 0 = initialState initial := rfl

theorem receive_every_edge {w : Nat} (initial : Initial w) (inputs : Nat → Input)
    (external : Nat → Bus w) (edge : Nat) :
    (run initial inputs external (edge + 1)).rx =
      resolveBus (driveBus (run initial inputs external edge).direction
        (run initial inputs external edge).tx) (external edge) := rfl

theorem output_shape {w : Nat} (s : State w) (external : Bus w) :
    (List.ofFn (observe s external).dout).length = w ∧
    (List.ofFn (observe s external).drive).length = w ∧
    (List.ofFn (observe s external).pad).length = w := by
  simp

end Casper.GpioBidir
