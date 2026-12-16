/- Source-shaped, clock-enabled register-bank semantics for cmult.
   This is a typed circuit interpreter, not Netlist.run.  No vendor execution
   equivalence or desired output behavior is assumed. -/
import CasperLean.Blocks.CmultFamilyConfig

namespace Casper.CmultFamily

abbrev Stream (α : Type) := Nat → Option α
abbrev Enable := Nat → Bool

/-- A bank of d simultaneous clock-enabled registers, initially unobserved.
Depth zero is a combinational wire. At a rising edge every enabled register
loads the previous register's pre-edge value. -/
def registers (enable : Enable) (input : Stream α) : Nat → Nat → Option α
  | 0, t => input t
  | _ + 1, 0 => none
  | d + 1, t + 1 => if enable t then registers enable input d t
      else registers enable input (d + 1) t

/-- Independent event history: newest admitted clock first. Payloads do not
participate, so identical words cannot conceal loss, duplication or reordering. -/
def admissions (enable : Enable) : Nat → List Nat
  | 0 => []
  | t + 1 => if enable t then t :: admissions enable t else admissions enable t

def serviceIndex (depth : Nat) (enable : Enable) (t : Nat) : Option Nat :=
  match depth with
  | 0 => some t
  | d + 1 => (admissions enable t)[d]?

theorem registers_history (enable : Enable) (input : Stream α) (depth t : Nat) :
    registers enable input depth t = (serviceIndex depth enable t).bind input := by
  induction t generalizing depth with
  | zero => cases depth <;> simp [registers, serviceIndex, admissions]
  | succ t ih =>
    cases depth with
    | zero => rfl
    | succ d =>
      by_cases h : enable t = true
      · cases d <;> simp [registers, serviceIndex, admissions, h, ih]
      · simp [registers, serviceIndex, admissions, h, ih]

theorem registers_history_fun (enable : Enable) (input : Stream α) (depth : Nat) :
    registers enable input depth = fun t => (serviceIndex depth enable t).bind input := by
  funext t
  exact registers_history enable input depth t

theorem registers_initial (enable : Enable) (input : Stream α) (depth : Nat) :
    registers enable input (depth + 1) 0 = none := rfl

theorem registers_step (enable : Enable) (input : Stream α) (depth t : Nat) :
    registers enable input (depth + 1) (t + 1) =
      if enable t then registers enable input depth t
      else registers enable input (depth + 1) t := rfl

theorem registers_hold (enable : Enable) (input : Stream α) (depth t : Nat)
    (h : enable t = false) :
    registers enable input (depth + 1) (t + 1) =
      registers enable input (depth + 1) t := by simp [registers, h]

theorem registers_map (enable : Enable) (input : Stream α) (f : α → β)
    (depth t : Nat) :
    registers enable (fun s => (input s).map f) depth t =
      (registers enable input depth t).map f := by
  rw [registers_history, registers_history]
  cases serviceIndex depth enable t <;> rfl

/-- The infinite state of a bank is its prefix of d physical register cells. -/
def bankState (depth : Nat) (enable : Enable) (input : Stream α) (t : Nat) : List (Option α) :=
  (List.range depth).map (fun k => registers enable input (k + 1) t)

theorem bankState_shape (depth : Nat) (enable : Enable) (input : Stream α) (t : Nat) :
    (bankState depth enable input t).length = depth := by simp [bankState]

theorem bankState_initial (depth : Nat) (enable : Enable) (input : Stream α) :
    bankState depth enable input 0 = List.replicate depth none := by
  have h : ∀ l : List Nat, l.map (fun _ => (none : Option α)) =
      List.replicate l.length none := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simpa only [List.map_cons, List.length_cons, List.replicate_succ]
        using congrArg (List.cons none) ih
  simpa [bankState, registers] using h (List.range depth)

theorem bankState_hold (depth : Nat) (enable : Enable) (input : Stream α) (t : Nat)
    (h : enable t = false) :
    bankState depth enable input (t + 1) = bankState depth enable input t := by
  simp [bankState, registers, h]

def always : Enable := fun _ => true

theorem registers_clock (input : Stream α) (depth t : Nat) :
    registers always input depth t = if depth ≤ t then input (t - depth) else none := by
  induction t generalizing depth with
  | zero => cases depth <;> simp [registers]
  | succ t ih =>
    cases depth with
    | zero => simp [registers]
    | succ d => simp [registers, always, ih, Nat.succ_le_succ_iff]

theorem serviceIndex_clock (depth t : Nat) :
    serviceIndex depth always t = if depth ≤ t then some (t - depth) else none := by
  have h := registers_history always (fun s => some s) depth t
  simpa [registers_clock] using h.symm

def clockEnable (delay : Nat) (enable : Enable) (t : Nat) : Bool :=
  if delay ≤ t then enable (t - delay) else false

inductive Control where
  | free
  | port
  | delay (cycles : Nat) (input : Control)
  deriving DecidableEq, Repr

/-- Control wires use free-running Delay primitives; they do not stall. -/
def evalControl (enable : Enable) : Control → Enable
  | .free => always
  | .port => enable
  | .delay n c => fun t => (registers always
      (fun s => some (evalControl enable c s)) n t).getD false

theorem evalControl_delay (enable : Enable) (c : Control) (n t : Nat) :
    evalControl enable (.delay n c) t = clockEnable n (evalControl enable c) t := by
  simp only [evalControl, registers_clock, clockEnable]
  split <;> rfl

theorem evalControl_delay_fun (enable : Enable) (c : Control) (n : Nat) :
    evalControl enable (.delay n c) = clockEnable n (evalControl enable c) := by
  funext t
  exact evalControl_delay enable c n t

theorem evalControl_free (enable : Enable) : evalControl enable .free = always := rfl
theorem evalControl_port (enable : Enable) : evalControl enable .port = enable := rfl

structure RegisterStage where
  depth : Nat
  control : Control
  deriving DecidableEq, Repr

structure Circuit where
  parameters : Params
  input : RegisterStage
  products : RegisterStage
  interstage : RegisterStage
  sums : RegisterStage
  conversion : RegisterStage
  valid : Option Control

/-- Free-running interstage storage and common-CE vendor storage have
different controls. Only one is instantiated at positive depth. -/
@[local simp] def arithmeticControl (p : Params) : Control :=
  if p.async then .delay 0 (if p.pipelinedEnable then .free else .port) else .free

@[local simp] theorem evalControl_choose (b : Bool) (x y : Control) (e : Enable) :
    evalControl e (if b then x else y) =
      if b then evalControl e x else evalControl e y := by split <;> rfl

@[local simp] theorem clock_wire (e : Enable) : clockEnable 0 e = e := by
  funext t
  simp [clockEnable]

def generate (p : Params) : Circuit :=
  let productsValid := Control.delay (p.inputDelay + p.mulDelay + p.extraDelay) .port
  let sumsValid := Control.delay p.addDelay productsValid
  { parameters := p
    input := ⟨p.inputDelay, .free⟩
    products := ⟨p.mulDelay, arithmeticControl p⟩
    interstage := ⟨p.extraDelay, .free⟩
    sums := ⟨p.addDelay, arithmeticControl p⟩
    conversion := ⟨p.convertDelay, arithmeticControl p⟩
    valid := if p.async && p.pipelinedEnable then
        some (.delay p.convertDelay sumsValid) else none }

/-- A common-CE product Delay replaces the free-running pipeline. -/
def productBank (c : Circuit) : RegisterStage :=
  if c.parameters.commonCE then ⟨c.interstage.depth, c.products.control⟩ else c.interstage

structure Packet (α : Type) where
  origin : Nat
  value : α
  deriving DecidableEq, Repr

def Packet.map (f : α → β) (p : Packet α) : Packet β := ⟨p.origin, f p.value⟩

abbrev InputWords := Nat × Nat
abbrev ProductWords := Sum (Products Int) (Products Nat)
abbrev SumWords := Sum (Int × Int) (Nat × Nat)
abbrev ResultWord := Except ArithmeticError Nat

/-- Four separate full-precision product nodes. -/
def multiplyNodes (p : Params) (words : InputWords) : ProductWords :=
  if p.floatingPoint then
    let f := p.floatFormat
    let a := unpackComplex f.width words.1
    let b := unpackComplex f.width words.2
    .inr ⟨mulFloat f a.1 b.1, mulFloat f a.2 b.2,
      mulFloat f a.2 b.1, mulFloat f a.1 b.2⟩
  else
    let a := unpackComplex p.widthA words.1
    let b := unpackComplex p.widthB words.2
    .inl (fourProducts (signedDecode p.widthA a.1) (signedDecode p.widthA a.2)
      (signedDecode p.widthB b.1) (signedDecode p.widthB b.2))

def addNodes (p : Params) : ProductWords → SumWords
  | .inl products => .inl (combineProducts p.conjugated products)
  | .inr products => .inr
      (if p.conjugated then
        (addFloat p.floatFormat products.rr products.ii,
         subFloat p.floatFormat products.ir products.ri)
       else
        (subFloat p.floatFormat products.rr products.ii,
         addFloat p.floatFormat products.ir products.ri))

def outputNodes (p : Params) : SumWords → ResultWord
  | .inl sums => do
      let real ← convertFixed p.quantization p.overflow p.outWidth
        (p.pointA + p.pointB) p.outPoint sums.1
      let imag ← convertFixed p.quantization p.overflow p.outWidth
        (p.pointA + p.pointB) p.outPoint sums.2
      pure (packComplex p.outWidth real imag)
  | .inr sums => .ok (packComplex p.floatFormat.width sums.1 sums.2)

/-- Independent pointwise public numerical contract.  Fixed outputs use the
mathematical quantization/overflow specification, not outputNodes. -/
def arithmeticSpec (p : Params) (words : InputWords) : ResultWord :=
  if p.floatingPoint then
    let sums := floatingComplex p.floatFormat p.conjugated words.1 words.2
    .ok (packComplex p.floatFormat.width sums.1 sums.2)
  else
    let a := unpackComplex p.widthA words.1
    let b := unpackComplex p.widthB words.2
    let sums := complexIntSpec p.conjugated
      (signedDecode p.widthA a.1) (signedDecode p.widthA a.2)
      (signedDecode p.widthB b.1) (signedDecode p.widthB b.2)
    do
      let real ← convertFixedSpec p.quantization p.overflow p.outWidth
        (p.pointA + p.pointB) p.outPoint sums.1
      let imag ← convertFixedSpec p.quantization p.overflow p.outWidth
        (p.pointA + p.pointB) p.outPoint sums.2
      pure (packComplex p.outWidth real imag)

theorem arithmetic_composition (p : Params) (words : InputWords) :
    outputNodes p (addNodes p (multiplyNodes p words)) = arithmeticSpec p words := by
  unfold multiplyNodes arithmeticSpec
  split
  · simp only [addNodes, outputNodes, floatingComplex]
  · simp only [addNodes, outputNodes, four_products_complex_contract,
      convertFixed_eq_spec]

def runStage (enable : Enable) (stage : RegisterStage) (input : Stream α) : Stream α :=
  registers (evalControl enable stage.control) input stage.depth

def mapStream (f : α → β) (input : Stream α) : Stream β := fun t => (input t).map f

/-- The validity bit travelling with a sum is the bit at its input clock.
Only flagged fixed conversions discard invalid sums. -/
def discardSum (p : Params) (enable : Enable) (n : Nat) : Bool :=
  p.async && p.pipelinedEnable && !p.floatingPoint && p.overflow == .flagError && !enable n

def guardedOutput (p : Params) (e : Enable) (x : Packet SumWords) : Packet ResultWord :=
  ⟨x.origin, outputNodes p (if discardSum p e x.origin then .inl (0, 0) else x.value)⟩

def executeData (c : Circuit) (input : Stream InputWords) (enable : Enable) :
    Stream (Packet ResultWord) :=
  let stamped := fun t => (input t).map (fun value => Packet.mk t value)
  let replicated := runStage enable c.input stamped
  let products := runStage enable c.products
    (mapStream (Packet.map (multiplyNodes c.parameters)) replicated)
  let piped := runStage enable (productBank c) products
  let sums := runStage enable c.sums
    (mapStream (Packet.map (addNodes c.parameters)) piped)
  runStage enable c.conversion
    (mapStream (guardedOutput c.parameters enable) sums)

def executeValid (c : Circuit) (enable : Enable) (t : Nat) : Option Bool :=
  c.valid.map (fun control => evalControl enable control t)

/-- The numerical value and the optional public sideband are separate: dvalid
is the literal control wire, not a fabricated assertion of payload presence. -/
structure Observation where
  data : Option (Packet ResultWord)
  dvalid : Option Bool
  deriving DecidableEq, Repr

def execute (c : Circuit) (input : Stream InputWords) (enable : Enable) (t : Nat) : Observation :=
  ⟨executeData c input enable t, executeValid c enable t⟩

/-- Public controls, defined from parameter equations independently of Control
syntax, circuit generation, and the register interpreter. -/
def multiplierEnable (p : Params) (enable : Enable) : Enable :=
  if p.async then (if p.pipelinedEnable then always else enable) else always

def adderEnable (p : Params) (enable : Enable) : Enable :=
  if p.async then (if p.pipelinedEnable then always else enable) else always

def converterEnable (p : Params) (enable : Enable) : Enable :=
  if p.async then (if p.pipelinedEnable then always else enable) else always

def inputOrigin (p : Params) (enable : Enable) (t : Nat) : Option Nat := do
  let conversionClock ← serviceIndex p.convertDelay (converterEnable p enable) t
  let additionClock ← serviceIndex p.addDelay (adderEnable p enable) conversionClock
  let pipelineClock ← serviceIndex p.extraDelay (multiplierEnable p enable) additionClock
  let multiplicationClock ← serviceIndex p.mulDelay (multiplierEnable p enable) pipelineClock
  serviceIndex p.inputDelay always multiplicationClock

def dataSpec (p : Params) (input : Stream InputWords) (enable : Enable) (t : Nat) :
    Option (Packet ResultWord) :=
  (inputOrigin p enable t).bind fun origin =>
    (input origin).map fun value =>
      ⟨origin, arithmeticSpec p
        (if discardSum p enable origin then (0, 0) else value)⟩

def validSpec (p : Params) (enable : Enable) (t : Nat) : Option Bool :=
  if p.async && p.pipelinedEnable then some (clockEnable p.dataClockDelay enable t) else none

theorem generated_controls (p : Params) (enable : Enable) :
    evalControl enable (generate p).input.control = always ∧
    evalControl enable (generate p).products.control = multiplierEnable p enable ∧
    evalControl enable (generate p).interstage.control = always ∧
    evalControl enable (generate p).sums.control = adderEnable p enable ∧
    evalControl enable (generate p).conversion.control = converterEnable p enable := by
  refine ⟨rfl, ?_, rfl, ?_, ?_⟩
  · cases h : p.async <;>
      simp [generate, h, multiplierEnable, evalControl_delay_fun,
        evalControl_free, evalControl_port]
  · cases h : p.async <;>
      simp [generate, h, adderEnable, evalControl_delay_fun,
        evalControl_free, evalControl_port]
  · cases h : p.async <;>
      simp [generate, h, converterEnable, evalControl_delay_fun,
        evalControl_free, evalControl_port]

theorem productBank_contract (p : Params) (e : Enable) :
    (productBank (generate p)).depth = p.extraDelay ∧
    evalControl e (productBank (generate p)).control = multiplierEnable p e := by
  unfold productBank
  cases h : p.async <;> cases k : p.pipelinedEnable <;>
    simp [generate, Params.commonCE, h, k, multiplierEnable, evalControl_free, evalControl_port, evalControl_delay_fun]

theorem guarded_arithmetic (p : Params) (e : Enable) (n : Nat) (v : InputWords) :
    guardedOutput p e ⟨n, addNodes p (multiplyNodes p v)⟩ =
    ⟨n, arithmeticSpec p (if discardSum p e n then (0, 0) else v)⟩ := by
  unfold guardedOutput
  cases h : discardSum p e n
  · simp [arithmetic_composition]
  · have hf : p.floatingPoint = false := by
      simp [discardSum] at h
      exact h.1.1.2
    simp only [ite_true, ← arithmetic_composition, multiplyNodes, hf, Bool.false_eq_true,
      ite_false, addNodes]
    simp [fourProducts, combineProducts, unpackComplex, signedDecode]

theorem executeData_contract (p : Params) (input : Stream InputWords)
    (enable : Enable) (t : Nat) :
    executeData (generate p) input enable t = dataSpec p input enable t := by
  have controls := generated_controls p enable
  simp only [executeData, runStage, show (generate p).parameters = p from rfl,
    controls.1, controls.2.1, (productBank_contract p enable).1, (productBank_contract p enable).2,
    controls.2.2.2.1, controls.2.2.2.2]
  simp only [registers_history_fun, generate, dataSpec, inputOrigin]
  delta mapStream
  simp [Option.bind_assoc, Option.map_bind, Option.map_map,
    Packet.map, Function.comp_def, guarded_arithmetic]

theorem clockEnable_compose (a b : Nat) (e : Enable) :
    clockEnable b (clockEnable a e) = clockEnable (a + b) e := by
  funext t
  unfold clockEnable
  split <;> split <;> try split
  all_goals first | rfl | omega | congr 1; omega

theorem executeValid_contract (p : Params) (enable : Enable) (t : Nat) :
    executeValid (generate p) enable t = validSpec p enable t := by
  simp only [executeValid, generate, validSpec]
  split <;> simp [evalControl_delay_fun, clockEnable_compose, evalControl_port,
    Params.dataClockDelay]

theorem complete_contract (p : Params) (input : Stream InputWords)
    (enable : Enable) (t : Nat) :
    execute (generate p) input enable t =
      ⟨dataSpec p input enable t, validSpec p enable t⟩ := by
  simp [execute, executeData_contract, executeValid_contract]

/-- Finite observations are prefixes of the same unbounded execution. -/
def run (p : Params) (input : Stream InputWords) (enable : Enable) (length : Nat) :
    List Observation := (List.range length).map (execute (generate p) input enable)

theorem run_shape (p : Params) (input : Stream InputWords) (enable : Enable) (length : Nat) :
    (run p input enable length).length = length := by simp [run]

theorem run_contract (p : Params) (input : Stream InputWords) (enable : Enable) (length : Nat) :
    run p input enable length = (List.range length).map
      (fun t => Observation.mk (dataSpec p input enable t) (validSpec p enable t)) := by
  unfold run
  congr 1
  funext t
  exact complete_contract p input enable t

end Casper.CmultFamily
