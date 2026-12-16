import CasperLean.Blocks.Cmult4bitSlArithmetic

/-!
Resolved, sample-indexed circuit semantics for the saved SID 146 graph.
The state has four independent product register banks and two independent
sum register banks. Registers outside each configured finite bank are absent.
Optional values and origin tags are proof instrumentation, not physical ports.
-/

namespace Casper.Cmult4bitSl

structure Config where
  multLatency : Nat
  addLatency : Nat
  deriving DecidableEq

def totalLatency (c : Config) : Nat := c.multLatency + c.addLatency

def libraryDefault : Config := ⟨1, 0⟩

/-- This is the resolved model's domain check, not a MATLAB initializer. -/
def resolveLatencies (m a : Int) : Option Config :=
  if 0 ≤ m ∧ 0 ≤ a then some ⟨m.toNat, a.toNat⟩ else none

theorem resolveLatencies_nat (m a : Nat) :
    resolveLatencies m a = some ⟨m, a⟩ := by
  simp [resolveLatencies]

theorem resolveLatencies_nonnegative (m a : Int) (hm : 0 ≤ m) (ha : 0 ≤ a) :
    resolveLatencies m a = some ⟨m.toNat, a.toNat⟩ := by
  simp [resolveLatencies, hm, ha]

theorem resolveLatencies_negative (m a : Int) (h : m < 0 ∨ a < 0) :
    resolveLatencies m a = none := by
  unfold resolveLatencies
  split
  next h' => omega
  next => rfl

theorem resolveLatencies_rejected_iff (m a : Int) :
    resolveLatencies m a = none ↔ m < 0 ∨ a < 0 := by
  unfold resolveLatencies
  split
  next h => simp; omega
  next h => simp; omega

theorem configuration_partition (c : Config) :
    (c.multLatency = 0 ∧ c.addLatency = 0) ∨
    (0 < c.multLatency ∧ c.addLatency = 0) ∨
    (c.multLatency = 0 ∧ 0 < c.addLatency) ∨
    (0 < c.multLatency ∧ 0 < c.addLatency) := by
  omega

structure Sample (α : Type) where
  origin : Nat
  value : α
  deriving DecidableEq

def mapSample (f : α → β) (x : Option (Sample α)) : Option (Sample β) :=
  x.map fun e => ⟨e.origin, f e.value⟩

/-- Wiring joins values only from the same sample event. -/
def zipSample (f : α → β → γ) (x : Option (Sample α))
    (y : Option (Sample β)) : Option (Sample γ) :=
  match x, y with
  | some e, some d =>
      if e.origin = d.origin then some ⟨e.origin, f e.value d.value⟩ else none
  | _, _ => none

abbrev RegisterBank (α : Type) := Nat → Option α

def emptyBank : RegisterBank α := fun _ => none

def shiftBank (depth : Nat) (bank : RegisterBank α) (input : Option α) :
    RegisterBank α := fun k =>
  if k < depth then
    match k with
    | 0 => input
    | j + 1 => bank j
  else none

def readBank (depth : Nat) (bank : RegisterBank α) (input : Option α) : Option α :=
  match depth with
  | 0 => input
  | j + 1 => bank j

/-- Actual recursive execution of a finite bank, with initially absent stages. -/
def bankAt (depth : Nat) (input : Nat → Option α) : Nat → RegisterBank α
  | 0 => emptyBank
  | t + 1 => shiftBank depth (bankAt depth input t) (input t)

structure ProductEvents where
  ac : Option (Sample Int)
  bd : Option (Sample Int)
  ad : Option (Sample Int)
  bc : Option (Sample Int)

structure SumEvents where
  real : Option (Sample Int)
  imag : Option (Sample Int)

structure ProductState where
  ac : RegisterBank (Sample Int)
  bd : RegisterBank (Sample Int)
  ad : RegisterBank (Sample Int)
  bc : RegisterBank (Sample Int)

structure MachineState where
  products : ProductState
  realRegs : RegisterBank (Sample Int)
  imagRegs : RegisterBank (Sample Int)

def initialProducts : ProductState := ⟨emptyBank, emptyBank, emptyBank, emptyBank⟩

def initialState : MachineState := ⟨initialProducts, emptyBank, emptyBank⟩

def productInputs (input : Option (Sample Input)) : ProductEvents :=
  ⟨mapSample (fun v => (multiplyChildren v).ac) input,
   mapSample (fun v => (multiplyChildren v).bd) input,
   mapSample (fun v => (multiplyChildren v).ad) input,
   mapSample (fun v => (multiplyChildren v).bc) input⟩

def productOutputs (c : Config) (s : ProductState)
    (input : Option (Sample Input)) : ProductEvents :=
  ⟨readBank c.multLatency s.ac (productInputs input).ac,
   readBank c.multLatency s.bd (productInputs input).bd,
   readBank c.multLatency s.ad (productInputs input).ad,
   readBank c.multLatency s.bc (productInputs input).bc⟩

def sumInputs (p : ProductEvents) : SumEvents :=
  ⟨zipSample (fun ac bd => ac - bd) p.ac p.bd,
   zipSample (fun bc ad => bc + ad) p.bc p.ad⟩

def advanceProducts (c : Config) (s : ProductState)
    (input : Option (Sample Input)) : ProductState :=
  ⟨shiftBank c.multLatency s.ac (productInputs input).ac,
   shiftBank c.multLatency s.bd (productInputs input).bd,
   shiftBank c.multLatency s.ad (productInputs input).ad,
   shiftBank c.multLatency s.bc (productInputs input).bc⟩

def advance (c : Config) (s : MachineState)
    (input : Option (Sample Input)) : MachineState :=
  ⟨advanceProducts c s.products input,
   shiftBank c.addLatency s.realRegs (sumInputs (productOutputs c s.products input)).real,
   shiftBank c.addLatency s.imagRegs (sumInputs (productOutputs c s.products input)).imag⟩

def observe (c : Config) (s : MachineState)
    (input : Option (Sample Input)) : Option (Sample Output) :=
  zipSample Output.mk
    (readBank c.addLatency s.realRegs (sumInputs (productOutputs c s.products input)).real)
    (readBank c.addLatency s.imagRegs (sumInputs (productOutputs c s.products input)).imag)

def inputAt (input : Nat → Option Input) (t : Nat) : Option (Sample Input) :=
  (input t).map fun v => ⟨t, v⟩

def productsAt (c : Config) (input : Nat → Option Input) (t : Nat) : ProductState :=
  ⟨bankAt c.multLatency (fun k => (productInputs (inputAt input k)).ac) t,
   bankAt c.multLatency (fun k => (productInputs (inputAt input k)).bd) t,
   bankAt c.multLatency (fun k => (productInputs (inputAt input k)).ad) t,
   bankAt c.multLatency (fun k => (productInputs (inputAt input k)).bc) t⟩

def sumsAt (c : Config) (input : Nat → Option Input) (t : Nat) : SumEvents :=
  sumInputs (productOutputs c (productsAt c input t) (inputAt input t))

def stateAt (c : Config) (input : Nat → Option Input) (t : Nat) : MachineState :=
  ⟨productsAt c input t,
   bankAt c.addLatency (fun k => (sumsAt c input k).real) t,
   bankAt c.addLatency (fun k => (sumsAt c input k).imag) t⟩

def run (c : Config) (input : Nat → Option Input) (t : Nat) : Option (Sample Output) :=
  observe c (stateAt c input t) (inputAt input t)

/-- Independent public contract: one mathematical product at the original index. -/
def traceSpec (c : Config) (input : Nat → Option Input) (t : Nat) :
    Option (Sample Output) :=
  if totalLatency c ≤ t then
    (input (t - totalLatency c)).map fun v =>
      ⟨t - totalLatency c, multiplySpec v⟩
  else none

theorem stateAt_zero (c : Config) (input : Nat → Option Input) :
    stateAt c input 0 = initialState := by
  rfl

theorem stateAt_step (c : Config) (input : Nat → Option Input) (t : Nat) :
    stateAt c input (t + 1) = advance c (stateAt c input t) (inputAt input t) := by
  rfl

/-- Sequential execution of the whole circuit, one sample transition at a time. -/
def machineAt (c : Config) (input : Nat → Option Input) : Nat → MachineState
  | 0 => initialState
  | t + 1 => advance c (machineAt c input t) (inputAt input t)

def execute (c : Config) (input : Nat → Option Input) (t : Nat) :
    Option (Sample Output) :=
  observe c (machineAt c input t) (inputAt input t)

theorem machineAt_eq_stateAt (c : Config) (input : Nat → Option Input) (t : Nat) :
    machineAt c input t = stateAt c input t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [machineAt, ih, stateAt_step]

theorem execute_eq_run (c : Config) (input : Nat → Option Input) (t : Nat) :
    execute c input t = run c input t := by
  unfold execute run
  rw [machineAt_eq_stateAt]

theorem machineAt_unique (c : Config) (input : Nat → Option Input)
    (states : Nat → MachineState) (init : states 0 = initialState)
    (step : ∀ t, states (t + 1) = advance c (states t) (inputAt input t)) (t : Nat) :
    states t = machineAt c input t := by
  induction t with
  | zero => exact init
  | succ t ih => rw [step, ih, machineAt]

def runPrefix (c : Config) (input : Nat → Option Input) (n : Nat) :
    List (Option (Sample Output)) :=
  (List.range n).map (run c input)

/-- An inherited finite shape is interpreted lane by lane, without a scalar restriction. -/
def runLanes {n : Nat} (c : Config) (input : Nat → Option (Fin n → Input))
    (t : Nat) : Fin n → Option (Sample Output) :=
  fun lane => run c (fun k => (input k).map fun values => values lane) t

end Casper.Cmult4bitSl
