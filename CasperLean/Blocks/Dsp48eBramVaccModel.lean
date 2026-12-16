import CasperLean.Blocks.Dsp48eBramVaccBasic
import CasperLean.Blocks.Dsp48eBramVaccMemory

namespace Casper.Dsp48eBramVacc

/-- Physical child state, sampled immediately before clock t.  RAM is read
before it is written; its two output registers and the DSP's two stages are
distinct.  No source reset/enable/ready port is added. -/
structure CircuitState where
  pulse : PulseState
  dsp : DspRegisters
  p : Nat
  ram : Ring Nat
  read0 : Nat
  read1 : Nat

def initial : CircuitState :=
  ⟨pulseInitial, dspInitial, 0, Ring.initial 0, 0, 0⟩

def outputBits (c : Config) (s : CircuitState) : Nat := trunc c.width s.read1
def outputValid (c : Config) (s : CircuitState) : Bool := pulseValid c s.pulse

def step (c : Config) (s : CircuitState) (x : Input) : CircuitState :=
  { pulse := pulseStep c s.pulse x.newAcc
    dsp := dspLoad c (outputBits c s) (outputValid c s) x
    p := dspAlu s.dsp
    ram := Ring.step c.ramPeriod s.ram (trunc 32 s.p)
    read0 := Ring.read c.ramPeriod s.ram
    read1 := s.read0 }

/-- The covered executable runner is this clocked represented circuit. -/
def run (c : Config) (xs : Nat → Input) : Nat → CircuitState
  | 0 => initial
  | t + 1 => step c (run c xs t) (xs t)

structure Observation where
  data : FixedOutput
  valid : Bool
  deriving DecidableEq, Repr

def observe (c : Config) (s : CircuitState) : Observation :=
  ⟨decode c (outputBits c s), outputValid c s⟩

def runPrefix (c : Config) (xs : Nat → Input) (horizon : Nat) : List Observation :=
  (List.range horizon).map (fun t => observe c (run c xs t))

theorem runPrefix_length (c : Config) (xs : Nat → Input) (horizon : Nat) :
    (runPrefix c xs horizon).length = horizon := by
  simp [runPrefix]

theorem runPrefix_get (c : Config) (xs : Nat → Input) (horizon t : Nat) (h : t < horizon) :
    (runPrefix c xs horizon)[t]? = some (observe c (run c xs t)) := by
  simp [runPrefix, h]

/-- The logical order in which stored/registered words will reach the output.
This is an abstraction of physical state, not the independent contract. -/
def queueView (c : Config) (s : CircuitState) (i : Nat) : Nat :=
  if i = 0 then trunc c.width s.read1
  else if i = 1 then trunc c.width s.read0
  else if i < c.ramPeriod + 2 then
    trunc c.width (Ring.view c.ramPeriod s.ram (i - 2))
  else if i = c.ramPeriod + 2 then trunc c.width s.p
  else trunc c.width (dspAlu s.dsp)

def combine (c : Config) (old input : Nat) (valid : Bool) : Nat :=
  trunc c.width (input + if valid then 0 else old)

theorem run_zero (c : Config) (xs : Nat → Input) : run c xs 0 = initial := rfl

theorem run_succ (c : Config) (xs : Nat → Input) (t : Nat) :
    run c xs (t + 1) = step c (run c xs t) (xs t) := rfl

theorem output_is_queue_head (c : Config) (s : CircuitState) :
    outputBits c s = queueView c s 0 := by simp [outputBits, queueView]

theorem public_metadata (c : Config) (s : CircuitState) :
    (observe c s).data.width = c.width ∧
    (observe c s).data.binaryPoint = c.binaryPoint ∧
    (observe c s).data.arithmetic = c.arithmetic ∧
    (observe c s).data.denominator = 2 ^ c.binaryPoint := by
  simp [observe, decode]

end Casper.Dsp48eBramVacc
