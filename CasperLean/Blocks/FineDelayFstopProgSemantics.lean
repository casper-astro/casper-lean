import CasperLean.Blocks.FineDelayFstopProg
import CasperLean.Blocks.FineDelayFstopProgControl

/-! The specialized cycle interpreter for the source's six pipeline banks.
Control registers/counters are interpreted by `Control.step`.  Values below
carry ghost input-clock/lane identities; these tags are not physical ports. -/
namespace Casper.Blocks.FineDelayFstopProg

structure Event (α : Type) where
  clock : Nat
  lane : Nat
  payload : α
  deriving DecidableEq, Repr

def Event.map {α β : Type} (f : α → β) (x : Event α) : Event β :=
  ⟨x.clock, x.lane, f x.payload⟩

def tag (clock lane : Nat) (x : Option ComplexWord) : Option (Event ComplexWord) :=
  x.map (fun z => ⟨clock, lane, z⟩)

structure Signals where
  fraction : Nat → Nat
  fringe : Nat → Nat

structure Pipeline where
  fraction : Pipe Nat 3
  fringe : Pipe Nat 2
  phase : Pipe Nat 2
  lookup : Pipe Complex 2
  data : Pipe (Option (Event ComplexWord)) 7
  multiply : Pipe (Option (Event Products)) 2

def pipelineInit : Pipeline :=
  ⟨pipeInit 3 0, pipeInit 2 0, pipeInit 2 0, pipeInit 2 zeroComplex,
    pipeInit 7 none, pipeInit 2 none⟩

def phaseSum (thetaBits a b : Nat) : Nat := (a + b) % modulus thetaBits

def multiplyEvent (c : Config) (a : Complex)
    (x : Option (Event ComplexWord)) : Option (Event Products) :=
  x.map (Event.map (fun w => products (decode c.fftBits w) a))

def pipelineStep (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (s : Pipeline) (fraction fringe : Nat) (clock lane : Nat)
    (x : Option ComplexWord) : Pipeline :=
  { fraction := pipePush s.fraction fraction
    fringe := pipePush s.fringe fringe
    phase := pipePush s.phase (phaseSum c.thetaBits (pipeOut s.fraction) (pipeOut s.fringe))
    lookup := pipePush s.lookup (coefficient table (pipeOut s.phase))
    data := pipePush s.data (tag clock lane x)
    multiply := pipePush s.multiply (multiplyEvent c (pipeOut s.lookup) (pipeOut s.data)) }

def pipelineRun (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (s : Signals) (lane : Nat) (x : Nat → Option ComplexWord) : Nat → Pipeline
  | 0 => pipelineInit
  | t + 1 => pipelineStep c table (pipelineRun c table s lane x t)
      (s.fraction t) (s.fringe t) t lane (x t)

def outputEvent (c : Config) (x : Event Products) : Event ComplexWord :=
  x.map (fun p => convert c.fftBits c.sineCosBits (combine p))

def pipelineOutput (c : Config) (s : Pipeline) : Option (Event ComplexWord) :=
  (pipeOut s.multiply).map (outputEvent c)

/- Independent wire traces are clock functions, not executions of pipelineStep.
Their recurrence-free delay equations also describe startup. -/
def phaseWire (c : Config) (s : Signals) (t : Nat) : Nat :=
  phaseSum c.thetaBits (delay 3 0 s.fraction t) (delay 2 0 s.fringe t)

def lookupWire (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (s : Signals) (t : Nat) : Complex :=
  coefficient table (delay 2 0 (phaseWire c s) t)

def multiplyWire (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (s : Signals) (lane : Nat) (x : Nat → Option ComplexWord) (t : Nat) :
    Option (Event Products) :=
  multiplyEvent c (delay 2 zeroComplex (lookupWire c table s) t)
    (delay 7 none (fun k => tag k lane (x k)) t)

theorem pipeline_fraction (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (s : Signals) (lane t : Nat) (x : Nat → Option ComplexWord) :
    (pipelineRun c table s lane x t).fraction = pipeRun 3 0 s.fraction t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [pipelineRun, pipelineStep, pipeRun, ih]

theorem pipeline_fringe (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (s : Signals) (lane t : Nat) (x : Nat → Option ComplexWord) :
    (pipelineRun c table s lane x t).fringe = pipeRun 2 0 s.fringe t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [pipelineRun, pipelineStep, pipeRun, ih]

theorem pipeline_data (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (s : Signals) (lane t : Nat) (x : Nat → Option ComplexWord) :
    (pipelineRun c table s lane x t).data =
      pipeRun 7 none (fun k => tag k lane (x k)) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [pipelineRun, pipelineStep, pipeRun, ih]

theorem pipeline_phase (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (s : Signals) (lane t : Nat) (x : Nat → Option ComplexWord) :
    (pipelineRun c table s lane x t).phase = pipeRun 2 0 (phaseWire c s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [pipelineRun, pipelineStep, pipeRun, ih]
    rw [pipeline_fraction, pipeline_fringe, pipeRun_out, pipeRun_out]
    rfl

theorem pipeline_lookup (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (s : Signals) (lane t : Nat) (x : Nat → Option ComplexWord) :
    (pipelineRun c table s lane x t).lookup =
      pipeRun 2 zeroComplex (lookupWire c table s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [pipelineRun, pipelineStep, pipeRun, ih]
    rw [pipeline_phase, pipeRun_out]
    rfl

theorem pipeline_multiply (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (s : Signals) (lane t : Nat) (x : Nat → Option ComplexWord) :
    (pipelineRun c table s lane x t).multiply =
      pipeRun 2 none (multiplyWire c table s lane x) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [pipelineRun, pipelineStep, pipeRun, ih]
    rw [pipeline_lookup, pipeline_data, pipeRun_out, pipeRun_out]
    rfl

theorem pipeline_clock_contract (c : Config)
    (table : Table c.thetaBits c.sineCosBits) (s : Signals)
    (lane t : Nat) (x : Nat → Option ComplexWord) :
    pipelineOutput c (pipelineRun c table s lane x t) =
      (delay 2 none (multiplyWire c table s lane x) t).map (outputEvent c) := by
  unfold pipelineOutput
  rw [pipeline_multiply, pipeRun_out]

/-- The independent, public sample-index formula, including the source's
one-clock displacement between fractional and fringe phase paths. -/
def samplePhase (c : Config) (s : Signals) (j : Nat) : Nat :=
  (s.fraction j + s.fringe (j + 1)) % modulus c.thetaBits

def sampleValue (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (s : Signals) (j : Nat) (x : ComplexWord) : ComplexWord :=
  convert c.fftBits c.sineCosBits
    (complexProduct (decode c.fftBits x) (coefficient table (samplePhase c s j)))

def sampleContract (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (s : Signals) (lane : Nat) (x : Nat → Option ComplexWord) (t : Nat) :
    Option (Event ComplexWord) :=
  if 9 ≤ t then (x (t - 9)).map
    (fun w => ⟨t - 9, lane, sampleValue c table s (t - 9) w⟩)
  else none

theorem pipeline_full_contract (c : Config)
    (table : Table c.thetaBits c.sineCosBits) (s : Signals)
    (lane t : Nat) (x : Nat → Option ComplexWord) :
    pipelineOutput c (pipelineRun c table s lane x t) =
      sampleContract c table s lane x t := by
  rw [pipeline_clock_contract]
  by_cases ht : 9 ≤ t
  · have h2 : 2 ≤ t := by omega
    have h7 : 7 ≤ t - 2 := by omega
    have h22 : 2 ≤ t - 2 := by omega
    have h24 : 2 ≤ t - 2 - 2 := by omega
    have h36 : 3 ≤ t - 2 - 2 - 2 := by omega
    have h26 : 2 ≤ t - 2 - 2 - 2 := by omega
    have e9 : t - 2 - 7 = t - 9 := by omega
    have ef : t - 2 - 2 - 2 - 3 = t - 9 := by omega
    have eg : t - 2 - 2 - 2 - 2 = t - 9 + 1 := by omega
    simp [sampleContract, ht, delay, h2, multiplyWire, h7, h22, lookupWire,
      h24, phaseWire, h36, h26, e9, ef, eg, multiplyEvent, tag, outputEvent,
      Event.map, sampleValue, samplePhase, phaseSum, four_product_contract,
      Option.map_map, Function.comp_def]
  · by_cases h2 : 2 ≤ t
    · have h7 : ¬ 7 ≤ t - 2 := by omega
      simp [sampleContract, ht, delay, h2, multiplyWire, h7, multiplyEvent]
    · simp [sampleContract, ht, delay, h2]

end Casper.Blocks.FineDelayFstopProg
