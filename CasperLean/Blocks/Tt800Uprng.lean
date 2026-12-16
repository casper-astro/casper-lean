import CasperLean.Blocks.Tt800UprngStructure

/-! Synchronous resolved circuit for the pinned static TT800 subsystem.

Every field is the current output of a source register or delay bank. `step`
uses only old fields, so all registers update simultaneously. The concrete
Fibonacci convention is part of this Lean primitive model; its correspondence
to the external Xilinx LFSR implementation is explicitly outside the proof.
-/
namespace Casper.Blocks.Tt800Uprng

abbrev Word := BitVec 32

structure Input where
  seed : Word
  ld : Bool
  deriving DecidableEq

def defaultSeed : Word := BitVec.ofNat 32 sourceDefaultSeed
def twistConstant : Word := BitVec.ofNat 32 sourceTwistConstant
def temperMaskB : Word := BitVec.ofNat 32 sourceTemperMaskB
def temperMaskC : Word := BitVec.ofNat 32 sourceTemperMaskC

/-- Concrete right-shifting Fibonacci primitive with polynomial C0000401.
The least significant bit has index zero. No nonzero-seed premise is used. -/
def fibonacci (x : Word) : Word :=
  (x >>> 1) |||
    (if Bool.xor (Bool.xor (x.getLsbD 0) (x.getLsbD 10))
          (Bool.xor (x.getLsbD 30) (x.getLsbD 31))
     then (0x80000000 : Word) else 0)

def selectedTwist (x : Word) : Word :=
  if x.getLsbD 0 then twistConstant else 0

def twist (x : Word) : Word := (x >>> 1) ^^^ selectedTwist x

def temperFirst (x : Word) : Word := x ^^^ ((x <<< 7) &&& temperMaskB)

/-- The source has exactly these two stages, without a final right shift. -/
def temper (x : Word) : Word :=
  temperFirst x ^^^ ((temperFirst x <<< 15) &&& temperMaskC)

/-- Source Register primitive: synchronous reset has priority over enable. -/
def boolRegister (data enable reset old : Bool) : Bool :=
  if reset then false else if enable then data else old

/-- Index zero is the newest stage, index n-1 the oldest stage. -/
def shiftBank {α : Type} {n : Nat} (data : α) (old : Fin n → α) : Fin n → α :=
  fun i => if h : i.val = 0 then data else old ⟨i.val - 1, by omega⟩

structure State where
  lfsr : Word
  previousLd : Bool
  bootstrapDelay : Fin 25 → Bool
  bootstrap : Bool
  edgeDelay : Fin 24 → Bool
  extension : Bool
  seedEnable : Bool
  injected : Word
  delay15 : Fin 15 → Word
  delay7 : Fin 7 → Word
  tapDelay : Word
  shifted : Word
  twistMux : Word
  feedback : Word
  temperDelay : Word
  temperAnd : Word
  temperFirstReg : Word
  temperSecondDelay : Word
  temperSecondAnd : Word
  u : Word

def initialState (seed : Word) : State where
  lfsr := seed
  previousLd := false
  bootstrapDelay := fun _ => false
  bootstrap := false
  edgeDelay := fun _ => false
  extension := false
  seedEnable := false
  injected := 0
  delay15 := fun _ => 0
  delay7 := fun _ => 0
  tapDelay := 0
  shifted := 0
  twistMux := 0
  feedback := 0
  temperDelay := 0
  temperAnd := 0
  temperFirstReg := 0
  temperSecondDelay := 0
  temperSecondAnd := 0
  u := 0

def rising (s : State) (i : Input) : Bool := i.ld && !s.previousLd

/-- One clock of the source-wired simultaneous register machine. -/
def step (s : State) (i : Input) : State where
  lfsr := if i.ld then i.seed else fibonacci s.lfsr
  previousLd := i.ld
  bootstrapDelay := shiftBank true s.bootstrapDelay
  bootstrap := boolRegister true true (s.bootstrapDelay ⟨24, by decide⟩) s.bootstrap
  edgeDelay := shiftBank (rising s i) s.edgeDelay
  extension := boolRegister true (rising s i) (s.edgeDelay ⟨23, by decide⟩) s.extension
  seedEnable := s.bootstrap || i.ld || s.extension
  injected := if s.seedEnable then s.lfsr else s.feedback
  delay15 := shiftBank s.injected s.delay15
  delay7 := shiftBank (s.delay15 ⟨14, by decide⟩) s.delay7
  tapDelay := s.delay15 ⟨14, by decide⟩
  shifted := (s.delay7 ⟨6, by decide⟩) >>> 1
  twistMux := selectedTwist (s.delay7 ⟨6, by decide⟩)
  feedback := (s.tapDelay ^^^ s.shifted) ^^^ s.twistMux
  temperDelay := s.delay7 ⟨6, by decide⟩
  temperAnd := ((s.delay7 ⟨6, by decide⟩) <<< 7) &&& temperMaskB
  temperFirstReg := s.temperDelay ^^^ s.temperAnd
  temperSecondDelay := s.temperFirstReg
  temperSecondAnd := (s.temperFirstReg <<< 15) &&& temperMaskC
  u := s.temperSecondDelay ^^^ s.temperSecondAnd

def run (seed : Word) (input : Nat → Input) : Nat → State
  | 0 => initialState seed
  | t + 1 => step (run seed input t) (input t)

/-- Finite public trace; the source has one continuously present output. -/
def execute (seed : Word) (input : Nat → Input) (horizon : Nat) : List Word :=
  (List.range horizon).map (fun t => (run seed input t).u)

theorem configurations_exhaustive (seed : Word) : seed = 0 ∨ seed ≠ 0 := by
  exact Classical.em (seed = 0)

theorem all_configurations_inhabited (seed : Word) :
    ∃ s : State, run seed (fun _ => ⟨0, false⟩) 0 = s :=
  ⟨initialState seed, rfl⟩

theorem register_reset_priority (data enable old : Bool) :
    boolRegister data enable true old = false := rfl

theorem register_hold (data old : Bool) :
    boolRegister data false false old = old := rfl

theorem initial_state (seed : Word) (input : Nat → Input) :
    run seed input 0 = initialState seed := rfl

theorem state_transition (seed : Word) (input : Nat → Input) (t : Nat) :
    run seed input (t + 1) = step (run seed input t) (input t) := rfl

theorem output_shape (seed : Word) (input : Nat → Input) (n : Nat) :
    (execute seed input n).length = n := by simp [execute]

theorem output_word_width (seed : Word) (input : Nat → Input) (t : Nat) :
    (run seed input t).u.toNat < 2 ^ 32 := (run seed input t).u.isLt

theorem fibonacci_zero : fibonacci 0 = 0 := by decide
theorem fibonacci_one : fibonacci 1 = 0x80000000 := by decide
theorem fibonacci_two : fibonacci 2 = 1 := by decide
theorem twist_zero : twist 0 = 0 := by decide
theorem twist_one : twist 1 = twistConstant := by decide
theorem temper_zero : temper 0 = 0 := by decide

end Casper.Blocks.Tt800Uprng
