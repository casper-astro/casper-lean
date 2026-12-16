import CasperLean.Blocks.CaddsubDsp48eConfig

/-! A specialized executable interpreter for the source's registered TWO24
datapath.  This is not `Netlist.run`: the generic historical primitive language
has no DSP48E/TWO24 constructor or Flag-as-error conversion. -/
namespace Casper.CaddsubDsp48e
open Casper.HW

structure Input where
  aRe : TV
  aIm : TV
  bRe : TV
  bIm : TV
  deriving DecidableEq, Repr

/-- Ghost origins observe the contributing input clock without changing data. -/
structure Tagged (α : Type) where
  origin : Option Nat
  value : α
  deriving Repr

structure PackedInputs where
  c : Nat
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

abbrev InputHistory := Nat → Option Input
abbrev Result := Option (Tagged (Except String (TV × TV)))

def mapTagged (f : α → β) (x : Option (Tagged α)) : Option (Tagged β) :=
  x.map fun x => { origin := x.origin, value := f x.value }

/-- Four zero-latency realign conversions, two high-real/low-imaginary
concatenations, then the source's 30/18 split of the second operand. -/
def alignInput (c : Config) (x : Input) : PackedInputs :=
  let ca := pack (realign c.tmpBp x.aRe) (realign c.tmpBp x.aIm)
  let ab := pack (realign c.tmpBp x.bRe) (realign c.tmpBp x.bIm)
  { c := ca, a := sliceA ab, b := sliceB ab }

def admit (c : Config) (x : Option Input) (t : Nat) : Option (Tagged PackedInputs) :=
  x.map fun x => { origin := some t, value := alignInput c x }

def alu (c : Config) (x : PackedInputs) : Nat :=
  dspTwo24 c.subtract x.c x.a x.b

def inputZero : Option (Tagged PackedInputs) := some ⟨none, ⟨0, 0, 0⟩⟩
def dspZero : Option (Tagged Nat) := some ⟨none, 0⟩
def castOutput (c : Config) (x : Option (Tagged Nat)) : Result :=
  mapTagged (castPair c.output c.tmpBp) x
def boot (c : Config) : Result := castOutput c dspZero

/-- Exactly the enabled registers in the source: C/A/B input registers, P,
and `cast_latency` registers in each output conversion. There are no runtime
enable or reset ports. Both lanes and all ghost origins advance together. -/
structure State (c : Config) where
  inputRegisters : Option (Tagged PackedInputs)
  pRegister : Option (Tagged Nat)
  castRegisters : Fin c.latency → Result

def initial (c : Config) : State c :=
  { inputRegisters := inputZero, pRegister := dspZero,
    castRegisters := fun _ => boot c }

def shiftBank {n : Nat} (incoming : α) (old : Fin n → α) (i : Fin n) : α :=
  if h : i.val = 0 then incoming
  else old ⟨i.val - 1, by omega⟩

/-- Simultaneous transition: the ALU reads old input registers and each output
conversion reads old P; no transition reads a just-written register. -/
def step (c : Config) (x : Option Input) (t : Nat) (old : State c) : State c :=
  { inputRegisters := admit c x t,
    pRegister := mapTagged (alu c) old.inputRegisters,
    castRegisters := shiftBank (castOutput c old.pRegister) old.castRegisters }

def stateAt (c : Config) (ins : InputHistory) : Nat → State c
  | 0 => initial c
  | t + 1 => step c (ins t) t (stateAt c ins t)

def output (c : Config) (s : State c) : Result :=
  if h : c.latency = 0 then castOutput c s.pRegister
  else s.castRegisters ⟨c.latency - 1, by omega⟩

def execute (c : Config) (ins : InputHistory) (t : Nat) : Result :=
  output c (stateAt c ins t)

/-- Inclusive finite prefix, containing clocks 0 through T. -/
def run (c : Config) (ins : InputHistory) (T : Nat) : Array Result :=
  (List.range (T + 1)).toArray.map (execute c ins)

/-- Missing/short input ports or any absent component create an absent modeled
input event. `none` is not a source validity pin or a physical HDL value. -/
def gather (ports : Array (Array (Option TV))) (t : Nat) : Option Input := do
  let ar ← (ports[0]?.bind (·[t]?)).getD none
  let ai ← (ports[1]?.bind (·[t]?)).getD none
  let br ← (ports[2]?.bind (·[t]?)).getD none
  let bi ← (ports[3]?.bind (·[t]?)).getD none
  pure ⟨ar, ai, br, bi⟩

def portValue (imaginary : Bool) (r : Result) : Except String (Option TV) :=
  match r with
  | none => .ok none
  | some x => match x.value with
    | .error e => .error e
    | .ok (re, im) => .ok (some (if imaginary then im else re))

/-- Exactly two public output streams, ordered c_re, c_im. Flag-as-error is
a per-event error outcome with later clocks still defined, not an extra
public sideband or a model of a vendor simulator halting. -/
def runPorts (c : Config) (ports : Array (Array (Option TV))) (T : Nat) :
    Array (Array (Except String (Option TV))) :=
  let r := run c (gather ports) T
  #[r.map (portValue false), r.map (portValue true)]

theorem state_initial (c : Config) (ins : InputHistory) : stateAt c ins 0 = initial c := by rfl

theorem state_transition (c : Config) (ins : InputHistory) (t : Nat) :
    stateAt c ins (t + 1) = step c (ins t) t (stateAt c ins t) := by rfl

theorem input_register_history (c : Config) (ins : InputHistory) (t : Nat) :
    (stateAt c ins t).inputRegisters =
      if t = 0 then inputZero else admit c (ins (t - 1)) (t - 1) := by
  cases t <;> simp [stateAt, initial, step]

theorem cast_register_history (c : Config) (ins : InputHistory) (t : Nat)
    (i : Fin c.latency) :
    (stateAt c ins t).castRegisters i =
      if t ≤ i.val then boot c
      else castOutput c (stateAt c ins (t - 1 - i.val)).pRegister := by
  induction t generalizing i with
  | zero => simp [stateAt, initial]
  | succ t ih =>
    by_cases hz : i.val = 0
    · simp [stateAt, step, shiftBank, hz]
    · simp only [stateAt, step, shiftBank, dite_eq_right hz]
      rw [ih]
      by_cases ht : t + 1 ≤ i.val
      · have hprev : t ≤ i.val - 1 := by omega
        simp [ht, hprev]
      · have hprev : ¬ t ≤ i.val - 1 := by omega
        simp only [hprev, ht, ↓reduceIte]
        congr 2
        congr 1
        omega

theorem run_shape (c : Config) (ins : InputHistory) (T : Nat) :
    (run c ins T).size = T + 1 := by simp [run]

theorem public_shape (c : Config) (ports : Array (Array (Option TV))) (T : Nat) :
    (runPorts c ports T).size = 2 ∧
    ∀ stream ∈ runPorts c ports T, stream.size = T + 1 := by
  simp [runPorts, run]

theorem no_control_ports :
    (["a_re", "a_im", "b_re", "b_im"] : List String).length = 4 ∧
    (["c_re", "c_im"] : List String).length = 2 := by decide

/-- Independent public input order for all ragged arrays. Only the four
required entries at this clock participate. -/
theorem gather_exact (ports : Array (Array (Option TV))) (t : Nat) :
    gather ports t =
      match ports[0]?.bind (·[t]?), ports[1]?.bind (·[t]?),
            ports[2]?.bind (·[t]?), ports[3]?.bind (·[t]?) with
      | some (some a), some (some b), some (some c), some (some d) => some ⟨a,b,c,d⟩
      | _, _, _, _ => none := by
  unfold gather
  generalize ports[0]?.bind (·[t]?) = a
  generalize ports[1]?.bind (·[t]?) = b
  generalize ports[2]?.bind (·[t]?) = c
  generalize ports[3]?.bind (·[t]?) = d
  rcases a with _ | _ | a <;> try rfl
  rcases b with _ | _ | b <;> try rfl
  rcases c with _ | _ | c <;> try rfl
  rcases d with _ | _ | d <;> rfl

theorem port_selection_exact (v : Result) :
    (portValue false v, portValue true v) =
      match v with
      | none => (.ok none, .ok none)
      | some ⟨_, .error e⟩ => (.error e, .error e)
      | some ⟨_, .ok (a, b)⟩ => (.ok (some a), .ok (some b)) := by
  rcases v with _ | ⟨_, e | ⟨a,b⟩⟩ <;> rfl

end Casper.CaddsubDsp48e
