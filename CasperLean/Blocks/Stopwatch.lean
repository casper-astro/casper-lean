-- CasperLean/Blocks/Stopwatch.lean
--
-- Source: `casper_library_misc/stopwatch`
-- mlib_devel m2025a, commit `a56efef5066d816749dc5829c07173ad4dae4bdf`
-- SLX SID 272 (`simulink/systems/system_272.xml`)

import CasperLean.Core.EvalLemmas

namespace Casper.Blocks.Stopwatch

open Casper.HW

inductive Config
  | fixed
  deriving DecidableEq, Repr

theorem configurations_exhaustive (c : Config) : c = .fixed := by
  cases c; rfl

inductive Node
  | start
  | stop
  | reset
  | const1
  | const8
  | logical1
  | reg1
  | reg3
  | logical
  | counter
  | out
  deriving DecidableEq, Repr

def boolTy : Ty := { w := 1, bool := true }

def countTy : Ty := { w := 32 }

def bit (b : Bool) : TV := ⟨boolTy, if b then 1 else 0⟩

def countWord (n : ℕ) : TV := ⟨countTy, n % 2 ^ 32⟩

def counterCfg : CounterCfg :=
  { w := 32, up := true, step := 1, start := 0, load := false, rst := true, en := true }

def drawing : Netlist Node where
  blocks :=
    [(.start, .inport 1),
     (.stop, .inport 2),
     (.reset, .inport 3),
     (.const1, .constant boolTy 1 "1"),
     (.const8, .constant boolTy 1 "1"),
     (.logical1, .logical .or 2 0),
     (.reg1, .regRE true true 0),
     (.reg3, .regRE true true 0),
     (.logical, .logical .and 2 0),
     (.counter, .counter counterCfg),
     (.out, .outport 1)]
  wires :=
    [⟨.const8, 1, .reg3, 1⟩,
     ⟨.counter, 1, .out, 1⟩,
     ⟨.const1, 1, .reg1, 1⟩,
     ⟨.start, 1, .reg1, 3⟩,
     ⟨.start, 1, .logical1, 1⟩,
     ⟨.reset, 1, .counter, 1⟩,
     ⟨.reset, 1, .reg1, 2⟩,
     ⟨.reset, 1, .logical1, 2⟩,
     ⟨.logical, 1, .counter, 2⟩,
     ⟨.reg3, 1, .logical, 1⟩,
     ⟨.reg1, 1, .logical, 2⟩,
     ⟨.stop, 1, .reg3, 2⟩,
     ⟨.logical1, 1, .reg3, 3⟩]
  name
    | .start => "start"
    | .stop => "stop"
    | .reset => "reset"
    | .const1 => "Constant1"
    | .const8 => "Constant8"
    | .logical1 => "Logical1"
    | .reg1 => "Register1"
    | .reg3 => "Register3"
    | .logical => "Logical"
    | .counter => "Counter1"
    | .out => "count_out"

def generate (_ : Config) : Netlist Node := drawing

def fuel (t : ℕ) : ℕ := t + 6

def execute (inp : ℕ → ℕ → Option TV) (t : ℕ) : Option TV :=
  drawing.eval inp (fuel t) t .out 1

def run (inp : ℕ → ℕ → Option TV) (T : ℕ) : Array (Array (Option TV)) :=
  #[(List.range (T + 1)).toArray.map (execute inp)]

def booleanInputs (start stop reset : ℕ → Bool) (p t : ℕ) : Option TV :=
  if p = 1 then some (bit (start t))
  else if p = 2 then some (bit (stop t))
  else if p = 3 then some (bit (reset t))
  else none

def booleanStreams (start stop reset : ℕ → Bool) (T : ℕ) : Array (Array (Option TV)) :=
  #[(List.range (T + 1)).toArray.map (fun t => some (bit (start t))),
    (List.range (T + 1)).toArray.map (fun t => some (bit (stop t))),
    (List.range (T + 1)).toArray.map (fun t => some (bit (reset t)))]

/-! ## Independent public specifications -/

def low (v : TV) : Bool := decide (v.bits % 2 = 1)

def orLow (a b : Option TV) : Option Bool := do
  let x ← a
  let y ← b
  if y.ty = x.ty then
    some (if x.ty.w = 0 then false else low x || low y)
  else
    none

def wordReg1 (st rs : ℕ → Option TV) : ℕ → Option Bool
  | 0 => some false
  | t + 1 => do
    let q ← wordReg1 st rs t
    let r ← rs t
    let s ← st t
    some (if low r then false else if low s then true else q)

def wordReg3 (st sp rs : ℕ → Option TV) : ℕ → Option Bool
  | 0 => some false
  | t + 1 => do
    let q ← wordReg3 st sp rs t
    let p ← sp t
    let e ← orLow (st t) (rs t)
    some (if low p then false else if e then true else q)

def wordEnable (st sp rs : ℕ → Option TV) (t : ℕ) : Option Bool := do
  let q3 ← wordReg3 st sp rs t
  let q1 ← wordReg1 st rs t
  some (q3 && q1)

def wordCount (st sp rs : ℕ → Option TV) : ℕ → Option ℕ
  | 0 => some 0
  | t + 1 => do
    let c ← wordCount st sp rs t
    let r ← rs t
    let en ← wordEnable st sp rs t
    some (if low r then 0 else if en then (c + 1) % 2 ^ 32 else c)

def WordContract (st sp rs : ℕ → Option TV) (t : ℕ) : Option TV :=
  (wordCount st sp rs t).map countWord

def reg1Bool (start reset : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | t + 1 =>
    if reset t then false
    else if start t then true
    else reg1Bool start reset t

def reg3Bool (start stop reset : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | t + 1 =>
    if stop t then false
    else if start t || reset t then true
    else reg3Bool start stop reset t

def running (start stop reset : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | t + 1 =>
    if reset t || stop t then false
    else if start t then true
    else running start stop reset t

def count (start stop reset : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    if reset t then 0
    else if running start stop reset t then (count start stop reset t + 1) % 2 ^ 32
    else count start stop reset t

def Active (start stop reset : ℕ → Bool) (t : ℕ) : Prop :=
  ∃ s < t, start s = true ∧ stop s = false ∧ reset s = false ∧
    ∀ k, s < k → k < t → stop k = false ∧ reset k = false

def sinceResetClocks (start stop reset : ℕ → Bool) : ℕ → List ℕ
  | 0 => []
  | t + 1 =>
    if reset t then []
    else if running start stop reset t then sinceResetClocks start stop reset t ++ [t]
    else sinceResetClocks start stop reset t

def periodicStart (t : ℕ) : Bool := decide (t % 4 = 0)

def periodicStop (t : ℕ) : Bool := decide (t % 4 = 2)

def periodicReset (t : ℕ) : Bool := decide (t % 4 = 3)

end Casper.Blocks.Stopwatch
