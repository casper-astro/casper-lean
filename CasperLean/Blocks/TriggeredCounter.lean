/-
  Source-shaped Netlist and complete synchronous contract for
  `casper_library_misc/triggered_counter`, SLX SID 303.
  Source: casper-astro/mlib_devel a56efef5066d816749dc5829c07173ad4dae4bdf,
  casper_library/casper_library_misc.slx, `system_303.xml` and `system_303_4.xml`.

  Executable semantics:
  - `drawing len : Netlist Node` represents the exact 7-block, 7-wire parent drawing of
    `system_303.xml`, embedding the previously certified `Casper.Blocks.edgeDetect "Rising" "Active High"`
    child (`system_303_4.xml`) via `Prim.lib` and `Netlist.sem 0`.
  - `executeOutput` / `drawing_eval_contract` execute `(drawing len).eval` and prove exact
    agreement with the synchronous state runner `signedRun` / `signedRunOutput` and with the
    independent latest-trigger/elapsed-age specification `signedStateSpecification` /
    `signedSpecification`. No equivalence to the distinct parent `Netlist.run` scheduler is claimed.

  External correspondence boundaries explicitly disclosed alongside these proofs:
  - IEEE-754 binary64 evaluation of `2^(nextpow2(len)+1)-len`: exact agreement is qualified by
    `Binary64ExactStart len` (guaranteed for `0 ≤ len ≤ 2^52` and for all signed `|len| ≤ 2^51`);
    `binary64Counterexample_arithmetic` and `binary64Counterexample_burst_divergence` exhibit a
    kernel-checked 1-clock burst discrepancy at `len = 3 * 2^51 + 1`.
  - Embedded `edge_detect` mask callback in `system_303.xml` L116: the saved drawing invokes
    `edge_detect_init(gcb,edge,polarity);` positionally whereas `edge_detect_init.m` expects
    name-value `varargin` pairs (`get_var.m` / `save_state.m`). The model represents the saved
    static `system_303_4.xml` (`edge_op = NOR`, matching `edgeDetect "Rising" "Active High"` and
    `edge_detect_init.m`'s `defaults` fallback); Simulink callback execution is external.
  - The source's zero-width low slice when `|len| ≤ 1` is preserved as `none`, not silently repaired.
-/
import CasperLean.Blocks.EdgeDetectComplete
import CasperLean.Blocks.TriggeredCounterArithmetic
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

namespace Casper.Blocks.TriggeredCounter

open Casper.HW Casper.HW.Netlist Casper.Blocks

/-- The only public mask parameter `len` has library default 8. There is no parent initializer. -/
def defaultLength : Nat := 8

/-- Optional positive-only integer helper, not the full family API or a claim about MATLAB
    or vendor validation. `drawing` / `executeOutput` / `signedRunOutput` provide the total
    signed-source model. Non-integer expressions, arrays, infinities and NaNs are outside. -/
def resolveLength (len : Int) : Except String Nat :=
  if 0 < len then .ok len.toNat
  else .error "triggered_counter resolved length must be positive"

/-- Canonical Boolean wire, reusing the certified `edgeBit` representation. -/
def bit (b : Bool) : TV := edgeBit b

/-- The free-running unsigned up-counter parameters for nonnegative lengths. -/
def counterCfg (L : Nat) : CounterCfg :=
  { w := countBits L + 1, up := true, step := 1, start := startCount L,
    load := false, rst := true, en := true }

/-- All source parameters preserved over signed integers; only the sign-sensitive start differs. -/
def signedCfg (len : Int) : CounterCfg :=
  { counterCfg len.natAbs with start := signedStart len }

def counterPrimitive (L : Nat) : Prim := .counter (counterCfg L)
def signedPrimitive (len : Int) : Prim := .counter (signedCfg len)
def countPrimitive : Prim := .sliceT (-1) 0
def validPrimitive : Prim := .sliceU 1 0 true
def inverterPrimitive : Prim := .inverter 0
def edgePrimitive : Prim := .logical .nor 2 0
def delayPrimitive : Prim := .delay 1 false

/-- Embedded `edge_detect` child executing the previously certified
    `Casper.Blocks.edgeDetect "Rising" "Active High"` netlist (not an assumed oracle). -/
def edgeDetectPrim : Prim :=
  .lib "casper_library_misc/edge_detect"
    [("edge", "Rising"), ("polarity", "Active High")] 1 1
    (Netlist.sem 0 (Casper.Blocks.edgeDetect "Rising" "Active High"))

/-- The seven exact parent block identities in `system_303.xml` SID order (`303:1`..`303:7`). -/
inductive Node
  | trig | counter | allButMsb | edgeDetect | msb | count | valid
  deriving DecidableEq, Repr

/-- Exact 7-block, 7-wire represented source graph for `casper_library_misc/triggered_counter`,
    in `system_303.xml` block and wire order, composing `edgeDetectPrim` with `Counter`,
    `all_but_msb`, and `msb`. -/
def drawing (len : Int) : Netlist Node where
  blocks :=
    [(.trig, .inport 1),
     (.counter, signedPrimitive len),
     (.allButMsb, countPrimitive),
     (.edgeDetect, edgeDetectPrim),
     (.msb, validPrimitive),
     (.count, .outport 1),
     (.valid, .outport 2)]
  wires :=
    [⟨.trig, 1, .edgeDetect, 1⟩,
     ⟨.msb, 1, .counter, 2⟩,
     ⟨.msb, 1, .valid, 1⟩,
     ⟨.counter, 1, .msb, 1⟩,
     ⟨.counter, 1, .allButMsb, 1⟩,
     ⟨.edgeDetect, 1, .counter, 1⟩,
     ⟨.allButMsb, 1, .count, 1⟩]
  name
    | .trig => "trig"
    | .counter => "Counter"
    | .allButMsb => "all_but_msb"
    | .edgeDetect => "edge_detect"
    | .msb => "msb"
    | .count => "count"
    | .valid => "valid"

/-- Canonical Boolean trigger stream lifted to the Netlist input-port convention. -/
def trigInputs (input : Nat → Bool) (p t : Nat) : Option TV :=
  if p = 1 then some (bit (input t)) else none

/-- Proved sufficient `Netlist.eval` recursion budget for clock `t` (2 fuel per feedback cycle
    through `Counter -> msb -> Counter`, plus 3 for output slicing and outport dispatch). -/
def fuel (t : Nat) : Nat := 2 * t + 3

/-- Primary executable entry point: evaluate both public outports of the represented
    source `drawing len` via `Netlist.eval`. -/
def executeOutput (len : Int) (input : Nat → Bool) (t : Nat) : Array (Option TV) :=
  #[(drawing len).eval (trigInputs input) (fuel t) t .count 1,
    (drawing len).eval (trigInputs input) (fuel t) t .valid 1]

def counterWord (L q : Nat) : TV := ⟨{ w := countBits L + 1 }, q⟩
def countWord (L q : Nat) : TV := ⟨{ w := countBits L }, q⟩

/-- The two registers in the synchronous state view: the counter and one-cycle trigger history.
    `previous` implements the embedded `edge_detect` Delay's zero-initialized Boolean register. -/
structure State where
  counter : Nat
  previous : Bool
  deriving DecidableEq, Repr

/-- Direct inverter/NOR combinational gate evaluation matching `edge_detect`'s combinational core. -/
def edgeValue (previous current : Bool) : Option TV := do
  let inverted ← inverterPrimitive.evalComb [bit current]
  edgePrimitive.evalComb [inverted, bit previous]

/-- Counter commit through the actual repository primitive, with MSB feedback to enable. -/
def nextCounter (L : Nat) (s : State) (current : Bool) : Option TV := do
  let reset ← edgeValue s.previous current
  let enable ← validPrimitive.evalComb [counterWord L s.counter]
  (counterPrimitive L).stepState (some (counterWord L s.counter)) [some reset, some enable]

/-- Initial counter state from the existing primitive. -/
def initial (L : Nat) : State :=
  { counter := ((counterPrimitive L).initState []).map TV.bits |>.getD 0,
    previous := false }

def step (L : Nat) (s : State) (current : Bool) : State :=
  { counter := (nextCounter L s current).map TV.bits |>.getD 0,
    previous := current }

/-- Positive-domain state runner, bridged to `signedRun` and `(drawing len).eval`. -/
def run (L : Nat) (input : Nat → Bool) : Nat → State
  | 0 => initial L
  | t + 1 => step L (run L input t) (input t)

/-- Both public output ports, in source port order. Slice errors are explicit optional values.
    In particular `|len| ≤ 1` has a present valid port and an absent low-slice count port. -/
def output (L : Nat) (s : State) : Array (Option TV) :=
  #[countPrimitive.evalComb [counterWord L s.counter],
    validPrimitive.evalComb [counterWord L s.counter]]

def runOutput (L : Nat) (input : Nat → Bool) (t : Nat) : Array (Option TV) :=
  output L (run L input t)

/-- Optional positive-only checked execution. This utility deliberately rejects nonpositive
    inputs; the total source-shaped family API is `executeOutput` / `signedRunOutput`. -/
def runResolved (len : Int) (input : Nat → Bool) (t : Nat) : Except String (Array (Option TV)) := do
  let L ← resolveLength len
  return runOutput L input t

theorem run_zero (L : Nat) (input : Nat → Bool) : run L input 0 = initial L := rfl

theorem run_succ (L : Nat) (input : Nat → Bool) (t : Nat) :
    run L input (t + 1) = step L (run L input t) (input t) := rfl

/-- The previous-input register starts at false and stores the preceding trigger sample. -/
theorem delay_initial (L : Nat) (input : Nat → Bool) :
    (run L input 0).previous = false := rfl

theorem delay_one_cycle (L : Nat) (input : Nat → Bool) (t : Nat) :
    (run L input (t + 1)).previous = input t := rfl

theorem run_output_shape (L : Nat) (input : Nat → Bool) (t : Nat) :
    (runOutput L input t).size = 2 := rfl

/-! Independent public specification: identify the latest prior rising input event, then
    measure its age. There are no calls to `drawing`, `Netlist.eval`, `run`, `step`,
    or the counter primitives here. -/

def previousInput (input : Nat → Bool) : Nat → Bool
  | 0 => false
  | t + 1 => input t

def rising (input : Nat → Bool) (t : Nat) : Bool :=
  input t && !(previousInput input t)

/-- `none` identifies the startup episode; `some s` identifies the rising input in cycle `s`.
    A trigger affects the state first at `s+1`, so only indices strictly below `t` are scanned. -/
def latestTrigger (input : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | t + 1 => if rising input t then some t else latestTrigger input t

def episodeStart (input : Nat → Bool) (t : Nat) : Nat :=
  match latestTrigger input t with
  | none => 0
  | some s => s + 1

def age (input : Nat → Bool) (t : Nat) : Nat := t - episodeStart input t

/-- Complete public value, presence and metadata contract for positive lengths.
    The count is offset by `H - L` when `L` is not a power of two; `L = 1` retains
    the source slice's empty-range `none`. -/
def specification (L : Nat) (input : Nat → Bool) (t : Nat) : Array (Option TV) :=
  #[if 1 < L then
      some (countWord L (if age input t < L then capacity L - L + age input t else 0))
    else none,
    some (bit (decide (age input t < L)))]

/-- A proof-oriented countdown specification, independent of the modular implementation. -/
def remaining (L : Nat) (input : Nat → Bool) : Nat → Nat
  | 0 => L
  | t + 1 => if rising input t then L else remaining L input t - 1

/-- Logical event identity remains distinct even when counter payloads repeat after retriggers. -/
def eventIdentity (input : Nat → Bool) (t : Nat) : Option Nat × Nat :=
  (latestTrigger input t, age input t)

end Casper.Blocks.TriggeredCounter

/-! ## Executed Netlist structure and primitive obligations -/

namespace Casper.Blocks.TriggeredCounter

open Casper.HW Casper.HW.Netlist Casper.Blocks

/-- Genuine structural theorem tied directly to the executed `drawing len : Netlist Node`:
    exact default length, all 7 blocks and primitives (including `edgeDetectPrim` wrapping
    `Casper.Blocks.edgeDetect`), all 7 wires, all 7 XML block names, and distinct node IDs. -/
theorem drawing_structure (len : Int) :
    defaultLength = 8 ∧
    (drawing len).blocks =
      [(.trig, .inport 1),
       (.counter, signedPrimitive len),
       (.allButMsb, .sliceT (-1) 0),
       (.edgeDetect, edgeDetectPrim),
       (.msb, .sliceU 1 0 true),
       (.count, .outport 1),
       (.valid, .outport 2)] ∧
    (drawing len).wires =
      [⟨.trig, 1, .edgeDetect, 1⟩,
       ⟨.msb, 1, .counter, 2⟩,
       ⟨.msb, 1, .valid, 1⟩,
       ⟨.counter, 1, .msb, 1⟩,
       ⟨.counter, 1, .allButMsb, 1⟩,
       ⟨.edgeDetect, 1, .counter, 1⟩,
       ⟨.allButMsb, 1, .count, 1⟩] ∧
    (drawing len).name .trig = "trig" ∧
    (drawing len).name .counter = "Counter" ∧
    (drawing len).name .allButMsb = "all_but_msb" ∧
    (drawing len).name .edgeDetect = "edge_detect" ∧
    (drawing len).name .msb = "msb" ∧
    (drawing len).name .count = "count" ∧
    (drawing len).name .valid = "valid" ∧
    ((drawing len).blocks.map Prod.fst).Nodup := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  change [Node.trig, Node.counter, Node.allButMsb, Node.edgeDetect,
    Node.msb, Node.count, Node.valid].Nodup
  decide

/-- Exact public input and output port inventory extracted directly from `drawing len`. -/
theorem drawing_ports (len : Int) :
    ((drawing len).blocks.filterMap fun (n, p) => match p with
      | .inport k => some (n, k) | _ => none) = [(.trig, 1)] ∧
    ((drawing len).blocks.filterMap fun (n, p) => match p with
      | .outport k => some (n, k) | _ => none) = [(.count, 1), (.valid, 2)] := by
  exact ⟨rfl, rfl⟩

/-- Exact driver resolution for every connected input port of `drawing len`. -/
theorem drawing_drivers (len : Int) :
    (drawing len).driver .edgeDetect 1 = some (.trig, 1) ∧
    (drawing len).driver .counter 1 = some (.edgeDetect, 1) ∧
    (drawing len).driver .counter 2 = some (.msb, 1) ∧
    (drawing len).driver .msb 1 = some (.counter, 1) ∧
    (drawing len).driver .allButMsb 1 = some (.counter, 1) ∧
    (drawing len).driver .count 1 = some (.allButMsb, 1) ∧
    (drawing len).driver .valid 1 = some (.msb, 1) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- No block in `drawing len` is pruned by `Netlist.clean`: every input port has a driver
    and every node is connected. -/
theorem drawing_clean (len : Int) : (drawing len).clean = drawing len := by
  let nl := drawing len
  let step : Netlist Node → Node × Prim → Netlist Node := fun n (b, p) =>
    let undriven := (List.range p.arity).any fun j => (n.driver b (j + 1)).isNone
    let connected := n.wires.any fun w => w.src = b ∨ w.dst = b
    if p.arity + p.outPorts = 0 then n
    else if undriven ∨ ¬ connected then n.remove b else n
  have hkeep : ∀ b p,
      (∀ j < p.arity, (nl.driver b (j + 1)).isSome = true) →
      (∃ w ∈ nl.wires, w.src = b ∨ w.dst = b) →
      step nl (b, p) = nl := by
    intro b p hd hc
    have hconn : (nl.wires.any fun w => w.src = b ∨ w.dst = b) = true := by
      simpa using hc
    have hdrive : ((List.range p.arity).any fun j => (nl.driver b (j + 1)).isNone) = false := by
      simp only [List.any_eq_false, List.mem_range]
      intro j hj
      have := hd j hj
      cases he : nl.driver b (j + 1) <;> simp_all
    dsimp only [step]
    rw [hdrive, hconn]
    simp
  have h1 : step nl (.trig, .inport 1) = nl :=
    hkeep _ _ (by intro j hj; simp [Prim.arity] at hj)
      ⟨⟨.trig, 1, .edgeDetect, 1⟩, by simp [nl, drawing], Or.inl rfl⟩
  have h2 : step nl (.counter, signedPrimitive len) = nl :=
    hkeep _ _ (by
      intro j hj
      have hj2 : j < 2 := by simpa [signedPrimitive, signedCfg, counterCfg, Prim.arity] using hj
      interval_cases j <;> simp [nl, drawing, Netlist.driver])
      ⟨⟨.counter, 1, .msb, 1⟩, by simp [nl, drawing], Or.inl rfl⟩
  have h3 : step nl (.allButMsb, countPrimitive) = nl :=
    hkeep _ _ (by
      intro j hj
      have hj1 : j < 1 := by simpa [countPrimitive, Prim.arity] using hj
      interval_cases j; simp [nl, drawing, Netlist.driver])
      ⟨⟨.allButMsb, 1, .count, 1⟩, by simp [nl, drawing], Or.inl rfl⟩
  have h4 : step nl (.edgeDetect, edgeDetectPrim) = nl :=
    hkeep _ _ (by
      intro j hj
      have hj1 : j < 1 := by simpa [edgeDetectPrim, Prim.arity] using hj
      interval_cases j; simp [nl, drawing, Netlist.driver])
      ⟨⟨.edgeDetect, 1, .counter, 1⟩, by simp [nl, drawing], Or.inl rfl⟩
  have h5 : step nl (.msb, validPrimitive) = nl :=
    hkeep _ _ (by
      intro j hj
      have hj1 : j < 1 := by simpa [validPrimitive, Prim.arity] using hj
      interval_cases j; simp [nl, drawing, Netlist.driver])
      ⟨⟨.msb, 1, .valid, 1⟩, by simp [nl, drawing], Or.inl rfl⟩
  have h6 : step nl (.count, .outport 1) = nl :=
    hkeep _ _ (by
      intro j hj
      have hj1 : j < 1 := by simpa [Prim.arity] using hj
      interval_cases j; simp [nl, drawing, Netlist.driver])
      ⟨⟨.allButMsb, 1, .count, 1⟩, by simp [nl, drawing], Or.inr rfl⟩
  have h7 : step nl (.valid, .outport 2) = nl :=
    hkeep _ _ (by
      intro j hj
      have hj1 : j < 1 := by simpa [Prim.arity] using hj
      interval_cases j; simp [nl, drawing, Netlist.driver])
      ⟨⟨.msb, 1, .valid, 1⟩, by simp [nl, drawing], Or.inr rfl⟩
  change nl.blocks.foldl step nl = nl
  have hblocks : nl.blocks =
      [(.trig, .inport 1), (.counter, signedPrimitive len), (.allButMsb, countPrimitive),
       (.edgeDetect, edgeDetectPrim), (.msb, validPrimitive), (.count, .outport 1),
       (.valid, .outport 2)] := rfl
  rw [hblocks]
  simp only [List.foldl_cons, List.foldl_nil, h1, h2, h3, h4, h5, h6, h7]

/-- Exact 5-block, 5-wire child structure of the actual `Casper.Blocks.edgeDetect` netlist
    embedded inside `edgeDetectPrim` (matching `system_303_4.xml`). -/
theorem edgeDetect_child_structure :
    ∃ child : Netlist EdgeV,
      Casper.Blocks.edgeDetect "Rising" "Active High" = .ok child ∧
      child.blocks =
        [(.inp, .inport 1), (.delay, .delay 1 false),
         (.inverter, .inverter 0), (.edgeOp, .logical .nor 2 0), (.out, .outport 1)] ∧
      child.wires =
        [⟨.inp, 1, .delay, 1⟩, ⟨.inp, 1, .inverter, 1⟩,
         ⟨.inverter, 1, .edgeOp, 1⟩, ⟨.delay, 1, .edgeOp, 2⟩, ⟨.edgeOp, 1, .out, 1⟩] ∧
      child.name .inp = "in" ∧ child.name .delay = "Delay" ∧
      child.name .inverter = "Inverter" ∧ child.name .edgeOp = "edge_op" ∧
      child.name .out = "out" := by
  refine ⟨⟨[(.inp, .inport 1), (.delay, .delay 1 false),
            (.inverter, .inverter 0), (.edgeOp, .logical .nor 2 0), (.out, .outport 1)],
           [⟨.inp, 1, .delay, 1⟩, ⟨.inp, 1, .inverter, 1⟩,
            ⟨.inverter, 1, .edgeOp, 1⟩, ⟨.delay, 1, .edgeOp, 2⟩, ⟨.edgeOp, 1, .out, 1⟩],
           fun | .inp => "in" | .delay => "Delay" | .inverter => "Inverter"
               | .edgeOp => "edge_op" | .out => "out"⟩,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact Counter primitive configuration embedded at `.counter` in `drawing len`. -/
theorem signed_source_structure (len : Int) :
    (drawing len).prim .counter = some (.counter (signedCfg len)) ∧
    (signedCfg len).w = Nat.clog 2 len.natAbs + 1 ∧
    (signedCfg len).start = (((2 ^ (Nat.clog 2 len.natAbs + 1) : Nat) : Int) - len).toNat ∧
    (signedCfg len).up = true ∧ (signedCfg len).step = 1 ∧
    (signedCfg len).load = false ∧ (signedCfg len).rst = true ∧
    (signedCfg len).en = true := by
  simp [drawing, Netlist.prim, signedPrimitive, signedCfg, counterCfg, signedStart,
    modulus_eq_pow, countBits]

theorem resolveLength_reject (len : Int) (h : len ≤ 0) :
    resolveLength len = .error "triggered_counter resolved length must be positive" := by
  simp [resolveLength, show ¬0 < len by omega]

theorem resolveLength_accept (L : Nat) (hL : 0 < L) :
    resolveLength (Int.ofNat L) = .ok L := by
  simp [resolveLength, Nat.ne_of_gt hL]

theorem resolveLength_complete (len : Int) :
    (∃ L : Nat, 0 < L ∧ len = (L : Int) ∧ resolveLength len = .ok L) ∨
    (len ≤ 0 ∧ resolveLength len =
      .error "triggered_counter resolved length must be positive") := by
  by_cases h : 0 < len
  · left
    refine ⟨len.toNat, by omega, by omega, ?_⟩
    simp [resolveLength, h]
  · exact Or.inr ⟨by omega, resolveLength_reject len (by omega)⟩

/-- Combinational Inverter/NOR gate evaluation on canonical Boolean wires. -/
theorem edgeValue_eq (previous current : Bool) :
    edgeValue previous current = some (bit (current && !previous)) := by
  cases previous <;> cases current <;> rfl

theorem previousInput_eq_edgePrevious (input : Nat → Bool) (t : Nat) :
    previousInput input t = edgePrevious input t := by
  cases t <;> rfl

theorem rising_eq_edgeSpec (input : Nat → Bool) (t : Nat) :
    rising input t = edgeSpec .rising true (input t) (edgePrevious input t) := by
  rw [rising, previousInput_eq_edgePrevious]
  rfl

theorem counter_initial (L : Nat) :
    (counterPrimitive L).initState [] =
      some (counterWord L (startCount L % modulus L)) := by
  simp [counterPrimitive, counterCfg, counterWord, Prim.initState, modulus_eq_pow]

/-- Actual counter-primitive transition, including reset priority when enable is false. -/
theorem counter_commit (L q : Nat) (reset enable : Bool) :
    (counterPrimitive L).stepState (some (counterWord L q))
      [some (bit reset), some (bit enable)] =
    some (counterWord L (if reset then startCount L % modulus L
      else if enable then (q + 1) % modulus L else q)) := by
  cases reset <;> cases enable <;>
    simp [counterPrimitive, counterCfg, counterWord, bit, edgeBit, Prim.stepState, modulus_eq_pow]

theorem valid_slice (L q : Nat) :
    validPrimitive.evalComb [counterWord L q] = some (bit (msb L q)) := by
  have hb : (if q / capacity L % 2 == 1 then 1 else 0) = q / capacity L % 2 := by
    have hm := Nat.mod_lt (q / capacity L) (by decide : 0 < 2)
    by_cases h : q / capacity L % 2 = 1
    · simp [h]
    · simp [h]
      omega
  simpa [validPrimitive, counterWord, Prim.evalComb, Prim.sliceTy, bit, edgeBit, msb, capacity] using
    congrArg (fun n : Nat => some ({ ty := { w := 1, bool := true }, bits := n } : TV)) hb.symm

theorem count_slice_positive (L q : Nat) (hL : 1 < L) :
    countPrimitive.evalComb [counterWord L q] = some (countWord L (q % capacity L)) := by
  have hk : 0 < countBits L := by
    have := countBits_eq_zero_iff L
    omega
  simp [countPrimitive, counterWord, countWord, Prim.evalComb,
    Prim.sliceTy, capacity, Nat.ne_of_gt hk]

/-- The source requests a negative upper location when `|len| ≤ 1`. The existing Slice
    interpreter rejects it, even though Counter and valid are productive for `len = ±1`. -/
theorem count_slice_small (L q : Nat) (hL : L ≤ 1) :
    countPrimitive.evalComb [counterWord L q] = none := by
  have hk : countBits L = 0 := (countBits_eq_zero_iff L).mpr hL
  simp [countPrimitive, counterWord, Prim.evalComb, hk]

theorem output_eq (L : Nat) (s : State) :
    output L s =
      #[if 1 < L then some (countWord L (s.counter % capacity L)) else none,
        some (bit (msb L s.counter))] := by
  unfold output
  rw [valid_slice]
  by_cases hL : 1 < L
  · rw [count_slice_positive L s.counter hL]
    simp [hL]
  · rw [count_slice_small L s.counter (by omega)]
    simp [hL]

theorem nextCounter_eq (L : Nat) (s : State) (current : Bool) :
    nextCounter L s current =
      some (counterWord L (if current && !s.previous then startCount L % modulus L
        else if msb L s.counter then (s.counter + 1) % modulus L else s.counter)) := by
  simp only [nextCounter, edgeValue_eq, valid_slice]
  exact counter_commit L s.counter (current && !s.previous) (msb L s.counter)

theorem initial_eq (L : Nat) :
    initial L = ⟨startCount L % modulus L, false⟩ := by
  simp [initial, counter_initial, counterWord]

theorem step_eq (L : Nat) (s : State) (current : Bool) :
    step L s current =
      ⟨if current && !s.previous then startCount L % modulus L
       else if msb L s.counter then (s.counter + 1) % modulus L else s.counter, current⟩ := by
  simp [step, nextCounter_eq, counterWord]

theorem output_shape (L : Nat) (s : State) : (output L s).size = 2 := rfl

theorem count_one_absent (input : Nat → Bool) (t : Nat) :
    (runOutput 1 input t)[0]? = some none := by
  simp [runOutput, output_eq]

end Casper.Blocks.TriggeredCounter

/-! ## Input history and event identity -/

namespace Casper.Blocks.TriggeredCounter

theorem latestTrigger_lt (input : Nat → Bool) (t s : Nat)
    (h : latestTrigger input t = some s) : s < t := by
  induction t generalizing s with
  | zero => simp [latestTrigger] at h
  | succ t ih =>
    cases he : rising input t with
    | false =>
      have hp : latestTrigger input t = some s := by simpa [latestTrigger, he] using h
      have := ih s hp
      omega
    | true =>
      have hs : t = s := by simpa [latestTrigger, he] using h
      omega

theorem episodeStart_le (input : Nat → Bool) (t : Nat) : episodeStart input t ≤ t := by
  cases he : latestTrigger input t with
  | none => simp [episodeStart, he]
  | some s =>
    have := latestTrigger_lt input t s he
    simp [episodeStart, he]
    omega

/-- An event label is exactly the latest rising input strictly before the observed cycle. -/
theorem latestTrigger_some_iff (input : Nat → Bool) (t s : Nat) :
    latestTrigger input t = some s ↔
      s < t ∧ rising input s = true ∧
      ∀ u, s < u → u < t → rising input u = false := by
  induction t generalizing s with
  | zero => simp [latestTrigger]
  | succ t ih =>
    cases he : rising input t with
    | false =>
      simp only [latestTrigger, he, Bool.false_eq_true, ite_false]
      rw [ih]
      constructor
      · rintro ⟨hs, hr, hlast⟩
        refine ⟨by omega, hr, ?_⟩
        intro u hsu hut
        by_cases hu : u = t
        · simpa [hu] using he
        · exact hlast u hsu (by omega)
      · rintro ⟨hs, hr, hlast⟩
        have hst : s < t := by
          by_contra hn
          have hse : s = t := by omega
          simp [hse, he] at hr
        exact ⟨hst, hr, fun u hsu hut => hlast u hsu (by omega)⟩
    | true =>
      simp only [latestTrigger, he, ite_true, Option.some.injEq]
      constructor
      · intro hs
        subst s
        exact ⟨by omega, he, by intro u htu hut; omega⟩
      · rintro ⟨hs, hr, hlast⟩
        by_contra hn
        have hst : s < t := by omega
        have hf := hlast t hst (by omega)
        simp [he] at hf

/-- `none` denotes startup, not a hidden unspecified event or absent hardware sample. -/
theorem latestTrigger_none_iff (input : Nat → Bool) (t : Nat) :
    latestTrigger input t = none ↔ ∀ u, u < t → rising input u = false := by
  induction t with
  | zero => simp [latestTrigger]
  | succ t ih =>
    cases he : rising input t with
    | false =>
      simp only [latestTrigger, he, Bool.false_eq_true, ite_false]
      rw [ih]
      constructor
      · intro h u hu
        by_cases hut : u = t
        · simpa [hut] using he
        · exact h u (by omega)
      · intro h u hu
        exact h u (by omega)
    | true =>
      simp only [latestTrigger, he, ite_true, Option.some_ne_none, false_iff]
      intro h
      have hf := h t (by omega)
      simp [he] at hf

theorem age_zero (input : Nat → Bool) : age input 0 = 0 := rfl

theorem age_succ (input : Nat → Bool) (t : Nat) :
    age input (t + 1) = if rising input t then 0 else age input t + 1 := by
  cases he : rising input t with
  | false =>
    have hs : episodeStart input (t + 1) = episodeStart input t := by
      simp [episodeStart, latestTrigger, he]
    have hb := episodeStart_le input t
    simp only [age, hs, Bool.false_eq_true, ite_false]
    omega
  | true => simp [age, episodeStart, latestTrigger, he]

theorem remaining_eq_age (L : Nat) (input : Nat → Bool) (t : Nat) :
    remaining L input t = L - age input t := by
  induction t with
  | zero => simp [remaining, age_zero]
  | succ t ih =>
    rw [remaining, age_succ]
    cases he : rising input t <;> simp [ih, Nat.sub_sub]

theorem remaining_le_length (L : Nat) (input : Nat → Bool) (t : Nat) :
    remaining L input t ≤ L := by
  rw [remaining_eq_age]
  exact Nat.sub_le _ _

/-- A trigger owns the subsequent episode precisely when no later trigger has intervened. -/
theorem trigger_episode (input : Nat → Bool) (s n : Nat)
    (hs : rising input s = true)
    (quiet : ∀ u, s < u → u < s + 1 + n → rising input u = false) :
    latestTrigger input (s + 1 + n) = some s ∧
      age input (s + 1 + n) = n := by
  have he : latestTrigger input (s + 1 + n) = some s :=
    (latestTrigger_some_iff input (s + 1 + n) s).mpr ⟨by omega, hs, quiet⟩
  refine ⟨he, ?_⟩
  simp only [age, episodeStart, he]
  omega

theorem startup_episode (input : Nat → Bool) (t : Nat)
    (quiet : ∀ u, u < t → rising input u = false) :
    latestTrigger input t = none ∧ age input t = t := by
  have he := (latestTrigger_none_iff input t).mpr quiet
  exact ⟨he, by simp [age, episodeStart, he]⟩

/-- A simple legal input, low before `s` and held high from `s` onward. -/
def oneTrigger (s : Nat) (t : Nat) : Bool := decide (s ≤ t)

theorem oneTrigger_rising (s t : Nat) : rising (oneTrigger s) t = decide (t = s) := by
  cases t with
  | zero =>
    cases s <;> rfl
  | succ t =>
    simp only [rising, previousInput, oneTrigger]
    by_cases h : s ≤ t
    · have h' : s ≤ t + 1 := by omega
      simp [h, h', show t + 1 ≠ s by omega]
    · by_cases h' : s ≤ t + 1
      · have hs : t + 1 = s := by omega
        simp [h, hs]
      · simp [h, h', show t + 1 ≠ s by omega]

theorem oneTrigger_episode (s n : Nat) :
    latestTrigger (oneTrigger s) (s + 1 + n) = some s ∧
      age (oneTrigger s) (s + 1 + n) = n := by
  apply trigger_episode
  · simp [oneTrigger_rising]
  · intro u hsu _
    simp [oneTrigger_rising, show u ≠ s by omega]

/-- Identical prefixes determine identical event identity; no future sample is consulted. -/
theorem latestTrigger_prefix (x y : Nat → Bool) (t : Nat)
    (h : ∀ s, s < t → x s = y s) : latestTrigger x t = latestTrigger y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hp : previousInput x t = previousInput y t := by
      cases t with
      | zero => rfl
      | succ u => exact h u (by omega)
    have hr : rising x t = rising y t := by rw [rising, rising, h t (by omega), hp]
    simp only [latestTrigger, hr]
    rw [ih (fun s hs => h s (by omega))]

/-- Event identity includes a clock ordinal within the episode, so equal payloads never
    identify distinct contributing clocks. -/
theorem eventIdentity_injective (input : Nat → Bool) (t u : Nat)
    (h : eventIdentity input t = eventIdentity input u) : t = u := by
  have he : latestTrigger input t = latestTrigger input u := congrArg Prod.fst h
  have ha : age input t = age input u := congrArg Prod.snd h
  have hb : episodeStart input t = episodeStart input u := by simp [episodeStart, he]
  have ht := episodeStart_le input t
  have hu := episodeStart_le input u
  unfold age at ha
  omega

theorem episode_order (input : Nat → Bool) (t u : Nat)
    (htu : t < u) (he : latestTrigger input t = latestTrigger input u) :
    age input t < age input u := by
  have hb : episodeStart input t = episodeStart input u := by simp [episodeStart, he]
  have ht := episodeStart_le input t
  have hu := episodeStart_le input u
  unfold age
  omega

end Casper.Blocks.TriggeredCounter

/-! ## Positive-length refinement and contract -/

namespace Casper.Blocks.TriggeredCounter

theorem step_encoding (L : Nat) (hL : 0 < L) (r : Nat) (hr : r ≤ L)
    (previous current : Bool) :
    step L ⟨encodeRemaining L r, previous⟩ current =
      ⟨encodeRemaining L (if current && !previous then L else r - 1), current⟩ := by
  rw [step_eq, msb_encodeRemaining L r hL hr]
  have hs : startCount L % modulus L = startCount L :=
    Nat.mod_eq_of_lt (startCount_bounds L hL).2
  cases he : current && !previous with
  | true => simp [hs, encodeRemaining_initial L hL]
  | false =>
    by_cases hz : r = 0
    · simp [hz]
    · have hp : 0 < r := by omega
      simp [hp, advance_encodeRemaining L r hp hr]

/-- All counter states and the delayed-trigger state, for arbitrary Boolean histories and
    every finite clock index. No child correctness or transition contract is assumed. -/
theorem run_state (L : Nat) (hL : 0 < L) (input : Nat → Bool) (t : Nat) :
    run L input t = ⟨encodeRemaining L (remaining L input t), previousInput input t⟩ := by
  induction t with
  | zero =>
    rw [run, initial_eq]
    simp [remaining, previousInput, encodeRemaining_initial L hL,
      Nat.mod_eq_of_lt (startCount_bounds L hL).2]
  | succ t ih =>
    rw [run, ih, step_encoding L hL _ (remaining_le_length L input t)]
    rfl

theorem run_state_latest (L : Nat) (hL : 0 < L) (input : Nat → Bool) (t : Nat) :
    run L input t =
      ⟨encodeRemaining L (L - age input t), previousInput input t⟩ := by
  rw [run_state L hL, remaining_eq_age]

/-- The implementation's actual slice results equal the independent event-and-age contract. -/
theorem run_output_eq_spec (L : Nat) (hL : 0 < L) (input : Nat → Bool) (t : Nat) :
    runOutput L input t = specification L input t := by
  have hrL := remaining_le_length L input t
  have hvalid : decide (0 < remaining L input t) = decide (age input t < L) := by
    simp only [remaining_eq_age, Nat.sub_pos_iff_lt]
  have hcount : (if remaining L input t = 0 then 0 else capacity L - remaining L input t) =
      (if age input t < L then capacity L - L + age input t else 0) := by
    rw [remaining_eq_age]
    have hc := length_le_capacity L
    split_ifs <;> omega
  unfold runOutput
  rw [run_state L hL, output_eq]
  simp only [msb_encodeRemaining L _ hL hrL, low_encodeRemaining L _ hL hrL, hvalid, hcount]
  rfl

/-- Positive-length core contract. All positive resolved lengths, all input histories, and all
    clock indices are quantified. The state and both public ports are fully determined. -/
theorem run_contract (L : Nat) (hL : 0 < L) (input : Nat → Bool) (t : Nat) :
    run L input t = ⟨encodeRemaining L (L - age input t), previousInput input t⟩ ∧
    runOutput L input t = specification L input t ∧
    (run L input t).counter < modulus L ∧
    (runOutput L input t).size = 2 := by
  refine ⟨run_state_latest L hL input t, run_output_eq_spec L hL input t, ?_, ?_⟩
  · rw [run_state L hL]
    exact encodeRemaining_lt_modulus L _ (remaining_le_length L input t)
  · exact output_shape L _

/-- Contract for the optional positive-only checked helper. Its rejections are a utility policy;
    the total signed family model and the source mask have no matching validation callback. -/
theorem runResolved_contract (len : Int) (input : Nat → Bool) (t : Nat) :
    runResolved len input t =
      if 0 < len then .ok (specification len.toNat input t)
      else .error "triggered_counter resolved length must be positive" := by
  by_cases h : 0 < len
  · have hL : 0 < len.toNat := by omega
    simp [runResolved, resolveLength, h, run_output_eq_spec len.toNat hL]
  · simp [runResolved, resolveLength, h]

/-- For every ordinary length, count is present with the exact unsigned integer metadata
    and a raw value in range, including the idle value. -/
theorem count_present_metadata (L : Nat) (hL : 1 < L) (input : Nat → Bool) (t : Nat) :
    ∃ v, (runOutput L input t)[0]? = some (some v) ∧
      v.ty = ({ w := countBits L } : Casper.HW.Ty) ∧ v.bits < capacity L := by
  rw [run_output_eq_spec L (by omega)]
  refine ⟨countWord L (if age input t < L then capacity L - L + age input t else 0),
    by simp [specification, hL], rfl, ?_⟩
  have hc := length_le_capacity L
  have hp := capacity_pos L
  simp only [countWord]
  split_ifs <;> omega

theorem valid_port_present (L : Nat) (hL : 0 < L) (input : Nat → Bool) (t : Nat) :
    (runOutput L input t)[1]? = some (some (bit (decide (age input t < L)))) := by
  rw [run_output_eq_spec L hL]
  simp [specification]

theorem count_absent_iff_one (L : Nat) (hL : 0 < L) (input : Nat → Bool) (t : Nat) :
    (runOutput L input t)[0]? = some none ↔ L = 1 := by
  rw [run_output_eq_spec L hL]
  by_cases h : 1 < L
  · simp [specification, h, show L ≠ 1 by omega]
  · have he : L = 1 := by omega
    simp [specification, he]

/-- A trigger resets on the next clock, including while the counter's enable feedback is low. -/
theorem trigger_reset_priority (L : Nat) (hL : 0 < L) (s : State) (current : Bool)
    (he : (current && !s.previous) = true) :
    step L s current = ⟨startCount L, current⟩ := by
  rw [step_eq]
  simp [he, Nat.mod_eq_of_lt (startCount_bounds L hL).2]

theorem rising_resets_next (L : Nat) (hL : 0 < L) (input : Nat → Bool) (t : Nat)
    (he : rising input t = true) :
    run L input (t + 1) = ⟨startCount L, input t⟩ := by
  rw [run_state L hL]
  simp [remaining, he, encodeRemaining_initial L hL, previousInput]

/-- With no reset and an idle counter, the zero state holds. The delay still samples input. -/
theorem idle_holds (L : Nat) (previous current : Bool)
    (he : (current && !previous) = false) :
    step L ⟨0, previous⟩ current = ⟨0, current⟩ := by
  rw [step_eq]
  simp [he, msb]

/-- Startup is already an active run; it does not wait for a trigger. -/
theorem startup_output (L : Nat) (hL : 0 < L) (input : Nat → Bool) :
    runOutput L input 0 =
      #[if 1 < L then some (countWord L (capacity L - L)) else none, some (bit true)] := by
  rw [run_output_eq_spec L hL]
  simp [specification, age_zero, hL]

/-- If the latest episode has finished, valid is low and the reachable counter is zero. -/
theorem completed_episode (L : Nat) (hL : 0 < L) (input : Nat → Bool) (t : Nat)
    (ht : L ≤ age input t) :
    (run L input t).counter = 0 ∧
    runOutput L input t =
      #[if 1 < L then some (countWord L 0) else none, some (bit false)] := by
  rw [run_state_latest L hL, run_output_eq_spec L hL]
  simp [show L - age input t = 0 by omega, specification, show ¬age input t < L by omega]

/-- Full produced run after an identified trigger, under the explicit condition that no newer
    trigger has cancelled its suffix. This states production, including the exact stop boundary. -/
theorem after_trigger (L : Nat) (hL : 0 < L) (input : Nat → Bool) (s n : Nat)
    (hs : rising input s = true)
    (quiet : ∀ u, s < u → u < s + 1 + n → rising input u = false) :
    eventIdentity input (s + 1 + n) = (some s, n) ∧
    runOutput L input (s + 1 + n) =
      #[if 1 < L then
          some (countWord L (if n < L then capacity L - L + n else 0))
        else none,
        some (bit (decide (n < L)))] := by
  obtain ⟨he, ha⟩ := trigger_episode input s n hs quiet
  constructor
  · simp [eventIdentity, he, ha]
  · rw [run_output_eq_spec L hL]
    simp [specification, ha]

/-- No trigger before a cycle means its event is startup and its age is the absolute clock. -/
theorem without_trigger (L : Nat) (hL : 0 < L) (input : Nat → Bool) (t : Nat)
    (quiet : ∀ u, u < t → rising input u = false) :
    eventIdentity input t = (none, t) ∧
    runOutput L input t =
      #[if 1 < L then
          some (countWord L (if t < L then capacity L - L + t else 0))
        else none,
        some (bit (decide (t < L)))] := by
  obtain ⟨he, ha⟩ := startup_episode input t quiet
  constructor
  · simp [eventIdentity, he, ha]
  · rw [run_output_eq_spec L hL]
    simp [specification, ha]

/-- Every positive length has a legal input that produces the complete valid interval after a
    trigger. For `L ≥ 2` every count is present; for `L = 1` the empty slice remains absent. -/
theorem productive_witness (L : Nat) (hL : 0 < L) (s n : Nat) :
    eventIdentity (oneTrigger s) (s + 1 + n) = (some s, n) ∧
    runOutput L (oneTrigger s) (s + 1 + n) =
      #[if 1 < L then
          some (countWord L (if n < L then capacity L - L + n else 0))
        else none,
        some (bit (decide (n < L)))] := by
  apply after_trigger L hL
  · simp [oneTrigger_rising]
  · intro u hsu _
    simp [oneTrigger_rising, show u ≠ s by omega]

/-- State and outputs depend only on past inputs. -/
theorem run_prefix (L : Nat) (x y : Nat → Bool) (t : Nat)
    (h : ∀ s, s < t → x s = y s) :
    run L x t = run L y t ∧ runOutput L x t = runOutput L y t := by
  have hr : run L x t = run L y t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [run, run, ih (fun s hs => h s (by omega)), h t (by omega)]
  exact ⟨hr, by simp [runOutput, hr]⟩

/-- A payload cannot repeat within one active episode. -/
theorem no_duplicate_count_within_episode (L : Nat) (hL : 1 < L)
    (input : Nat → Bool) (t u : Nat)
    (he : latestTrigger input t = latestTrigger input u)
    (ht : age input t < L) (hu : age input u < L)
    (hc : (runOutput L input t)[0]? = (runOutput L input u)[0]?) : t = u := by
  rw [run_output_eq_spec L (by omega), run_output_eq_spec L (by omega)] at hc
  have hbits : capacity L - L + age input t = capacity L - L + age input u := by
    simpa [specification, hL, ht, hu, countWord] using hc
  have hb : episodeStart input t = episodeStart input u := by simp [episodeStart, he]
  have hbt := episodeStart_le input t
  have hbu := episodeStart_le input u
  have ha : age input t = age input u := by
    omega
  unfold age at ha
  omega

end Casper.Blocks.TriggeredCounter

/-! ## Positive-length and control witnesses -/

namespace Casper.Blocks.TriggeredCounter

def lowInput : Nat → Bool := fun _ => false
def highInput : Nat → Bool := fun _ => true

theorem lowInput_no_edges (t : Nat) : rising lowInput t = false := by
  cases t <;> rfl

theorem highInput_one_edge : rising highInput 0 = true ∧
    ∀ t, rising highInput (t + 1) = false := by
  exact ⟨rfl, fun _ => rfl⟩

/-- Parameterized spontaneous startup witness, including its exact stopping time. -/
theorem startup_witness (L : Nat) (hL : 0 < L) (t : Nat) :
    eventIdentity lowInput t = (none, t) ∧
    runOutput L lowInput t =
      #[if 1 < L then
          some (countWord L (if t < L then capacity L - L + t else 0))
        else none,
        some (bit (decide (t < L)))] := by
  exact without_trigger L hL lowInput t (fun u _ => lowInput_no_edges u)

/-- The smallest ordinary count port: two one-bit values followed by an idle zero. -/
theorem length_two_witness :
    [runOutput 2 lowInput 0, runOutput 2 lowInput 1, runOutput 2 lowInput 2] =
      [#[some (countWord 2 0), some (bit true)],
       #[some (countWord 2 1), some (bit true)],
       #[some (countWord 2 0), some (bit false)]] := by decide

/-- Positive one has a valid pulse but no count sample: the actual low Slice rejects its range. -/
theorem length_one_witness :
    [runOutput 1 lowInput 0, runOutput 1 lowInput 1] =
      [#[none, some (bit true)], #[none, some (bit false)]] := by decide

/-- A non-power-of-two run length starts its low counter at `H - L`, here `8 - 5 = 3`. -/
theorem length_five_offset_witness :
    (List.range 7).map (runOutput 5 lowInput) =
      [#[some (countWord 5 3), some (bit true)],
       #[some (countWord 5 4), some (bit true)],
       #[some (countWord 5 5), some (bit true)],
       #[some (countWord 5 6), some (bit true)],
       #[some (countWord 5 7), some (bit true)],
       #[some (countWord 5 0), some (bit false)],
       #[some (countWord 5 0), some (bit false)]] := by decide

theorem default_eight_witness :
    runOutput 8 lowInput 0 = #[some (countWord 8 0), some (bit true)] ∧
    runOutput 8 lowInput 7 = #[some (countWord 8 7), some (bit true)] ∧
    runOutput 8 lowInput 8 = #[some (countWord 8 0), some (bit false)] := by decide

/-- A high input at zero retriggers the already active startup run once; holding it high
    thereafter does not reload at every clock. -/
theorem held_high_witness :
    (List.range 5).map (runOutput 3 highInput) =
      [#[some (countWord 3 1), some (bit true)],
       #[some (countWord 3 1), some (bit true)],
       #[some (countWord 3 2), some (bit true)],
       #[some (countWord 3 3), some (bit true)],
       #[some (countWord 3 0), some (bit false)]] := by decide

/-- Reset takes effect despite the low enable feedback in idle. -/
theorem idle_restart_witness :
    runOutput 3 (oneTrigger 5) 5 = #[some (countWord 3 0), some (bit false)] ∧
    runOutput 3 (oneTrigger 5) 6 = #[some (countWord 3 1), some (bit true)] ∧
    runOutput 3 (oneTrigger 5) 8 = #[some (countWord 3 3), some (bit true)] ∧
    runOutput 3 (oneTrigger 5) 9 = #[some (countWord 3 0), some (bit false)] := by decide

/-- A reset coinciding with the last active count beats wraparound; valid remains asserted. -/
theorem terminal_retrigger_witness :
    runOutput 3 (oneTrigger 2) 2 = #[some (countWord 3 3), some (bit true)] ∧
    runOutput 3 (oneTrigger 2) 3 = #[some (countWord 3 1), some (bit true)] ∧
    runOutput 3 (oneTrigger 2) 6 = #[some (countWord 3 0), some (bit false)] := by decide

/-- Earlier run suffixes are cancelled by a newer trigger. -/
theorem retrigger_cancellation_witness :
    eventIdentity (oneTrigger 2) 2 = (none, 2) ∧
    eventIdentity (oneTrigger 2) 3 = (some 2, 0) ∧
    runOutput 5 (oneTrigger 2) 2 = #[some (countWord 5 5), some (bit true)] ∧
    runOutput 5 (oneTrigger 2) 3 = #[some (countWord 5 3), some (bit true)] := by decide

/-- Falling inputs update history but do not reload the source's rising-edge counter. -/
theorem falling_edge_witness :
    (run 3 (fun t => t == 0) 2).counter = 6 ∧
    runOutput 3 (fun t => t == 0) 2 = #[some (countWord 3 2), some (bit true)] := by decide

/-- Rejections by the optional positive-only utility, not errors of the CASPER mask. -/
theorem rejected_integer_witness :
    runResolved 0 lowInput 10 = .error "triggered_counter resolved length must be positive" ∧
    runResolved (-3) lowInput 10 = .error "triggered_counter resolved length must be positive" := by
  decide

end Casper.Blocks.TriggeredCounter

/-! ## Complete signed-integer family and Netlist.eval correspondence -/

namespace Casper.Blocks.TriggeredCounter

open Casper.HW Casper.HW.Netlist Casper.Blocks

def signedInitial (len : Int) : State :=
  { counter := ((signedPrimitive len).initState []).map TV.bits |>.getD 0,
    previous := false }

/-- Execute the same source edge child, MSB feedback, and existing Counter primitive. -/
def signedNextCounter (len : Int) (s : State) (current : Bool) : Option TV := do
  let reset ← edgeValue s.previous current
  let enable ← validPrimitive.evalComb [counterWord len.natAbs s.counter]
  (signedPrimitive len).stepState (some (counterWord len.natAbs s.counter))
    [some reset, some enable]

def signedStep (len : Int) (s : State) (current : Bool) : State :=
  { counter := (signedNextCounter len s current).map TV.bits |>.getD 0,
    previous := current }

def signedRun (len : Int) (input : Nat → Bool) : Nat → State
  | 0 => signedInitial len
  | t + 1 => signedStep len (signedRun len input t) (input t)

def signedOutput (len : Int) (s : State) : Array (Option TV) := output len.natAbs s

def signedRunOutput (len : Int) (input : Nat → Bool) (t : Nat) : Array (Option TV) :=
  signedOutput len (signedRun len input t)

theorem signedRun_previous (len : Int) (input : Nat → Bool) (t : Nat) :
    (signedRun len input t).previous = previousInput input t := by
  cases t <;> rfl

/-- Independent state contract, using only the latest input event and its age. -/
def signedStateSpecification (len : Int) (input : Nat → Bool) (t : Nat) : State :=
  if 0 < len then
    ⟨encodeRemaining len.toNat (len.toNat - age input t), previousInput input t⟩
  else if len.natAbs = capacity len.natAbs then
    ⟨encodeRemaining len.natAbs (len.natAbs - age input t), previousInput input t⟩
  else ⟨len.natAbs, previousInput input t⟩

/-- Independent public contract for the exhaustive signed-integer partition.
    Zero and negative non-powers of two are permanently idle in the Lean primitive model. -/
def signedSpecification (len : Int) (input : Nat → Bool) (t : Nat) : Array (Option TV) :=
  if 0 < len then specification len.toNat input t
  else if len = 0 then #[none, some (bit false)]
  else if len.natAbs = capacity len.natAbs then specification len.natAbs input t
  else #[if 1 < len.natAbs then some (countWord len.natAbs len.natAbs) else none,
         some (bit false)]

/-- Exact primitive initialization, including unsigned reduction of a large start constant. -/
theorem signed_counter_initial (len : Int) :
    (signedPrimitive len).initState [] =
      some (counterWord len.natAbs (signedStart len % modulus len.natAbs)) := by
  simp [signedPrimitive, signedCfg, counterCfg, counterWord, Prim.initState, modulus_eq_pow]

theorem signed_counter_commit (len : Int) (q : Nat) (reset enable : Bool) :
    (signedPrimitive len).stepState (some (counterWord len.natAbs q))
      [some (bit reset), some (bit enable)] =
    some (counterWord len.natAbs (if reset then signedStart len % modulus len.natAbs
      else if enable then (q + 1) % modulus len.natAbs else q)) := by
  cases reset <;> cases enable <;>
    simp [signedPrimitive, signedCfg, counterCfg, counterWord, bit, edgeBit, Prim.stepState,
      modulus_eq_pow]

theorem signedInitial_eq (len : Int) :
    signedInitial len = ⟨signedStart len % modulus len.natAbs, false⟩ := by
  simp [signedInitial, signed_counter_initial, counterWord]

theorem signedNextCounter_eq (len : Int) (s : State) (current : Bool) :
    signedNextCounter len s current =
      some (counterWord len.natAbs
        (if current && !s.previous then signedStart len % modulus len.natAbs
         else if msb len.natAbs s.counter then (s.counter + 1) % modulus len.natAbs
         else s.counter)) := by
  simp only [signedNextCounter, edgeValue_eq, valid_slice]
  exact signed_counter_commit len s.counter (current && !s.previous) (msb len.natAbs s.counter)

theorem signedStep_eq (len : Int) (s : State) (current : Bool) :
    signedStep len s current =
      ⟨if current && !s.previous then signedStart len % modulus len.natAbs
       else if msb len.natAbs s.counter then (s.counter + 1) % modulus len.natAbs
       else s.counter, current⟩ := by
  simp [signedStep, signedNextCounter_eq, counterWord]

theorem signedOutput_eq (len : Int) (s : State) :
    signedOutput len s =
      #[if 1 < len.natAbs then some (countWord len.natAbs (s.counter % capacity len.natAbs))
        else none, some (bit (msb len.natAbs s.counter))] := by
  exact output_eq len.natAbs s

theorem signedInitial_nat (L : Nat) : signedInitial (L : Int) = initial L := by
  rw [signedInitial_eq, initial_eq]
  simp [signedStart_nat]

theorem signedStep_nat (L : Nat) (s : State) (current : Bool) :
    signedStep (L : Int) s current = step L s current := by
  rw [signedStep_eq, step_eq]
  simp [signedStart_nat]

theorem signedRun_nat (L : Nat) (input : Nat → Bool) (t : Nat) :
    signedRun (L : Int) input t = run L input t := by
  induction t with
  | zero => exact signedInitial_nat L
  | succ t ih => rw [signedRun, run, ih, signedStep_nat]

theorem signedRunOutput_nat (L : Nat) (input : Nat → Bool) (t : Nat) :
    signedRunOutput (L : Int) input t = runOutput L input t := by
  simp [signedRunOutput, signedOutput, signedRun_nat, runOutput]

theorem signedInitial_neg (a : Nat) : signedInitial (-(a : Int)) = ⟨a, false⟩ := by
  rw [signedInitial_eq]
  simp [signedStart_neg_mod]

theorem startCount_power (a : Nat) (ha : a = capacity a) : startCount a = a := by
  unfold startCount modulus
  omega

theorem signedInitial_neg_power (a : Nat) (ha : a = capacity a) :
    signedInitial (-(a : Int)) = initial a := by
  rw [signedInitial_neg, initial_eq, startCount_power a ha,
    Nat.mod_eq_of_lt (magnitude_lt_modulus a)]

theorem signedStep_neg_power (a : Nat) (ha : a = capacity a) (s : State) (current : Bool) :
    signedStep (-(a : Int)) s current = step a s current := by
  rw [signedStep_eq, step_eq, startCount_power a ha]
  simp [signedStart_neg_mod, Nat.mod_eq_of_lt (magnitude_lt_modulus a)]

/-- Negative powers of two have exactly the same represented execution as their magnitude. -/
theorem signedRun_neg_power (a : Nat) (ha : a = capacity a) (input : Nat → Bool) (t : Nat) :
    signedRun (-(a : Int)) input t = run a input t := by
  induction t with
  | zero => exact signedInitial_neg_power a ha
  | succ t ih => rw [signedRun, run, ih, signedStep_neg_power a ha]

theorem signedRunOutput_neg_power (a : Nat) (ha : a = capacity a)
    (input : Nat → Bool) (t : Nat) :
    signedRunOutput (-(a : Int)) input t = runOutput a input t := by
  simp [signedRunOutput, signedOutput, signedRun_neg_power a ha, runOutput]

theorem capacity_power (k : Nat) : capacity (2 ^ k) = 2 ^ k := by
  simp [capacity, countBits, Nat.clog_pow 2 k (by decide)]

/-- Every nonnegative exponent supplies a member of the productive negative class. -/
theorem negative_power_family (k : Nat) (input : Nat → Bool) (t : Nat) :
    signedRun (-((2 ^ k : Nat) : Int)) input t = run (2 ^ k) input t := by
  exact signedRun_neg_power (2 ^ k) (capacity_power k).symm input t

theorem msb_below_capacity (a q : Nat) (hq : q < capacity a) : msb a q = false := by
  simp [msb, Nat.div_eq_of_lt hq]

theorem signedStep_neg_idle (a : Nat) (ha : a < capacity a) (previous current : Bool) :
    signedStep (-(a : Int)) ⟨a, previous⟩ current = ⟨a, current⟩ := by
  rw [signedStep_eq]
  simp [signedStart_neg_mod, msb_below_capacity a a ha]

/-- The entire negative non-power-of-two execution is idle, regardless of retriggers. -/
theorem signedRun_neg_idle (a : Nat) (ha : a < capacity a)
    (input : Nat → Bool) (t : Nat) :
    signedRun (-(a : Int)) input t = ⟨a, previousInput input t⟩ := by
  induction t with
  | zero => exact signedInitial_neg a
  | succ t ih =>
    simp only [signedRun, ih, signedStep_neg_idle a ha, previousInput]

theorem signedRunOutput_neg_idle (a : Nat) (ha : a < capacity a)
    (input : Nat → Bool) (t : Nat) :
    signedRunOutput (-(a : Int)) input t =
      #[if 1 < a then some (countWord a a) else none, some (bit false)] := by
  simp [signedRunOutput, signedOutput, signedRun_neg_idle a ha, output_eq,
    msb_below_capacity a a ha, Nat.mod_eq_of_lt ha]

theorem signedRun_zero (input : Nat → Bool) (t : Nat) :
    signedRun 0 input t = ⟨0, previousInput input t⟩ := by
  simpa using signedRun_neg_idle 0 (by decide) input t

theorem signedRunOutput_zero (input : Nat → Bool) (t : Nat) :
    signedRunOutput 0 input t = #[none, some (bit false)] := by
  simpa using signedRunOutput_neg_idle 0 (by decide) input t

/-- Exhaustive resolved-integer configuration classes; none is silently rejected. -/
theorem signed_configuration_partition (len : Int) :
    0 < len ∨ len = 0 ∨
      (len < 0 ∧ len.natAbs = capacity len.natAbs) ∨
      (len < 0 ∧ len.natAbs < capacity len.natAbs) := by
  have hbound := length_le_capacity len.natAbs
  by_cases hp : 0 < len
  · exact Or.inl hp
  by_cases hz : len = 0
  · exact Or.inr (Or.inl hz)
  by_cases hc : len.natAbs = capacity len.natAbs
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, hc⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

theorem signed_refinement (len : Int) (input : Nat → Bool) (t : Nat) :
    signedRun len input t = signedStateSpecification len input t ∧
    signedRunOutput len input t = signedSpecification len input t := by
  by_cases hp : 0 < len
  · have he : len = (len.toNat : Int) := by omega
    have hL : 0 < len.toNat := by omega
    have hr : signedRun len input t = run len.toNat input t := by
      conv_lhs => rw [he]
      exact signedRun_nat len.toNat input t
    have ho : signedRunOutput len input t = runOutput len.toNat input t := by
      conv_lhs => rw [he]
      exact signedRunOutput_nat len.toNat input t
    constructor
    · rw [hr, run_state_latest len.toNat hL]
      simp [signedStateSpecification, hp]
    · rw [ho, run_output_eq_spec len.toNat hL]
      simp [signedSpecification, hp]
  by_cases hz : len = 0
  · subst len
    constructor
    · simpa [signedStateSpecification, capacity, countBits] using signedRun_zero input t
    · simpa [signedSpecification] using signedRunOutput_zero input t
  have ha : 0 < len.natAbs := Int.natAbs_pos.mpr hz
  have he : len = -(len.natAbs : Int) := Int.eq_neg_natAbs_of_nonpos (by omega)
  by_cases hc : len.natAbs = capacity len.natAbs
  · have hr : signedRun len input t = run len.natAbs input t := by
      conv_lhs => rw [he]
      exact signedRun_neg_power len.natAbs hc input t
    have ho : signedRunOutput len input t = runOutput len.natAbs input t := by
      conv_lhs => rw [he]
      exact signedRunOutput_neg_power len.natAbs hc input t
    constructor
    · rw [hr, run_state_latest len.natAbs ha]
      unfold signedStateSpecification
      split_ifs
      rfl
    · rw [ho, run_output_eq_spec len.natAbs ha]
      unfold signedSpecification
      split_ifs
      rfl
  · have hl : len.natAbs < capacity len.natAbs := by
      have := length_le_capacity len.natAbs
      omega
    have hr : signedRun len input t = ⟨len.natAbs, previousInput input t⟩ := by
      conv_lhs => rw [he]
      exact signedRun_neg_idle len.natAbs hl input t
    have ho : signedRunOutput len input t =
        #[if 1 < len.natAbs then some (countWord len.natAbs len.natAbs) else none,
          some (bit false)] := by
      conv_lhs => rw [he]
      exact signedRunOutput_neg_idle len.natAbs hl input t
    constructor
    · simpa [signedStateSpecification, hp, hc] using hr
    · simpa [signedSpecification, hp, hz, hc] using ho

theorem signed_counter_bounded (len : Int) (input : Nat → Bool) (t : Nat) :
    (signedRun len input t).counter < modulus len.natAbs := by
  induction t with
  | zero =>
    simp only [signedRun, signedInitial_eq]
    exact Nat.mod_lt _ (modulus_pos _)
  | succ t ih =>
    rw [signedRun, signedStep_eq]
    dsimp only
    split_ifs <;> first | exact Nat.mod_lt _ (modulus_pos _) | exact ih

/-- Principal synchronous state-runner contract: all integers, histories and clocks. -/
theorem signed_run_contract (len : Int) (input : Nat → Bool) (t : Nat) :
    signedRun len input t = signedStateSpecification len input t ∧
    signedRunOutput len input t = signedSpecification len input t ∧
    (signedRun len input t).counter < modulus len.natAbs ∧
    (signedRunOutput len input t).size = 2 := by
  obtain ⟨hs, ho⟩ := signed_refinement len input t
  exact ⟨hs, ho, signed_counter_bounded len input t, rfl⟩

theorem signed_output_eq_spec (len : Int) (input : Nat → Bool) (t : Nat) :
    signedRunOutput len input t = signedSpecification len input t :=
  (signed_refinement len input t).2

/-! ### Exact `Netlist.eval` correspondence for `drawing len` (composing `edgeDetect`) -/

theorem eval_trig (len : Int) (input : Nat → Bool) (f t : Nat) :
    (drawing len).eval (trigInputs input) (f + 1) t .trig 1 = some (bit (input t)) := by
  rw [(drawing len).eval_inport (trigInputs input) (n := 1) (by simp [drawing, Netlist.prim])]
  rfl

/-- Compositional child discharge: evaluating `.edgeDetect` inside `drawing len` runs the
    certified `Casper.Blocks.edgeDetect "Rising" "Active High"` netlist via `Netlist.sem`
    and produces the exact rising-edge Boolean signal for every clock `t`. -/
theorem eval_edgeDetect (len : Int) (input : Nat → Bool) (f t : Nat) (hf : 2 ≤ f) :
    (drawing len).eval (trigInputs input) f t .edgeDetect 1 = some (bit (rising input t)) := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  rw [(drawing len).eval_lib (trigInputs input)
    (ref := "casper_library_misc/edge_detect")
    (ps := [("edge", "Rising"), ("polarity", "Active High")])
    (nin := 1) (nout := 1)
    (sem := Netlist.sem 0 (Casper.Blocks.edgeDetect "Rising" "Active High"))
    (by simp [drawing, edgeDetectPrim, Netlist.prim])]
  have hdrv : (drawing len).driver .edgeDetect 1 = some (.trig, 1) := by
    simp [drawing, Netlist.driver]
  have hins :
      ((List.range 1).toArray.map fun j => (List.range (t + 1)).toArray.map fun t' =>
        do let (s, q) ← (drawing len).driver .edgeDetect (j + 1)
           (drawing len).eval (trigInputs input) (g + 1) t' s q) =
      #[(List.range (t + 1)).toArray.map fun t' => some (edgeBit (input t'))] := by
    simp [List.range_one, hdrv, eval_trig, bit]
  rw [hins, rising_eq_edgeSpec]
  simpa [EdgeKind.mask, edgePolarity, bit] using
    Casper.Blocks.edgeDetect_event_complete .rising true 0 t t input (Nat.le_refl t)

theorem eval_msb_step (len : Int) (input : Nat → Bool) (f t : Nat) :
    (drawing len).eval (trigInputs input) (f + 1) t .msb 1 =
      ((drawing len).eval (trigInputs input) f t .counter 1).bind
        (fun x => validPrimitive.evalComb [x]) :=
  (drawing len).eval_unary0 (trigInputs input)
    (p := validPrimitive) (s := .counter) (q := 1)
    (by simp [drawing, Netlist.prim]) (by simp [drawing, Netlist.driver])
    rfl rfl rfl rfl (by intro k h; cases h) f t 1

theorem eval_allButMsb_step (len : Int) (input : Nat → Bool) (f t : Nat) :
    (drawing len).eval (trigInputs input) (f + 1) t .allButMsb 1 =
      ((drawing len).eval (trigInputs input) f t .counter 1).bind
        (fun x => countPrimitive.evalComb [x]) :=
  (drawing len).eval_unary0 (trigInputs input)
    (p := countPrimitive) (s := .counter) (q := 1)
    (by simp [drawing, Netlist.prim]) (by simp [drawing, Netlist.driver])
    rfl rfl rfl rfl (by intro k h; cases h) f t 1

theorem eval_counter_transition (len : Int) (input : Nat → Bool) (f t : Nat) :
    (drawing len).eval (trigInputs input) (f + 1) (t + 1) .counter 1 =
      (signedPrimitive len).stepState
        ((drawing len).eval (trigInputs input) f t .counter 1)
        [(drawing len).eval (trigInputs input) f t .edgeDetect 1,
         (drawing len).eval (trigInputs input) f t .msb 1] := by
  rw [(drawing len).eval_counter_succ (trigInputs input) (c := signedCfg len)
    (by simp [drawing, signedPrimitive, Netlist.prim])]
  simp [Netlist.inputs, Prim.arity, signedPrimitive, signedCfg, counterCfg,
    drawing, Netlist.driver, List.range_succ]

/-- Exact counter state under `Netlist.eval` for `drawing len`, closing the MSB-to-enable
    feedback loop and the embedded `edgeDetect` reset path without assumptions. -/
theorem eval_counter (len : Int) (input : Nat → Bool) (t f : Nat) (hf : 2 * t + 1 ≤ f) :
    (drawing len).eval (trigInputs input) f t .counter 1 =
      some (counterWord len.natAbs (signedRun len input t).counter) := by
  induction t generalizing f with
  | zero =>
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [(drawing len).eval_counter_zero (trigInputs input) (c := signedCfg len)
      (by simp [drawing, signedPrimitive, Netlist.prim])]
    simp [signedRun, signedInitial_eq, signedCfg, counterCfg, counterWord, modulus_eq_pow]
  | succ t ih =>
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 3 := ⟨f - 3, by omega⟩
    rw [eval_counter_transition, ih (g + 2) (by omega),
        eval_edgeDetect len input (g + 2) t (by omega),
        eval_msb_step, ih (g + 1) (by omega), Option.bind_some, valid_slice,
        signed_counter_commit]
    simp [signedRun, signedStep_eq, rising, signedRun_previous]

theorem eval_msb (len : Int) (input : Nat → Bool) (t f : Nat) (hf : 2 * t + 2 ≤ f) :
    (drawing len).eval (trigInputs input) f t .msb 1 =
      some (bit (msb len.natAbs (signedRun len input t).counter)) := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [eval_msb_step, eval_counter len input t g (by omega), Option.bind_some, valid_slice]

theorem eval_allButMsb (len : Int) (input : Nat → Bool) (t f : Nat) (hf : 2 * t + 2 ≤ f) :
    (drawing len).eval (trigInputs input) f t .allButMsb 1 =
      countPrimitive.evalComb [counterWord len.natAbs (signedRun len input t).counter] := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [eval_allButMsb_step, eval_counter len input t g (by omega), Option.bind_some]

theorem eval_count (len : Int) (input : Nat → Bool) (t f : Nat) (hf : 2 * t + 3 ≤ f) :
    (drawing len).eval (trigInputs input) f t .count 1 =
      (signedRunOutput len input t)[0]?.getD none := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [(drawing len).eval_outport (trigInputs input) (n := 1) (s := .allButMsb) (q := 1)
    (by simp [drawing, Netlist.prim]) (by simp [drawing, Netlist.driver])]
  rw [eval_allButMsb len input t g (by omega)]
  rfl

theorem eval_valid (len : Int) (input : Nat → Bool) (t f : Nat) (hf : 2 * t + 3 ≤ f) :
    (drawing len).eval (trigInputs input) f t .valid 1 =
      (signedRunOutput len input t)[1]?.getD none := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [(drawing len).eval_outport (trigInputs input) (n := 2) (s := .msb) (q := 1)
    (by simp [drawing, Netlist.prim]) (by simp [drawing, Netlist.driver])]
  rw [eval_msb len input t g (by omega)]
  simp [signedRunOutput, signedOutput, output, valid_slice]

/-- Exact equivalence between `Netlist.eval` execution of `drawing len` (`executeOutput`)
    and the synchronous state runner `signedRunOutput`. -/
theorem executeOutput_eq_signedRunOutput (len : Int) (input : Nat → Bool) (t : Nat) :
    executeOutput len input t = signedRunOutput len input t := by
  unfold executeOutput
  rw [eval_count len input t (fuel t) (by unfold fuel; omega),
      eval_valid len input t (fuel t) (by unfold fuel; omega)]
  simp [signedRunOutput, signedOutput, output]

/-- Exact equality of `Netlist.eval` execution of `drawing len` with the independent
    latest-trigger/elapsed-age specification `signedSpecification`. -/
theorem executeOutput_eq_spec (len : Int) (input : Nat → Bool) (t : Nat) :
    executeOutput len input t = signedSpecification len input t := by
  rw [executeOutput_eq_signedRunOutput, signed_output_eq_spec]

/-- Principal Netlist contract: for every resolved integer `len`, every total Boolean trigger
    history, every natural clock `t`, and every sufficient fuel `f ≥ 2 * t + 3`, evaluating
    the actual 7-node represented graph `drawing len` (with embedded certified `edgeDetect`)
    matches the independent state and output specifications and agrees with `signedRunOutput`. -/
theorem drawing_eval_contract (len : Int) (input : Nat → Bool) (t f : Nat)
    (hf : 2 * t + 3 ≤ f) :
    (drawing len).eval (trigInputs input) f t .edgeDetect 1 = some (bit (rising input t)) ∧
    (drawing len).eval (trigInputs input) f t .counter 1 =
      some (counterWord len.natAbs (signedStateSpecification len input t).counter) ∧
    #[(drawing len).eval (trigInputs input) f t .count 1,
      (drawing len).eval (trigInputs input) f t .valid 1] = signedSpecification len input t ∧
    executeOutput len input t = signedRunOutput len input t := by
  refine ⟨eval_edgeDetect len input f t (by omega), ?_, ?_,
          executeOutput_eq_signedRunOutput len input t⟩
  · rw [eval_counter len input t f (by omega), (signed_refinement len input t).1]
  · rw [eval_count len input t f hf, eval_valid len input t f hf]
    have h := executeOutput_eq_spec len input t
    unfold executeOutput at h
    rw [eval_count len input t (fuel t) (by unfold fuel; omega),
        eval_valid len input t (fuel t) (by unfold fuel; omega)] at h
    exact h

/-- Fuel independence above `2 * t + 3` for both public outports of `drawing len`. -/
theorem drawing_eval_fuel_independent (len : Int) (input : Nat → Bool) (t f g : Nat)
    (hf : 2 * t + 3 ≤ f) (hg : 2 * t + 3 ≤ g) :
    (drawing len).eval (trigInputs input) f t .count 1 =
      (drawing len).eval (trigInputs input) g t .count 1 ∧
    (drawing len).eval (trigInputs input) f t .valid 1 =
      (drawing len).eval (trigInputs input) g t .valid 1 := by
  rw [eval_count len input t f hf, eval_count len input t g hg,
      eval_valid len input t f hf, eval_valid len input t g hg]
  exact ⟨rfl, rfl⟩

/-- Prefix causality directly on the executed Netlist `drawing len`. -/
theorem drawing_eval_prefix (len : Int) (x y : Nat → Bool) (t f g : Nat)
    (hf : 2 * t + 3 ≤ f) (hg : 2 * t + 3 ≤ g) (h : ∀ s, s < t → x s = y s) :
    (drawing len).eval (trigInputs x) f t .count 1 =
      (drawing len).eval (trigInputs y) g t .count 1 ∧
    (drawing len).eval (trigInputs x) f t .valid 1 =
      (drawing len).eval (trigInputs y) g t .valid 1 := by
  have hrun : signedRun len x t = signedRun len y t := by
    clear hf hg
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [signedRun, signedRun, ih (fun s hs => h s (by omega)), h t (by omega)]
  rw [eval_count len x t f hf, eval_count len y t g hg,
      eval_valid len x t f hf, eval_valid len y t g hg]
  simp [signedRunOutput, hrun]

theorem signed_count_absent_iff (len : Int) (input : Nat → Bool) (t : Nat) :
    (signedRunOutput len input t)[0]? = some none ↔ len.natAbs ≤ 1 := by
  simp only [signedRunOutput, signedOutput_eq]
  by_cases h : 1 < len.natAbs
  · simp [h, show ¬len.natAbs ≤ 1 by omega]
  · simp [h, show len.natAbs ≤ 1 by omega]

/-- Every present count is an unsigned integer at binary point zero, in its exact bit range. -/
theorem signed_count_metadata (len : Int) (input : Nat → Bool) (t : Nat) (v : TV)
    (hv : ((signedRunOutput len input t)[0]?).bind id = some v) :
    v.ty = ({ w := countBits len.natAbs } : Ty) ∧ v.bits < capacity len.natAbs := by
  simp only [signedRunOutput, signedOutput_eq] at hv
  by_cases h : 1 < len.natAbs
  · have he : countWord len.natAbs
        ((signedRun len input t).counter % capacity len.natAbs) = v := by
      simpa [h] using hv
    subst v
    exact ⟨rfl, Nat.mod_lt _ (capacity_pos _)⟩
  · simp [h] at hv

/-- Exact integer decoding, with zero-width absence retained, over the independent state spec. -/
theorem signed_count_decoding (len : Int) (input : Nat → Bool) (t : Nat) :
    (((signedRunOutput len input t)[0]?).bind id).map TV.val =
      if 1 < len.natAbs then
        some (((signedStateSpecification len input t).counter % capacity len.natAbs : Nat) : Int)
      else none := by
  have hs := (signed_refinement len input t).1
  simp only [signedRunOutput, signedOutput_eq, hs]
  by_cases h : 1 < len.natAbs <;>
    simp [h, countWord, TV.val, Casper.Fixed.ofBits]

/-- Reset wins over the enable feedback in every signed configuration. -/
theorem signed_trigger_reset_priority (len : Int) (s : State) (current : Bool)
    (he : (current && !s.previous) = true) :
    signedStep len s current = ⟨signedStart len % modulus len.natAbs, current⟩ := by
  rw [signedStep_eq]
  simp [he]

/-- Any finite prefix agrees with every continuation sharing that prefix. -/
theorem signed_run_prefix (len : Int) (x y : Nat → Bool) (t : Nat)
    (h : ∀ s, s < t → x s = y s) :
    signedRun len x t = signedRun len y t ∧
    signedRunOutput len x t = signedRunOutput len y t := by
  have hs : signedRun len x t = signedRun len y t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [signedRun, signedRun, ih (fun s hs => h s (by omega)), h t (by omega)]
  exact ⟨hs, by simp [signedRunOutput, hs]⟩

/-- Every productive negative class has a legal witness delivering its complete run. -/
theorem negative_power_productive_witness (a : Nat) (ha : a = capacity a) (s n : Nat) :
    eventIdentity (oneTrigger s) (s + 1 + n) = (some s, n) ∧
    signedRunOutput (-(a : Int)) (oneTrigger s) (s + 1 + n) =
      #[if 1 < a then some (countWord a (if n < a then capacity a - a + n else 0))
        else none, some (bit (decide (n < a)))] := by
  have hp : 0 < a := by have := capacity_pos a; omega
  rw [signedRunOutput_neg_power a ha]
  exact productive_witness a hp s n

/-- No input history can make a zero or negative non-power-of-two counter valid. -/
theorem negative_idle_obstruction (a : Nat) (ha : a < capacity a)
    (input : Nat → Bool) (t : Nat) :
    (signedRunOutput (-(a : Int)) input t)[1]? = some (some (bit false)) := by
  rw [signedRunOutput_neg_idle a ha]
  simp

/-- Kernel-checked behavioral witness of the 1-clock IEEE-754 binary64 burst discrepancy at
    `len = 3 * 2^51 + 1 = 6,755,399,441,055,745`:
    replacing `start` in `signedCfg (3 * 2^51 + 1)` with its binary64 round-to-nearest-even
    value `5 * 2^51 = 11,258,999,068,426,240` yields the exact Counter configuration
    `signedCfg (3 * 2^51)`. At clock `t = 3 * 2^51`, the exact circuit is still valid with
    final count `2^53 - 1` (finishing at `3 * 2^51 + 1`), whereas the binary64-rounded
    circuit has already ended (`valid = false`, `count = 0`). -/
theorem binary64Counterexample_burst_divergence :
    signedCfg (3 * 2 ^ 51) =
      { signedCfg binary64CounterexampleLen with start := binary64CounterexampleRoundedStart } ∧
    executeOutput binary64CounterexampleLen lowInput (3 * 2 ^ 51) =
      #[some (countWord binary64CounterexampleLen.natAbs (2 ^ 53 - 1)), some (bit true)] ∧
    executeOutput (3 * 2 ^ 51) lowInput (3 * 2 ^ 51) =
      #[some (countWord (3 * 2 ^ 51) 0), some (bit false)] ∧
    executeOutput binary64CounterexampleLen lowInput (3 * 2 ^ 51 + 1) =
      #[some (countWord binary64CounterexampleLen.natAbs 0), some (bit false)] := by
  have hcbL : countBits binary64CounterexampleLen.natAbs = 53 := countBits_binary64Counterexample
  have hcbN : countBits ((3 * 2 ^ 51 : Int).natAbs) = 53 := by
    simpa using countBits_binary64RoundedNeighbor
  have hcfg :
      signedCfg (3 * 2 ^ 51) =
        { signedCfg binary64CounterexampleLen with start := binary64CounterexampleRoundedStart } := by
    unfold signedCfg counterCfg signedStart
    rw [modulus_eq_pow, hcbN, hcbL]
    have hs : (((2 ^ (53 + 1) : Nat) : Int) - (3 * 2 ^ 51 : Int)).toNat =
        binary64CounterexampleRoundedStart := by
      unfold binary64CounterexampleRoundedStart
      decide
    rw [hs]
  have hage0 : age lowInput (3 * 2 ^ 51) = 3 * 2 ^ 51 :=
    (startup_episode lowInput (3 * 2 ^ 51) (fun u _ => lowInput_no_edges u)).2
  have hage1 : age lowInput (3 * 2 ^ 51 + 1) = 3 * 2 ^ 51 + 1 :=
    (startup_episode lowInput (3 * 2 ^ 51 + 1) (fun u _ => lowInput_no_edges u)).2
  have hcapL : capacity binary64CounterexampleLen.natAbs = 2 ^ 53 := by
    simp [capacity, hcbL]
  have htoNatL : binary64CounterexampleLen.toNat = binary64CounterexampleLen.natAbs := by decide
  have hposL : 0 < binary64CounterexampleLen := by decide
  have hgt1L : 1 < binary64CounterexampleLen.natAbs := by decide
  have hposN : 0 < (3 * 2 ^ 51 : Int) := by decide
  have hgt1N : 1 < (3 * 2 ^ 51 : Nat) := by decide
  have htoNatN : (3 * 2 ^ 51 : Int).toNat = 3 * 2 ^ 51 := by decide
  have hlt : 3 * 2 ^ 51 < binary64CounterexampleLen.natAbs := by decide
  have hnotltN : ¬ (3 * 2 ^ 51 < 3 * 2 ^ 51) := by omega
  have hnotltL : ¬ (3 * 2 ^ 51 + 1 < binary64CounterexampleLen.natAbs) := by decide
  have hval : capacity binary64CounterexampleLen.natAbs -
      binary64CounterexampleLen.natAbs + 3 * 2 ^ 51 = 2 ^ 53 - 1 := by
    rw [hcapL]
    decide
  refine ⟨hcfg, ?_, ?_, ?_⟩
  · rw [executeOutput_eq_spec]
    simp only [signedSpecification, hposL, ↓reduceIte, specification, htoNatL, hgt1L, hage0,
      hlt, hval, decide_true]
  · rw [executeOutput_eq_spec]
    simp only [signedSpecification, hposN, ↓reduceIte, specification, htoNatN, hgt1N, hage0,
      hnotltN, decide_false]
  · rw [executeOutput_eq_spec]
    simp only [signedSpecification, hposL, ↓reduceIte, specification, htoNatL, hgt1L, hage1,
      hnotltL, decide_false]

theorem negative_one_witness :
    [signedRunOutput (-1) (fun _ => false) 0, signedRunOutput (-1) (fun _ => false) 1] =
      [#[none, some (bit true)], #[none, some (bit false)]] := by decide

theorem negative_two_witness :
    [signedRunOutput (-2) (fun _ => false) 0, signedRunOutput (-2) (fun _ => false) 1,
     signedRunOutput (-2) (fun _ => false) 2] =
      [#[some (countWord 2 0), some (bit true)],
       #[some (countWord 2 1), some (bit true)],
       #[some (countWord 2 0), some (bit false)]] := by decide

theorem negative_three_witness (input : Nat → Bool) (t : Nat) :
    signedRunOutput (-3) input t = #[some (countWord 3 3), some (bit false)] := by
  simpa using signedRunOutput_neg_idle 3 (by decide) input t

theorem zero_length_witness (input : Nat → Bool) (t : Nat) :
    signedRunOutput 0 input t = #[none, some (bit false)] := signedRunOutput_zero input t

end Casper.Blocks.TriggeredCounter

namespace Casper.Blocks.TriggeredCounter.Simulink
open Casper.Simulink Casper.HW

def inputs : Ports := noSync (single flagTy)

/-- Count and valid are separate data pins. Valid describes a trigger episode. -/
def outputs (len : Int) : Ports :=
  noSync (join (single (unsignedTy (countBits len.natAbs))) (single flagTy))

def trigger (x : Stream inputs) (t : Nat) : Bool := ((x t).data ()).getLsbD 0

def decode (len : Int) (y : Array (Option TV)) : PortFrame (outputs len) :=
  ⟨fun i => Bridge.unpack ((outputs len).ty i)
    (y[Sum.elim (fun _ => 0) (fun _ => 1) i]?.getD none), false⟩

def block (len : Int) : SimulinkBlock inputs (outputs len) :=
  ⟨fun x t => decode len (executeOutput len (trigger x) t)⟩

theorem spec (len : Int) :
    Spec (block len) (fun x t => decode len (signedSpecification len (trigger x) t)) := by
  intro x
  funext t
  exact congrArg (decode len) (executeOutput_eq_spec len (trigger x) t)

theorem positive_spec (L : Nat) (hL : 0 < L) :
    Spec (block L) (fun x t => decode L (specification L (trigger x) t)) := by
  intro x
  funext t
  apply congrArg (decode L)
  rw [executeOutput_eq_signedRunOutput, signedRunOutput_nat]
  exact (run_contract L hL (trigger x) t).2.1

end Casper.Blocks.TriggeredCounter.Simulink
