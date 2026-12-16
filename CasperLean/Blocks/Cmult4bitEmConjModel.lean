import CasperLean.Blocks.Cmult4bitEmConjArithmetic

/-!
Source-shaped circuit and explicit register transition semantics.  A tick is one
common resolved sample period.  Optional events and origin indices are logical
observations; the source has no valid, reset, enable, or origin port.
-/

namespace Casper.Cmult4bitEmConj

structure LatencyConfig where
  mult : Nat
  add : Nat
  deriving DecidableEq

def totalLatency (cfg : LatencyConfig) : Nat := cfg.mult + cfg.add

def defaultLatency : LatencyConfig := ⟨1, 0⟩

/-- Domain resolution for the mathematical model, not a MATLAB error routine. -/
def resolveLatency (mult add : Int) : Option LatencyConfig :=
  if 0 ≤ mult ∧ 0 ≤ add then some ⟨mult.toNat, add.toNat⟩ else none

theorem resolveLatency_supported (m a : Int) (hm : 0 ≤ m) (ha : 0 ≤ a) :
    resolveLatency m a = some ⟨m.toNat, a.toNat⟩ := by
  simp [resolveLatency, hm, ha]

theorem resolveLatency_negative (m a : Int) (h : m < 0 ∨ a < 0) :
    resolveLatency m a = none := by
  simp [resolveLatency, show ¬ (0 ≤ m ∧ 0 ≤ a) by omega]

theorem configuration_coverage (m a : Int) :
    (m < 0 ∨ a < 0) ∧ resolveLatency m a = none ∨
    (0 ≤ m ∧ 0 ≤ a) ∧ resolveLatency m a = some ⟨m.toNat, a.toNat⟩ := by
  by_cases h : 0 ≤ m ∧ 0 ≤ a
  · exact Or.inr ⟨h, resolveLatency_supported m a h.1 h.2⟩
  · have hn : m < 0 ∨ a < 0 := by omega
    exact Or.inl ⟨hn, resolveLatency_negative m a hn⟩

theorem latency_partition (cfg : LatencyConfig) :
    (cfg.mult = 0 ∧ cfg.add = 0) ∨
    (0 < cfg.mult ∧ cfg.add = 0) ∨
    (cfg.mult = 0 ∧ 0 < cfg.add) ∨
    (0 < cfg.mult ∧ 0 < cfg.add) := by
  omega

theorem resolved_latency_witness (cfg : LatencyConfig) :
    resolveLatency cfg.mult cfg.add = some cfg := by
  cases cfg
  simp [resolveLatency]

theorem default_latency_source : resolveLatency 1 0 = some defaultLatency := by decide

inductive InputPort where
  | a | b | c | d
  deriving DecidableEq

inductive ProductNode where
  | ac | ad | bc | bd
  deriving DecidableEq

def inputPorts : List String := ["a", "b", "c", "d"]

def outputPorts : List String := ["real", "imag"]

def sourceNodeNames : List String :=
  ["a", "b", "c", "d", "Resource Estimator", "ac", "ad", "bc", "bd",
   "imag_sum", "real_sum", "real", "imag"]

/-- Flattened source SID/port edges; Resource Estimator has no data edge. -/
def sourceWires : List (Nat × Nat × Nat × Nat) :=
  [(212, 1, 217, 1), (212, 1, 218, 1),
   (213, 1, 219, 1), (213, 1, 220, 1),
   (214, 1, 217, 2), (214, 1, 219, 2),
   (215, 1, 218, 2), (215, 1, 220, 2),
   (217, 1, 222, 1), (220, 1, 222, 2),
   (219, 1, 221, 1), (218, 1, 221, 2),
   (222, 1, 223, 1), (221, 1, 224, 1)]

def productInputs : ProductNode → InputPort × InputPort
  | .ac => (.a, .c)
  | .ad => (.a, .d)
  | .bc => (.b, .c)
  | .bd => (.b, .d)

def inputValue (x : Sample) : InputPort → Int
  | .a => x.a
  | .b => x.b
  | .c => x.c
  | .d => x.d

def evalProduct (node : ProductNode) (x : Sample) : Int :=
  inputValue x (productInputs node).1 * inputValue x (productInputs node).2

def graphProducts (x : Sample) : Products :=
  ⟨evalProduct .ac x, evalProduct .ad x, evalProduct .bc x, evalProduct .bd x⟩

theorem graphProducts_eq_mulStage (x : Sample) : graphProducts x = mulStage x := by
  rfl

theorem source_interface :
    inputPorts = ["a", "b", "c", "d"] ∧
    outputPorts = ["real", "imag"] ∧
    sourceNodeNames.length = 13 ∧ sourceWires.length = 14 := by decide

theorem no_control_ports :
    "en" ∉ inputPorts ∧ "rst" ∉ inputPorts ∧ "valid" ∉ inputPorts ∧
    "valid" ∉ outputPorts ∧ "overflow" ∉ outputPorts := by decide

theorem source_product_connections :
    productInputs .ac = (.a, .c) ∧ productInputs .ad = (.a, .d) ∧
    productInputs .bc = (.b, .c) ∧ productInputs .bd = (.b, .d) := by decide

/-- Resolved primitive settings. The estimator has no signal terminals. -/
inductive Cell where
  | inport (port : Nat)
  | outport (port : Nat)
  | estimator (source : String)
  | mult (source precision : String) (embedded : Bool) (latency : Nat)
  | addSub (source precision mode : String) (latency : Nat)
  deriving DecidableEq

def sourceNodes (cfg : LatencyConfig) : List (Nat × String × Cell) :=
  let mult := Cell.mult "xbsIndex_r4/Mult" "Full" true cfg.mult
  let sum := Cell.addSub "xbsIndex_r4/AddSub" "Full"
  [(212, "a", .inport 1), (213, "b", .inport 2),
   (214, "c", .inport 3), (215, "d", .inport 4),
   (216, "Resource Estimator", .estimator "xbsIndex_r4/Resource Estimator"),
   (217, "ac", mult), (218, "ad", mult), (219, "bc", mult), (220, "bd", mult),
   (221, "imag_sum", sum "Subtraction" cfg.add),
   (222, "real_sum", sum "Addition" cfg.add),
   (223, "real", .outport 1), (224, "imag", .outport 2)]

def cellAt (cfg : LatencyConfig) (sid : Nat) : Option Cell :=
  ((sourceNodes cfg).lookup sid).map Prod.snd

/-- Follow a driven terminal backwards. Each source has a single output. -/
def driver (dst port : Nat) : Option Nat :=
  (sourceWires.find? fun w => w.2.1 == 1 && w.2.2 == (dst, port)).map Prod.fst

/-- Exhaustive SID, name and primitive inventory, including the disconnected estimator. -/
theorem source_nodes_exact (cfg : LatencyConfig) :
    (sourceNodes cfg).map (fun n => n.2.1) = sourceNodeNames ∧
    sourceNodeNames = ["a", "b", "c", "d", "Resource Estimator", "ac", "ad", "bc", "bd",
      "imag_sum", "real_sum", "real", "imag"] ∧
    (sourceNodes cfg).map Prod.fst = [212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224] ∧
    cellAt cfg 212 = some (.inport 1) ∧ cellAt cfg 213 = some (.inport 2) ∧
    cellAt cfg 214 = some (.inport 3) ∧ cellAt cfg 215 = some (.inport 4) ∧
    cellAt cfg 216 = some (.estimator "xbsIndex_r4/Resource Estimator") ∧
    cellAt cfg 217 = some (.mult "xbsIndex_r4/Mult" "Full" true cfg.mult) ∧
    cellAt cfg 218 = some (.mult "xbsIndex_r4/Mult" "Full" true cfg.mult) ∧
    cellAt cfg 219 = some (.mult "xbsIndex_r4/Mult" "Full" true cfg.mult) ∧
    cellAt cfg 220 = some (.mult "xbsIndex_r4/Mult" "Full" true cfg.mult) ∧
    cellAt cfg 221 = some (.addSub "xbsIndex_r4/AddSub" "Full" "Subtraction" cfg.add) ∧
    cellAt cfg 222 = some (.addSub "xbsIndex_r4/AddSub" "Full" "Addition" cfg.add) ∧
    cellAt cfg 223 = some (.outport 1) ∧ cellAt cfg 224 = some (.outport 2) := by
  repeat' first | constructor | rfl

/-- Fourteen distinct driven terminals exhaust the fourteen edges. -/
theorem source_wires_exact :
    sourceWires.length = 14 ∧
    driver 217 1 = some 212 ∧ driver 217 2 = some 214 ∧
    driver 218 1 = some 212 ∧ driver 218 2 = some 215 ∧
    driver 219 1 = some 213 ∧ driver 219 2 = some 214 ∧
    driver 220 1 = some 213 ∧ driver 220 2 = some 215 ∧
    driver 221 1 = some 219 ∧ driver 221 2 = some 218 ∧
    driver 222 1 = some 217 ∧ driver 222 2 = some 220 ∧
    driver 223 1 = some 222 ∧ driver 224 1 = some 221 := by decide

def operand (fmt : FormatConfig) (cfg : LatencyConfig) (x : Sample)
    (sid port : Nat) : Option (WordFormat × Int) := do
  let src ← driver sid port
  match ← cellAt cfg src with
  | .inport 1 => some (fmt.a, x.a)
  | .inport 2 => some (fmt.b, x.b)
  | .inport 3 => some (fmt.c, x.c)
  | .inport 4 => some (fmt.d, x.d)
  | _ => none

structure ProductSignal where
  leftWidth : Nat
  rightWidth : Nat
  coefficient : Int
  point : Int
  latency : Nat

/-- Only embedded full-precision multipliers implement these product nodes. -/
def evalEmbedded (fmt : FormatConfig) (cfg : LatencyConfig) (x : Sample)
    (sid : Nat) : Option ProductSignal := do
  let some (.mult "xbsIndex_r4/Mult" "Full" true m) := cellAt cfg sid | none
  let (left, u) ← operand fmt cfg x sid 1
  let (right, v) ← operand fmt cfg x sid 2
  return ⟨left.width, right.width, u * v, left.binaryPoint + right.binaryPoint, m⟩

theorem embedded_products (fmt : FormatConfig) (cfg : LatencyConfig) (x : Sample) :
    evalEmbedded fmt cfg x 217 =
      some ⟨fmt.a.width, fmt.c.width, x.a * x.c, acBinaryPoint fmt, cfg.mult⟩ ∧
    evalEmbedded fmt cfg x 218 =
      some ⟨fmt.a.width, fmt.d.width, x.a * x.d, adBinaryPoint fmt, cfg.mult⟩ ∧
    evalEmbedded fmt cfg x 219 =
      some ⟨fmt.b.width, fmt.c.width, x.b * x.c, bcBinaryPoint fmt, cfg.mult⟩ ∧
    evalEmbedded fmt cfg x 220 =
      some ⟨fmt.b.width, fmt.d.width, x.b * x.d, bdBinaryPoint fmt, cfg.mult⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The documented specialization allows independent binary points and signedness. -/
theorem four_bit_embedded_products (fmt : FormatConfig) (cfg : LatencyConfig)
    (v : RawSample fmt) (ha : fmt.a.width = 4) (hb : fmt.b.width = 4)
    (hc : fmt.c.width = 4) (hd : fmt.d.width = 4) :
    let x := decodeSample fmt v
    evalEmbedded fmt cfg x 217 = some ⟨4, 4, x.a * x.c, acBinaryPoint fmt, cfg.mult⟩ ∧
    evalEmbedded fmt cfg x 218 = some ⟨4, 4, x.a * x.d, adBinaryPoint fmt, cfg.mult⟩ ∧
    evalEmbedded fmt cfg x 219 = some ⟨4, 4, x.b * x.c, bcBinaryPoint fmt, cfg.mult⟩ ∧
    evalEmbedded fmt cfg x 220 = some ⟨4, 4, x.b * x.d, bdBinaryPoint fmt, cfg.mult⟩ := by
  simpa only [ha, hb, hc, hd] using embedded_products fmt cfg (decodeSample fmt v)

/-- Require simultaneous operands. Carry the path delay to the public terminal. -/
def combineSignals (mode : String) (a : Nat) (p q : ProductSignal) : Option (Nat × Int) :=
  if p.latency = q.latency then
    let point := max p.point q.point
    let u := alignCoeff p.coefficient p.point point
    let v := alignCoeff q.coefficient q.point point
    match mode with
    | "Addition" => some (p.latency + a, u + v)
    | "Subtraction" => some (p.latency + a, u - v)
    | _ => none
  else none

def evalOutput (fmt : FormatConfig) (cfg : LatencyConfig) (x : Sample)
    (sid port : Nat) : Option (Nat × Int) := do
  let some (.outport index) := cellAt cfg sid | none
  guard (index == port)
  let sum ← driver sid 1
  let some (.addSub "xbsIndex_r4/AddSub" "Full" mode a) := cellAt cfg sum | none
  let p ← evalEmbedded fmt cfg x (← driver sum 1)
  let q ← evalEmbedded fmt cfg x (← driver sum 2)
  combineSignals mode a p q

def evalNetlist (fmt : FormatConfig) (cfg : LatencyConfig) (x : Sample) :=
  (evalOutput fmt cfg x 223 1, evalOutput fmt cfg x 224 2)

/-- Follow each public output through the actual wire list to the four inputs. -/
theorem netlist_refinement (fmt : FormatConfig) (cfg : LatencyConfig) (x : Sample) :
    evalNetlist fmt cfg x =
      (some (cfg.mult + cfg.add, (addStage fmt (graphProducts x)).re),
       some (cfg.mult + cfg.add, (addStage fmt (graphProducts x)).im)) := by
  change (combineSignals "Addition" cfg.add
      ⟨_, _, x.a * x.c, acBinaryPoint fmt, cfg.mult⟩
      ⟨_, _, x.b * x.d, bdBinaryPoint fmt, cfg.mult⟩,
    combineSignals "Subtraction" cfg.add
      ⟨_, _, x.b * x.c, bcBinaryPoint fmt, cfg.mult⟩
      ⟨_, _, x.a * x.d, adBinaryPoint fmt, cfg.mult⟩) = _
  simp only [combineSignals, ↓reduceIte]
  rfl

abbrev Trace (α : Type) := Nat → Option α

abbrev Tagged (α : Type) := Nat × α

def mapTagged (f : α → β) (x : Tagged α) : Tagged β := (x.1, f x.2)

/-- Recursive evaluation of an initially empty chain of registers. -/
def delay : Nat → Trace α → Nat → Option α
  | 0, x, t => x t
  | _n + 1, _x, 0 => none
  | n + 1, x, t + 1 => delay n x t

theorem delay_closed (n : Nat) (x : Trace α) (t : Nat) :
    delay n x t = if n ≤ t then x (t - n) else none := by
  induction n generalizing t with
  | zero => simp [delay]
  | succ n ih =>
    cases t with
    | zero => simp [delay]
    | succ t => simpa [delay] using ih t

theorem delay_map (n : Nat) (x : Trace α) (f : α → β) (t : Nat) :
    delay n (fun k => (x k).map f) t = (delay n x t).map f := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    cases t with
    | zero => rfl
    | succ t => exact ih t

theorem delay_compose (m a : Nat) (x : Trace α) (t : Nat) :
    delay a (delay m x) t = delay (m + a) x t := by
  induction a generalizing t with
  | zero => simp [delay]
  | succ a ih =>
    cases t with
    | zero => simp [delay]
    | succ t => simpa [delay, Nat.add_succ] using ih t

def productInputTrace (x : Trace Sample) : Trace (Tagged Products) :=
  fun t => (x t).map (fun v => (t, graphProducts v))

def sumInputTrace (fmt : FormatConfig) (cfg : LatencyConfig) (x : Trace Sample) :
    Trace (Tagged Result) :=
  fun t => (delay cfg.mult (productInputTrace x) t).map (mapTagged (addStage fmt))

def recursiveEval (fmt : FormatConfig) (cfg : LatencyConfig) (x : Trace Sample) :
    Trace (Tagged Result) := delay cfg.add (sumInputTrace fmt cfg x)

abbrev LineState (α : Type) (n : Nat) := Fin n → Option α

def initialLine (n : Nat) : LineState α n := fun _ => none

def lineOutput {n : Nat} (s : LineState α n) (x : Option α) : Option α :=
  if h : n = 0 then x else s ⟨n - 1, by omega⟩

def stepLine {n : Nat} (s : LineState α n) (x : Option α) : LineState α n :=
  fun i => if h : i.val = 0 then x else s ⟨i.val - 1, by omega⟩

def registerHistory (n : Nat) (x : Trace α) (t : Nat) : LineState α n :=
  fun i => delay (i.val + 1) x t

theorem registerHistory_initial (n : Nat) (x : Trace α) :
    registerHistory n x 0 = initialLine n := by
  funext i
  simp [registerHistory, initialLine, delay]

theorem lineOutput_history (n : Nat) (x : Trace α) (t : Nat) :
    lineOutput (registerHistory n x t) (x t) = delay n x t := by
  by_cases hn : n = 0
  · subst n
    simp [lineOutput, delay]
  · have h : n - 1 + 1 = n := by omega
    simp [lineOutput, hn, registerHistory, h]

theorem stepLine_history (n : Nat) (x : Trace α) (t : Nat) :
    stepLine (registerHistory n x t) (x t) = registerHistory n x (t + 1) := by
  funext i
  by_cases hi : i.val = 0
  · simp [stepLine, registerHistory, hi, delay]
  · have h : i.val - 1 + 1 = i.val := by omega
    simp [stepLine, registerHistory, hi, delay, h]

structure CircuitState (cfg : LatencyConfig) where
  multipliers : LineState (Tagged Products) cfg.mult
  adders : LineState (Tagged Result) cfg.add

def initialState (cfg : LatencyConfig) : CircuitState cfg :=
  ⟨initialLine cfg.mult, initialLine cfg.add⟩

def currentProduct (t : Nat) (x : Option Sample) : Option (Tagged Products) :=
  x.map (fun v => (t, graphProducts v))

def currentSum (fmt : FormatConfig) (cfg : LatencyConfig) (s : CircuitState cfg)
    (t : Nat) (x : Option Sample) : Option (Tagged Result) :=
  (lineOutput s.multipliers (currentProduct t x)).map (mapTagged (addStage fmt))

def stepState (fmt : FormatConfig) (cfg : LatencyConfig) (s : CircuitState cfg)
    (t : Nat) (x : Option Sample) : CircuitState cfg :=
  ⟨stepLine s.multipliers (currentProduct t x),
   stepLine s.adders (currentSum fmt cfg s t x)⟩

def readState (fmt : FormatConfig) (cfg : LatencyConfig) (s : CircuitState cfg)
    (t : Nat) (x : Option Sample) : Option (Tagged Result) :=
  lineOutput s.adders (currentSum fmt cfg s t x)

def stateAt (fmt : FormatConfig) (cfg : LatencyConfig) (x : Trace Sample) :
    Nat → CircuitState cfg
  | 0 => initialState cfg
  | t + 1 => stepState fmt cfg (stateAt fmt cfg x t) t (x t)

def run (fmt : FormatConfig) (cfg : LatencyConfig) (x : Trace Sample) :
    Trace (Tagged Result) :=
  fun t => readState fmt cfg (stateAt fmt cfg x t) t (x t)

def historyState (fmt : FormatConfig) (cfg : LatencyConfig) (x : Trace Sample)
    (t : Nat) : CircuitState cfg :=
  ⟨registerHistory cfg.mult (productInputTrace x) t,
   registerHistory cfg.add (sumInputTrace fmt cfg x) t⟩

theorem stateAt_eq_history (fmt : FormatConfig) (cfg : LatencyConfig)
    (x : Trace Sample) (t : Nat) : stateAt fmt cfg x t = historyState fmt cfg x t := by
  induction t with
  | zero => simp [stateAt, initialState, historyState, registerHistory_initial]
  | succ t ih =>
    simp only [stateAt, ih, stepState, historyState, currentSum, currentProduct]
    change CircuitState.mk
      (stepLine (registerHistory cfg.mult (productInputTrace x) t) (productInputTrace x t))
      (stepLine (registerHistory cfg.add (sumInputTrace fmt cfg x) t)
        ((lineOutput (registerHistory cfg.mult (productInputTrace x) t)
          (productInputTrace x t)).map (mapTagged (addStage fmt)))) = _
    rw [lineOutput_history, stepLine_history]
    change CircuitState.mk _
      (stepLine (registerHistory cfg.add (sumInputTrace fmt cfg x) t)
        (sumInputTrace fmt cfg x t)) = _
    rw [stepLine_history]

theorem run_eq_recursiveEval (fmt : FormatConfig) (cfg : LatencyConfig)
    (x : Trace Sample) (t : Nat) : run fmt cfg x t = recursiveEval fmt cfg x t := by
  simp only [run, stateAt_eq_history, readState, historyState, currentSum,
    currentProduct]
  change lineOutput (registerHistory cfg.add (sumInputTrace fmt cfg x) t)
    ((lineOutput (registerHistory cfg.mult (productInputTrace x) t)
      (productInputTrace x t)).map (mapTagged (addStage fmt))) = _
  rw [lineOutput_history]
  change lineOutput (registerHistory cfg.add (sumInputTrace fmt cfg x) t)
    (sumInputTrace fmt cfg x t) = _
  exact lineOutput_history cfg.add (sumInputTrace fmt cfg x) t

theorem register_shape (fmt : FormatConfig) (cfg : LatencyConfig)
    (x : Trace Sample) (t : Nat) (i : Fin cfg.mult) (j : Fin cfg.add) :
    (stateAt fmt cfg x t).multipliers i = delay (i.val + 1) (productInputTrace x) t ∧
    (stateAt fmt cfg x t).adders j = delay (j.val + 1) (sumInputTrace fmt cfg x) t := by
  rw [stateAt_eq_history]
  exact ⟨rfl, rfl⟩

end Casper.Cmult4bitEmConj
