/-
Resolved fir_tap graph, pinned to mlib_devel ae0a1f9e9c6024a59410d6ca41f0443e9f646898.
The four mask values and the inherited vendor resolution are separate data.
The public executors use Core.Netlist.eval.
-/
import CasperLean.Core.EvalLemmas

namespace Casper.FirTap
open Casper.HW Casper.Fixed

/-- Inherited multiplier precision, these are not additional public mask switches.
The source writes 18/17, but does not select Full versus User Defined precision. -/
inductive Precision where
  | full
  | user (arith : Arith) (quant : Quant) (overflow : Ovf)
  deriving DecidableEq, Repr

/-- Resolved scalar mask values. factorCode is the integer code at coeffBP, after
raw expression evaluation/scaling. That external conversion is not assumed proved. -/
structure Params where
  factorText : String := "1"
  factorCode : ℤ := 0
  coeffWidth : ℤ := 0
  coeffBP : ℤ := 24
  latency : ℤ := 2
  deriving Repr

/-- Unspecified template settings supplied explicitly at the primitive boundary.
The two retained Mult blocks need not inherit the same precision settings. -/
structure Inherited where
  coeffArith : Arith := .signed
  coeffBool : Bool := false
  realPrecision : Precision := .full
  imagPrecision : Precision := .full
  realEmbedded : Bool := false
  imagEmbedded : Bool := false
  deriving Repr

structure Config where
  width : ℕ
  bp : ℤ
  code : ℤ
  latency : ℕ
  inherited : Inherited
  deriving Repr

inductive Lane | a | b deriving DecidableEq, Repr
inductive Output | aOut | bOut | real | imag deriving DecidableEq, Repr
inductive Node | a | b | coefficient | multA | multB | regA | regB | aOut | bOut | real | imag
  | high | low | concat | signedWord | format
  deriving DecidableEq, Repr

def Lane.port : Lane → ℕ | .a => 1 | .b => 2
def Lane.inputNode : Lane → Node | .a => .a | .b => .b
def Lane.registerNode : Lane → Node | .a => .regA | .b => .regB
def Lane.multNode : Lane → Node | .a => .multA | .b => .multB
def Lane.precision (c : Config) : Lane → Precision
  | .a => c.inherited.realPrecision | .b => c.inherited.imagPrecision
def Lane.embedded (c : Config) : Lane → Bool
  | .a => c.inherited.realEmbedded | .b => c.inherited.imagEmbedded
def Output.node : Output → Node
  | .aOut => .aOut | .bOut => .bOut | .real => .real | .imag => .imag
def Output.lane : Output → Lane
  | .aOut | .real => .a | .bOut | .imag => .b
def Output.delay (c : Config) : Output → ℕ
  | .aOut | .bOut => 1 | .real | .imag => c.latency
def Output.port : Output → ℕ
  | .aOut => 1 | .bOut => 2 | .real => 3 | .imag => 4

def nodeName : Node → String
  | .high => "coeff_high" | .low => "coeff_low" | .concat => "coeff_concat"
  | .signedWord => "coeff_signed" | .format => "coeff_format"
  | .a => "a" | .b => "b" | .coefficient => "Constant"
  | .multA => "Mult0" | .multB => "Mult1"
  | .regA => "Register0" | .regB => "Register1"
  | .aOut => "a_out" | .bOut => "b_out" | .real => "real" | .imag => "imag"

/-- Arbitrary represented coefficient metadata, including Boolean/zero-width
extensions. Operational mask resolution supplies a strictly positive width. -/
def coefficientType (c : Config) : Ty :=
  ⟨c.width, c.inherited.coeffArith, c.bp, c.inherited.coeffBool⟩

def multiplier (c : Config) (lane : Lane) : Prim :=
  match lane.precision c with
  | .full => .mult c.latency true (lane.embedded c)
  | .user a q o => .multUser a 18 17 q o c.latency true (lane.embedded c)

/-- Resolved eleven-node normal form after reducing the coefficient subgraph.
Additional resolved primitive fields are not claimed to be explicit source settings. -/
def drawing (c : Config) : Netlist Node :=
  ⟨[(.a,.inport 1),(.b,.inport 2),
    (.coefficient,.constant (coefficientType c) c.code "factor"),
    (.multA,multiplier c .a),(.multB,multiplier c .b),
    (.regA,.register),(.regB,.register),
    (.aOut,.outport 1),(.bOut,.outport 2),(.real,.outport 3),(.imag,.outport 4)],
   [⟨.b,1,.multB,2⟩,⟨.b,1,.regB,1⟩,
    ⟨.a,1,.multA,2⟩,⟨.a,1,.regA,1⟩,
    ⟨.coefficient,1,.multB,1⟩,⟨.coefficient,1,.multA,1⟩,
    ⟨.multA,1,.real,1⟩,⟨.multB,1,.imag,1⟩,
    ⟨.regA,1,.aOut,1⟩,⟨.regB,1,.bOut,1⟩],nodeName⟩

def empty : Netlist Node := ⟨[],[],nodeName⟩

inductive ResolveError | maskMismatch | negativeWidth | negativeLatency
  deriving DecidableEq, Repr

/-- The zero-width source return precedes adapter domain checks. Negative cases
are Lean representability diagnostics, not invented MATLAB/vendor errors. -/
def resolve (p : Params) (r : Inherited) : Except ResolveError (Option Config) :=
  if p.coeffWidth = 0 then .ok none
  else if p.coeffWidth < 0 then .error .negativeWidth
  else if p.latency < 0 then .error .negativeLatency
  else .ok (some ⟨p.coeffWidth.toNat,p.coeffBP,p.factorCode,p.latency.toNat,r⟩)

def generate (p : Params) (r : Inherited) : Except ResolveError (Netlist Node) :=
  (resolve p r).map fun c => c.map drawing |>.getD empty

/-- Resolved cache/mask boundary. A hit preserves the old graph without assuming
that hash equality implies parameter equality. Raw helper exceptions remain external. -/
def initializeGraph (maskMatches cacheHit : Bool) (old : Netlist Node)
    (p : Params) (r : Inherited) : Except ResolveError (Netlist Node) :=
  if !maskMatches then .error .maskMismatch
  else if cacheHit then .ok old else generate p r

def Inputs := ℕ → ℕ → Option TV

/-- Actual public execution: bounded-depth recursive evaluation of the graph. -/
def execute (c : Config) (input : Inputs) (o : Output) (t : ℕ) : Option TV :=
  (drawing c).eval input 3 t o.node 1

/-- Finite-prefix adapter around the actual evaluator, in public port order. -/
def run (c : Config) (input : Inputs) (T : ℕ) : Array (Array (Option TV)) :=
  #[.aOut,.bOut,.real,.imag].map fun o =>
    (List.range (T+1)).toArray.map (execute c input o)

/-- Independent constant arithmetic; no interpreter call occurs in this definition. -/
def coefficient (c : Config) : TV :=
  ⟨coefficientType c,
    toBits c.width (fit .saturate
      (c.inherited.coeffArith = .signed ∧ ¬ c.inherited.coeffBool) c.width c.code)⟩

/-- Independent exact integer arithmetic, with all output metadata explicit. -/
def product (mode : Precision) (k x : TV) : TV :=
  match mode with
  | .full =>
    ⟨{w := k.ty.w+x.ty.w,
      arith := if k.ty.arith = .signed ∨ x.ty.arith = .signed then .signed else .unsigned,
      bp := k.ty.bp+x.ty.bp}, toBits (k.ty.w+x.ty.w) (k.val*x.val)⟩
  | .user a q o =>
    ⟨{w := 18, arith := a, bp := 17},
      toBits 18 (fit o (a = .signed) 18 (requant q (k.val*x.val) (k.ty.bp+x.ty.bp) 17))⟩

def Output.transform (c : Config) : Output → TV → TV
  | .aOut | .bOut => id
  | .real => product c.inherited.realPrecision (coefficient c)
  | .imag => product c.inherited.imagPrecision (coefficient c)

/-- Independent input-history contract. Current absence suppresses a delayed
sample in the repository's optional-value semantics; this is not a valid pin. -/
def delaySpec (D : ℕ) (f : TV → TV) (x : ℕ → Option TV) (t : ℕ) : Option TV :=
  (x t).bind fun now =>
    if D ≤ t then (x (t-D)).map f else some {f now with bits := 0}

def spec (c : Config) (input : Inputs) (o : Output) (t : ℕ) : Option TV :=
  delaySpec (o.delay c) (o.transform c) (input o.lane.port) t

@[simp] theorem multiplier_arity (c : Config) (lane : Lane) :
    (multiplier c lane).arity = 2 := by
  unfold multiplier; cases lane.precision c <;> rfl

@[simp] theorem multiplier_latency (c : Config) (lane : Lane) :
    (multiplier c lane).latency = c.latency := by
  unfold multiplier; cases lane.precision c <;> rfl

@[simp] theorem multiplier_stateful (c : Config) (lane : Lane) :
    (multiplier c lane).stateful = false := by
  unfold multiplier; cases lane.precision c <;> rfl

@[simp] theorem input_prim (c : Config) (lane : Lane) :
    (drawing c).prim lane.inputNode = some (.inport lane.port) := by
  cases lane <;> rfl

@[simp] theorem register_prim (c : Config) (lane : Lane) :
    (drawing c).prim lane.registerNode = some .register := by
  cases lane <;> rfl

@[simp] theorem mult_prim (c : Config) (lane : Lane) :
    (drawing c).prim lane.multNode = some (multiplier c lane) := by
  cases lane <;> rfl

@[simp] theorem coefficient_prim (c : Config) :
    (drawing c).prim .coefficient = some (.constant (coefficientType c) c.code "factor") := rfl

@[simp] theorem register_driver (c : Config) (lane : Lane) :
    (drawing c).driver lane.registerNode 1 = some (lane.inputNode,1) := by
  cases lane <;> rfl

@[simp] theorem mult_driver_one (c : Config) (lane : Lane) :
    (drawing c).driver lane.multNode 1 = some (.coefficient,1) := by
  cases lane <;> rfl

@[simp] theorem mult_driver_two (c : Config) (lane : Lane) :
    (drawing c).driver lane.multNode 2 = some (lane.inputNode,1) := by
  cases lane <;> rfl

theorem source_structure (c : Config) :
    (drawing c).blocks.length = 11 ∧ (drawing c).wires.length = 10 ∧
    ((drawing c).blocks.map fun b => (drawing c).name b.1) =
      ["a","b","Constant","Mult0","Mult1","Register0","Register1",
       "a_out","b_out","real","imag"] := by
  exact ⟨rfl,rfl,rfl⟩

/-- Every source wire in its original insertion order. -/
theorem source_wiring (c : Config) :
    ((drawing c).wires.map fun w => (w.src,w.sp,w.dst,w.dp)) =
      [(.b,1,.multB,2),(.b,1,.regB,1),(.a,1,.multA,2),(.a,1,.regA,1),
       (.coefficient,1,.multB,1),(.coefficient,1,.multA,1),
       (.multA,1,.real,1),(.multB,1,.imag,1),(.regA,1,.aOut,1),(.regB,1,.bOut,1)] := rfl

theorem public_interface (c : Config) :
    [(drawing c).prim .a,(drawing c).prim .b] = [some (.inport 1),some (.inport 2)] ∧
    [(drawing c).prim .aOut,(drawing c).prim .bOut,
      (drawing c).prim .real,(drawing c).prim .imag] =
      [some (.outport 1),some (.outport 2),some (.outport 3),some (.outport 4)] :=
  ⟨rfl,rfl⟩

/-- No controls or sidebands are hidden in the represented child interface. -/
theorem no_control_ports (c : Config) :
    ((drawing c).blocks.map fun b => b.2.arity) = [0,0,0,2,2,1,1,1,1,1,1] := by
  simp [drawing,Prim.arity]
  constructor <;> (unfold multiplier; cases Lane.precision _ _ <;> rfl)

theorem resolve_zero (p : Params) (r : Inherited) (h : p.coeffWidth = 0) :
    resolve p r = .ok none := by simp [resolve,h]

theorem resolve_active (p : Params) (r : Inherited)
    (hw : 0 < p.coeffWidth) (hl : 0 ≤ p.latency) :
    resolve p r = .ok (some ⟨p.coeffWidth.toNat,p.coeffBP,p.factorCode,p.latency.toNat,r⟩) := by
  simp [resolve,show p.coeffWidth ≠ 0 by omega,show ¬p.coeffWidth < 0 by omega,
    show ¬p.latency < 0 by omega]

/-- Exhaustive integer partition; zero width wins even for negative latency. -/
theorem configuration_coverage (p : Params) (r : Inherited) :
    (p.coeffWidth = 0 ∧ resolve p r = .ok none) ∨
    (p.coeffWidth < 0 ∧ resolve p r = .error .negativeWidth) ∨
    (0 < p.coeffWidth ∧ p.latency < 0 ∧ resolve p r = .error .negativeLatency) ∨
    (0 < p.coeffWidth ∧ 0 ≤ p.latency ∧
      resolve p r = .ok (some ⟨p.coeffWidth.toNat,p.coeffBP,p.factorCode,p.latency.toNat,r⟩)) := by
  by_cases hz : p.coeffWidth = 0
  · exact Or.inl ⟨hz,resolve_zero p r hz⟩
  by_cases hn : p.coeffWidth < 0
  · exact Or.inr (Or.inl ⟨hn,by simp [resolve,hz,hn]⟩)
  have hp : 0 < p.coeffWidth := by omega
  by_cases hl : p.latency < 0
  · exact Or.inr (Or.inr (Or.inl ⟨hp,hl,by simp [resolve,hz,hn,hl]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hp,by omega,resolve_active p r hp (by omega)⟩))

theorem initialize_mask_priority (cacheHit : Bool) (old : Netlist Node) (p : Params) (r : Inherited) :
    initializeGraph false cacheHit old p r = .error .maskMismatch := by simp [initializeGraph]

theorem initialize_cache_preserves (old : Netlist Node) (p : Params) (r : Inherited) :
    initializeGraph true true old p r = .ok old := by simp [initializeGraph]

theorem initialize_fresh (old : Netlist Node) (p : Params) (r : Inherited) :
    initializeGraph true false old p r = generate p r := by simp [initializeGraph]

theorem library_default_empty (r : Inherited) : resolve ({} : Params) r = .ok none := rfl

theorem empty_execution (input : Inputs) (fuel t : ℕ) (node : Node) :
    empty.eval input fuel t node 1 = none := by
  cases fuel <;> simp [empty,Netlist.eval,Netlist.prim]


/-! The source graph before constant folding. The narrow Constant takes a resolved
code. The split path computes that code from the actual two words. -/

inductive Route where
  | direct (integer : Bool)
  | wide (value : ℤ)
  deriving DecidableEq

def Route.driver : Route → Node
  | .direct _ => .coefficient
  | .wide _ => .format

def highWord (z : ℤ) := z / 4294967296 % 8589934592
def lowWord (z : ℤ) := z % 4294967296

def coefficientBlocks (c : Config) : Route → List (Node × Prim)
  | .direct i =>
    [(.coefficient, .constant ⟨c.width,.signed,c.bp,false⟩ c.code
      (if i then "double(factor)" else "factor") (some "Signed (2's comp)"))]
  | .wide z =>
    [(.high,.constant ⟨33,.unsigned,0,false⟩ (highWord z) (toString (highWord z)) (some "Unsigned")),
     (.low,.constant ⟨32,.unsigned,0,false⟩ (lowWord z) (toString (lowWord z)) (some "Unsigned")),
     (.concat,.concat 2),(.signedWord,.reinterpret .signed 0),
     (.format,.xconvert .signed c.width c.bp .roundInf .saturate 0)]

def coefficientWires : Route → List (Wire Node)
  | .direct _ => []
  | .wide _ => [⟨.high,1,.concat,1⟩,⟨.low,1,.concat,2⟩,
      ⟨.concat,1,.signedWord,1⟩,⟨.signedWord,1,.format,1⟩]

def sourceDrawing (c : Config) (r : Route) : Netlist Node :=
  ⟨[(.a,.inport 1),(.b,.inport 2)] ++ coefficientBlocks c r ++ (drawing c).blocks.drop 3,
   coefficientWires r ++ (drawing c).wires.map (fun w =>
     if w.src = .coefficient then {w with src := r.driver} else w), nodeName⟩

/-- Coordinates in the same order as the generated nodes. -/
def position : Node → ℕ × ℕ × ℕ × ℕ
  | .a => (205,68,235,82) | .b => (205,158,235,172)
  | .coefficient => (25,36,150,64)
  | .high => (20,26,75,46) | .low => (20,56,75,76)
  | .concat => (90,36,120,64) | .signedWord => (135,36,185,64)
  | .format => (200,36,250,64)
  | .multA => (280,37,330,88) | .multB => (280,127,330,178)
  | .regA => (410,86,455,134) | .regB => (410,181,455,229)
  | .aOut => (495,103,525,117) | .bOut => (495,198,525,212)
  | .real => (355,58,385,72) | .imag => (355,148,385,162)

def folded (c : Config) (r : Route) : Config :=
  { c with inherited := {c.inherited with coeffArith := .signed, coeffBool := false}
           code := match r with
                   | .direct _ => c.code
                   | .wide z => requant .roundInf z 0 c.bp }

def sourceExecute (c : Config) (r : Route) (input : Inputs) (o : Output) (t : ℕ) :=
  (sourceDrawing c r).eval input 6 t o.node 1

/-- Both multiplier selections, including both embedded-hardware flags. -/
theorem multiplier_settings (c : Config) :
    multiplier c .a = (match c.inherited.realPrecision with
      | .full => .mult c.latency true c.inherited.realEmbedded
      | .user a q o => .multUser a 18 17 q o c.latency true c.inherited.realEmbedded) ∧
    multiplier c .b = (match c.inherited.imagPrecision with
      | .full => .mult c.latency true c.inherited.imagEmbedded
      | .user a q o => .multUser a 18 17 q o c.latency true c.inherited.imagEmbedded) := by
  constructor <;> simp only [multiplier,Lane.precision,Lane.embedded]

theorem source_blocks (c : Config) (r : Route) :
    (sourceDrawing c r).blocks =
      [(.a,.inport 1),(.b,.inport 2)] ++
      (match r with
       | .direct i => [(.coefficient,.constant ⟨c.width,.signed,c.bp,false⟩ c.code
          (if i then "double(factor)" else "factor") (some "Signed (2's comp)"))]
       | .wide z =>
          [(.high,.constant ⟨33,.unsigned,0,false⟩ (z / 2^32 % 2^33)
            (toString (z / 2^32 % 2^33)) (some "Unsigned")),
           (.low,.constant ⟨32,.unsigned,0,false⟩ (z % 2^32) (toString (z % 2^32)) (some "Unsigned")),
           (.concat,.concat 2),(.signedWord,.reinterpret .signed 0),
           (.format,.xconvert .signed c.width c.bp .roundInf .saturate 0)]) ++
      [(.multA,multiplier c .a),(.multB,multiplier c .b),(.regA,.register),(.regB,.register),
       (.aOut,.outport 1),(.bOut,.outport 2),(.real,.outport 3),(.imag,.outport 4)] := by
  cases r <;> rfl

theorem source_edges (c : Config) (r : Route) :
    let k : Node := match r with | .direct _ => .coefficient | .wide _ => .format
    ((sourceDrawing c r).wires.map fun w => (w.src,w.sp,w.dst,w.dp)) =
      (match r with
       | .direct _ => []
       | .wide _ => [(.high,1,.concat,1),(.low,1,.concat,2),
          (.concat,1,.signedWord,1),(.signedWord,1,.format,1)]) ++
      [(.b,1,.multB,2),(.b,1,.regB,1),(.a,1,.multA,2),(.a,1,.regA,1),
       (k,1,.multB,1),(k,1,.multA,1),(.multA,1,.real,1),(.multB,1,.imag,1),
       (.regA,1,.aOut,1),(.regB,1,.bOut,1)] := by cases r <;> rfl

theorem source_layout (c : Config) (r : Route) :
    ((sourceDrawing c r).blocks.map fun b => ((sourceDrawing c r).name b.1,position b.1)) =
      [("a",205,68,235,82),("b",205,158,235,172)] ++
      (match r with
       | .direct _ => [("Constant",25,36,150,64)]
       | .wide _ => [("coeff_high",20,26,75,46),("coeff_low",20,56,75,76),
          ("coeff_concat",90,36,120,64),("coeff_signed",135,36,185,64),
          ("coeff_format",200,36,250,64)]) ++
      [("Mult0",280,37,330,88),("Mult1",280,127,330,178),("Register0",410,86,455,134),
       ("Register1",410,181,455,229),("a_out",495,103,525,117),("b_out",495,198,525,212),
       ("real",355,58,385,72),("imag",355,148,385,162)] := by cases r <;> rfl

theorem folded_fields (c : Config) (r : Route) :
    folded c r = ⟨c.width,c.bp,
      (match r with
       | .direct _ => c.code
       | .wide z =>
        if 0 ≤ c.bp then z * 2^c.bp.toNat else Casper.Fixed.round .roundInf z (-c.bp).toNat),
      c.latency,⟨.signed,false,c.inherited.realPrecision,c.inherited.imagPrecision,
      c.inherited.realEmbedded,c.inherited.imagEmbedded⟩⟩ := by
  cases r with
  | direct => rfl
  | wide z =>
    have q : requant .roundInf z 0 c.bp =
        if 0 ≤ c.bp then z * 2^c.bp.toNat else Casper.Fixed.round .roundInf z (-c.bp).toNat := by
      change (if c.bp ≥ 0 then z * 2^(c.bp - 0).toNat
        else Casper.Fixed.round .roundInf z (0 - c.bp).toNat) = _
      simp
    simp [folded,q]

end Casper.FirTap
