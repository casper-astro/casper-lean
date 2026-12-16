/- Pinned static SLX drawing, exact source primitive parameters, checked latency adapter,
   and recursive graph evaluator for `casper_library_multipliers/cmult_4bit_hdl*`. -/
import CasperLean.Blocks.Cmult4BitHdlConjArithmetic
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

namespace Casper.Blocks.Cmult4BitHdlConj

open Casper.HW Casper.Blocks.Cmult4BitHdl

structure Parameters where
  multLatency : Int := 1
  addLatency : Int := 0
  deriving DecidableEq, Repr

structure Config where
  multLatency : Nat
  addLatency : Nat
  deriving DecidableEq, Repr

inductive ParameterError | negativeMultiplierLatency | negativeAdderLatency
  deriving DecidableEq, Repr

/-- A resolved-integer model-domain adapter. The static mask itself has no MATLAB
validator: negative-value rejection and multiplier-before-adder classification here
are explicit model policy, not claimed source/vendor error behavior. -/
def resolve (p : Parameters) : Except ParameterError Config :=
  if p.multLatency < 0 then .error .negativeMultiplierLatency
  else if p.addLatency < 0 then .error .negativeAdderLatency
  else .ok ⟨p.multLatency.toNat, p.addLatency.toNat⟩

theorem configuration_coverage (p : Parameters) :
    (p.multLatency < 0 ∧ resolve p = .error .negativeMultiplierLatency) ∨
    (0 ≤ p.multLatency ∧ p.addLatency < 0 ∧ resolve p = .error .negativeAdderLatency) ∨
    (0 ≤ p.multLatency ∧ 0 ≤ p.addLatency ∧
      resolve p = .ok ⟨p.multLatency.toNat, p.addLatency.toNat⟩) := by
  by_cases hm : p.multLatency < 0
  · exact Or.inl ⟨hm, by simp [resolve, hm]⟩
  · by_cases ha : p.addLatency < 0
    · exact Or.inr (Or.inl ⟨by omega, ha, by simp [resolve, hm, ha]⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, by simp [resolve, hm, ha]⟩)

theorem defaults : resolve ({} : Parameters) = .ok ⟨1, 0⟩ := rfl

theorem every_latency_pair (m a : Nat) :
    resolve ⟨m, a⟩ = .ok ⟨m, a⟩ := by
  have hm : ¬ ((m : ℤ) < 0) := by omega
  have ha : ¬ ((a : ℤ) < 0) := by omega
  simp [resolve, hm, ha]

inductive InputPort | a | b | c | d
  deriving DecidableEq, Repr

def InputPort.number : InputPort → Nat
  | .a => 1 | .b => 2 | .c => 3 | .d => 4

def InputPort.name : InputPort → String
  | .a => "a" | .b => "b" | .c => "c" | .d => "d"

def InputPort.sid : InputPort → String
  | .a => "237" | .b => "238" | .c => "239" | .d => "240"

inductive Product | ac | ad | bc | bd
  deriving DecidableEq, Repr

def Product.left : Product → InputPort
  | .ac | .ad => .a | .bc | .bd => .b

def Product.right : Product → InputPort
  | .ac | .bc => .c | .ad | .bd => .d

def Product.name : Product → String
  | .ac => "ac" | .ad => "ad" | .bc => "bc" | .bd => "bd"

def Product.sid : Product → String
  | .ac => "241" | .ad => "242" | .bc => "243" | .bd => "244"

inductive Node | input (port : InputPort) | product (p : Product) | sum (imag : Bool)
  | output (imag : Bool)
  deriving DecidableEq, Repr

def Node.name : Node → String
  | .input p => p.name | .product p => p.name
  | .sum false => "real_sum" | .sum true => "imag_sum"
  | .output false => "real" | .output true => "imag"

def Node.sid : Node → String
  | .input p => p.sid | .product p => p.sid
  | .sum true => "245" | .sum false => "246"
  | .output false => "247" | .output true => "248"

def sumLeft (imag : Bool) : Product := if imag then .bc else .ac
def sumRight (imag : Bool) : Product := if imag then .ad else .bd

/-- Source-exact primitives of `system_145.xml`, recording active hardware implementation
attributes (`pipelined = false`, `hwSelection = "Fabric"`, `behavioral = true`, etc.)
and exact full-precision arithmetic including signed subtraction of unsigned inputs. -/
inductive BlockPrim where
  | inport (port : Nat)
  | outport (port : Nat)
  | mult (latency : Nat) (behavioral embedded optimumPipeline pipeline : Bool)
  | addSub (sub : Bool) (latency : Nat) (behavioral : Bool) (hwSelection : String) (pipelined : Bool)
  deriving DecidableEq, Repr

def onOff (b : Bool) : String := if b then "on" else "off"

def BlockPrim.sourceBlock : BlockPrim → String
  | .inport _ => "Inport"
  | .outport _ => "Outport"
  | .mult .. => "xbsIndex_r4/Mult"
  | .addSub .. => "xbsIndex_r4/AddSub"

/-- Active semantic and hardware-implementation parameters recorded in `system_145.xml`.
The represented Full-precision semantics does not apply the stored custom fields
(`arith_type`, `n_bits`, `bin_pt`, `quantization`, `overflow`), which are recorded
separately below. Agreement with vendor Full-mode inference remains external. -/
def BlockPrim.params : BlockPrim → List (String × String)
  | .inport p => [("Port", toString p)]
  | .outport p => [("Port", toString p), ("VectorParamsAs1DForOutWhenUnconnected", "off")]
  | .mult l beh emb optPipe pipe =>
      [("precision", "Full"), ("en", "off"), ("latency", toString l),
       ("use_behavioral_HDL", onOff beh), ("opt", "Speed"),
       ("use_embedded", onOff emb), ("optimum_pipeline", onOff optPipe),
       ("pipeline", onOff pipe), ("dbl_ovrd", "off"),
       ("use_rpm", "on"), ("placement_style", "Rectangular shape")]
  | .addSub sub l beh hw pipe =>
      [("mode", if sub then "Subtraction" else "Addition"),
       ("use_carryin", "off"), ("use_carryout", "off"), ("en", "off"),
       ("latency", toString l), ("precision", "Full"),
       ("use_behavioral_HDL", onOff beh), ("hw_selection", hw),
       ("pipelined", onOff pipe), ("use_rpm", "on"), ("dbl_ovrd", "off")]

/-- Exact stored custom-precision settings in the pinned XML. These are preserved
as source metadata; the represented `Full` arithmetic below computes its own
inherited output format. Vendor activation of these settings is not proved here. -/
def BlockPrim.storedCustomPrecision : BlockPrim → List (String × String)
  | .mult .. =>
      [("arith_type", "Signed  (2's comp)"), ("n_bits", "7"), ("bin_pt", "6"),
       ("quantization", "Truncate"), ("overflow", "Wrap")]
  | .addSub .. =>
      [("arith_type", "Unsigned"), ("n_bits", "8"), ("bin_pt", "2"),
       ("quantization", "Truncate"), ("overflow", "Wrap")]
  | _ => []

def BlockPrim.arity : BlockPrim → Nat
  | .inport _ => 0
  | .outport _ => 1
  | .mult .. | .addSub .. => 2

def BlockPrim.latency : BlockPrim → Nat
  | .inport _ | .outport _ => 0
  | .mult l .. | .addSub _ l .. => l

/-- Executable combinational semantics of the source arithmetic primitives.
Hardware-implementation flags (`behavioral`, `embedded`, `hwSelection`, `pipelined`)
do not alter sample-indexed fixed-point arithmetic and remain an external synthesis boundary. -/
def BlockPrim.evalComb : BlockPrim → List TV → Option TV
  | .mult _ _ _ _ _, [x, y] =>
      let isSigned := x.ty.arith = .signed ∨ y.ty.arith = .signed
      let w := x.ty.w + y.ty.w
      some ⟨{ w := w, arith := if isSigned then .signed else .unsigned,
              bp := x.ty.bp + y.ty.bp },
            Casper.Fixed.toBits w (x.val * y.val)⟩
  | .addSub sub _ _ _ _, [x, y] =>
      let anySigned := x.ty.arith = .signed ∨ y.ty.arith = .signed
      let outSigned := sub ∨ anySigned
      let b := max x.ty.bp y.ty.bp
      let ib (t : Ty) : ℤ :=
        (t.w : ℤ) - t.bp + (if anySigned ∧ t.arith = .unsigned then 1 else 0)
      let w := (max (ib x.ty) (ib y.ty) + 1 + b).toNat
      let xv := x.val * 2 ^ (b - x.ty.bp).toNat
      let yv := y.val * 2 ^ (b - y.ty.bp).toNat
      some ⟨{ w := w, arith := if outSigned then .signed else .unsigned, bp := b },
            Casper.Fixed.toBits w (if sub then xv - yv else xv + yv)⟩
  | _, _ => none

theorem primitive_product (x y : TV) (l : Nat) (beh emb optPipe pipe : Bool) :
    BlockPrim.evalComb (.mult l beh emb optPipe pipe) [x, y] = some (productWord x y) := rfl

theorem primitive_sum (sub : Bool) (x y : TV) (l : Nat) (beh : Bool) (hw : String) (pipe : Bool) :
    BlockPrim.evalComb (.addSub sub l beh hw pipe) [x, y] = some (sumWord sub x y) := rfl

/-- Multiplier combinational semantics agrees unconditionally with `Casper.HW.Prim.mult`. -/
theorem mult_core_agree (x y : TV) (l : Nat) (beh emb optPipe pipe : Bool) :
    BlockPrim.evalComb (.mult l beh emb optPipe pipe) [x, y] =
      Prim.evalComb (.mult l beh emb) [x, y] := rfl

/-- AddSub combinational semantics agrees with `Casper.HW.Prim.addFull` everywhere outside
the legacy unsigned-subtraction wrap case. -/
theorem addSub_core_agree (sub : Bool) (x y : TV) (l : Nat) (beh : Bool) (hw : String) (pipe : Bool)
    (h : sub = false ∨ x.ty.arith = .signed ∨ y.ty.arith = .signed) :
    BlockPrim.evalComb (.addSub sub l beh hw pipe) [x, y] =
      Prim.evalComb (.addFull sub l) [x, y] := by
  rw [primitive_sum, sum_core_agree sub x y h]
  rfl

structure CircuitWire where
  src : Node
  srcPort : Nat
  dst : Node
  dstPort : Nat
  deriving DecidableEq, Repr

structure Circuit where
  blocks : List (Node × BlockPrim)
  wires : List CircuitWire
  name : Node → String
  sid : Node → String

def Circuit.prim (g : Circuit) (b : Node) : Option BlockPrim :=
  g.blocks.lookup b

def Circuit.driver (g : Circuit) (b : Node) (p : Nat) : Option (Node × Nat) :=
  (g.wires.find? fun w => w.dst == b && w.dstPort == p).map fun w => (w.src, w.srcPort)

abbrev Inputs := Nat → Nat → Option TV

/-- Recursive graph evaluator for `Circuit`, with explicit fuel and the registered-word
convention matching `Netlist.eval`: missing current inputs yield `none`, latency zero is
combinational, and startup `t < latency` emits a typed zero word using current metadata. -/
def Circuit.eval (g : Circuit) (inp : Inputs) : Nat → Nat → Node → Nat → Option TV
  | 0, _, _, _ => none
  | f + 1, t, b, _ =>
      match g.prim b with
      | none => none
      | some (.inport p) => inp p t
      | some (.outport _) =>
          match g.driver b 1 with
          | some (s, sp) => g.eval inp f t s sp
          | none => none
      | some p =>
          let readInputs (tau : Nat) : Option (List TV) :=
            (List.range p.arity).mapM fun j => do
              let (s, sp) ← g.driver b (j + 1)
              g.eval inp f tau s sp
          do
            let xs ← readInputs t
            let now ← p.evalComb xs
            if p.latency = 0 then
              some now
            else if p.latency ≤ t then
              let ys ← readInputs (t - p.latency)
              p.evalComb ys
            else
              some ⟨now.ty, 0⟩

/-- All 12 source nodes and 14 directed wires of `system_145.xml`; inactive custom-precision
fields are not applied by the represented Full semantics, and AddSub records `pipelined = false`, `hwSelection = "Fabric"`. -/
def circuit (c : Config) : Circuit :=
  Circuit.mk
    [(.input .a, .inport 1), (.input .b, .inport 2),
     (.input .c, .inport 3), (.input .d, .inport 4),
     (.product .ac, .mult c.multLatency true false false false),
     (.product .ad, .mult c.multLatency true false false false),
     (.product .bc, .mult c.multLatency true false false false),
     (.product .bd, .mult c.multLatency true false false false),
     (.sum true, .addSub true c.addLatency true "Fabric" false),
     (.sum false, .addSub false c.addLatency true "Fabric" false),
     (.output false, .outport 1), (.output true, .outport 2)]
    [⟨.product .ac, 1, .sum false, 1⟩, ⟨.product .bd, 1, .sum false, 2⟩,
     ⟨.product .bc, 1, .sum true, 1⟩, ⟨.product .ad, 1, .sum true, 2⟩,
     ⟨.input .a, 1, .product .ad, 1⟩, ⟨.input .a, 1, .product .ac, 1⟩,
     ⟨.input .c, 1, .product .bc, 2⟩, ⟨.input .c, 1, .product .ac, 2⟩,
     ⟨.input .b, 1, .product .bc, 1⟩, ⟨.input .b, 1, .product .bd, 1⟩,
     ⟨.input .d, 1, .product .ad, 2⟩, ⟨.input .d, 1, .product .bd, 2⟩,
     ⟨.sum false, 1, .output false, 1⟩, ⟨.sum true, 1, .output true, 1⟩]
    Node.name
    Node.sid

def build (p : Parameters) : Except ParameterError Circuit :=
  (resolve p).map circuit

/-- A public read selects the unique data pin on an output node. The internal
evaluator uses the node identity alone, so check the pin before invoking it. -/
def Circuit.readPort (g : Circuit) (inp : Inputs) (f t : Nat) (n : Node) (pin : Nat) : Option TV :=
  if pin = 1 then g.eval inp f t n 1 else none

theorem read_port_contract (g : Circuit) (inp : Inputs) (f t : Nat) (n : Node) (pin : Nat) :
    g.readPort inp f t n pin = if pin = 1 then g.eval inp f t n 1 else none := rfl

/-- The actual recursive evaluator, with sufficient depth for every public path.
This is a family-local typed circuit interpreter, not `Netlist.run`. -/
def execute (c : Config) (inp : Inputs) (t : Nat) : Option TV × Option TV :=
  ((circuit c).readPort inp 4 t (.output false) 1,
   (circuit c).readPort inp 4 t (.output true) 1)

def runPrefix (c : Config) (inp : Inputs) (n : Nat) : List (Option TV × Option TV) :=
  (List.range n).map (execute c inp)

theorem circuit_blocks (c : Config) : (circuit c).blocks.length = 12 := rfl
theorem circuit_wires (c : Config) : (circuit c).wires.length = 14 := rfl

theorem circuit_names (c : Config) :
    (circuit c).blocks.map (fun b => (circuit c).name b.1) =
      ["a", "b", "c", "d", "ac", "ad", "bc", "bd", "imag_sum", "real_sum", "real", "imag"] := rfl

theorem circuit_sids (c : Config) :
    (circuit c).blocks.map (fun b => (circuit c).sid b.1) =
      ["237", "238", "239", "240", "241", "242", "243", "244", "245", "246", "247", "248"] := rfl

@[simp] theorem prim_input (c : Config) (p : InputPort) :
    (circuit c).prim (.input p) = some (.inport p.number) := by
  cases p <;> rfl

@[simp] theorem prim_product (c : Config) (p : Product) :
    (circuit c).prim (.product p) = some (.mult c.multLatency true false false false) := by
  cases p <;> rfl

@[simp] theorem prim_sum (c : Config) (imag : Bool) :
    (circuit c).prim (.sum imag) = some (.addSub imag c.addLatency true "Fabric" false) := by
  cases imag <;> rfl

@[simp] theorem prim_output (c : Config) (imag : Bool) :
    (circuit c).prim (.output imag) = some (.outport (if imag then 2 else 1)) := by
  cases imag <;> rfl

@[simp] theorem driver_product_left (c : Config) (p : Product) :
    (circuit c).driver (.product p) 1 = some (.input p.left, 1) := by
  cases p <;> rfl

@[simp] theorem driver_product_right (c : Config) (p : Product) :
    (circuit c).driver (.product p) 2 = some (.input p.right, 1) := by
  cases p <;> rfl

@[simp] theorem driver_sum_left (c : Config) (imag : Bool) :
    (circuit c).driver (.sum imag) 1 = some (.product (sumLeft imag), 1) := by
  cases imag <;> rfl

@[simp] theorem driver_sum_right (c : Config) (imag : Bool) :
    (circuit c).driver (.sum imag) 2 = some (.product (sumRight imag), 1) := by
  cases imag <;> rfl

@[simp] theorem driver_output (c : Config) (imag : Bool) :
    (circuit c).driver (.output imag) 1 = some (.sum imag, 1) := by
  cases imag <;> rfl

/-- Four data inputs and two ordered data outputs; no enable/reset/valid interface. -/
theorem circuit_ports (c : Config) :
    (∀ p, (circuit c).prim (.input p) = some (.inport p.number)) ∧
    (circuit c).prim (.output false) = some (.outport 1) ∧
    (circuit c).prim (.output true) = some (.outport 2) :=
  ⟨prim_input c, prim_output c false, prim_output c true⟩

/-- Both AddSub nodes represent the exact source attributes `pipelined = off`,
`hw_selection = Fabric`, `precision = Full`, `en = off`, `use_behavioral_HDL = on`,
`use_carryin = off`, `use_carryout = off`, and `use_rpm = on`. -/
theorem circuit_addsub_pipelined_off (c : Config) (imag : Bool) :
    ∃ p, (circuit c).prim (.sum imag) = some p ∧
      p.sourceBlock = "xbsIndex_r4/AddSub" ∧
      ("pipelined", "off") ∈ p.params ∧
      ("hw_selection", "Fabric") ∈ p.params ∧
      ("precision", "Full") ∈ p.params ∧
      ("en", "off") ∈ p.params ∧
      ("mode", if imag then "Subtraction" else "Addition") ∈ p.params := by
  refine ⟨.addSub imag c.addLatency true "Fabric" false, prim_sum c imag, rfl, ?_⟩
  cases imag <;> simp [BlockPrim.params, onOff]

/-- All four Mult nodes represent the exact source attributes `precision = Full`,
`use_behavioral_HDL = on`, `use_embedded = off`, `optimum_pipeline = off`,
`pipeline = off`, and `en = off`. -/
theorem circuit_mult_params (c : Config) (prod : Product) :
    ∃ p, (circuit c).prim (.product prod) = some p ∧
      p.sourceBlock = "xbsIndex_r4/Mult" ∧
      ("precision", "Full") ∈ p.params ∧
      ("use_behavioral_HDL", "on") ∈ p.params ∧
      ("use_embedded", "off") ∈ p.params ∧
      ("optimum_pipeline", "off") ∈ p.params ∧
      ("pipeline", "off") ∈ p.params ∧
      ("en", "off") ∈ p.params := by
  refine ⟨.mult c.multLatency true false false false, prim_product c prod, rfl, ?_⟩
  simp [BlockPrim.params, onOff]

/-- The model retains the apparently contrasting stored custom formats for
multipliers and sums without applying them as Full-mode truncation rules. -/
theorem circuit_stored_custom_precision (c : Config) (prod : Product) (imag : Bool) :
    ((circuit c).prim (.product prod)).map BlockPrim.storedCustomPrecision =
      some [("arith_type", "Signed  (2's comp)"), ("n_bits", "7"), ("bin_pt", "6"),
        ("quantization", "Truncate"), ("overflow", "Wrap")] ∧
    ((circuit c).prim (.sum imag)).map BlockPrim.storedCustomPrecision =
      some [("arith_type", "Unsigned"), ("n_bits", "8"), ("bin_pt", "2"),
        ("quantization", "Truncate"), ("overflow", "Wrap")] := by
  constructor
  · rw [prim_product]
    rfl
  · rw [prim_sum]
    rfl

@[simp] theorem eval_input (c : Config) (inp : Inputs) (f t : Nat) (p : InputPort) :
    (circuit c).eval inp (f+1) t (.input p) 1 = inp p.number t := by
  simp [Circuit.eval, prim_input]

/-- Independent registered-word convention. `none` is a modeled missing value,
not a hardware valid signal. Current presence gates access to delayed data. -/
def registered (latency : Nat) (raw : Nat → Option TV) (t : Nat) : Option TV :=
  match raw t with
  | none => none
  | some now => if latency ≤ t then raw (t-latency) else some ⟨now.ty, 0⟩

def pairWord (op : TV → TV → TV) (x y : Option TV) : Option TV := do
  let u ← x
  let v ← y
  pure (op u v)

/-- Product values defined only with integer arithmetic and input histories. -/
def productSpec (c : Config) (inp : Inputs) (p : Product) : Nat → Option TV :=
  registered c.multLatency (fun t =>
    pairWord productWord (inp p.left.number t) (inp p.right.number t))

/-- Public specification independently composes the four arithmetic product histories. -/
def componentSpec (c : Config) (inp : Inputs) (imag : Bool) : Nat → Option TV :=
  registered c.addLatency (fun t => pairWord (sumWord imag)
    (productSpec c inp (sumLeft imag) t) (productSpec c inp (sumRight imag) t))

def specification (c : Config) (inp : Inputs) (t : Nat) : Option TV × Option TV :=
  (componentSpec c inp false t, componentSpec c inp true t)

/-- A family-local binary composition lemma discharges actual primitive and wiring obligations. -/
theorem eval_binary_registered (g : Circuit)
    (inp : Inputs) (b s₁ s₂ : Node) (p : BlockPrim) (op : TV → TV → TV)
    (hp : g.prim b = some p) (hd₁ : g.driver b 1 = some (s₁, 1))
    (hd₂ : g.driver b 2 = some (s₂, 1))
    (ha : p.arity = 2)
    (hin : ∀ n, p ≠ .inport n) (hout : ∀ n, p ≠ .outport n)
    (hcomb : ∀ x y, p.evalComb [x, y] = some (op x y)) (f t : Nat) :
    g.eval inp (f+1) t b 1 =
      registered p.latency (fun s => pairWord op
        (g.eval inp f s s₁ 1) (g.eval inp f s s₂ 1)) t := by
  cases p with
  | inport n => exact absurd rfl (hin n)
  | outport n => exact absurd rfl (hout n)
  | mult l beh emb optPipe pipe =>
    simp only [Circuit.eval, hp, BlockPrim.arity, BlockPrim.latency]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.mapM_cons, List.mapM_nil, hd₁, hd₂, Option.pure_def]
    cases hx : g.eval inp f t s₁ 1 <;> cases hy : g.eval inp f t s₂ 1 <;>
      simp [registered, pairWord, hx, hy, hcomb]
    rename_i x y
    by_cases hz : l = 0
    · simp [hz, hx, hy]
    · cases hx' : g.eval inp f (t - l) s₁ 1 <;>
        cases hy' : g.eval inp f (t - l) s₂ 1 <;> simp [hz, hcomb]
  | addSub sub l beh hw pipe =>
    simp only [Circuit.eval, hp, BlockPrim.arity, BlockPrim.latency]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.mapM_cons, List.mapM_nil, hd₁, hd₂, Option.pure_def]
    cases hx : g.eval inp f t s₁ 1 <;> cases hy : g.eval inp f t s₂ 1 <;>
      simp [registered, pairWord, hx, hy, hcomb]
    rename_i x y
    by_cases hz : l = 0
    · simp [hz, hx, hy]
    · cases hx' : g.eval inp f (t - l) s₁ 1 <;>
        cases hy' : g.eval inp f (t - l) s₂ 1 <;> simp [hz, hcomb]

theorem eval_product (c : Config) (inp : Inputs) (p : Product) (f t : Nat) :
    (circuit c).eval inp (f+2) t (.product p) 1 = productSpec c inp p t := by
  rw [show f+2 = (f+1)+1 by omega]
  rw [eval_binary_registered (circuit c) inp (.product p) (.input p.left) (.input p.right)
    (.mult c.multLatency true false false false) productWord (prim_product c p)
    (driver_product_left c p) (driver_product_right c p) rfl
    (by intro n h; cases h) (by intro n h; cases h) (fun x y => primitive_product x y _ _ _ _ _)]
  simp only [BlockPrim.latency, eval_input, productSpec]

theorem eval_sum (c : Config) (inp : Inputs) (imag : Bool) (f t : Nat) :
    (circuit c).eval inp (f+3) t (.sum imag) 1 = componentSpec c inp imag t := by
  rw [show f+3 = (f+2)+1 by omega]
  rw [eval_binary_registered (circuit c) inp (.sum imag) (.product (sumLeft imag))
    (.product (sumRight imag)) (.addSub imag c.addLatency true "Fabric" false) (sumWord imag)
    (prim_sum c imag) (driver_sum_left c imag) (driver_sum_right c imag)
    rfl (by intro n h; cases h) (by intro n h; cases h) (fun x y => primitive_sum imag x y _ _ _ _)]
  simp only [BlockPrim.latency, eval_product, componentSpec]

/-- All optional histories, all represented widths/types, all natural latencies, unbounded time. -/
theorem eval_component (c : Config) (inp : Inputs) (imag : Bool) (f t : Nat) :
    (circuit c).eval inp (f+4) t (.output imag) 1 = componentSpec c inp imag t := by
  rw [show f+4 = (f+3)+1 by omega]
  simp only [Circuit.eval, prim_output, driver_output]
  exact eval_sum c inp imag f t

/-- Principal executable-to-independent-contract theorem. No behavioral assumptions. -/
theorem complete_contract (c : Config) (inp : Inputs) (t : Nat) :
    execute c inp t = specification c inp t := by
  exact Prod.ext (eval_component c inp false 0 t) (eval_component c inp true 0 t)

theorem fuel_stability (c : Config) (inp : Inputs) (imag : Bool) (f g t : Nat) :
    (circuit c).eval inp (f+4) t (.output imag) 1 =
    (circuit c).eval inp (g+4) t (.output imag) 1 := by
  rw [eval_component, eval_component]

theorem prefix_contract (c : Config) (inp : Inputs) (n : Nat) :
    runPrefix c inp n = (List.range n).map (specification c inp) := by
  unfold runPrefix
  have h : execute c inp = specification c inp := funext (complete_contract c inp)
  rw [h]

theorem prefix_length (c : Config) (inp : Inputs) (n : Nat) :
    (runPrefix c inp n).length = n := by simp [runPrefix]

/-- Exact construction for every resolved latency pair, including both rejection paths. -/
theorem build_contract (p : Parameters) :
    build p = if p.multLatency < 0 then .error .negativeMultiplierLatency
      else if p.addLatency < 0 then .error .negativeAdderLatency
      else .ok (circuit ⟨p.multLatency.toNat, p.addLatency.toNat⟩) := by
  unfold build resolve
  split_ifs <;> rfl

/-- SID 145 selects imaginary subtraction and real addition in this exact block order. -/
theorem circuit_inventory (c : Config) :
    (circuit c).blocks =
      [(.input .a, .inport 1), (.input .b, .inport 2),
       (.input .c, .inport 3), (.input .d, .inport 4),
       (.product .ac, .mult c.multLatency true false false false),
       (.product .ad, .mult c.multLatency true false false false),
       (.product .bc, .mult c.multLatency true false false false),
       (.product .bd, .mult c.multLatency true false false false),
       (.sum true, .addSub true c.addLatency true "Fabric" false),
       (.sum false, .addSub false c.addLatency true "Fabric" false),
       (.output false, .outport 1), (.output true, .outport 2)] := rfl

/-- Every flattened branch, including source ports and the order of the AddSub operands. -/
theorem circuit_routing (c : Config) :
    (circuit c).wires =
      [⟨.product .ac, 1, .sum false, 1⟩, ⟨.product .bd, 1, .sum false, 2⟩,
       ⟨.product .bc, 1, .sum true, 1⟩, ⟨.product .ad, 1, .sum true, 2⟩,
       ⟨.input .a, 1, .product .ad, 1⟩, ⟨.input .a, 1, .product .ac, 1⟩,
       ⟨.input .c, 1, .product .bc, 2⟩, ⟨.input .c, 1, .product .ac, 2⟩,
       ⟨.input .b, 1, .product .bc, 1⟩, ⟨.input .b, 1, .product .bd, 1⟩,
       ⟨.input .d, 1, .product .ad, 2⟩, ⟨.input .d, 1, .product .bd, 2⟩,
       ⟨.sum false, 1, .output false, 1⟩, ⟨.sum true, 1, .output true, 1⟩] := rfl

/-- Lookups used by both recursive traversals, including queries at unused pins. -/
theorem circuit_lookup (g : Circuit) (n : Node) (k : Nat) :
    g.prim n = g.blocks.lookup n ∧
    g.driver n k =
      (g.wires.find? fun w => w.dst == n && w.dstPort == k).map (fun w => (w.src, w.srcPort)) :=
  ⟨rfl, rfl⟩

theorem port_parameters (k : Nat) :
    let i := BlockPrim.inport k
    let o := BlockPrim.outport k
    i.sourceBlock = "Inport" ∧ i.arity = 0 ∧ i.latency = 0 ∧
    i.params = [("Port", toString k)] ∧ i.storedCustomPrecision = [] ∧
    o.sourceBlock = "Outport" ∧ o.arity = 1 ∧ o.latency = 0 ∧
    o.params = [("Port", toString k), ("VectorParamsAs1DForOutWhenUnconnected", "off")] ∧
    o.storedCustomPrecision = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Whole parameter lists forbid extra or duplicate keys as well as missing entries. -/
theorem mult_parameters (m : Nat) (beh emb opt pipe : Bool) :
    let p := BlockPrim.mult m beh emb opt pipe
    p.sourceBlock = "xbsIndex_r4/Mult" ∧ p.arity = 2 ∧ p.latency = m ∧
    p.params = [("precision", "Full"), ("en", "off"), ("latency", toString m),
      ("use_behavioral_HDL", if beh then "on" else "off"), ("opt", "Speed"),
      ("use_embedded", if emb then "on" else "off"),
      ("optimum_pipeline", if opt then "on" else "off"),
      ("pipeline", if pipe then "on" else "off"), ("dbl_ovrd", "off"),
      ("use_rpm", "on"), ("placement_style", "Rectangular shape")] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem addsub_parameters (sub : Bool) (a : Nat) (beh : Bool) (hw : String) (pipe : Bool) :
    let p := BlockPrim.addSub sub a beh hw pipe
    p.sourceBlock = "xbsIndex_r4/AddSub" ∧ p.arity = 2 ∧ p.latency = a ∧
    p.params = [("mode", if sub then "Subtraction" else "Addition"),
      ("use_carryin", "off"), ("use_carryout", "off"), ("en", "off"),
      ("latency", toString a), ("precision", "Full"),
      ("use_behavioral_HDL", if beh then "on" else "off"), ("hw_selection", hw),
      ("pipelined", if pipe then "on" else "off"), ("use_rpm", "on"), ("dbl_ovrd", "off")] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Depth-first inventory of the actual drivers in input-pin order.
Shared inputs appear once on each path. Missing primitives contribute no nodes. -/
def Circuit.walk (g : Circuit) : Nat → Node → List Node
  | 0, _ => []
  | f + 1, n =>
    match g.prim n with
    | none => []
    | some p => n :: (List.range p.arity).flatMap fun j =>
        match g.driver n (j + 1) with
        | none => []
        | some (src, _) => g.walk f src

theorem walk_unfold (g : Circuit) (n : Node) (f : Nat) :
    g.walk 0 n = [] ∧
    g.walk (f + 1) n =
      (match g.prim n with
       | none => []
       | some p => n :: (List.range p.arity).flatMap fun j =>
           match g.driver n (j + 1) with
           | none => []
           | some (src, _) => g.walk f src) := ⟨rfl, rfl⟩

theorem recursive_inventory (c : Config) (f : Nat) :
    (circuit c).walk (f+4) (.output false) =
      [.output false, .sum false, .product .ac, .input .a, .input .c,
       .product .bd, .input .b, .input .d] ∧
    (circuit c).walk (f+4) (.output true) =
      [.output true, .sum true, .product .bc, .input .b, .input .c,
       .product .ad, .input .a, .input .d] := ⟨rfl, rfl⟩

theorem execution_ports (c : Config) (inp : Inputs) (t : Nat) :
    execute c inp t = ((circuit c).eval inp 4 t (.output false) 1,
                       (circuit c).eval inp 4 t (.output true) 1) := rfl

end Casper.Blocks.Cmult4BitHdlConj

namespace Casper.Blocks.Cmult4BitHdlConj
namespace Simulink
open Casper.Simulink

open Casper.HW

def inputs (ty : InputPort → Ty) : Ports := ⟨InputPort, ty, true⟩

/-- The real and imaginary outports inherit the full product and sum types. -/
def outputs (ty : InputPort → Ty) : Ports :=
  let z := fun i => TV.mk (ty i) 0
  let component := fun op => (op (z .a) (z .b) (z .c) (z .d) : TV).ty
  join (single (component realWord)) (single (component imagWord))

variable {ty : InputPort → Ty}

def encode (x : Stream (inputs ty)) : Inputs
  | 1, t => some ((x t).tv .a)
  | 2, t => some ((x t).tv .b)
  | 3, t => some ((x t).tv .c)
  | 4, t => some ((x t).tv .d)
  | _, _ => none

def frame (ty : InputPort → Ty) (y : Option TV × Option TV) (pulse : Bool) :
    PortFrame (outputs ty) :=
  ⟨fun i => Bridge.unpack ((outputs ty).ty i) (Sum.elim (fun _ => y.1) (fun _ => y.2) i),
    pulse⟩

/-- Carry the alignment pulse through the same two register depths as the data. -/
def block (c : Config) (ty : InputPort → Ty) : SimulinkBlock (inputs ty) (outputs ty) :=
  ⟨fun x t => frame ty (execute c (encode x) t)
    (shift c.addLatency false (shift c.multLatency false (pulses x)) t)⟩

theorem spec (c : Config) (ty : InputPort → Ty) :
    Spec (block c ty) (fun x t => frame ty (specification c (encode x) t)
      (shift (c.multLatency + c.addLatency) false (pulses x) t)) := by
  intro x
  funext t
  simp only [block, complete_contract, shift_add]

theorem sync (c : Config) (ty : InputPort → Ty) :
    SyncContract (block c ty) (c.multLatency + c.addLatency) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec c ty x]
  rfl

end Simulink
end Casper.Blocks.Cmult4BitHdlConj
