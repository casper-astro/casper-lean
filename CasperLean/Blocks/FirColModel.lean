import CasperLean.Blocks.FirColConfiguration
import CasperLean.Blocks.FirTapProvenance
import CasperLean.Blocks.AdderTreeSource
import CasperLean.Blocks.FirTapContract
import CasperLean.Blocks.AdderTreeFixed

/-!
# Executable hierarchical model of `casper_library_downconverter/fir_col`

The parent interpreter connects the actual accepted tap evaluator and the actual
generated adder-tree runner. It is a hierarchical execution, not a claim that
recursive `Netlist.eval` and `Netlist.run` coincide for arbitrary netlists.
The named input interface avoids inventing numeric input-port assignments which
the MATLAB initializer does not write. `fromPhysical` makes a resolved assignment
explicit. Outputs have the numeric ordering assigned by the source.
-/

namespace Casper.FirCol

open Casper.HW Casper.Fixed Casper.Blocks
open Casper.Blocks.AdderTreeFamily

abbrev Stream := Nat → Option TV
abbrev Inputs := Nat → FirTap.Lane → Stream
abbrev TapInheritance := Nat → FirTap.Inherited

/-- The raw helper/vendor layer resolves these input port numbers. -/
abbrev InputPorts := Nat → FirTap.Lane → Nat

def canonicalInputPorts (i : Nat) : FirTap.Lane → Nat
  | .a => 2 * i + 1
  | .b => 2 * i + 2

def fromPhysical (ports : InputPorts) (x : Nat → Stream) : Inputs :=
  fun i lane => x (ports i lane)

theorem physical_lane_exact (ports : InputPorts) (x : Nat → Stream)
    (i : Nat) (lane : FirTap.Lane) (t : Nat) :
    fromPhysical ports x i lane t = x (ports i lane) t ∧
    fromPhysical canonicalInputPorts x i .a t = x (2*i+1) t ∧
    fromPhysical canonicalInputPorts x i .b t = x (2*i+2) t := ⟨rfl,rfl,rfl⟩

inductive Output where
  | forward (index : Nat) (lane : FirTap.Lane)
  | sum (lane : FirTap.Lane)
  deriving DecidableEq, Repr

def Output.port (c : Config) : Output → Nat
  | .forward i .a => 2 * i + 1
  | .forward i .b => 2 * i + 2
  | .sum .a => 2 * c.nInputs + 1
  | .sum .b => 2 * c.nInputs + 2

def Output.present (c : Config) : Output → Prop
  | .forward i _ => i < c.nInputs
  | .sum _ => 0 < c.nInputs

def tapConfig (c : Config) (r : TapInheritance) (i : Nat) : FirTap.Config :=
  ⟨c.coeffWidth, c.coeffBP, c.coefficient i, c.multLatency, r i⟩

def tapInput (x : Inputs) (i : Nat) : FirTap.Inputs :=
  fun port => if port = 1 then x i .a else if port = 2 then x i .b else fun _ => none

def tapProductOutput : FirTap.Lane → FirTap.Output
  | .a => .real
  | .b => .imag

def tapForwardOutput : FirTap.Lane → FirTap.Output
  | .a => .aOut
  | .b => .bOut

/-- This calls the accepted tap's actual eleven-node recursive evaluator. -/
def productExecute (c : Config) (r : TapInheritance) (x : Inputs)
    (i : Nat) (lane : FirTap.Lane) : Stream :=
  FirTap.execute (tapConfig c r i) (tapInput x i) (tapProductOutput lane)

def forwardExecute (c : Config) (r : TapInheritance) (x : Inputs)
    (i : Nat) (lane : FirTap.Lane) : Stream :=
  FirTap.execute (tapConfig c r i) (tapInput x i) (tapForwardOutput lane)

def sample (x : Stream) (T : Nat) : Array (Option TV) :=
  Array.ofFn (fun t : Fin (T + 1) => x t)

/-- The internal sync value is immaterial to the disabled-enable data tree.
Generalize the two unsigned ones to arbitrary streams for the independence proof. -/
def treeInputs (n : Nat) (sync : Stream) (products : Nat → Stream) (T : Nat) :
    Array (Array (Option TV)) :=
  Array.ofFn (fun k : Fin (n + 1) =>
    sample (if k.val = 0 then sync else products (k.val - 1)) T)

/-- Port one carries sync even if it is absent and the first product is
present. Check the raw rows before the tree discards its sync output. -/
theorem tree_input_rows (n T t : Nat) (sync : Stream) (products : Nat → Stream) (ht : t ≤ T) :
    (treeInputs n sync products T)[0]? = some (sample sync T) ∧
    ((treeInputs n sync products T)[0]?.bind (·[t]?)) = some (sync t) ∧
    ∀ i < n, ((treeInputs n sync products T)[i+1]?.bind (·[t]?)) = some (products i t) := by
  have h : t < T + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp [treeInputs]
  · simp [treeInputs, sample, h]
  · intro i hi
    simp [treeInputs, sample, h, show i + 1 < n + 1 by omega]

def sampledLane (ins : Array (Array (Option TV))) (i : Nat) : Stream :=
  fun t => (ins[i + 1]?.bind (·[t]?)).getD none

/-- Actual generated adder-tree execution, with its sync output terminated. -/
def treeExecute (c : Config) (ins : Array (Array (Option TV))) (T t : Nat) : Option TV :=
  ((Netlist.sem 0 (adderTree (adderTreeParams c.nInputs c.addLatency
      c.firstStageHdl c.adderImp)) ins T)[1]?.bind (·[t]?)).getD none

/-- Bounded-prefix execution of the source's hierarchical parent drawing.
Zero inputs is the empty family; one input connects a tap directly to each sum. -/
def executePrefix (c : Config) (r : TapInheritance) (x : Inputs)
    (sync : FirTap.Lane → Stream) (T : Nat) (o : Output) (t : Nat) : Option TV :=
  match o with
  | .forward i lane =>
      if i < c.nInputs then forwardExecute c r x i lane t else none
  | .sum lane =>
      if c.nInputs = 0 then none
      else if c.nInputs = 1 then productExecute c r x 0 lane t
      else treeExecute c
        (treeInputs c.nInputs (sync lane) (fun i => productExecute c r x i lane) T) T t

def execute (c : Config) (r : TapInheritance) (x : Inputs)
    (sync : FirTap.Lane → Stream) (o : Output) (t : Nat) : Option TV :=
  executePrefix c r x sync t o t

/-- Every output in exactly the source's assigned output-port order. -/
def outputOrder (c : Config) : List Output :=
  (List.range c.nInputs).flatMap (fun i => [.forward i .a, .forward i .b]) ++
    if c.nInputs = 0 then [] else [.sum .a, .sum .b]

def run (c : Config) (r : TapInheritance) (x : Inputs)
    (sync : FirTap.Lane → Stream) (T : Nat) : Array (Array (Option TV)) :=
  (outputOrder c).toArray.map fun o =>
    Array.ofFn (fun t : Fin (T + 1) => executePrefix c r x sync T o t)

/-! The independent public contract uses arithmetic and input history only. -/

def coefficientWord (c : Config) (r : TapInheritance) (i : Nat) : TV :=
  FirTap.coefficient (tapConfig c r i)

def productWord (c : Config) (r : TapInheritance) (i : Nat)
    (lane : FirTap.Lane) (v : TV) : TV :=
  FirTap.product (lane.precision (tapConfig c r i)) (coefficientWord c r i) v

def productSpec (c : Config) (r : TapInheritance) (x : Inputs)
    (i : Nat) (lane : FirTap.Lane) : Stream :=
  FirTap.delaySpec c.multLatency (productWord c r i lane) (x i lane)

def forwardSpec (x : Inputs) (i : Nat) (lane : FirTap.Lane) : Stream :=
  FirTap.delaySpec 1 id (x i lane)

/-- Pairwise full-precision reduction, including every odd-tail delay and
every optional-current guard. This specification calls no parent/child executor. -/
def sumSpec (c : Config) (r : TapInheritance) (x : Inputs)
    (lane : FirTap.Lane) : Stream :=
  evalOptFixedTree c.addLatency
    ((List.range c.nInputs).map fun i => productSpec c r x i lane)

def spec (c : Config) (r : TapInheritance) (x : Inputs)
    (o : Output) (t : Nat) : Option TV :=
  match o with
  | .forward i lane => if i < c.nInputs then forwardSpec x i lane t else none
  | .sum lane => sumSpec c r x lane t

def sumLatency (c : Config) : Nat := c.multLatency + ceilLog2 c.nInputs * c.addLatency

def outputLatency (c : Config) : Output → Nat
  | .forward _ _ => 1
  | .sum _ => sumLatency c

/-- The complete signed-integer resolver is connected to the public executor. -/
def resolvedExecute (p : RawParams) (r : TapInheritance) (x : Inputs)
    (sync : FirTap.Lane → Stream) (o : Output) (t : Nat) :
    Except ResolveError (Option TV) :=
  (resolve p).map fun cfg => cfg.bind fun c => execute c r x sync o t

end Casper.FirCol

namespace Casper.FirCol

/-! Evaluated mask values. Atoms use the canonical decimal token of
mat2str(double(x),17) for nonintegers (including NaN and infinities).
Integral atoms retain their exact mathematical value. A numeric array has
one MATLAB class and column-major order. Other classes and ranks keep a
typed equality token. -/
inductive Atom where
  | integer (z : Int)
  | decimal (token : String)
  deriving DecidableEq

inductive Value where
  | numeric (kind : String) (rows cols : Nat) (xs : List Atom)
  | chars (text : String)
  | stringScalar (text : String)
  | other (kind : String) (shape : List Nat) (token : String)
  deriving DecidableEq

def number (z : Int) : Value := .numeric "double" 1 1 [.integer z]

def Value.int? : Value → Option Int
  | .numeric _ 1 1 [.integer z] => some z
  | _ => none

def Value.str? : Value → Option String
  | .chars s | .stringScalar s => some s
  | _ => none

def Value.empty : Value → Bool
  | .numeric _ _ _ xs => xs.isEmpty
  | .chars s => s.isEmpty
  | .stringScalar _ => false
  | .other _ dims _ => dims.contains 0

theorem empty_all_dimensions (k s : String) (ds : List Nat) (r c : Nat) (xs : List Atom) :
    ((Value.other k ds s).empty = true ↔ 0 ∈ ds) ∧
    (Value.other k [2,2,0] s).empty = true ∧ (Value.other k [2,2,1] s).empty = false ∧
    ((Value.numeric k r c xs).empty = true ↔ xs = []) ∧
    (Value.chars s).empty = s.isEmpty ∧ (Value.stringScalar s).empty = false := by
  simp [Value.empty]

abbrev Args := List (String × Value)

structure Fields where
  count : Value
  coeff : Value
  add : Value
  mult : Value
  width : Value
  point : Value
  first : Value
  imp : Value
  deriving DecidableEq

def tenth : Value := .numeric "double" 1 1 [.decimal "0.10000000000000001"]

def directDefaults : Args :=
  [("n_inputs", number 1), ("coeff", tenth), ("add_latency", number 2),
   ("mult_latency", number 3), ("coeff_bit_width", number 25), ("coeff_bin_pt", number 24),
   ("first_stage_hdl", .chars "off"), ("adder_imp", .chars "Fabric")]

def maskValues : List (String × String) :=
  [("n_inputs", "0"), ("coeff", "0.10000000000000000555111512312578"),
   ("add_latency", "2"), ("mult_latency", "3"), ("coeff_bit_width", "25"),
   ("coeff_bin_pt", "24"), ("first_stage_hdl", "off"), ("adder_imp", "Fabric")]

def callback (f : Fields) : Args :=
  [("n_inputs", f.count), ("coeff", f.coeff), ("mult_latency", f.mult),
   ("add_latency", f.add), ("coeff_bit_width", f.width), ("coeff_bin_pt", f.point),
   ("first_stage_hdl", f.first), ("adder_imp", f.imp)]

def libraryCall : Args :=
  callback ⟨number 0, tenth, number 2, number 3, number 25, number 24, .chars "off", .chars "Fabric"⟩

theorem library_call_order :
    libraryCall =
      [("n_inputs", .numeric "double" 1 1 [.integer 0]),
       ("coeff", .numeric "double" 1 1 [.decimal "0.10000000000000001"]),
       ("mult_latency", .numeric "double" 1 1 [.integer 3]),
       ("add_latency", .numeric "double" 1 1 [.integer 2]),
       ("coeff_bit_width", .numeric "double" 1 1 [.integer 25]),
       ("coeff_bin_pt", .numeric "double" 1 1 [.integer 24]),
       ("first_stage_hdl", .chars "off"), ("adder_imp", .chars "Fabric")] := rfl

def getVar (a : Args) (k : String) : Value :=
  ((a.lookup k).or (directDefaults.lookup k)).getD (.numeric "double" 1 1 [.decimal "NaN"])

def readFields (a : Args) : Fields :=
  ⟨getVar a "n_inputs", getVar a "coeff", getVar a "add_latency", getVar a "mult_latency",
   getVar a "coeff_bit_width", getVar a "coeff_bin_pt",
   getVar a "first_stage_hdl", getVar a "adder_imp"⟩

theorem callback_fields (f : Fields) :
    callback f = [("n_inputs", f.count), ("coeff", f.coeff), ("mult_latency", f.mult),
      ("add_latency", f.add), ("coeff_bit_width", f.width), ("coeff_bin_pt", f.point),
      ("first_stage_hdl", f.first), ("adder_imp", f.imp)] ∧
    readFields (callback f) = f := ⟨rfl, rfl⟩

theorem library_defaults :
    maskValues = [("n_inputs","0"), ("coeff","0.10000000000000000555111512312578"),
      ("add_latency","2"), ("mult_latency","3"), ("coeff_bit_width","25"),
      ("coeff_bin_pt","24"), ("first_stage_hdl","off"), ("adder_imp","Fabric")] ∧
    readFields libraryCall = ⟨number 0, .numeric "double" 1 1 [.decimal "0.10000000000000001"],
      number 2, number 3, number 25, number 24, .chars "off", .chars "Fabric"⟩ ∧
    readFields [] = ⟨number 1, .numeric "double" 1 1 [.decimal "0.10000000000000001"],
      number 2, number 3, number 25, number 24, .chars "off", .chars "Fabric"⟩ := ⟨rfl,rfl,rfl⟩

theorem get_first (k name : String) (v : Value) (a : Args) :
    getVar ((k,v)::a) name = if name = k then v else getVar a name := by
  by_cases h : name = k <;> simp [getVar, List.lookup, h, Bool.beq_eq_decide_eq]

theorem fallback_fields (a : Args) :
    readFields a =
      ⟨(a.lookup "n_inputs").getD (number 1),
       (a.lookup "coeff").getD (.numeric "double" 1 1 [.decimal "0.10000000000000001"]),
       (a.lookup "add_latency").getD (number 2), (a.lookup "mult_latency").getD (number 3),
       (a.lookup "coeff_bit_width").getD (number 25), (a.lookup "coeff_bin_pt").getD (number 24),
       (a.lookup "first_stage_hdl").getD (.chars "off"), (a.lookup "adder_imp").getD (.chars "Fabric")⟩ := by
  have d (k : String) (v : Value) (h : directDefaults.lookup k = some v) :
      getVar a k = (a.lookup k).getD v := by
    unfold getVar
    rw [h]
    cases a.lookup k <;> rfl
  unfold readFields
  rw [d "n_inputs" (number 1) rfl, d "coeff" tenth rfl, d "add_latency" (number 2) rfl,
      d "mult_latency" (number 3) rfl, d "coeff_bit_width" (number 25) rfl,
      d "coeff_bin_pt" (number 24) rfl, d "first_stage_hdl" (.chars "off") rfl,
      d "adder_imp" (.chars "Fabric") rfl]
  rfl

def Atom.edit (k : String) : Atom → FirTap.Edit
  | .integer z => .integral k z
  | .decimal s => .decimal k s

def Value.edits : Value → List FirTap.Edit
  | .numeric k _ _ xs => xs.map (Atom.edit k)
  | _ => []

def vectorText (column : Bool) (xs : List String) : String :=
  match xs with
  | [s] => s
  | _ => "[" ++ String.intercalate (if column then ";" else " ") xs ++ "]"

/-- For 64-bit arrays the two mat2str calls format entire half-word vectors. -/
def coefficientText (active : Bool) (v : Value) : String :=
  if !active then "" else
  match v with
  | .numeric k _ cols _ =>
    let pack := vectorText (cols == 1)
    if k == "int64" || k == "uint64" then
      let zs := v.edits.map fun x => x.int?.getD 0
      "bitshift(" ++ k ++ "(" ++ pack (zs.map fun z => toString (z / 4294967296)) ++
        "),32)+" ++ k ++ "(" ++ pack (zs.map fun z => toString (z % 4294967296)) ++ ")"
    else pack (v.edits.map (FirTap.coeffText true))
  | _ => ""

def isWide (x : FirTap.Edit) : Bool :=
  match FirTap.selectRoute x with | .wide _ => true | .direct _ => false

def vectorOK (n : Int) : Value → Bool
  | .numeric _ r c xs =>
    decide ((r = 1 ∨ c = 1) ∧ xs.length = r*c ∧ xs ≠ [] ∧ (xs.length : Int) = n)
  | _ => false

def validate (f : Fields) : Option ResolveError :=
  match f.count.int? with
  | none => some .count
  | some n =>
    if n < 0 then some .count
    else if n = 0 then none
    else if f.width.int?.getD 0 ≤ 0 then some .width
    else if !vectorOK n f.coeff then some .coefficientCount
    else if f.coeff.edits.any isWide then
      if 4096 < f.width.int?.getD 0 then some .wordWidth
      else if f.point.int?.isNone then some .wordPoint else none
    else none

theorem scalar_classification (v : Value) :
    v.int? = (match v with | .numeric _ 1 1 [.integer z] => some z | _ => none) ∧
    v.str? = (match v with | .chars s | .stringScalar s => some s | _ => none) := by
  constructor
  · unfold Value.int?; split <;> simp_all
  · cases v <;> rfl

theorem vector_classification (n : Int) (v : Value) :
    vectorOK n v = true ↔ ∃ k r c xs, v = .numeric k r c xs ∧
      (r = 1 ∨ c = 1) ∧ xs.length = r*c ∧ xs ≠ [] ∧ (xs.length : Int) = n := by
  cases v <;> simp [vectorOK]

theorem validation_priority (f : Fields) :
    validate f = match f.count.int? with
      | none => some .count
      | some n =>
        if n < 0 then some .count
        else if n = 0 then none
        else if f.width.int?.getD 0 < 1 then some .width
        else if vectorOK n f.coeff = false then some .coefficientCount
        else if ∃ x ∈ f.coeff.edits, isWide x = true then
          if 4097 ≤ f.width.int?.getD 0 then some .wordWidth
          else if f.point.int? = none then some .wordPoint else none
        else none := by
  have hw : f.width.int?.getD 0 ≤ 0 ↔ f.width.int?.getD 0 < 1 := by omega
  have hb : 4096 < f.width.int?.getD 0 ↔ 4097 ≤ f.width.int?.getD 0 := by omega
  cases h : f.count.int? <;> simp [validate, h, hw, hb]

theorem wide_selection (k : String) (z : Int) :
    isWide (.integral k z) = true ↔
      (k = "int64" ∨ k = "uint64") ∧ (¬ 2^(z.natAbs.log2 - 52) ∣ z.natAbs ∨
        z = (if k = "int64" then 2^63-1 else 2^64-1)) := by
  unfold isWide
  rw [FirTap.path_selection]
  dsimp only
  split_ifs <;> simp_all

theorem vector_precision (k : String) (r c : Nat) (xs : List Atom) :
    coefficientText true (.numeric k r c xs) =
      if k = "int64" ∨ k = "uint64" then
        let zs := xs.map fun x => (x.edit k).int?.getD 0
        "bitshift(" ++ k ++ "(" ++ vectorText (decide (c = 1)) (zs.map fun z => toString (z / 2^32)) ++
          "),32)+" ++ k ++ "(" ++ vectorText (decide (c = 1)) (zs.map fun z => toString (z % 2^32)) ++ ")"
      else vectorText (decide (c = 1)) (xs.map fun x => FirTap.coeffText true (x.edit k)) := by
  simp [coefficientText, Value.edits, Function.comp_def, Bool.beq_eq_decide_eq]

theorem orientation_and_precision (s : String) (xs : List String) :
    vectorText false [s] = s ∧ vectorText true [s] = s ∧
    vectorText false (s::s::xs) = "[" ++ String.intercalate " " (s::s::xs) ++ "]" ∧
    vectorText true (s::s::xs) = "[" ++ String.intercalate ";" (s::s::xs) ++ "]" ∧
    coefficientText true (.numeric "uint64" 1 2 [.integer 9007199254740993, .integer 1]) =
      "bitshift(uint64([2097152 0]),32)+uint64([1 1])" ∧
    coefficientText true (.numeric "int64" 2 1 [.integer (-1), .integer 0]) =
      "bitshift(int64([-1;0]),32)+int64([4294967295;0])" ∧
    coefficientText true tenth = "0.10000000000000001" := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  decide

end Casper.FirCol

namespace Casper.FirCol

/-- First pair is the nested defaults cell, followed by the ordered scalar and
array edits. Equality preserves classes, shapes and canonical NaN tokens. -/
abbrev Key := (String × Args) × Args
abbrev Hash := Key → Nat

def keyText (a : Args) : String :=
  coefficientText ((readFields a).count.int? != some 0) (readFields a).coeff

def stateArgs (a : Args) : Key :=
  (("defaults", directDefaults),
   [("fir_draw_version", number 4)] ++ a ++ [("coeff_text", .chars (keyText a))])

theorem key_exact (a : Args) :
    stateArgs a =
      (("defaults", [("n_inputs", number 1), ("coeff", .numeric "double" 1 1 [.decimal "0.10000000000000001"]),
       ("add_latency", number 2), ("mult_latency", number 3), ("coeff_bit_width", number 25),
       ("coeff_bin_pt", number 24), ("first_stage_hdl", .chars "off"), ("adder_imp", .chars "Fabric")]),
       ("fir_draw_version", .numeric "double" 1 1 [.integer 4]) :: a ++
         [("coeff_text", .chars (if (readFields a).count.int? = some 0 then ""
           else coefficientText true (readFields a).coeff))]) := by
  by_cases h : (readFields a).count.int? = some 0
  · simp only [stateArgs, keyText, h, ite_true, bne_self_eq_false]; rfl
  · simp only [stateArgs, keyText, bne_iff_ne.mpr h, ite_eq_right h]; rfl

/-- MATLAB isequal against the two cache sentinels. Version 3 is numeric.
Coefficient expressions are ASCII character rows, with '' of shape 0 by 0.
Neither comparison has a class guard, unlike the ordered snapshot. -/
def versionThree : Value → Bool
  | .chars s => s.toList.map Char.toNat == [3]
  | v => decide (v.int? = some 3)

def textEqual (s : String) : Value → Bool
  | .chars t | .stringScalar t => s == t
  | .numeric _ r c xs =>
    decide (r = (if s = "" then 0 else 1) ∧ c = s.length ∧
      xs = s.toList.map fun ch => Atom.integer ch.toNat)
  | .other .. => false

theorem sentinel_values (k s t : String) (r c : Nat) (xs : List Atom) :
    versionThree (.numeric k r c xs) = decide ((Value.numeric k r c xs).int? = some 3) ∧
    versionThree (.chars t) = decide (t.toList.map Char.toNat = [3]) ∧
    versionThree (.stringScalar t) = false ∧ versionThree (.other k [r,c] t) = false ∧
    textEqual s (.chars t) = decide (s = t) ∧ textEqual s (.stringScalar t) = decide (s = t) ∧
    textEqual s (.other k [r,c] t) = false ∧
    (textEqual s (.numeric k r c xs) = true ↔
      r = (if s = "" then 0 else 1) ∧ c = s.length ∧
      xs = s.toList.map fun ch => Atom.integer ch.toNat) := by
  simp [versionThree, textEqual, Bool.beq_eq_decide_eq, Value.int?]

structure Saved where
  scalarStruct : Bool
  version : Option Value
  hash : Option Nat
  snapshot : Option Key
  parameters : Option Key
  persistent : Bool

def hit (s : Saved) (hash : Hash) (a : Args) : Bool :=
  let key := stateArgs a
  s.scalarStruct && s.version.any versionThree &&
    decide (s.hash = some (hash key)) && decide (s.snapshot = some key) &&
    (s.parameters.bind fun p => p.2.reverse.lookup "coeff_text").any (textEqual (keyText a))

theorem cache_hit_iff (s : Saved) (hash : Hash) (a : Args) :
    hit s hash a = true ↔
      s.scalarStruct = true ∧ s.version.any versionThree = true ∧
      s.hash = some (hash (stateArgs a)) ∧ s.snapshot = some (stateArgs a) ∧
      (s.parameters.bind fun p => p.2.reverse.lookup "coeff_text").any
        (textEqual (keyText a)) = true := by
  simp only [hit, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem collision_misses (s : Saved) (hash : Hash) (a : Args)
    (h : s.snapshot ≠ some (stateArgs a)) : hit s hash a = false := by
  simp [hit, h]

theorem ordered_args_injective (a b : Args) (h : stateArgs a = stateArgs b) : a = b := by
  have he := congrArg (fun p : Key => p.2.tail.dropLast) h
  simpa [stateArgs] using he

theorem typed_collision_misses (s : Saved) (hash : Hash) (a b : Args) (hne : a ≠ b)
    (h : s.snapshot = some (stateArgs b)) : hit s hash a = false := by
  apply collision_misses
  rw [h]
  exact fun he => hne (ordered_args_injective _ _ (Option.some.inj he.symm))

def invalidate (s : Saved) : Saved :=
  if s.scalarStruct && s.hash.isSome && s.parameters.isSome then {s with hash := none} else s

def save (library : Bool) (hash : Hash) (a : Args) : Saved :=
  let key := stateArgs a
  ⟨true, if library then none else some (number 3), if library then none else some (hash key),
    if library then none else some key, some key, true⟩

theorem save_fields (hash : Hash) (a : Args) :
    save false hash a = ⟨true, some (.numeric "double" 1 1 [.integer 3]), some (hash (stateArgs a)),
      some (stateArgs a), some (stateArgs a), true⟩ ∧
    save true hash a = ⟨true, none, none, none, some (stateArgs a), true⟩ := ⟨rfl,rfl⟩

theorem cache_round_trip (lib : Bool) (hash : Hash) (a : Args) :
    hit (save lib hash a) hash a = !lib := by
  cases lib <;> simp [hit, save, stateArgs, versionThree, number, Value.int?, textEqual]

theorem invalidation (s : Saved) :
    invalidate s = if s.scalarStruct = true ∧ s.hash ≠ none ∧ s.parameters ≠ none
      then ⟨true, s.version, none, s.snapshot, s.parameters, s.persistent⟩ else s := by
  simp only [invalidate, Bool.and_eq_true, Option.isSome_iff_ne_none, and_assoc]
  split <;> simp_all

theorem failed_redraw_misses (s : Saved) (hash : Hash) (a : Args) :
    hit (invalidate s) hash a = false := by
  rw [invalidation]
  cases s with
  | mk v ver h k p per =>
    cases v <;> cases h <;> cases p <;> simp [hit]

structure Inspection where
  block : String
  evaluated : String → Bool
  edit : String → Bool
  raw : String → String
  resolver : String → String → String → Option Bool

def inspect (e : Inspection) (k : String) (v : Value) : Option ResolveError :=
  match FirTap.checkResolved v.empty (e.evaluated k)
      (FirTap.resolveEdit e.block (e.raw k) (e.evaluated k) (e.edit k) e.resolver) with
  | none => none
  | some .unresolved => some .unresolved
  | some _ => some .emptyEdit

def inspectArgs (e : Inspection) (a : Args) : Option ResolveError :=
  a.findSome? fun p => inspect e p.1 p.2

theorem inspect_exact (e : Inspection) (k : String) (v : Value) (a : Args) :
    inspectArgs e [] = none ∧
    inspectArgs e ((k,v)::a) = (inspect e k v).or (inspectArgs e a) ∧
    inspect e k v =
      if v.empty = true ∧ e.evaluated k = true ∧ e.raw k ≠ "" then
        if e.edit k then match e.resolver (e.raw k) e.block "expression" with
          | none => some .unresolved
          | some true => none
          | some false => some .emptyEdit
        else some .emptyEdit
      else none := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [inspectArgs, List.findSome?]
    cases inspect e k v <;> rfl
  · unfold inspect
    rw [FirTap.edit_diagnostic]
    split_ifs <;> try rfl
    cases e.resolver (e.raw k) e.block "expression" with
    | none => rfl
    | some b => cases b <;> rfl

end Casper.FirCol

namespace Casper.FirCol
open Casper.Fixed

/-- The mask evaluator parses ordinary literals as double. The shift and
addition expression preserves the original signed or unsigned 64-bit class. -/
def parsedFactor : FirTap.Edit → FirTap.Edit
  | .integral k z => .integral (if k == "int64" || k == "uint64" then k else "double") z
  | .decimal _ s => .decimal "double" s
  | x => x

abbrev DirectCode := String → Nat → Int → Int

def laneCode (direct : DirectCode) (w : Nat) (bp : Int) (x : FirTap.Edit) : Int :=
  match FirTap.selectRoute (parsedFactor x) with
  | .wide z => requant .roundInf z 0 bp
  | .direct _ => direct (FirTap.coeffText true x) w bp

def tapArguments (c : Config) (x : FirTap.Edit) : List (String × String) :=
  [("csp_latency", toString c.multLatency), ("factor", FirTap.coeffText true x),
   ("coeff_bit_width", toString c.coeffWidth), ("coeff_bin_pt", toString c.coeffBP)]

def tapCallback (c : Config) (x : FirTap.Edit) : FirTap.Args :=
  FirTap.callback (parsedFactor x) (.integral "double" c.multLatency)
    (.integral "double" c.coeffWidth) (.integral "double" c.coeffBP)

def treeArguments (c : Config) : List (String × String) :=
  [("n_inputs", toString c.nInputs), ("csp_latency", toString c.addLatency),
   ("first_stage_hdl", if c.firstStageHdl then "on" else "off"), ("adder_imp", c.adderImp)]

/-- The other five fields come from the evaluated SID 414 mask. In particular
both unchecked flags are scalar doubles in UserData_414.parameters. -/
def treeCallback (c : Config) : Blocks.AdderTreeFamily.Arguments :=
  [("n_inputs", .number "double" c.nInputs), ("csp_latency", .number "double" c.addLatency),
   ("adder_imp", .text c.adderImp), ("dvalid_en", .number "double" 0),
   ("floating_point", .number "double" 0),
   ("float_type", .number "double" 1), ("exp_width", .number "double" 0),
   ("frac_width", .number "double" 0), ("first_stage_hdl", .text (if c.firstStageHdl then "on" else "off"))]

def treeConfig (c : Config) := Blocks.AdderTreeFamily.readConfig (treeCallback c)

theorem tree_typed_cache (hash : Blocks.AdderTreeFamily.StateKey → Nat) :
    let c : Config := ⟨[0,0],25,24,3,1,true,"Fabric"⟩
    let a := treeCallback c
    let key := Blocks.AdderTreeFamily.stateArgs a
    let old := Blocks.AdderTreeFamily.stateArgs Blocks.AdderTreeFamily.maskCall
    a = [("n_inputs", .number "double" 2), ("csp_latency", .number "double" 1),
         ("adder_imp", .text "Fabric"), ("dvalid_en", .number "double" 0),
         ("floating_point", .number "double" 0), ("float_type", .number "double" 1),
         ("exp_width", .number "double" 0), ("frac_width", .number "double" 0),
         ("first_stage_hdl", .text "on")] ∧
    treeConfig c = Blocks.AdderTreeFamily.readConfig Blocks.AdderTreeFamily.maskCall ∧
    Blocks.AdderTreeFamily.sameState hash (some ⟨3, some (hash key), key⟩) a = true ∧
    Blocks.AdderTreeFamily.sameState hash (some ⟨3, some (hash key), old⟩) a = false := by
  refine ⟨rfl,rfl,?_,?_⟩
  · exact (Blocks.AdderTreeFamily.cache_exact _ _ _).mpr rfl
  · apply Blocks.AdderTreeFamily.cache_collision_miss
    decide

def assemble (d : DirectCode) (xs : List FirTap.Edit) (w : Nat) (bp : Int)
    (mult add : Nat) (first imp : String) : Config :=
  ⟨xs.map (laneCode d w bp), w, bp, mult, add, first == "on", imp⟩

def prepare (d : DirectCode) (f : Fields) : Except ResolveError Config :=
  let n := f.count.int?.getD 0
  let w := (f.width.int?.getD 0).toNat
  let add := if n > 1 then f.add.int? else some 0
  let first := if n > 1 then f.first.str? else some "off"
  let imp := if n > 1 then f.imp.str? else some "Fabric"
  match f.point.int?, f.mult.int?, add, first, imp with
  | some bp, some m, some l, some h, some i =>
    if m < 0 then .error .negativeMultiplierLatency
    else if l < 0 then .error .negativeAdderLatency
    else if n > 2^53 ∨ l > 2^53 then .error .treeLimit
    else .ok (assemble d f.coeff.edits w bp m.toNat l.toNat h i)
  | _, _, _, _, _ => .error .settings

theorem parsed_factor_exact (k s : String) (z : Int) :
    parsedFactor (.integral k z) =
      .integral (if k = "int64" ∨ k = "uint64" then k else "double") z ∧
    parsedFactor (.decimal k s) = .decimal "double" s := by simp [parsedFactor]

theorem precise_factor_forwarding (d : DirectCode) (c : Config) (k : String) (z : Int)
    (hk : k = "int64" ∨ k = "uint64") :
    let x := FirTap.Edit.integral k z
    let literal := "bitshift(" ++ k ++ "(" ++ toString (z / 2^32) ++ "),32)+" ++
      k ++ "(" ++ toString (z % 2^32) ++ ")"
    tapArguments c x = [("csp_latency",toString c.multLatency), ("factor",literal),
      ("coeff_bit_width",toString c.coeffWidth), ("coeff_bin_pt",toString c.coeffBP)] ∧
    tapCallback c x = [("factor",x), ("csp_latency",.integral "double" c.multLatency),
      ("coeff_bit_width",.integral "double" c.coeffWidth), ("coeff_bin_pt",.integral "double" c.coeffBP)] ∧
    laneCode d c.coeffWidth c.coeffBP x =
      if ¬ 2^(z.natAbs.log2 - 52) ∣ z.natAbs ∨
          z = (if k = "int64" then 2^63-1 else 2^64-1)
      then requant .roundInf z 0 c.coeffBP else d literal c.coeffWidth c.coeffBP := by
  dsimp only
  unfold tapArguments tapCallback laneCode
  rw [(FirTap.coefficient_serialization _).2, (parsed_factor_exact k "" z).1,
      ite_eq_left hk, FirTap.path_selection]
  simp only [hk, true_and, ite_true, FirTap.callback]
  split_ifs <;> rfl

theorem decimal_forwarding (d : DirectCode) (c : Config) (k s : String) :
    tapArguments c (.decimal k s) =
      [("csp_latency",toString c.multLatency), ("factor",s),
       ("coeff_bit_width",toString c.coeffWidth), ("coeff_bin_pt",toString c.coeffBP)] ∧
    tapCallback c (.decimal k s) =
      [("factor",.decimal "double" s), ("csp_latency",.integral "double" c.multLatency),
       ("coeff_bit_width",.integral "double" c.coeffWidth), ("coeff_bin_pt",.integral "double" c.coeffBP)] ∧
    laneCode d c.coeffWidth c.coeffBP (.decimal k s) = d s c.coeffWidth c.coeffBP := ⟨rfl,rfl,rfl⟩

theorem ordinary_integer_forwarding (d : DirectCode) (c : Config) (k : String) (z : Int)
    (hs : k ≠ "int64") (hu : k ≠ "uint64") :
    tapArguments c (.integral k z) =
      [("csp_latency",toString c.multLatency), ("factor",toString z),
       ("coeff_bit_width",toString c.coeffWidth), ("coeff_bin_pt",toString c.coeffBP)] ∧
    FirTap.readMask (tapCallback c (.integral k z)) =
      ⟨.integral "double" z, .integral "double" c.coeffWidth, .integral "double" c.coeffBP,
       .integral "double" c.multLatency⟩ ∧
    laneCode d c.coeffWidth c.coeffBP (.integral k z) = d (toString z) c.coeffWidth c.coeffBP := by
  unfold tapArguments tapCallback laneCode
  rw [(FirTap.coefficient_serialization _).2, (parsed_factor_exact k "" z).1]
  simp only [hs, hu, or_self, ite_false]
  exact ⟨trivial,rfl,rfl⟩

theorem assembled_lane (d : DirectCode) (xs : List FirTap.Edit) (w : Nat) (bp : Int)
    (m l i : Nat) (h imp : String) (x : FirTap.Edit) (hx : xs[i]? = some x) :
    let c := assemble d xs w bp m l h imp
    c.nInputs = xs.length ∧ tapSettings c i = ⟨laneCode d w bp x, w, bp, m⟩ ∧
    treeSettings c = ⟨xs.length, l, decide (h = "on"), imp⟩ := by
  simp [assemble, tapSettings, treeSettings, Config.nInputs, Config.coefficient, hx,
    Bool.beq_eq_decide_eq]

theorem prepare_exact (d : DirectCode) (f : Fields) :
    prepare d f =
      match f.point.int?, f.mult.int?,
          (if 1 < f.count.int?.getD 0 then f.add.int? else some 0),
          (if 1 < f.count.int?.getD 0 then f.first.str? else some "off"),
          (if 1 < f.count.int?.getD 0 then f.imp.str? else some "Fabric") with
      | some bp, some m, some l, some h, some i =>
        if m < 0 then .error .negativeMultiplierLatency
        else if l < 0 then .error .negativeAdderLatency
        else if 9007199254740992 < f.count.int?.getD 0 ∨ 9007199254740992 < l then .error .treeLimit
        else .ok (assemble d f.coeff.edits (f.width.int?.getD 0).toNat bp m.toNat l.toNat h i)
      | _, _, _, _, _ => .error .settings := by
  rfl

structure Environment where
  mask : String
  library : Bool
  hash : Hash
  inspectEdits : Inspection
  direct : DirectCode
  existingTrees : Side → Option (List String)
  mungeFails : Bool
  deleteFails : Bool
  childFails : Bool
  wiringFails : Bool
  cleanupFails : Bool
  saveFails : Bool

def staleTrees (old : Side → Option (List String)) (n : Nat) : List Side :=
  if 1 < n then [.real, .imag].filter fun s =>
    (old s).any fun names => !names.contains "csp_latency"
  else []

structure Plan where
  resolved : Option Config
  graph : Drawing
  factors : List (List (String × String))
  removeTrees : List Side
  trees : List (List (String × String))

def makePlan (e : Environment) (f : Fields) (c : Config) : Plan :=
  ⟨some c, drawing c, f.coeff.edits.map (tapArguments c), staleTrees e.existingTrees c.nInputs,
    if 1 < c.nInputs then [treeArguments c, treeArguments c] else []⟩

inductive Result where
  | failure (reason : ResolveError) (state : Saved)
  | cached (old : Drawing) (state : Saved)
  | drawn (plan : Plan) (state : Saved)

def finish (e : Environment) (s : Saved) (a : Args) (p : Plan) : Result :=
  if e.cleanupFails then .failure .cleanup s
  else if e.saveFails then .failure .save s
  else .drawn p (save e.library e.hash a)

def redraw (e : Environment) (s : Saved) (a : Args) : Result :=
  let f := readFields a
  let expired := invalidate s
  if !e.library && e.mungeFails then .failure .munge s
  else if e.deleteFails then .failure .deleteLines expired
  else if f.count.int? = some 0 then finish e expired a ⟨none, emptyDrawing, [], [], []⟩
  else match prepare e.direct f with
    | .error reason => .failure reason expired
    | .ok c =>
      if e.childFails then .failure .child expired
      else if e.wiringFails then .failure .wiring expired
      else finish e expired a (makePlan e f c)

def initializeGraph (e : Environment) (s : Saved) (old : Drawing) (a : Args) : Result :=
  if e.mask != "fir_col" then .failure .maskMismatch s
  else if let some err := validate (readFields a) then .failure err s
  else if let some err := inspectArgs e.inspectEdits (stateArgs a).2 then .failure err s
  else if hit s e.hash a then .cached old s
  else redraw e s a

theorem mask_mismatch_priority (e : Environment) (s : Saved) (old : Drawing) (a : Args)
    (h : e.mask ≠ "fir_col") : initializeGraph e s old a = .failure .maskMismatch s := by
  simp [initializeGraph, h]

theorem initialization_order (e : Environment) (s : Saved) (old : Drawing) (a : Args) :
    initializeGraph e s old a =
      if e.mask ≠ "fir_col" then .failure .maskMismatch s
      else match validate (readFields a) with
        | some err => .failure err s
        | none => match inspectArgs e.inspectEdits (stateArgs a).2 with
          | some err => .failure err s
          | none => if hit s e.hash a then .cached old s else redraw e s a := by
  by_cases h : e.mask = "fir_col"
  · cases hv : validate (readFields a) <;> cases hi : inspectArgs e.inspectEdits (stateArgs a).2 <;>
      simp [initializeGraph,h,hv,hi]
  · exact (mask_mismatch_priority e s old a h).trans (ite_eq_left h).symm

theorem active_width_required (e : Environment) (s : Saved) (old : Drawing) (a : Args)
    (hm : e.mask = "fir_col") (n : Int) (hc : (readFields a).count.int? = some n)
    (hn : 0 < n) (hw : (readFields a).width.int?.getD 0 ≤ 0) :
    initializeGraph e s old a = .failure .width s := by
  simp [initializeGraph, hm, validate, hc, hw, show ¬ n < 0 by omega, show n ≠ 0 by omega]

theorem cache_preserves_old (e : Environment) (s : Saved) (old : Drawing) (a : Args)
    (hm : e.mask = "fir_col") (hv : validate (readFields a) = none)
    (hi : inspectArgs e.inspectEdits (stateArgs a).2 = none) (hh : hit s e.hash a = true) :
    initializeGraph e s old a = .cached old s := by simp [initializeGraph, hm, hv, hi, hh]

theorem redraw_order (e : Environment) (s : Saved) (a : Args) :
    redraw e s a =
      if e.library = false ∧ e.mungeFails = true then .failure .munge s
      else if e.deleteFails then .failure .deleteLines (invalidate s)
      else if (readFields a).count.int? = some 0 then
        finish e (invalidate s) a ⟨none, ⟨[],[]⟩, [], [], []⟩
      else match prepare e.direct (readFields a) with
        | .error err => .failure err (invalidate s)
        | .ok c =>
          if e.childFails then .failure .child (invalidate s)
          else if e.wiringFails then .failure .wiring (invalidate s)
          else finish e (invalidate s) a (makePlan e (readFields a) c) := by
  simp only [redraw, Bool.and_eq_true, Bool.not_eq_true', emptyDrawing]

theorem finish_order (e : Environment) (s : Saved) (a : Args) (p : Plan) :
    finish e s a p =
      if e.cleanupFails then .failure .cleanup s
      else if e.saveFails then .failure .save s
      else .drawn p (save e.library e.hash a) := rfl

theorem empty_initialization (e : Environment) (s : Saved) (old : Drawing) (a : Args)
    (hm : e.mask = "fir_col") (hz : (readFields a).count.int? = some 0)
    (hi : inspectArgs e.inspectEdits (stateArgs a).2 = none) (hh : hit s e.hash a = false)
    (hu : e.mungeFails = false) (hd : e.deleteFails = false)
    (hc : e.cleanupFails = false) (hs : e.saveFails = false) :
    initializeGraph e s old a = .drawn ⟨none, ⟨[],[]⟩, [], [], []⟩ (save e.library e.hash a) ∧
    keyText a = "" := by
  simp [initializeGraph, validate, hm, hz, hi, hh, redraw, hu, hd, finish, hc, hs,
    keyText, coefficientText, emptyDrawing]

theorem active_initialization (e : Environment) (s : Saved) (old : Drawing) (a : Args) (c : Config)
    (hm : e.mask = "fir_col") (hv : validate (readFields a) = none)
    (hi : inspectArgs e.inspectEdits (stateArgs a).2 = none) (hh : hit s e.hash a = false)
    (hn : (readFields a).count.int? ≠ some 0) (hp : prepare e.direct (readFields a) = .ok c)
    (hu : e.mungeFails = false) (hd : e.deleteFails = false) (hb : e.childFails = false)
    (hw : e.wiringFails = false) (hc : e.cleanupFails = false) (hs : e.saveFails = false) :
    initializeGraph e s old a =
      .drawn (makePlan e (readFields a) c) (save e.library e.hash a) := by
  simp [initializeGraph, hm, hv, hi, hh, redraw, hu, hd, hn, hp, hb, hw, finish, hc, hs]

theorem stale_tree_policy (old : Side → Option (List String)) (n : Nat) :
    staleTrees old n =
      if 2 ≤ n then [.real, .imag].filter fun s =>
        decide (∃ names, old s = some names ∧ "csp_latency" ∉ names)
      else [] := by
  have eq (s : Side) : ((old s).any fun names => !names.contains "csp_latency") =
      decide (∃ names, old s = some names ∧ "csp_latency" ∉ names) := by
    cases h : old s <;> simp
  simp only [staleTrees, eq]
  rfl

theorem plan_exact (e : Environment) (f : Fields) (c : Config) :
    makePlan e f c =
      ⟨some c, drawing c, f.coeff.edits.map (tapArguments c), staleTrees e.existingTrees c.nInputs,
        if 1 < c.nInputs then [treeArguments c, treeArguments c] else []⟩ := rfl

end Casper.FirCol

namespace Casper.FirCol

theorem atom_and_shape (k : String) (z : Int) (s : String) (r c : Nat) (xs : List Atom) :
    number z = .numeric "double" 1 1 [.integer z] ∧
    Atom.edit k (.integer z) = .integral k z ∧ Atom.edit k (.decimal s) = .decimal k s ∧
    (Value.numeric k r c xs).edits = xs.map (Atom.edit k) ∧
    (Value.numeric k r c xs).empty = xs.isEmpty ∧ (Value.chars s).empty = s.isEmpty ∧
    (Value.stringScalar s).empty = false ∧
    (Value.other k [r,c] s).empty = decide (r = 0 ∨ c = 0) ∧
    isWide (.decimal k s) = false := by
  simp [Value.empty, eq_comm (a := 0) (b := r), eq_comm (a := 0) (b := c)]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem validated_vector (f : Fields) (hv : validate f = none)
    (hn : f.count.int? ≠ some 0) :
    ∃ n w, f.count.int? = some n ∧ 0 < n ∧ f.width.int? = some w ∧ 0 < w ∧
      vectorOK n f.coeff = true ∧ (f.coeff.edits.length : Int) = n ∧
      (∀ x ∈ f.coeff.edits, isWide x = true → w ≤ 4096 ∧ f.point.int? ≠ none) := by
  rw [validation_priority] at hv
  cases hc : f.count.int? with
  | none => simp [hc] at hv
  | some n =>
    have hz : n ≠ 0 := by simpa [hc] using hn
    simp only [hc,hz,ite_false] at hv
    split at hv
    · contradiction
    split at hv
    · contradiction
    split at hv
    · contradiction
    rename_i hp hw hs
    have hvect : vectorOK n f.coeff = true := by simpa using hs
    obtain ⟨k,r,c,xs,hx,_,_,_,hl⟩ := (vector_classification n _).mp hvect
    have he : (f.coeff.edits.length : Int) = n := by simp [hx, Value.edits, hl]
    cases h : f.width.int? with
    | none => simp [h] at hw
    | some w =>
      simp only [h, Option.getD_some] at hw hv
      refine ⟨n,w,rfl,by omega,rfl,by omega,hvect,he,?_⟩
      intro x hm hwide
      rw [ite_eq_left ⟨x,hm,hwide⟩] at hv
      split_ifs at hv
      exact ⟨by omega, by assumption⟩

theorem prepared_active (d : DirectCode) (f : Fields) (c : Config) (hv : validate f = none)
    (hn : f.count.int? ≠ some 0) (hp : prepare d f = .ok c) :
    f.count.int? = some (c.nInputs : Int) ∧ f.width.int? = some (c.coeffWidth : Int) ∧
    0 < c.nInputs ∧ 0 < c.coeffWidth ∧ c.nInputs = f.coeff.edits.length ∧
    (1 < c.nInputs → c.nInputs ≤ 2^53 ∧ c.addLatency ≤ 2^53) := by
  obtain ⟨n,w,hc,hnp,hw,hwp,_,he,_⟩ := validated_vector f hv hn
  unfold prepare at hp
  simp only [hc,hw,Option.getD_some] at hp
  split at hp
  · split_ifs at hp
    apply Except.ok.inj at hp
    rw [← hp]
    simp only [assemble, Config.nInputs, List.length_map, hc, hw, Option.some.injEq]
    simp only [true_and]
    omega
  · contradiction

end Casper.FirCol
