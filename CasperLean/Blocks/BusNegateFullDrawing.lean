import CasperLean.Blocks.BusNegateFullArithmetic
import CasperLean.Core.BusAlgebra

/-! A typed represented drawing for the complete bus-negate family.
`busExecWithWidth inputWidth` interprets source-shaped scalar instruction paths
and Slices taken relative to the MSB of the actual inherited `inputWidth`-bit
input (`bus_expand_init.m`: `Upper Bit Location + Width`, `MSB of Input`,
`bit1 = -acc_bits`). `busExec` is its equal-width specialization
`inputWidth = c.width`; it makes no claim about wider inherited inputs. `busSpec` independently extracts suffix-indexed fields, applies the
integer/sign-field specification, and packs the results. Clock registers are
handled by `BusNegateFullHistory`; every Negate and the optional misc Delay carry
the identical configured latency. Arithmetic error indices are model diagnostics,
not source output ports and not a claim about vendor diagnostic scheduling.
-/
namespace Casper.BusNegateFull

def Circuit.widths (c : Circuit) : List Nat := c.lanes.map (·.width)
def Circuit.width (c : Circuit) : Nat := c.widths.sum

inductive Precision where
  | userDefined | full
  deriving DecidableEq, Repr

inductive Metadata where
  | signedFixed (bp : Int)
  | floating (fractionWidth : Int)
  | unsignedBits
  deriving DecidableEq, Repr

structure Word where
  bits : Nat
  width : Nat
  metadata : Metadata
  deriving DecidableEq, Repr

inductive Operation where
  | reinterpretFloat (fractionWidth : Int)
  | negate (precision : Precision) (lane : Lane) (latency : Nat)
  | reinterpretUnsigned
  deriving DecidableEq, Repr

structure NamedOperation where
  name : String
  operation : Operation
  deriving DecidableEq, Repr

def scalarExec (op : Operation) (x : Word) : Except ArithmeticError Word :=
  match op with
  | .reinterpretFloat f => .ok {x with metadata := .floating f}
  | .reinterpretUnsigned => .ok {x with metadata := .unsignedBits}
  | .negate .userDefined l _ =>
    (laneExec .fixed l x.bits).map fun y => ⟨y, l.width, .signedFixed l.bp⟩
  | .negate .full l _ =>
    (laneExec .floating l x.bits).map fun y => ⟨y, l.width, x.metadata⟩

def runOperations : List NamedOperation → Word → Except ArithmeticError Word
  | [], x => .ok x
  | op :: rest, x => match scalarExec op.operation x with
    | .error e => .error e
    | .ok y => runOperations rest y

def laneOperations (mode : Mode) (fracWidth : Int) (latency index : Nat)
    (l : Lane) : List NamedOperation :=
  match mode with
  | .fixed => [⟨s!"neg{index + 1}", .negate .userDefined l latency⟩]
  | .floating =>
    [⟨s!"reintp_in{index + 1}", .reinterpretFloat fracWidth⟩,
     ⟨s!"neg{index + 1}", .negate .full l latency⟩,
     ⟨s!"reintp_out{index + 1}", .reinterpretUnsigned⟩]

def laneOutputMetadata (mode : Mode) (l : Lane) : Metadata :=
  match mode with
  | .fixed => .signedFixed l.bp
  | .floating => .unsignedBits

theorem laneOperations_exec (mode : Mode) (fracWidth : Int) (latency index : Nat)
    (l : Lane) (bits : Nat) :
    runOperations (laneOperations mode fracWidth latency index l)
      ⟨bits, l.width, .signedFixed l.bp⟩ =
    (laneExec mode l bits).map fun y => ⟨y, l.width, laneOutputMetadata mode l⟩ := by
  cases mode with
  | fixed =>
    cases h : laneExec .fixed l bits <;>
      simp [laneOperations, runOperations, scalarExec, h, Except.map, laneOutputMetadata]
  | floating =>
    simp [laneOperations, runOperations, scalarExec, laneExec, Except.map, laneOutputMetadata]

theorem laneOperations_metadata (mode : Mode) (fracWidth : Int) (latency index : Nat)
    (l : Lane) (bits : Nat) (out : Word)
    (h : runOperations (laneOperations mode fracWidth latency index l)
      ⟨bits, l.width, .signedFixed l.bp⟩ = .ok out) :
    out.width = l.width ∧ out.metadata = laneOutputMetadata mode l := by
  rw [laneOperations_exec] at h
  cases he : laneExec mode l bits with
  | error e => simp [he, Except.map] at h
  | ok y =>
    simp only [he, Except.map, Except.ok.injEq] at h
    cases h
    exact ⟨rfl, rfl⟩

theorem laneOperations_latency (mode : Mode) (fracWidth : Int) (latency index : Nat)
    (l : Lane) :
    (laneOperations mode fracWidth latency index l).filterMap (fun op =>
      match op.operation with
      | .negate _ _ d => some d
      | _ => none) = [latency] := by
  cases mode <;> rfl

structure LanePath where
  index : Nat
  lane : Lane
  inputWidth : Nat
  offset : Nat
  operations : List NamedOperation
  deriving DecidableEq, Repr

def compilePaths (mode : Mode) (fracWidth : Int) (latency total : Nat) :
    Nat → Nat → List Lane → List LanePath
  | _, _, [] => []
  | offset, index, l :: rest =>
    ⟨index, l, total, offset, laneOperations mode fracWidth latency index l⟩ ::
      compilePaths mode fracWidth latency total (offset + l.width) (index + 1) rest

structure Drawing where
  inputPorts : List (String × Nat)
  outputPorts : List (String × Nat)
  splitterName : String
  splitterWidths : List Nat
  splitterBinaryPoints : List Int
  splitterArithmetic : List Int
  paths : List LanePath
  joinName : String
  joinInputCount : Nat
  miscDelay : Option Nat
  deriving DecidableEq, Repr

def compile (c : Circuit) : Drawing :=
  { inputPorts := [("din", 1)] ++ if c.misc then [("misci", 2)] else []
    outputPorts := [("dout", 1)] ++ if c.misc then [("misco", 2)] else []
    splitterName := "debus"
    splitterWidths := c.widths
    splitterBinaryPoints := c.lanes.map (·.bp)
    splitterArithmetic := List.replicate c.lanes.length 1
    paths := compilePaths c.mode c.fracWidth c.latency c.width 0 0 c.lanes
    joinName := "bussify"
    joinInputCount := c.lanes.length
    miscDelay := if c.misc then some c.latency else none }

/-- Drawing for an inherited `din` of explicit width `inputWidth`. Every Slice is
taken from the MSB of that actual input, so the lanes read its top `c.width` bits.
The intended domain is `c.width ≤ inputWidth`. -/
def compileWithWidth (inputWidth : Nat) (c : Circuit) : Drawing :=
  { compile c with
    paths := compilePaths c.mode c.fracWidth c.latency inputWidth 0 0 c.lanes }

/-- `compile` is exactly the equal-width specialization `inputWidth = c.width`. -/
theorem compile_eq_compileWithWidth (c : Circuit) :
    compile c = compileWithWidth c.width c := rfl

def pathExec (p : LanePath) (bits : Nat) : Except ArithmeticError Word :=
  runOperations p.operations
    ⟨Casper.sliceMSB p.inputWidth p.offset p.lane.width bits,
      p.lane.width, .signedFixed p.lane.bp⟩

def pathsExec : List LanePath → Nat → Except Nat (List (Nat × Nat))
  | [], _ => .ok []
  | p :: rest, bits => match pathExec p bits with
    | .error _ => .error p.index
    | .ok y => match pathsExec rest bits with
      | .error i => .error i
      | .ok ys => .ok ((y.bits, y.width) :: ys)

/-- Combinational drawing interpreter for an inherited input of width `inputWidth`. -/
def busExecWithWidth (inputWidth : Nat) (c : Circuit) (bits : Nat) : Except Nat Nat :=
  (pathsExec (compileWithWidth inputWidth c).paths bits).map Casper.concat

/-- Equal-width drawing interpreter: the inherited input is exactly `c.width` bits. -/
def busExec (c : Circuit) (bits : Nat) : Except Nat Nat :=
  (pathsExec (compile c).paths bits).map Casper.concat

theorem busExec_eq_busExecWithWidth (c : Circuit) (bits : Nat) :
    busExec c bits = busExecWithWidth c.width c bits := rfl

/-- Specification of a sequence of MSB-first fields, independent of instruction paths. -/
def fieldsSpec (mode : Mode) (bits : Nat) : Nat → List Lane → Except Nat (List (Nat × Nat))
  | _, [] => .ok []
  | index, l :: rest =>
    let x := bits / 2 ^ (rest.map (·.width)).sum % 2 ^ l.width
    match laneSpec mode l x with
    | .error _ => .error index
    | .ok y => match fieldsSpec mode bits (index + 1) rest with
      | .error i => .error i
      | .ok ys => .ok ((y, l.width) :: ys)

def busSpec (c : Circuit) (bits : Nat) : Except Nat Nat :=
  (fieldsSpec c.mode bits 0 c.lanes).map Casper.concat

private theorem paths_correct (mode : Mode) (fracWidth : Int)
    (latency total offset index bits : Nat) (lanes : List Lane)
    (hwidth : total = offset + (lanes.map (·.width)).sum)
    (hv : ∀ l ∈ lanes, 0 < l.width) :
    pathsExec (compilePaths mode fracWidth latency total offset index lanes) bits =
      fieldsSpec mode bits index lanes := by
  induction lanes generalizing offset index with
  | nil => rfl
  | cons l rest ih =>
    have hl : 0 < l.width := hv l (by simp)
    have hr : ∀ q ∈ rest, 0 < q.width := fun q hq => hv q (by simp [hq])
    have he : total - offset - l.width = (rest.map (·.width)).sum := by
      simp only [List.map_cons, List.sum_cons] at hwidth
      omega
    have ht : total = (offset + l.width) + (rest.map (·.width)).sum := by
      simp only [List.map_cons, List.sum_cons] at hwidth
      omega
    simp only [compilePaths, pathsExec, pathExec, laneOperations_exec,
      Casper.sliceMSB, he, lane_correct mode l _ hl, fieldsSpec]
    rw [ih (offset + l.width) (index + 1) ht hr]
    cases laneSpec mode l (bits / 2 ^ (rest.map (·.width)).sum % 2 ^ l.width) <;>
      simp [Except.map]

/-- Complete correspondence of the represented drawing to its public bus contract. -/
theorem bus_correct (c : Circuit) (hc : c.Valid) (bits : Nat) :
    busExec c bits = busSpec c bits := by
  unfold busExec busSpec
  congr 1
  apply paths_correct
  · simp [Circuit.width, Circuit.widths]
  · intro l hl
    exact (hc.2 l hl).1

private theorem paths_correct_shift (mode : Mode) (fracWidth : Int)
    (latency total offset index bits k : Nat) (lanes : List Lane)
    (hwidth : total = k + offset + (lanes.map (·.width)).sum)
    (hv : ∀ l ∈ lanes, 0 < l.width) :
    pathsExec (compilePaths mode fracWidth latency total offset index lanes) bits =
      fieldsSpec mode (bits / 2 ^ k) index lanes := by
  induction lanes generalizing offset index with
  | nil => rfl
  | cons l rest ih =>
    have hl : 0 < l.width := hv l (by simp)
    have hr : ∀ q ∈ rest, 0 < q.width := fun q hq => hv q (by simp [hq])
    have he : total - offset - l.width = k + (rest.map (·.width)).sum := by
      simp only [List.map_cons, List.sum_cons] at hwidth
      omega
    have ht : total = k + (offset + l.width) + (rest.map (·.width)).sum := by
      simp only [List.map_cons, List.sum_cons] at hwidth
      omega
    simp only [compilePaths, pathsExec, pathExec, laneOperations_exec,
      Casper.sliceMSB, he, pow_add, ← Nat.div_div_eq_div_mul,
      lane_correct mode l _ hl, fieldsSpec]
    rw [ih (offset + l.width) (index + 1) ht hr]
    cases laneSpec mode l (bits / 2 ^ k / 2 ^ (rest.map (·.width)).sum % 2 ^ l.width) <;>
      simp [Except.map]

/-- General inherited-width correspondence. For every valid circuit and every
inherited input width `inputWidth ≥ c.width`, the drawing slices the top
`c.width` bits of the actual input (MSB-relative, as upstream) and then obeys the
public bus contract on that field. -/
theorem bus_correct_with_width (inputWidth : Nat) (c : Circuit) (hc : c.Valid)
    (hw : c.width ≤ inputWidth) (bits : Nat) :
    busExecWithWidth inputWidth c bits = busSpec c (bits / 2 ^ (inputWidth - c.width)) := by
  unfold busExecWithWidth busSpec compileWithWidth
  congr 1
  apply paths_correct_shift
  · simp only [Circuit.width, Circuit.widths] at hw ⊢
    omega
  · intro l hl
    exact (hc.2 l hl).1

/-- Explicit equal-width specialization: only when `inputWidth = c.width` is the
input word itself the packed bus operand. -/
theorem bus_correct_equal_width (c : Circuit) (hc : c.Valid) (bits : Nat) :
    busExecWithWidth c.width c bits = busSpec c bits := by
  simpa using bus_correct_with_width c.width c hc (le_refl _) bits

/-- One fixed Wrap lane of 4 bits (binary point 0). -/
def wideInputWitnessCircuit : Circuit := ⟨[⟨4, 0, .wrap⟩], .fixed, 0, 0, false⟩

/-- Concrete inherited-width witness: an 8-bit input `0x10` into one 4-bit Wrap lane.
The MSB-of-Input Slice selects `0001`, whose negation is `1111` (15). -/
theorem wide_input_msb_witness :
    busExecWithWidth 8 wideInputWitnessCircuit 0x10 = .ok 15 := by decide

/-- Contrast: the equal-width interpreter treats the word as a 4-bit input and
therefore reads the low field `0000`; it is not a model of the 8-bit case. -/
theorem wide_input_equal_width_contrast :
    busExec wideInputWitnessCircuit 0x10 = .ok 0 := by decide

private theorem fieldsSpec_result (mode : Mode) (bits index : Nat)
    (lanes : List Lane) (ys : List (Nat × Nat))
    (hv : ∀ l ∈ lanes, 0 < l.width)
    (h : fieldsSpec mode bits index lanes = .ok ys) :
    ys.map Prod.snd = lanes.map (·.width) ∧ Casper.Fits ys := by
  induction lanes generalizing index ys with
  | nil =>
    simp only [fieldsSpec, Except.ok.injEq] at h
    subst ys
    simp [Casper.Fits]
  | cons l rest ih =>
    have hl := hv l (by simp)
    have hr : ∀ q ∈ rest, 0 < q.width := fun q hq => hv q (by simp [hq])
    cases he : laneSpec mode l (bits / 2 ^ (rest.map (·.width)).sum % 2 ^ l.width) with
    | error e => simp [fieldsSpec, he] at h
    | ok y =>
      cases ht : fieldsSpec mode bits (index + 1) rest with
      | error i => simp [fieldsSpec, he, ht] at h
      | ok tail =>
        simp only [fieldsSpec, he, ht, Except.ok.injEq] at h
        subst ys
        obtain ⟨htw, htf⟩ := ih (index + 1) tail hr ht
        have hy : y < 2 ^ l.width :=
          lane_width mode l _ y ((lane_correct mode l _ hl).trans he)
        constructor
        · simp [htw]
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hy
          · exact htf p hp

/-- A successful packed output has exactly the declared total word capacity. -/
theorem bus_width (c : Circuit) (hc : c.Valid) (bits out : Nat)
    (h : busExec c bits = .ok out) : out < 2 ^ c.width := by
  rw [bus_correct c hc bits] at h
  cases hs : fieldsSpec c.mode bits 0 c.lanes with
  | error i => simp [busSpec, hs, Except.map] at h
  | ok ys =>
    have hv : ∀ l ∈ c.lanes, 0 < l.width := fun l hl => (hc.2 l hl).1
    obtain ⟨hw, hf⟩ := fieldsSpec_result c.mode bits 0 c.lanes ys hv hs
    simp only [busSpec, hs, Except.map, Except.ok.injEq] at h
    rw [← h]
    simpa [Circuit.width, Circuit.widths, hw] using Casper.concat_lt ys hf

theorem compile_interface (c : Circuit) :
    (compile c).inputPorts = [("din", 1)] ++ (if c.misc then [("misci", 2)] else []) ∧
    (compile c).outputPorts = [("dout", 1)] ++ (if c.misc then [("misco", 2)] else []) ∧
    (compile c).miscDelay = (if c.misc then some c.latency else none) := by
  exact ⟨rfl, rfl, rfl⟩

theorem compile_children (c : Circuit) :
    (compile c).splitterName = "debus" ∧
    (compile c).splitterWidths = c.widths ∧
    (compile c).splitterBinaryPoints = c.lanes.map (·.bp) ∧
    (compile c).splitterArithmetic = List.replicate c.lanes.length 1 ∧
    (compile c).joinName = "bussify" ∧
    (compile c).joinInputCount = c.lanes.length := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem laneOperations_fixed (fracWidth : Int) (latency index : Nat) (l : Lane) :
    laneOperations .fixed fracWidth latency index l =
      [⟨s!"neg{index + 1}", .negate .userDefined l latency⟩] := rfl

theorem laneOperations_floating (fracWidth : Int) (latency index : Nat) (l : Lane) :
    laneOperations .floating fracWidth latency index l =
      [⟨s!"reintp_in{index + 1}", .reinterpretFloat fracWidth⟩,
       ⟨s!"neg{index + 1}", .negate .full l latency⟩,
       ⟨s!"reintp_out{index + 1}", .reinterpretUnsigned⟩] := rfl

theorem compilePaths_count (mode : Mode) (fracWidth : Int)
    (latency total offset index : Nat) (lanes : List Lane) :
    (compilePaths mode fracWidth latency total offset index lanes).length = lanes.length := by
  induction lanes generalizing offset index with
  | nil => rfl
  | cons l rest ih => simp [compilePaths, ih]

theorem compile_lane_count (c : Circuit) : (compile c).paths.length = c.lanes.length :=
  compilePaths_count _ _ _ _ _ _ _

/-- Every path has the source's lane index, MSB offset, and common register latency. -/
theorem compilePaths_position (mode : Mode) (fracWidth : Int)
    (latency total offset index : Nat) (lanes : List Lane) (j : Nat) (hj : j < lanes.length) :
    (compilePaths mode fracWidth latency total offset index lanes)[j]? =
      some ⟨index + j, lanes[j]'hj, total,
        offset + ((lanes.take j).map (·.width)).sum,
        laneOperations mode fracWidth latency (index + j) (lanes[j]'hj)⟩ := by
  induction lanes generalizing offset index j with
  | nil => simp at hj
  | cons l rest ih =>
    cases j with
    | zero => simp [compilePaths]
    | succ j =>
      have hj' : j < rest.length := by simpa using hj
      simpa [compilePaths, List.take_succ_cons, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using ih (offset + l.width) (index + 1) j hj'

/-- The source's MSB-relative Slice parameters select exactly the public lane index. -/
theorem compile_input_field (c : Circuit) (bits i : Nat) (hi : i < c.lanes.length) :
    Casper.sliceMSB c.width ((c.lanes.take i).map (·.width)).sum
      (c.lanes[i]'hi).width bits = Casper.field c.widths bits i := by
  have hg : c.widths.getD i 0 = (c.lanes[i]'hi).width := by
    simp [Circuit.widths, List.getElem?_eq_getElem hi]
  rw [← hg]
  simpa [Circuit.width, Circuit.widths, List.map_take] using
    Casper.sliceMSB_eq_field c.widths bits i

/-- Packing is MSB-first and cannot hide field duplication, loss, or reordering. -/
theorem bus_fields (c : Circuit) (hc : c.Valid) (bits : Nat)
    (ys : List (Nat × Nat)) (hs : fieldsSpec c.mode bits 0 c.lanes = .ok ys)
    (i : Nat) (hi : i < ys.length) :
    Casper.field c.widths (Casper.concat ys) i = (ys[i]'hi).1 := by
  obtain ⟨hw, hf⟩ := fieldsSpec_result c.mode bits 0 c.lanes ys
    (fun l hl => (hc.2 l hl).1) hs
  rw [← show ys.map Prod.snd = c.widths from hw]
  exact Casper.field_concat ys hf i hi

private theorem fields_zero_productive (mode : Mode) (index : Nat) (lanes : List Lane)
    (hv : ∀ l ∈ lanes, 0 < l.width) :
    ∃ ys, fieldsSpec mode 0 index lanes = .ok ys := by
  induction lanes generalizing index with
  | nil => exact ⟨[], rfl⟩
  | cons l rest ih =>
    obtain ⟨ys, hy⟩ := ih (index + 1) (fun q hq => hv q (by simp [hq]))
    have hl := hv l (by simp)
    cases mode with
    | fixed =>
      have he : laneSpec .fixed l 0 = .ok 0 :=
        (lane_correct .fixed l 0 hl).symm.trans (fixed_zero l hl)
      exact ⟨(0, l.width) :: ys, by simp [fieldsSpec, he, hy]⟩
    | floating =>
      have he : laneSpec .floating l 0 = .ok (2 ^ (l.width - 1)) :=
        (lane_correct .floating l 0 hl).symm.trans (floating_zero l hl)
      exact ⟨(2 ^ (l.width - 1), l.width) :: ys, by simp [fieldsSpec, he, hy]⟩

/-- Every legal parameter family has a successful input without an output-side premise. -/
theorem bus_zero_productive (c : Circuit) (hc : c.Valid) :
    ∃ out, busExec c 0 = .ok out := by
  obtain ⟨ys, hy⟩ := fields_zero_productive c.mode 0 c.lanes
    (fun l hl => (hc.2 l hl).1)
  refine ⟨Casper.concat ys, ?_⟩
  rw [bus_correct c hc 0]
  simp [busSpec, hy, Except.map]


/- Net inventories use local names in each subsystem. Numeric parameters
are evaluated mask values. Wire endpoints are one-based signal ports. -/
inductive Setting where
  | literal (s : String)
  | integer (z : Int)
  | vector (xs : List Int)

abbrev Node := String × String × List (String × Setting)
abbrev Wire := String × Nat × String × Nat

structure Net where
  nodes : List Node
  wires : List Wire

def Net.append (a b : Net) : Net := ⟨a.nodes ++ b.nodes, a.wires ++ b.wires⟩

theorem net_append (a b : Net) :
    (a.append b).nodes = a.nodes ++ b.nodes ∧ (a.append b).wires = a.wires ++ b.wires :=
  ⟨rfl,rfl⟩

def portNode (name : String) (input : Bool) (port : Nat) : Node :=
  (name, if input then "built-in/inport" else "built-in/outport", [("Port",.integer port)])

def reinterpretNode (name kind : String) (bp : Int) : Node :=
  (name, "xbsIndex_r4/Reinterpret",
   [("force_arith_type",.literal "on"), ("arith_type",.literal kind),
    ("force_bin_pt",.literal "on"), ("bin_pt",.integer bp)])

def policyName : Overflow → String
  | .wrap => "Wrap"
  | .saturate => "Saturate"
  | .flagError => "Flag as error"

def operationNode (op : NamedOperation) : Node :=
  match op.operation with
  | .reinterpretFloat f => reinterpretNode op.name "Floating-point" f
  | .reinterpretUnsigned => reinterpretNode op.name "Unsigned" 0
  | .negate prec l d =>
    (op.name, "xbsIndex_r4/Negate",
     [("precision",.literal (if prec = .full then "Full" else "User Defined")),
      ("n_bits",.integer l.width), ("bin_pt",.integer l.bp), ("arith_type",.literal "Signed"),
      ("overflow",.literal (policyName l.overflow)), ("quantization",.literal "Truncate"),
      ("latency",.integer d)])

theorem port_exact (s : String) (n : Nat) :
    portNode s true n = (s,"built-in/inport",[("Port",.integer n)]) ∧
    portNode s false n = (s,"built-in/outport",[("Port",.integer n)]) := ⟨rfl,rfl⟩

theorem cast_exact (n a : String) (b : Int) :
    reinterpretNode n a b = (n,"xbsIndex_r4/Reinterpret",
      [("force_arith_type",.literal "on"),("arith_type",.literal a),
       ("force_bin_pt",.literal "on"),("bin_pt",.integer b)]) ∧
    operationNode ⟨n,.reinterpretUnsigned⟩ = reinterpretNode n "Unsigned" 0 ∧
    operationNode ⟨n,.reinterpretFloat b⟩ = reinterpretNode n "Floating-point" b := ⟨rfl,rfl,rfl⟩

theorem negate_exact (name : String) (prec : Precision) (l : Lane) (d : Nat) :
    operationNode ⟨name,.negate prec l d⟩ = (name,"xbsIndex_r4/Negate",
      [("precision",.literal (match prec with | .userDefined => "User Defined" | .full => "Full")),
       ("n_bits",.integer l.width),("bin_pt",.integer l.bp),("arith_type",.literal "Signed"),
       ("overflow",.literal (match l.overflow with
          | .wrap => "Wrap" | .saturate => "Saturate" | .flagError => "Flag as error")),
       ("quantization",.literal "Truncate"),("latency",.integer d)]) := by
  cases l with | mk _ _ o => cases prec <;> cases o <;> rfl

def laneWires (dest : Nat) (fromName : String) (port : Nat) : List NamedOperation → List Wire
  | [] => [(fromName,port,"bussify",dest)]
  | op :: ops => (fromName,port,op.name,1) :: laneWires dest op.name 1 ops

theorem lane_wires_exact (n i : Nat) (s : String) (op : NamedOperation) (ops : List NamedOperation) :
    laneWires n s i [] = [(s,i,"bussify",n)] ∧
    laneWires n s i (op::ops) = (s,i,op.name,1) :: laneWires n op.name 1 ops := ⟨rfl,rfl⟩

def chain (p : LanePath) : Net :=
  ⟨p.operations.map operationNode, laneWires (p.index+1) "debus" (p.index+1) p.operations⟩

theorem chain_exact (p : LanePath) :
    chain p = ⟨p.operations.map operationNode,
      laneWires (p.index+1) "debus" (p.index+1) p.operations⟩ := rfl

theorem chain_routes (i w off d : Nat) (f : Int) (l : Lane) :
    let n := i + 1
    let neg := s!"neg{n}"
    let a := s!"reintp_in{n}"
    let b := s!"reintp_out{n}"
    (chain ⟨i,l,w,off,laneOperations .fixed f d i l⟩).wires =
      [("debus",n,neg,1),(neg,1,"bussify",n)] ∧
    (chain ⟨i,l,w,off,laneOperations .floating f d i l⟩).wires =
      [("debus",n,a,1),(a,1,neg,1),(neg,1,b,1),(b,1,"bussify",n)] := ⟨rfl,rfl⟩

def outputName (total k : Nat) : String :=
  (if k = total then "msb_" else "") ++ (if k = 1 then "lsb_" else "") ++ s!"out{k}"

def splitLane (total : Nat) (p : LanePath) : Net :=
  let k := total - p.index
  let a := s!"slice{k}"
  let b := s!"reinterpret{k}"
  let out := outputName total k
  ⟨[(a,"xbsIndex_r4/Slice",
     [("boolean_output",.literal "off"),("nbits",.integer p.lane.width),
      ("bit1",.integer (-(p.offset : Int))),("mode",.literal "Upper Bit Location + Width"),
      ("base1",.literal "MSB of Input")]),
    reinterpretNode b "Signed  (2's comp)" p.lane.bp, portNode out false (p.index+1)],
   [("bus_in",1,a,1),(a,1,b,1),(b,1,out,1)]⟩

def joinLane (total : Nat) (p : LanePath) : Net :=
  let i := p.index + 1
  let a := s!"in{i}"
  let b := s!"reinterpret{i}"
  ⟨[portNode a true i, reinterpretNode b "Unsigned" 0],
    [(a,1,b,1),if total > 1 then (b,1,"concatenate",i) else (b,1,"bus_out",1)]⟩

theorem split_lane_exact (n : Nat) (p : LanePath) :
    let k := n - p.index
    let slice := s!"slice{k}"
    let cast := s!"reinterpret{k}"
    let out := (if k = n then "msb_" else "") ++ (if k = 1 then "lsb_" else "") ++ s!"out{k}"
    splitLane n p =
      ⟨[(slice,"xbsIndex_r4/Slice",
         [("boolean_output",.literal "off"),("nbits",.integer p.lane.width),
          ("bit1",.integer (-(p.offset : Int))),("mode",.literal "Upper Bit Location + Width"),
          ("base1",.literal "MSB of Input")]),
        reinterpretNode cast "Signed  (2's comp)" p.lane.bp, portNode out false (p.index+1)],
       [("bus_in",1,slice,1),(slice,1,cast,1),(cast,1,out,1)]⟩ := rfl

theorem join_lane_exact (n : Nat) (p : LanePath) :
    let i := p.index + 1
    let a := s!"in{i}"
    let b := s!"reinterpret{i}"
    joinLane n p = ⟨[portNode a true i, reinterpretNode b "Unsigned" 0],
      [(a,1,b,1),if n > 1 then (b,1,"concatenate",i) else (b,1,"bus_out",1)]⟩ := rfl

def inventory (f : LanePath → Net) : List LanePath → Net
  | [] => ⟨[],[]⟩
  | p::ps => (f p).append (inventory f ps)

theorem inventory_exact (f : LanePath → Net) (p : LanePath) (ps : List LanePath) :
    inventory f [] = ⟨[],[]⟩ ∧
    inventory f (p::ps) = ⟨(f p).nodes ++ (inventory f ps).nodes,
      (f p).wires ++ (inventory f ps).wires⟩ := ⟨rfl,rfl⟩

theorem all_inventory (f : LanePath → Net) (ps : List LanePath) :
    inventory f ps = ⟨ps.flatMap (fun p => (f p).nodes), ps.flatMap (fun p => (f p).wires)⟩ := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [inventory,ih,Net.append]

def splitter (d : Drawing) : Node :=
  (d.splitterName,"casper_library_flow_control/bus_expand",
    [("mode",.literal "divisions of arbitrary size"),
     ("outputWidth",.vector (d.splitterWidths.map Int.ofNat)),
     ("outputBinaryPt",.vector d.splitterBinaryPoints),
     ("outputArithmeticType",.vector d.splitterArithmetic),("show_format",.literal "on"),
     ("outputToWorkspace",.literal "off"),("variablePrefix",.literal ""),
     ("outputToModelAsWell",.literal "on")])

def sideband : Option Nat → Net
  | none => ⟨[],[]⟩
  | some d => ⟨[("dmisc","xbsIndex_r4/Delay",[("latency",.integer d)])],
      [("misci",1,"dmisc",1),("dmisc",1,"misco",1)]⟩

def parent (d : Drawing) : Net :=
  let ports := d.inputPorts.map (fun x => portNode x.1 true x.2) ++
    d.outputPorts.map (fun x => portNode x.1 false x.2)
  let join : Node := (d.joinName,"casper_library_flow_control/bus_create",
    [("inputNum",.integer d.joinInputCount)])
  let base : Net := ⟨ports ++ [splitter d,join],
    [("din",1,d.splitterName,1),(d.joinName,1,"dout",1)]⟩
  (base.append (inventory chain d.paths)).append (sideband d.miscDelay)

def splitChild (d : Drawing) : Net :=
  (Net.mk [portNode "bus_in" true 1] []).append (inventory (splitLane d.joinInputCount) d.paths)

def concatNet (n : Nat) : Net :=
  if n > 1 then ⟨[("concatenate","xbsIndex_r4/Concat",[("num_inputs",.integer n)])],
    [("concatenate",1,"bus_out",1)]⟩ else ⟨[],[]⟩

def joinChild (d : Drawing) : Net :=
  ((Net.mk [portNode "bus_out" false 1] []).append (concatNet d.joinInputCount)).append
    (inventory (joinLane d.joinInputCount) d.paths)

structure Graph where
  drawing : Drawing
  root : Net
  debus : Net
  bussify : Net

def generate (w : Nat) (c : Circuit) : Graph :=
  let d := compileWithWidth w c
  ⟨d,parent d,splitChild d,joinChild d⟩

theorem graph_exact (w : Nat) (c : Circuit) :
    let d := compileWithWidth w c
    generate w c = ⟨d,parent d,splitChild d,joinChild d⟩ := rfl

theorem drawing_exact (w : Nat) (c : Circuit) :
    compileWithWidth w c =
      ⟨[("din",1)] ++ (if c.misc then [("misci",2)] else []),
       [("dout",1)] ++ (if c.misc then [("misco",2)] else []),
       "debus", c.lanes.map (·.width), c.lanes.map (·.bp), List.replicate c.lanes.length 1,
       compilePaths c.mode c.fracWidth c.latency w 0 0 c.lanes,
       "bussify",c.lanes.length,if c.misc then some c.latency else none⟩ := rfl

theorem paths_exact (m : Mode) (f : Int) (d w a i : Nat) (l : Lane) (ls : List Lane) :
    compilePaths m f d w a i [] = [] ∧
    compilePaths m f d w a i (l::ls) = ⟨i,l,w,a,laneOperations m f d i l⟩ ::
      compilePaths m f d w (a + l.width) (i + 1) ls := ⟨rfl,rfl⟩

theorem splitter_exact (d : Drawing) :
    splitter d = (d.splitterName,"casper_library_flow_control/bus_expand",
      [("mode",.literal "divisions of arbitrary size"),
       ("outputWidth",.vector (d.splitterWidths.map Int.ofNat)),
       ("outputBinaryPt",.vector d.splitterBinaryPoints),
       ("outputArithmeticType",.vector d.splitterArithmetic),("show_format",.literal "on"),
       ("outputToWorkspace",.literal "off"),("variablePrefix",.literal ""),
       ("outputToModelAsWell",.literal "on")]) := rfl

theorem sideband_exact (d : Nat) :
    sideband none = ⟨[],[]⟩ ∧
    sideband (some d) = ⟨[("dmisc","xbsIndex_r4/Delay",[("latency",.integer d)])],
      [("misci",1,"dmisc",1),("dmisc",1,"misco",1)]⟩ := ⟨rfl,rfl⟩

theorem parent_exact (d : Drawing) :
    parent d =
      ⟨(((d.inputPorts.map (fun x => portNode x.1 true x.2) ++
        d.outputPorts.map (fun x => portNode x.1 false x.2)) ++
        [splitter d,(d.joinName,"casper_library_flow_control/bus_create",
           [("inputNum",.integer d.joinInputCount)])]) ++ (inventory chain d.paths).nodes) ++
          (sideband d.miscDelay).nodes,
       ([("din",1,d.splitterName,1),(d.joinName,1,"dout",1)] ++
          (inventory chain d.paths).wires) ++ (sideband d.miscDelay).wires⟩ := rfl

theorem concat_exact (n : Nat) :
    concatNet n = if n > 1 then
      ⟨[("concatenate","xbsIndex_r4/Concat",[("num_inputs",.integer n)])],
       [("concatenate",1,"bus_out",1)]⟩ else ⟨[],[]⟩ := rfl

theorem children_exact (d : Drawing) :
    let n := d.joinInputCount
    let a := inventory (splitLane n) d.paths
    let b := inventory (joinLane n) d.paths
    splitChild d = ⟨portNode "bus_in" true 1 :: a.nodes, a.wires⟩ ∧
    joinChild d = ⟨([portNode "bus_out" false 1] ++ (concatNet n).nodes) ++ b.nodes,
      (concatNet n).wires ++ b.wires⟩ := ⟨rfl,rfl⟩

theorem generated_execution (w : Nat) (c : Circuit) (bits : Nat)
    (hc : c.Valid) (hw : c.width ≤ w) :
    (pathsExec (generate w c).drawing.paths bits).map Casper.concat =
      busSpec c (bits / 2 ^ (w - c.width)) := bus_correct_with_width w c hc hw bits

end Casper.BusNegateFull
