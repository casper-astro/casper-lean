import CasperLean.Blocks.Of1
import CasperLean.Core.Ports

/-! Independent public contract and refinement of the executable source graph. -/
namespace CasperLean.Of1

/-- Specification ordering, defined using rational ordering rather than the
integer cross-product implementation. NaN is unordered. -/
def OrderedLT : Number → Number → Prop
  | .finite a, .finite b => a < b
  | .negInf, .finite _ => True
  | .negInf, .posInf => True
  | .finite _, .posInf => True
  | _, _ => False

instance orderedLTDecidable (a b : Number) : Decidable (OrderedLT a b) := by
  unfold OrderedLT
  split <;> infer_instance

/-- Four comparisons are specified separately: interval complementation alone
would incorrectly label NaN as overflow. -/
def Overflow (c : Resolved) (s : Samples) : Prop :=
  OrderedLT s.s0 c.low0 ∨ OrderedLT c.high0 s.s0 ∨
  OrderedLT s.s1 c.low1 ∨ OrderedLT c.high1 s.s1

instance overflowDecidable (c : Resolved) (s : Samples) : Decidable (Overflow c s) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- Independent input/output formula: it does not call the graph interpreter,
any primitive evaluator, `less`, or `multiplyFlag`. -/
def publicSpec (c : Resolved) (s : Samples) : Number :=
  if Overflow c s then c.gain else
    match c.gain with
    | .finite _ => .finite 0
    | _ => .nan

theorem less_correct (a b : Number) : less a b = true ↔ OrderedLT a b := by
  cases a <;> cases b <;> simp [less, OrderedLT, Rat.lt_iff]

theorem multiplication_true (g : Number) : multiplyFlag g true = g := by
  cases g <;> rfl

theorem multiplication_false (g : Number) :
    multiplyFlag g false = (match g with | .finite _ => .finite 0 | _ => .nan) := by
  cases g <;> rfl

theorem flags_correct (c : Resolved) (s : Samples) :
    (less s.s0 c.low0 || less c.high0 s.s0 || less s.s1 c.low1 || less c.high1 s.s1) = true
      ↔ Overflow c s := by
  simp [Overflow, Bool.or_eq_true, less_correct, or_assoc]

/-- All internal primitive obligations, including their input arity, sort,
source port and ordering, are discharged without child-correctness hypotheses. -/
theorem all_nodes_evaluate (c : Resolved) (s : Samples) :
    runGraph c s .s0 = some (.number s.s0) ∧
    runGraph c s .s1 = some (.number s.s1) ∧
    runGraph c s .high0 = some (.flag (less c.high0 s.s0)) ∧
    runGraph c s .high1 = some (.flag (less c.high1 s.s1)) ∧
    runGraph c s .low0 = some (.flag (less s.s0 c.low0)) ∧
    runGraph c s .low1 = some (.flag (less s.s1 c.low1)) ∧
    runGraph c s .any = some (.flag
      (less s.s0 c.low0 || less c.high0 s.s0 || less s.s1 c.low1 || less c.high1 s.s1)) ∧
    runGraph c s .gain = some (.number (multiplyFlag c.gain
      (less s.s0 c.low0 || less c.high0 s.s0 || less s.s1 c.low1 || less c.high1 s.s1))) ∧
    runGraph c s .out = runGraph c s .gain := by
  simp [runGraph, circuit, evalNode, writeValue, evalPrimitive, resolveBound, List.foldl]

theorem graph_formula (c : Resolved) (s : Samples) :
    runEvent c s = some (multiplyFlag c.gain
      (less s.s0 c.low0 || less c.high0 s.s0 || less s.s1 c.low1 || less c.high1 s.s1)) := by
  simp [runEvent, runGraph, circuit, evalNode, writeValue, evalPrimitive,
    resolveBound, List.foldl]

/-- Principal scalar refinement. It quantifies over all resolved constants,
both arbitrary samples, and every finite/nonfinite comparison class. -/
theorem runEvent_contract (c : Resolved) (s : Samples) :
    runEvent c s = some (publicSpec c s) := by
  rw [graph_formula]
  by_cases h : Overflow c s
  · rw [(flags_correct c s).mpr h, multiplication_true]
    simp [publicSpec, h]
  · have hflag : (less s.s0 c.low0 || less c.high0 s.s0 ||
        less s.s1 c.low1 || less c.high1 s.s1) = false := by
      apply Bool.eq_false_iff.mpr
      intro htrue
      exact h ((flags_correct c s).mp htrue)
    rw [hflag, multiplication_false]
    simp [publicSpec, h]

/-- No environmental assumptions are needed for output production. -/
theorem total_productive (c : Resolved) (s : Samples) :
    ∃ value, runEvent c s = some value :=
  ⟨publicSpec c s, runEvent_contract c s⟩

theorem exact_integer_contract (p : Parameters) (x y : Rat) :
    runEvent (resolveExact p) ⟨.finite x, .finite y⟩ =
      some (.finite (if x < 0 ∨ (2 : Rat) ^ p.n_adc_bits - 1 < x ∨
          y < 0 ∨ (2 : Rat) ^ p.n_adc_bits - 1 < y
        then (2 : Rat) ^ p.bit_num else 0)) := by
  rw [runEvent_contract]
  simp only [publicSpec, Overflow, resolveExact, OrderedLT]
  split <;> simp_all

/-- This is a complete partition, not an admissibility test: all nine signed
parameter classes use the same total exact arithmetic adapter. -/
theorem configuration_coverage (p : Parameters) :
    (p.n_adc_bits < 0 ∨ p.n_adc_bits = 0 ∨ 0 < p.n_adc_bits) ∧
    (p.bit_num < 0 ∨ p.bit_num = 0 ∨ 0 < p.bit_num) := by
  omega

theorem finite_no_overflow_iff (low0 high0 low1 high1 gain x y : Rat) :
    ¬ Overflow ⟨.finite low0, .finite high0, .finite low1, .finite high1, .finite gain⟩
        ⟨.finite x, .finite y⟩ ↔
      low0 ≤ x ∧ x ≤ high0 ∧ low1 ≤ y ∧ y ≤ high1 := by
  simp [Overflow, OrderedLT, not_or, Rat.not_lt]

theorem finite_value_range (c : Resolved) (s : Samples) (g : Rat)
    (hg : c.gain = .finite g) :
    runEvent c s = some (.finite 0) ∨ runEvent c s = some (.finite g) := by
  rw [runEvent_contract]
  by_cases h : Overflow c s <;> simp [publicSpec, h, hg]

theorem runFrame_contract {shape : List Nat} (f : Frame shape)
    (lane : Fin (elementCount shape)) :
    runFrame f lane = some (publicSpec (f.constants lane) (frameSamples f lane)) :=
  runEvent_contract _ _

/-- Arbitrary unbounded histories and tunable configurations; the contributing
input event and lane are recorded independently of equal payloads. -/
theorem runStream_contract {shape : List Nat} (input : Nat → Frame shape)
    (event : Nat) (lane : Fin (elementCount shape)) :
    runStream input event lane =
      some ⟨event, lane.val,
        publicSpec ((input event).constants lane) (frameSamples (input event) lane)⟩ := by
  simp [runStream, runFrame_contract]

theorem stream_productive {shape : List Nat} (input : Nat → Frame shape)
    (event : Nat) (lane : Fin (elementCount shape)) :
    ∃ out, runStream input event lane = some out ∧ out.event = event ∧ out.lane = lane.val := by
  exact ⟨_, runStream_contract input event lane, rfl, rfl⟩

theorem stream_origin {shape : List Nat} (input : Nat → Frame shape)
    (event : Nat) (lane : Fin (elementCount shape)) (out : Observation)
    (h : runStream input event lane = some out) : out.event = event ∧ out.lane = lane.val := by
  rw [runStream_contract] at h
  cases Option.some.inj h
  exact ⟨rfl, rfl⟩

theorem no_event_or_lane_duplication {shape : List Nat} (input : Nat → Frame shape)
    (t u : Nat) (i j : Fin (elementCount shape)) (out : Observation)
    (ht : runStream input t i = some out) (hu : runStream input u j = some out) :
    t = u ∧ i = j := by
  obtain ⟨htime, hlane⟩ := stream_origin input t i out ht
  obtain ⟨utime, ulane⟩ := stream_origin input u j out hu
  exact ⟨htime.symm.trans utime, Fin.ext (hlane.symm.trans ulane)⟩

theorem event_order {shape : List Nat} (input : Nat → Frame shape)
    (t u : Nat) (i j : Fin (elementCount shape)) (a b : Observation)
    (ht : runStream input t i = some a) (hu : runStream input u j = some b) :
    a.event < b.event ↔ t < u := by
  rw [(stream_origin input t i a ht).1, (stream_origin input u j b hu).1]

theorem runPrefix_contract {shape : List Nat} (input : Nat → Frame shape) (count : Nat)
    (lane : Fin (elementCount shape)) :
    runPrefix input count lane = (List.range count).map (fun event =>
      some (Observation.mk event lane.val
        (publicSpec ((input event).constants lane) (frameSamples (input event) lane)))) := by
  simp [runPrefix, runStream_contract]

theorem prefix_length {shape : List Nat} (input : Nat → Frame shape) (count : Nat)
    (lane : Fin (elementCount shape)) : (runPrefix input count lane).length = count := by
  simp [runPrefix]

theorem prefix_consistency {shape : List Nat} (input : Nat → Frame shape) (n m : Nat)
    (h : n ≤ m) (lane : Fin (elementCount shape)) :
    (runPrefix input m lane).take n = runPrefix input n lane := by
  simp only [runPrefix, ← List.map_take, List.take_range, Nat.min_eq_left h]

/-- No hidden one-event delay, startup fill, sticky flag, drain or state. -/
theorem current_event_locality {shape : List Nat} (left right : Nat → Frame shape)
    (event : Nat) (lane : Fin (elementCount shape)) (h : left event = right event) :
    runStream left event lane = runStream right event lane := by
  simp [runStream, h]

theorem lane_locality {shape : List Nat} (a b : Frame shape)
    (lane : Fin (elementCount shape))
    (hc : a.constants lane = b.constants lane)
    (h0 : atLane a.s0 lane = atLane b.s0 lane)
    (h1 : atLane a.s1 lane = atLane b.s1 lane) : runFrame a lane = runFrame b lane := by
  simp [runFrame, frameSamples, hc, h0, h1]

theorem scalar_broadcast {shape : List Nat} (c : Fin (elementCount shape) → Resolved)
    (x y : Number) (lane : Fin (elementCount shape)) :
    runFrame (Frame.mk c (.scalar x) (.scalar y)) lane = runEvent (c lane) ⟨x, y⟩ := rfl

theorem empty_shape : elementCount [0] = 0 := rfl

theorem empty_shape_has_no_lane (lane : Fin (elementCount [0])) : False := by
  have := lane.isLt
  simp [elementCount] at this

/-- The degenerate case is covered for every resolved shape, not only [0]. -/
theorem any_empty_shape_has_no_lane {shape : List Nat}
    (h : elementCount shape = 0) (lane : Fin (elementCount shape)) : False := by
  have := lane.isLt
  omega

theorem zero_dimension_empty (before after : List Nat) :
    elementCount (before ++ 0 :: after) = 0 := by
  induction before with
  | nil => simp [elementCount]
  | cons d ds ih =>
    simpa [elementCount] using congrArg (fun n => d * n) ih

theorem stateless_step (state : State) (c : Resolved) (s : Samples) :
    step state c s = (initialState, some (publicSpec c s)) := by
  cases state
  simp [step, initialState, runEvent_contract]

/-- All primitives are combinational; there is no delay operation to interpret. -/
theorem graph_shape : circuit.length = 9 ∧
    circuit.map (fun n => sourceSid n.id) = [87, 88, 89, 90, 91, 92, 94, 93, 95] := by
  decide

def graphEdges : List (Nat × Nat × Nat) :=
  circuit.flatMap (fun n => n.inputs.zipIdx |>.map
    (fun (src, port) => (sourceSid src, sourceSid n.id, port + 1)))

theorem graph_wiring : graphEdges =
    [(87, 89, 1), (88, 90, 1), (87, 91, 1), (88, 92, 1),
     (91, 94, 1), (89, 94, 2), (92, 94, 3), (90, 94, 4),
     (94, 93, 1), (93, 95, 1)] := by
  decide

/-- Scalar shape is one lane, distinct from any shape containing a zero
length dimension. -/
theorem scalar_shape_one : elementCount [] = 1 := rfl

/-- Principal contract for arbitrary shape changes, per-event tuning, and
finite or nonfinite data. No relationship between successive shapes is assumed. -/
theorem runDynamicStream_contract (input : Nat → DynamicFrame) (event : Nat)
    (lane : Fin (elementCount (input event).shape)) :
    runDynamicStream input event lane =
      some ⟨event, lane.val,
        publicSpec ((input event).frame.constants lane)
          (frameSamples (input event).frame lane)⟩ := by
  simp [runDynamicStream, runFrame_contract]

theorem dynamic_stream_productive (input : Nat → DynamicFrame) (event : Nat)
    (lane : Fin (elementCount (input event).shape)) :
    ∃ out, runDynamicStream input event lane = some out ∧
      out.event = event ∧ out.lane = lane.val :=
  ⟨_, runDynamicStream_contract input event lane, rfl, rfl⟩

theorem dynamic_stream_origin (input : Nat → DynamicFrame) (event : Nat)
    (lane : Fin (elementCount (input event).shape)) (out : Observation)
    (h : runDynamicStream input event lane = some out) :
    out.event = event ∧ out.lane = lane.val := by
  rw [runDynamicStream_contract] at h
  cases Option.some.inj h
  exact ⟨rfl, rfl⟩

/-- Event and lane identity remain unique even when lane types at different
events have different bounds. Equal values do not erase these identities. -/
theorem no_dynamic_event_or_lane_duplication (input : Nat → DynamicFrame)
    (t u : Nat) (i : Fin (elementCount (input t).shape))
    (j : Fin (elementCount (input u).shape)) (out : Observation)
    (ht : runDynamicStream input t i = some out)
    (hu : runDynamicStream input u j = some out) : t = u ∧ i.val = j.val := by
  obtain ⟨htime, hlane⟩ := dynamic_stream_origin input t i out ht
  obtain ⟨utime, ulane⟩ := dynamic_stream_origin input u j out hu
  exact ⟨htime.symm.trans utime, hlane.symm.trans ulane⟩

theorem dynamic_event_order (input : Nat → DynamicFrame) (t u : Nat)
    (i : Fin (elementCount (input t).shape))
    (j : Fin (elementCount (input u).shape)) (a b : Observation)
    (ht : runDynamicStream input t i = some a)
    (hu : runDynamicStream input u j = some b) :
    a.event < b.event ↔ t < u := by
  rw [(dynamic_stream_origin input t i a ht).1,
    (dynamic_stream_origin input u j b hu).1]

theorem runDynamicEvent_contract (input : Nat → DynamicFrame) (event : Nat) :
    runDynamicEvent input event = List.ofFn
      (fun lane : Fin (elementCount (input event).shape) =>
        some (Observation.mk event lane.val
          (publicSpec ((input event).frame.constants lane)
            (frameSamples (input event).frame lane)))) := by
  simp only [runDynamicEvent, runDynamicStream_contract]

/-- Output cardinality follows the current event's resolved dimensions. -/
theorem dynamic_event_shape (input : Nat → DynamicFrame) (event : Nat) :
    (runDynamicEvent input event).length = elementCount (input event).shape := by
  simp [runDynamicEvent]

theorem dynamic_event_empty (input : Nat → DynamicFrame) (event : Nat)
    (h : elementCount (input event).shape = 0) : runDynamicEvent input event = [] := by
  apply List.length_eq_zero_iff.mp
  rw [dynamic_event_shape, h]

theorem dynamic_event_lane_index (input : Nat → DynamicFrame) (event : Nat)
    (lane : Fin (elementCount (input event).shape)) :
    (runDynamicEvent input event)[lane.val]'(by
      rw [dynamic_event_shape]
      exact lane.isLt) =
      some ⟨event, lane.val,
        publicSpec ((input event).frame.constants lane)
          (frameSamples (input event).frame lane)⟩ := by
  simp [runDynamicEvent, runDynamicStream_contract]

/-- Every finite prefix includes all events, including zero-lane events, with
independently specified values for every lane present at that event. -/
theorem runDynamicPrefix_contract (input : Nat → DynamicFrame) (count : Nat) :
    runDynamicPrefix input count = (List.range count).map (fun event =>
      List.ofFn (fun lane : Fin (elementCount (input event).shape) =>
        some (Observation.mk event lane.val
          (publicSpec ((input event).frame.constants lane)
            (frameSamples (input event).frame lane))))) := by
  unfold runDynamicPrefix
  apply congrArg (fun f : Nat → List (Option Observation) => (List.range count).map f)
  funext event
  exact runDynamicEvent_contract input event

theorem dynamic_prefix_length (input : Nat → DynamicFrame) (count : Nat) :
    (runDynamicPrefix input count).length = count := by
  simp [runDynamicPrefix]

theorem dynamic_prefix_index (input : Nat → DynamicFrame) (count event : Nat)
    (h : event < count) :
    (runDynamicPrefix input count)[event]'(by
      simpa [runDynamicPrefix] using h) = runDynamicEvent input event := by
  simp [runDynamicPrefix]

theorem dynamic_prefix_consistency (input : Nat → DynamicFrame) (n m : Nat)
    (h : n ≤ m) : (runDynamicPrefix input m).take n = runDynamicPrefix input n := by
  simp only [runDynamicPrefix, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem dynamic_current_event_locality (left right : Nat → DynamicFrame)
    (event : Nat) (h : left event = right event) :
    runDynamicEvent left event = runDynamicEvent right event := by
  exact congrArg (fun f : DynamicFrame =>
    List.ofFn (fun lane : Fin (elementCount f.shape) =>
      (runFrame f.frame lane).map (fun v => Observation.mk event lane.val v))) h

/-- The fixed-shape stream is recovered exactly when every event supplies the
same shape; the dynamic lifting inserts no new arithmetic or temporal step. -/
theorem dynamic_fixed_shape_agreement {shape : List Nat} (input : Nat → Frame shape)
    (event : Nat) (lane : Fin (elementCount shape)) :
    runDynamicStream (fun t => ⟨shape, input t⟩) event lane =
      runStream input event lane := rfl

end CasperLean.Of1

namespace CasperLean.Of1.Simulink
open Casper.Simulink Casper.HW

def inputs (a b : Ty) : Ports := join (single a) (single b)
def outputs (out : Ty) : Ports := single out

/-- Interpret each inherited binary point independently. -/
def number (v : TV) : Number :=
  .finite ((v.val : Rat) * (2 : Rat) ^ (-v.ty.bp))

def encode (a b : Ty) (x : Stream (inputs a b)) (t : Nat) : Samples :=
  ⟨number ((x t).tv (.inl ())), number ((x t).tv (.inr ()))⟩

/-- Fixed-point boundary with floor rounding and modular fitting.
Absent and nonfinite results have no fixed-point representation and read as zero. -/
def decode (out : Ty) (pulse : Bool) (y : Option Number) : PortFrame (outputs out) :=
  let bits := match y with
    | some (.finite q) => (q * (2 : Rat) ^ out.bp).floor
    | _ => 0
  ⟨fun _ => BitVec.ofInt _ bits, pulse⟩

def block (c : Resolved) (a b out : Ty) : SimulinkBlock (inputs a b) (outputs out) :=
  ⟨fun x t => decode out (x t).sync (runEvent c (encode a b x t))⟩

theorem spec (c : Resolved) (a b out : Ty) :
    Spec (block c a b out) (fun x t =>
      decode out (x t).sync (some (publicSpec c (encode a b x t)))) := by
  intro x
  funext t
  exact congrArg (decode out (x t).sync) (runEvent_contract c (encode a b x t))

theorem sync (c : Resolved) (a b out : Ty) : SyncContract (block c a b out) 0 :=
  ⟨rfl, rfl, fun _ => rfl⟩

end CasperLean.Of1.Simulink
