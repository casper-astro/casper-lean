import CasperLean.Blocks.BusLogicalParams
import CasperLean.Blocks.BusLogicalWord
import CasperLean.Blocks.BusLogicalTiming
import CasperLean.Blocks.BusLogicalPacking
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

/-!
Source-compiled, executable hierarchical circuit for `bus_logical`.

`Circuit.run` is the execution entry point proved here. It interprets two
MSB-first bus expanders, the compiled lane/enable wiring, fixed-format Logical
primitives with actual register cascades, the ungated miscellaneous delay, and
the final MSB-first concatenation. This is a represented circuit interpreter;
no theorem about this entry point is silently transferred to `Netlist.run`,
recursive `Netlist.eval`, MATLAB, HDL, or silicon.
-/

namespace Casper.BusLogical
open Casper.HW Casper.Blocks

structure Inputs where
  a : Nat → Option TV
  b : Nat → Option TV
  enable : Nat → Option TV
  misc : Nat → Option TV

/-- One executable Logical instruction, including all source connection indices
(zero based internally) and user-defined precision parameters. -/
structure LaneProgram where
  sourceA : Nat
  sourceB : Nat
  sourceEnable : Nat
  outputTy : Ty
  operation : LogicFn
  latency : Nat
  enabled : Bool
  alignBP : Bool

structure Circuit where
  aFormats : List Ty
  bFormats : List Ty
  enableWidth : Nat
  lanes : List LaneProgram
  hasMisc : Bool
  miscLatency : Nat

def BusLogicalChecked.aFormats (c : BusLogicalChecked) : List Ty := c.a.map (·.val.ty)
def BusLogicalChecked.bFormats (c : BusLogicalChecked) : List Ty := c.b.map (·.val.ty)

def aIndex (c : BusLogicalChecked) (j : Fin c.output.length) : Nat := j.val % c.a.length
def bIndex (c : BusLogicalChecked) (j : Fin c.output.length) : Nat := j.val % c.b.length
def enableIndex (c : BusLogicalChecked) (j : Fin c.output.length) : Nat :=
  if c.cmplx then j.val / 2 else j.val
def outputType (c : BusLogicalChecked) (j : Fin c.output.length) : Ty := c.output.get j

theorem aIndex_lt (c : BusLogicalChecked) (j : Fin c.output.length) :
    aIndex c j < c.aFormats.length := by
  simpa [aIndex,BusLogicalChecked.aFormats] using Nat.mod_lt j.val c.aNonempty

theorem bIndex_lt (c : BusLogicalChecked) (j : Fin c.output.length) :
    bIndex c j < c.bFormats.length := by
  simpa [bIndex,BusLogicalChecked.bFormats] using Nat.mod_lt j.val c.bNonempty

theorem enableIndex_lt (c : BusLogicalChecked) (j : Fin c.output.length) :
    enableIndex c j < c.componentCount := by
  have hj := lt_of_lt_of_eq j.isLt c.outputCount
  cases h : c.cmplx <;> simp [enableIndex,h,complexFactor] at hj ⊢ <;> omega

def compileLane (c : BusLogicalChecked) (j : Fin c.output.length) : LaneProgram :=
  ⟨aIndex c j,bIndex c j,enableIndex c j,outputType c j,
    c.operation,c.latency,c.enabled,c.alignBP⟩

def compile (c : BusLogicalChecked) : Circuit :=
  ⟨c.aFormats,c.bFormats,c.componentCount,List.ofFn (compileLane c),c.misc,c.latency⟩

/-- Data inputs cycle independently. Complex pairs share one enable. -/
theorem compiled_connections (c : BusLogicalChecked) (j : Fin c.output.length) :
    (compile c).lanes[j.val]? = some (compileLane c j) ∧
    (compileLane c j).sourceA = j.val % c.a.length ∧
    (compileLane c j).sourceB = j.val % c.b.length ∧
    (compileLane c j).sourceEnable = (if c.cmplx then j.val / 2 else j.val) ∧
    (compileLane c j).outputTy = c.output.get j := by
  simp [compile,compileLane,aIndex,bIndex,enableIndex,outputType,j.isLt]

def logicalParameters (p : LaneProgram) : List (String × String) :=
  [("inputs","2"),("logical_function",p.operation.str),("latency",toString p.latency),
   ("en",if p.enabled then "on" else "off"),("precision","User Defined"),
   ("arith_type",if p.outputTy.arith = .signed then "Signed" else "Unsigned"),
   ("align_bp",if p.alignBP then "on" else "off"),
   ("n_bits",toString p.outputTy.w),("bin_pt",toString p.outputTy.bp)]

def inputNames (c : BusLogicalChecked) : List String :=
  ["a","b"] ++ (if c.enabled then ["en"] else []) ++
    (if c.misc then ["misci"] else [])

def outputNames (c : BusLogicalChecked) : List String :=
  ["a " ++ c.operation.str ++ " b"] ++ (if c.misc then ["misco"] else [])

theorem public_interface (c : BusLogicalChecked) :
    (inputNames c).length = 2 + (if c.enabled then 1 else 0) + (if c.misc then 1 else 0) ∧
    (outputNames c).length = 1 + (if c.misc then 1 else 0) ∧
    (compile c).lanes.length = complexFactor c.cmplx * c.componentCount := by
  cases he : c.enabled <;> cases hm : c.misc <;>
    simp [inputNames,outputNames,compile,he,hm,c.outputCount]

/-- The source en_debus is an MSB-first Boolean bus. Missing or undersized
enables denote no modeled service event; this is an Option convention, not an
HDL X-propagation assertion. -/
def serviceEvent (width index : Nat) (enabled : Bool) (enable : Nat → Option TV)
    (t : Nat) : Bool :=
  if !enabled then true else
  match enable t with
  | none => false
  | some v => if width ≤ v.ty.w ∧ index < width then
      v.bits.testBit (v.ty.w - index - 1)
    else false

def laneService (c : BusLogicalChecked) (inputs : Inputs)
    (j : Fin c.output.length) : Nat → Bool :=
  serviceEvent c.componentCount (enableIndex c j) c.enabled inputs.enable

def LaneProgram.evaluate (program : LaneProgram) (circuit : Circuit)
    (inputs : Inputs) (t : Nat) : Option TV := do
  let a ← unpack circuit.aFormats program.sourceA (inputs.a t)
  let b ← unpack circuit.bFormats program.sourceB (inputs.b t)
  return evalWord program.operation program.outputTy a b

def LaneProgram.run (program : LaneProgram) (circuit : Circuit)
    (inputs : Inputs) (T : Nat) : Array (Option TV) :=
  pipeline program.latency (some ⟨program.outputTy,0⟩)
    (program.evaluate circuit inputs)
    (serviceEvent circuit.enableWidth program.sourceEnable program.enabled inputs.enable) T

def laneAt (c : BusLogicalChecked) (inputs : Inputs) (j : Fin c.output.length)
    (T t : Nat) : Option TV :=
  ((compileLane c j).run (compile c) inputs T)[t]?.getD none

def laneValues (c : BusLogicalChecked) (inputs : Inputs) (T t : Nat) : List (Option TV) :=
  List.ofFn (fun j => laneAt c inputs j T t)

/-- Independent single-clock clause, stated in terms of raw public input words,
bit-indexed expander relations, and the independent logical truth table. -/
def CombinationalContract (c : BusLogicalChecked) (inputs : Inputs)
    (j : Fin c.output.length) (n : Nat) (result : Option TV) : Prop :=
  match inputs.a n,inputs.b n with
  | some a,some b =>
    if totalWidth c.aFormats ≤ a.ty.w ∧ totalWidth c.bFormats ≤ b.ty.w then
      ∃ ax bx y, SliceContract c.aFormats (aIndex c j) a ax ∧
        SliceContract c.bFormats (bIndex c j) b bx ∧
        WordContract c.operation (outputType c j) ax bx y ∧ result = some y
    else result = none
  | _,_ => result = none

/-- Full per-lane temporal/numerical relation. Event identity selects the input
clock independently of payload and independently of the executable registers. -/
def LaneContract (c : BusLogicalChecked) (inputs : Inputs)
    (j : Fin c.output.length) (t : Nat) (result : Option TV) : Prop :=
  match origin c.latency (laneService c inputs j) t with
  | none => result = some ⟨outputType c j,0⟩
  | some n => CombinationalContract c inputs j n result

theorem combinational_correct (c : BusLogicalChecked) (inputs : Inputs)
    (j : Fin c.output.length) (t : Nat) :
    CombinationalContract c inputs j t ((compileLane c j).evaluate (compile c) inputs t) := by
  cases ha : inputs.a t with
  | none => simp [CombinationalContract,ha,LaneProgram.evaluate,compile,compileLane,unpack]
  | some a =>
    cases hb : inputs.b t with
    | none => simp [CombinationalContract,ha,hb,LaneProgram.evaluate,compile,compileLane,unpack]
    | some b =>
      by_cases hwa : totalWidth c.aFormats ≤ a.ty.w
      · by_cases hwb : totalWidth c.bFormats ≤ b.ty.w
        · simp only [CombinationalContract,ha,hb,hwa,hwb,and_self,ite_true]
          refine ⟨sliceWord c.aFormats (aIndex c j) a,
            sliceWord c.bFormats (bIndex c j) b,
            evalWord c.operation (outputType c j)
              (sliceWord c.aFormats (aIndex c j) a) (sliceWord c.bFormats (bIndex c j) b),
            sliceWord_correct _ _ _,sliceWord_correct _ _ _,word_correct _ _ _ _,?_⟩
          simp [LaneProgram.evaluate,compileLane,compile,ha,hb,
            unpack_present _ _ _ (aIndex_lt c j) hwa,
            unpack_present _ _ _ (bIndex_lt c j) hwb]
        · simp [CombinationalContract,ha,hb,hwa,hwb,LaneProgram.evaluate,compileLane,compile,
            unpack,aIndex_lt,bIndex_lt]
      · simp [CombinationalContract,ha,hb,hwa,LaneProgram.evaluate,compileLane,compile,
          unpack,aIndex_lt,bIndex_lt]

theorem lane_correct (c : BusLogicalChecked) (inputs : Inputs)
    (j : Fin c.output.length) (T t : Nat) (ht : t ≤ T) :
    LaneContract c inputs j t (laneAt c inputs j T t) := by
  unfold laneAt LaneProgram.run
  rw [pipeline_at _ _ _ _ T t ht, outputAt_origin]
  change LaneContract c inputs j t
    (match origin c.latency (laneService c inputs j) t with
     | none => some ⟨outputType c j,0⟩
     | some n => (compileLane c j).evaluate (compile c) inputs n)
  unfold LaneContract
  cases ho : origin c.latency (laneService c inputs j) t with
  | none => rfl
  | some n => exact combinational_correct c inputs j n

theorem evaluate_typed (c : BusLogicalChecked) (inputs : Inputs)
    (j : Fin c.output.length) (t : Nat) (v : TV)
    (h : (compileLane c j).evaluate (compile c) inputs t = some v) :
    v.ty = outputType c j ∧ v.bits < 2 ^ v.ty.w := by
  unfold LaneProgram.evaluate at h
  cases ha : unpack (compile c).aFormats (compileLane c j).sourceA (inputs.a t) with
  | none => simp [ha] at h
  | some a =>
    cases hb : unpack (compile c).bFormats (compileLane c j).sourceB (inputs.b t) with
    | none => simp [ha,hb] at h
    | some b =>
      simp [ha,hb] at h
      subst v
      exact ⟨rfl,(word_correct _ _ _ _).2.1⟩

theorem lane_typed (c : BusLogicalChecked) (inputs : Inputs)
    (j : Fin c.output.length) (T t : Nat) (ht : t ≤ T) (v : TV)
    (h : laneAt c inputs j T t = some v) :
    v.ty = outputType c j ∧ v.bits < 2 ^ v.ty.w := by
  let P : Option TV → Prop := fun x => ∀ v, x = some v →
    v.ty = outputType c j ∧ v.bits < 2 ^ v.ty.w
  have hh := pipeline_preserves P c.latency (some ⟨outputType c j,0⟩)
    ((compileLane c j).evaluate (compile c) inputs) (laneService c inputs j) T t ht
    (by intro v hv; cases Option.some.inj hv; exact ⟨rfl,by positivity⟩)
    (by intro s _ v hv; exact evaluate_typed c inputs j s v hv)
  exact hh v h

/-- Public data output relation: every physical lane, its event identity, its
bit-level arithmetic, and recovery of its own packed field. A missing lane
suppresses the packed optional value, as the final Concat model requires. -/
def DataContract (c : BusLogicalChecked) (inputs : Inputs) (t : Nat)
    (data : Option TV) : Prop :=
  ∃ lanes : Fin c.output.length → Option TV,
    (∀ j, LaneContract c inputs j t (lanes j)) ∧
    ((none ∈ List.ofFn lanes ∧ data = none) ∨
      ∃ vs y, (List.ofFn lanes).mapM id = some vs ∧ data = some y ∧ PackedContract vs y)

/-- Executable free-running misc delay. It retains the repository's current
presence guard: missing current misc suppresses output, and startup zeros use
the current word's metadata. The pipeline itself advances every clock. -/
def runMisc (L : Nat) (data : Nat → Option TV) (T : Nat) : Array (Option TV) :=
  let delayed := pipeline L none data (fun _ => true) T
  finiteStream (fun t => do
    let now ← data t
    if t < L then return {now with bits := 0}
    else delayed[t]?.getD none) T

/-- Independent wall-clock misc specification; its clock is not a lane's CE. -/
def MiscContract (L : Nat) (data : Nat → Option TV) (t : Nat) (result : Option TV) : Prop :=
  result = (do
    let now ← data t
    if t < L then return {now with bits := 0} else data (t - L))

theorem misc_correct (L : Nat) (data : Nat → Option TV) (T t : Nat) (ht : t ≤ T) :
    MiscContract L data t ((runMisc L data T)[t]?.getD none) := by
  unfold runMisc
  rw [finiteStream_at _ T t ht]
  simp only [Option.getD_some]
  unfold MiscContract
  cases hx : data t with
  | none => simp
  | some v =>
    by_cases h : t < L
    · simp [h]
    · simp [h,pipeline_clocked L none data T t ht,show L ≤ t by omega]

theorem misc_prefix (L : Nat) (data : Nat → Option TV) (T U t : Nat)
    (ht : t ≤ T) (hu : t ≤ U) :
    (runMisc L data T)[t]?.getD none = (runMisc L data U)[t]?.getD none := by
  have hT := misc_correct L data T t ht
  have hU := misc_correct L data U t hu
  exact hT.trans hU.symm

/-- Actual compiled program execution. Lane instructions, source indices,
register chains, and final concatenation are all executed here. -/
def Circuit.run (circuit : Circuit) (inputs : Inputs) (T : Nat) : Array (Array (Option TV)) :=
  let streams := circuit.lanes.map (fun p => p.run circuit inputs T)
  let data := finiteStream (fun t => packOptional (streams.map (fun s => s[t]?.getD none))) T
  if circuit.hasMisc then #[data,runMisc circuit.miscLatency inputs.misc T] else #[data]

def run (c : BusLogicalChecked) (inputs : Inputs) (T : Nat) : Array (Array (Option TV)) :=
  (compile c).run inputs T

theorem run_data (c : BusLogicalChecked) (inputs : Inputs) (T t : Nat) (ht : t ≤ T) :
    ((run c inputs T)[0]?.getD #[])[t]?.getD none = packOptional (laneValues c inputs T t) := by
  cases hm : c.misc <;>
    simp [run,Circuit.run,compile,hm,finiteStream_at _ T t ht,laneValues,
      laneAt,List.map_ofFn,Function.comp_def]

theorem run_misc (c : BusLogicalChecked) (inputs : Inputs) (T t : Nat)
    (hm : c.misc = true) :
    ((run c inputs T)[1]?.getD #[])[t]?.getD none =
      (runMisc c.latency inputs.misc T)[t]?.getD none := by
  simp [run,Circuit.run,compile,hm]

theorem run_shape (c : BusLogicalChecked) (inputs : Inputs) (T : Nat) :
    (run c inputs T).size = 1 + (if c.misc then 1 else 0) ∧
    ∀ port < (run c inputs T).size, ((run c inputs T)[port]?.getD #[]).size = T + 1 := by
  cases hm : c.misc <;> simp [run,Circuit.run,compile,hm,runMisc]
  all_goals intro port hp; interval_cases port <;> simp

/-- Complete data and miscellaneous public contract for every finite prefix,
every clock, every operation, every generated lane/format and all histories. -/
theorem complete_contract (c : BusLogicalChecked) (inputs : Inputs)
    (T t : Nat) (ht : t ≤ T) :
    DataContract c inputs t (((run c inputs T)[0]?.getD #[])[t]?.getD none) ∧
    (c.misc = true →
      MiscContract c.latency inputs.misc t (((run c inputs T)[1]?.getD #[])[t]?.getD none)) := by
  constructor
  · rw [run_data c inputs T t ht]
    refine ⟨fun j => laneAt c inputs j T t,fun j => lane_correct c inputs j T t ht,?_⟩
    have hf : ∀ x ∈ laneValues c inputs T t, ∀ v, x = some v → v.bits < 2 ^ v.ty.w := by
      intro x hx v hv
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
      exact (lane_typed c inputs j T t ht v hv).2
    rcases packOptional_correct (laneValues c inputs T t) hf with h | ⟨vs,hs,hp,hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨vs,packWords vs,hs,hp,hc⟩
  · intro hm
    simpa [run,Circuit.run,compile,hm] using misc_correct c.latency inputs.misc T t ht

/-- Only a successfully cleared drawing returns an empty interface. -/
def execute (p : BusLogicalP) (inputs : Inputs) (T : Nat) :
    Except String (Array (Array (Option TV))) := do
  match ← busLogicalResolve p with
  | .empty => return #[]
  | .configured c => return run c inputs T

theorem resolved_complete (p : BusLogicalP) (c : BusLogicalChecked)
    (hc : busLogicalResolve p = .ok (.configured c)) (inputs : Inputs)
    (T t : Nat) (ht : t ≤ T) :
    execute p inputs T = .ok (run c inputs T) ∧
    DataContract c inputs t (((run c inputs T)[0]?.getD #[])[t]?.getD none) ∧
    (c.misc = true →
      MiscContract c.latency inputs.misc t (((run c inputs T)[1]?.getD #[])[t]?.getD none)) := by
  exact ⟨by simp [execute,hc,bind,Except.bind,pure,Except.pure],
    complete_contract c inputs T t ht⟩

/-- Data-side legality is a condition only on public inputs, never on outputs
or a child refinement conclusion. Extra low packed bits remain allowed. -/
def LegalData (c : BusLogicalChecked) (inputs : Inputs) (t : Nat) : Prop :=
  ∀ s ≤ t, ∃ a b, inputs.a s = some a ∧ inputs.b s = some b ∧
    totalWidth c.aFormats ≤ a.ty.w ∧ totalWidth c.bFormats ≤ b.ty.w

theorem evaluate_present (c : BusLogicalChecked) (inputs : Inputs)
    (j : Fin c.output.length) (t : Nat) (h : LegalData c inputs t) :
    ∃ v, (compileLane c j).evaluate (compile c) inputs t = some v := by
  obtain ⟨a,b,ha,hb,hwa,hwb⟩ := h t (by omega)
  refine ⟨evalWord c.operation (outputType c j)
    (sliceWord c.aFormats (aIndex c j) a) (sliceWord c.bFormats (bIndex c j) b),?_⟩
  simp [LaneProgram.evaluate,compileLane,compile,ha,hb,
    unpack_present _ _ _ (aIndex_lt c j) hwa,unpack_present _ _ _ (bIndex_lt c j) hwb]

theorem lane_present (c : BusLogicalChecked) (inputs : Inputs)
    (j : Fin c.output.length) (T t : Nat) (ht : t ≤ T) (h : LegalData c inputs t) :
    ∃ v, laneAt c inputs j T t = some v := by
  apply pipeline_present c.latency ⟨outputType c j,0⟩
    ((compileLane c j).evaluate (compile c) inputs) (laneService c inputs j) T t ht
  intro s hs
  apply evaluate_present c inputs j s
  intro u hu
  exact h u (by omega)

/-- Every legal data history produces a present packed public output at every
clock (startup included), even under arbitrary independent enable stalls. -/
theorem productive (c : BusLogicalChecked) (inputs : Inputs) (T t : Nat)
    (ht : t ≤ T) (h : LegalData c inputs t) :
    ∃ y, ((run c inputs T)[0]?.getD #[])[t]?.getD none = some y := by
  rw [run_data c inputs T t ht]
  have hn : none ∉ laneValues c inputs T t := by
    intro hx
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hx
    obtain ⟨v,hv⟩ := lane_present c inputs j T t ht h
    rw [hv] at hj
    cases hj
  have hp := mt (packOptional_none_iff (laneValues c inputs T t)).mp hn
  cases ho : packOptional (laneValues c inputs T t) with
  | none => exact False.elim (hp ho)
  | some y => exact ⟨y,rfl⟩

/-- Each admitted event is delivered after the required later input service;
the independent contract identifies the original input clock, even if payloads
are equal. Other lanes may have different event clocks, exactly as wired. -/
theorem lane_delivery (c : BusLogicalChecked) (inputs : Inputs)
    (j : Fin c.output.length) (n T : Nat) (hL : 0 < c.latency)
    (hnT : n + 1 ≤ T) (hen : laneService c inputs j n = true)
    (hc : serviceCount (laneService c inputs j) (n + 1) + (c.latency - 1) ≤
      serviceCount (laneService c inputs j) T) :
    ∃ t, n < t ∧ t ≤ T ∧ origin c.latency (laneService c inputs j) t = some n ∧
      CombinationalContract c inputs j n (laneAt c inputs j T t) := by
  obtain ⟨t,hnt,htT,ho,hv⟩ := pipeline_progress c.latency hL (some ⟨outputType c j,0⟩)
    ((compileLane c j).evaluate (compile c) inputs) (laneService c inputs j) n T hnT hen hc
  refine ⟨t,hnt,htT,ho,?_⟩
  change laneAt c inputs j T t = _ at hv
  rw [hv]
  exact combinational_correct c inputs j n

theorem lane_hold (c : BusLogicalChecked) (inputs : Inputs) (j : Fin c.output.length)
    (T t : Nat) (ht : t + 1 ≤ T) (hL : 0 < c.latency)
    (he : laneService c inputs j t = false) :
    laneAt c inputs j T (t + 1) = laneAt c inputs j T t :=
  pipeline_hold c.latency hL (some ⟨outputType c j,0⟩)
    ((compileLane c j).evaluate (compile c) inputs) (laneService c inputs j) T t ht he

theorem lane_zero_latency (c : BusLogicalChecked) (inputs : Inputs)
    (j : Fin c.output.length) (T t : Nat) (ht : t ≤ T) (hL : c.latency = 0) :
    CombinationalContract c inputs j t (laneAt c inputs j T t) := by
  have h := lane_correct c inputs j T t ht
  simpa [LaneContract,origin,hL] using h

theorem lane_prefix (c : BusLogicalChecked) (inputs : Inputs) (j : Fin c.output.length)
    (T U t : Nat) (ht : t ≤ T) (hu : t ≤ U) :
    laneAt c inputs j T t = laneAt c inputs j U t :=
  pipeline_prefix c.latency (some ⟨outputType c j,0⟩)
    ((compileLane c j).evaluate (compile c) inputs) (laneService c inputs j) T U t ht hu

/-- The family origin is an admitted public-input clock at the exact required
service count. No comparison of payload values is used to identify an event. -/
theorem lane_origin_iff (c : BusLogicalChecked) (inputs : Inputs)
    (j : Fin c.output.length) (t n : Nat) (hL : 0 < c.latency) :
    origin c.latency (laneService c inputs j) t = some n ↔
      n < t ∧ laneService c inputs j n = true ∧
      serviceCount (laneService c inputs j) t =
        serviceCount (laneService c inputs j) (n + 1) + (c.latency - 1) :=
  origin_eq_some_iff c.latency hL (laneService c inputs j) t n

/-- Two observations of one admitted event have the same service count;
observations during a stall are holds rather than extra emissions. -/
theorem lane_no_service_duplication (c : BusLogicalChecked) (inputs : Inputs)
    (j : Fin c.output.length) (n s t : Nat) (hL : 0 < c.latency)
    (hs : origin c.latency (laneService c inputs j) s = some n)
    (ht : origin c.latency (laneService c inputs j) t = some n) :
    serviceCount (laneService c inputs j) s = serviceCount (laneService c inputs j) t :=
  origin_no_service_duplication c.latency hL (laneService c inputs j) n s t hs ht

theorem lane_service_order (c : BusLogicalChecked) (inputs : Inputs)
    (j : Fin c.output.length) (a b s t : Nat) (hL : 0 < c.latency)
    (hs : origin c.latency (laneService c inputs j) s = some a)
    (ht : origin c.latency (laneService c inputs j) t = some b)
    (hst : serviceCount (laneService c inputs j) s < serviceCount (laneService c inputs j) t) :
    a < b :=
  origin_service_order c.latency hL (laneService c inputs j) a b s t hs ht hst

/-- Under unbounded input service, every admitted lane event reaches an actual
execution prefix satisfying its independent bit-level input/output contract. -/
theorem lane_eventual (c : BusLogicalChecked) (inputs : Inputs)
    (j : Fin c.output.length) (n : Nat) (hL : 0 < c.latency)
    (hf : FairService (laneService c inputs j)) (hen : laneService c inputs j n = true) :
    ∃ t, n < t ∧ origin c.latency (laneService c inputs j) t = some n ∧
      CombinationalContract c inputs j n (laneAt c inputs j t t) := by
  obtain ⟨t,hnt,ho,hv⟩ := pipeline_eventual c.latency hL (some ⟨outputType c j,0⟩)
    ((compileLane c j).evaluate (compile c) inputs) (laneService c inputs j) hf n hen
  refine ⟨t,hnt,ho,?_⟩
  change laneAt c inputs j t t = _ at hv
  rw [hv]
  exact combinational_correct c inputs j n

/-- Every public output port agrees on overlapping finite execution prefixes,
including the misc port and absent out-of-range ports. -/
theorem run_prefix (c : BusLogicalChecked) (inputs : Inputs) (T U t port : Nat)
    (ht : t ≤ T) (hu : t ≤ U) :
    ((run c inputs T)[port]?.getD #[])[t]?.getD none =
      ((run c inputs U)[port]?.getD #[])[t]?.getD none := by
  cases port with
  | zero =>
    rw [run_data c inputs T t ht,run_data c inputs U t hu]
    unfold laneValues
    apply congrArg packOptional
    apply congrArg List.ofFn
    funext j
    exact lane_prefix c inputs j T U t ht hu
  | succ port =>
    cases port with
    | zero =>
      cases hm : c.misc with
      | false => simp [run,Circuit.run,compile,hm]
      | true =>
        rw [run_misc c inputs T t hm,run_misc c inputs U t hm]
        exact misc_prefix c.latency inputs.misc T U t ht hu
    | succ port => cases hm : c.misc <;> simp [run,Circuit.run,compile,hm]

/-- Both halves use the same public service history, including stalls. -/
theorem complex_enable_map (c : BusLogicalChecked) (hc : c.cmplx = true)
    (inputs : Inputs) (i j : Fin c.output.length) (pair : j.val / 2 = i.val / 2) :
    (compileLane c i).sourceEnable = i.val / 2 ∧
    (compileLane c j).sourceEnable = i.val / 2 ∧
    laneService c inputs i = serviceEvent c.componentCount (i.val / 2) c.enabled inputs.enable ∧
    laneService c inputs j = laneService c inputs i ∧
    ∀ t, origin c.latency (laneService c inputs i) t =
      origin c.latency (laneService c inputs j) t := by
  simp [compileLane,laneService,enableIndex,hc,pair]

/-- Under a stall, the misc wall clock and the data event clock can disagree.
Thus unconditional bus/misc alignment is not part of the source contract. -/
theorem misc_alignment_obstruction :
    origin 1 (fun t => decide (t = 0)) 2 = some 0 ∧
    origin 1 (fun _ => true) 2 = some 1 := by decide


namespace Mask

/-- Numeric classes of the resolved parent arguments, before num2str. -/
abbrev Classes := String → String

def measured (cls : String) (layout : ArrayLayout) (xs : List Int) : Value :=
  .array cls (shape (dimensions layout xs.length)) (xs.map Number.finite)

def defaults : Args :=
  [("drawing_revision",scalar 3),
   ("n_bits_a",row (List.replicate 8 8)),("bin_pt_a",scalar 3),("type_a",scalar 1),
   ("n_bits_b",row (List.replicate 8 4)),("bin_pt_b",scalar 3),("type_b",scalar 1),
   ("n_bits_out",scalar 8),("bin_pt_out",scalar 3),("type_out",scalar 1),
   ("logical_function",text "AND"),("csp_latency",scalar 1),("en",text "on"),
   ("cmplx",text "on"),("misc",text "on"),("align_bp",text "off")]

def callback (cls : Classes) (p : BusLogicalP) : Args :=
  [("logical_function",text p.operation), ("en",flag p.en),
   ("n_bits_a",measured (cls "n_bits_a") p.layouts.nBitsA p.nBitsA),
   ("bin_pt_a",measured (cls "bin_pt_a") p.layouts.binPtA p.binPtA),
   ("type_a",measured (cls "type_a") p.layouts.typeA p.typeA),
   ("n_bits_b",measured (cls "n_bits_b") p.layouts.nBitsB p.nBitsB),
   ("bin_pt_b",measured (cls "bin_pt_b") p.layouts.binPtB p.binPtB),
   ("type_b",measured (cls "type_b") p.layouts.typeB p.typeB),
   ("n_bits_out",measured (cls "n_bits_out") p.layouts.nBitsOut p.nBitsOut),
   ("bin_pt_out",measured (cls "bin_pt_out") p.layouts.binPtOut p.binPtOut),
   ("type_out",measured (cls "type_out") p.layouts.typeOut p.typeOut),
   ("csp_latency",.array (cls "csp_latency") [1,1] [.finite p.latency]),
   ("cmplx",flag p.cmplx),("align_bp",flag p.alignBP),("misc",flag p.misc)]

def withDefaults (d a : Args) := ("defaults",pairs d)::a
def parentArgs (cls : Classes) (p : BusLogicalP) := withDefaults defaults (callback cls p)

theorem mask_defaults :
    libraryDefaults = ⟨[],[3],[1],[4],[3],[1],[8],[3],[1],1,true,true,true,true,"AND",{}⟩ ∧
    initializerDefaults =
      ⟨[8,8,8,8,8,8,8,8],[3],[1],[4,4,4,4,4,4,4,4],[3],[1],[8],[3],[1],1,
        true,true,true,false,"AND",{}⟩ ∧
    defaults = [("drawing_revision",scalar 3),
      ("n_bits_a",row initializerDefaults.nBitsA),("bin_pt_a",row [3]),("type_a",scalar 1),
      ("n_bits_b",row initializerDefaults.nBitsB),("bin_pt_b",row [3]),("type_b",row [1]),
      ("n_bits_out",scalar 8),("bin_pt_out",row [3]),("type_out",row [1]),
      ("logical_function",text "AND"),("csp_latency",scalar 1),("en",text "on"),
      ("cmplx",text "on"),("misc",text "on"),("align_bp",text "off")] :=
  ⟨rfl,rfl,rfl⟩

theorem callback_order (f : Classes) (p : BusLogicalP) :
    let a := fun k l xs => Value.array (f k) (shape (dimensions l (List.length xs)))
      (xs.map Number.finite)
    parentArgs f p =
     [("defaults",pairs defaults),("logical_function",text p.operation),
      ("en",text (if p.en then "on" else "off")),
      ("n_bits_a",a "n_bits_a" p.layouts.nBitsA p.nBitsA),
      ("bin_pt_a",a "bin_pt_a" p.layouts.binPtA p.binPtA),
      ("type_a",a "type_a" p.layouts.typeA p.typeA),
      ("n_bits_b",a "n_bits_b" p.layouts.nBitsB p.nBitsB),
      ("bin_pt_b",a "bin_pt_b" p.layouts.binPtB p.binPtB),
      ("type_b",a "type_b" p.layouts.typeB p.typeB),
      ("n_bits_out",a "n_bits_out" p.layouts.nBitsOut p.nBitsOut),
      ("bin_pt_out",a "bin_pt_out" p.layouts.binPtOut p.binPtOut),
      ("type_out",a "type_out" p.layouts.typeOut p.typeOut),
      ("csp_latency",.array (f "csp_latency") [1,1] [.finite p.latency]),
      ("cmplx",text (if p.cmplx then "on" else "off")),
      ("align_bp",text (if p.alignBP then "on" else "off")),
      ("misc",text (if p.misc then "on" else "off"))] := rfl

theorem measured_vectors (c : String) (x : Int) (xs : List Int) :
    measured c .column [x] = measured c .row [x] ∧
    measured c .column (x::xs) = .array c [xs.length+1,1] ((x::xs).map Number.finite) ∧
    measured c .row (x::xs) = .array c [1,xs.length+1] ((x::xs).map Number.finite) :=
  ⟨rfl,rfl,rfl⟩

def expandDefaults : Args :=
  [("mode",text "divisions of equal size"),("outputNum",scalar 2),
   ("outputWidth",scalar 8),("outputBinaryPt",scalar 7),("outputArithmeticType",scalar 1),
   ("outputToWorkspace",text "off"),("variablePrefix",text "out"),
   ("outputToModelAsWell",text "off"),("block_version",scalar 1),("draw_version",scalar 3)]

def createArgs (n : Nat) : Args :=
  withDefaults [("inputNum",scalar 2)] [("inputNum",scalar n)]

def expandArgs (equal : Bool) (count w b a : Value) : Args :=
  withDefaults expandDefaults
    [("mode",text (if equal then "divisions of equal size" else "divisions of arbitrary size")),
     ("outputNum",count),("outputWidth",w),("outputBinaryPt",b),("outputArithmeticType",a),
     ("show_format",text "on"),("outputToWorkspace",text "off"),
     ("variablePrefix",text ""),("outputToModelAsWell",text "on")]

def typeCode (t : Ty) : Int := if t.bool then 2 else if t.arith = .signed then 1 else 0

/-- The arbitrary-mode child inherits outputNum on reuse. Only this field
does not come from the parent. Evaluated bracket literals produce doubles. -/
def dataArgs (ts : List Ty) (prior : Option Value) :=
  expandArgs false (prior.getD (scalar 2)) (row (ts.map fun t => t.w))
    (row (ts.map (·.bp))) (row (ts.map typeCode))

def enableArgs (n : Nat) := expandArgs true (scalar n) (scalar 1) (scalar 0) (scalar 2)

theorem child_defaults :
    expandDefaults = [("mode",text "divisions of equal size"),("outputNum",scalar 2),
      ("outputWidth",scalar 8),("outputBinaryPt",scalar 7),("outputArithmeticType",scalar 1),
      ("outputToWorkspace",text "off"),("variablePrefix",text "out"),
      ("outputToModelAsWell",text "off"),("block_version",scalar 1),("draw_version",scalar 3)] ∧
    (∀ n, createArgs n = [("defaults",cellRow [text "inputNum",scalar 2]),
      ("inputNum",.array "double" [1,1] [.finite n])]) := ⟨rfl,fun _ => rfl⟩

theorem callback_classes (ts : List Ty) (prior : Option Value) (n : Nat) :
    let tail := [("show_format",text "on"),("outputToWorkspace",text "off"),
      ("variablePrefix",Value.array "char" [0,0] []),("outputToModelAsWell",text "on")]
    dataArgs ts prior =
      [("defaults",pairs expandDefaults),("mode",text "divisions of arbitrary size"),
       ("outputNum",prior.getD (.array "double" [1,1] [.finite 2])),
       ("outputWidth",row (ts.map fun t => Int.ofNat t.w)),
       ("outputBinaryPt",row (ts.map fun t => t.bp)),
       ("outputArithmeticType",row (ts.map fun t =>
         if t.bool then 2 else if t.arith = .signed then 1 else 0))] ++ tail ∧
    enableArgs n = [("defaults",pairs expandDefaults),("mode",text "divisions of equal size"),
       ("outputNum",.array "double" [1,1] [.finite n]),("outputWidth",scalar 1),
       ("outputBinaryPt",scalar 0),("outputArithmeticType",scalar 2)] ++ tail := ⟨rfl,rfl⟩

theorem evaluated_classes (xs : List Int) (s : String) (a : Args) :
    row xs = .array "double" [1,xs.length] (xs.map Number.finite) ∧
    scalar 0 = .array "double" [1,1] [.finite 0] ∧
    className (text s) = "char" ∧
    pairs a = .cell [1,(a.flatMap fun kv => [text kv.1,kv.2]).length]
      ((a.flatMap fun kv => [text kv.1,kv.2]).foldr Value.cons .nil) := ⟨rfl,rfl,rfl,rfl⟩

end Mask

namespace Drawing
open Mask

structure Node where
  name : String
  source : String
  parameters : List (String × String)

abbrev Wire := String × Nat × String × Nat

structure Net where
  nodes : List Node
  wires : List Wire

def unionNet (nets : List Net) : Net := ⟨nets.flatMap (·.nodes),nets.flatMap (·.wires)⟩

def portName (count k : Nat) :=
  (if k = count then "msb_" else "") ++ (if k = 1 then "lsb_" else "") ++ s!"out{k}"

def splitLane (ts : List Ty) (t : Ty) (i : Nat) : Net :=
  let k := ts.length - i
  let slice := s!"slice{k}"
  let reinterpret := s!"reinterpret{k}"
  let out := portName ts.length k
  let cast : Node := ⟨reinterpret,"xbsIndex_r4/Reinterpret",
    [("force_arith_type","on"),("arith_type",if t.arith = .signed then "Signed  (2's comp)" else "Unsigned"),
     ("force_bin_pt","on"),("bin_pt",toString t.bp)]⟩
  ⟨[⟨slice,"xbsIndex_r4/Slice",[("boolean_output",if t.bool then "on" else "off"),
      ("nbits",toString t.w),("bit1",toString (-(sliceOffset ts i : Int))),
      ("base1","MSB of Input"),("mode","Upper Bit Location + Width")]⟩] ++
    (if t.bool then [] else [cast]) ++ [⟨out,"built-in/outport",[("Port",toString (i+1))]⟩],
   [("bus_in",1,slice,1)] ++
    (if t.bool then [(slice,1,out,1)] else [(slice,1,reinterpret,1),(reinterpret,1,out,1)])⟩

def expandNet (ts : List Ty) := unionNet
  (⟨[⟨"bus_in","built-in/inport",[]⟩],[]⟩ :: ts.zipIdx.map fun (t,i) => splitLane ts t i)

theorem expand_inventory (ts : List Ty) :
    (expandNet ts).nodes = ⟨"bus_in","built-in/inport",[]⟩ ::
      ts.zipIdx.flatMap (fun x => (splitLane ts x.1 x.2).nodes) ∧
    (expandNet ts).wires = ts.zipIdx.flatMap (fun x => (splitLane ts x.1 x.2).wires) := by
  simp [expandNet,unionNet,List.flatMap_map]

theorem split_routing (ts : List Ty) (t : Ty) (i : Nat) :
    let k := ts.length - i
    let s := "slice" ++ toString k
    let r := "reinterpret" ++ toString k
    let out := (if k = ts.length then "msb_" else "") ++
      (if k = 1 then "lsb_" else "") ++ ("out" ++ toString k)
    splitLane ts t i =
      ⟨[⟨s,"xbsIndex_r4/Slice",
         [("boolean_output",if t.bool then "on" else "off"),("nbits",toString t.w),
          ("bit1",toString (-Int.ofNat ((ts.map Ty.w).take i).sum)),
          ("base1","MSB of Input"),("mode","Upper Bit Location + Width")]⟩] ++
        (if t.bool then [] else [⟨r,"xbsIndex_r4/Reinterpret",
          [("force_arith_type","on"),("arith_type",if t.arith = .signed then "Signed  (2's comp)" else "Unsigned"),
           ("force_bin_pt","on"),("bin_pt",toString t.bp)]⟩]) ++
        [⟨out,"built-in/outport",[("Port",toString (i+1))]⟩],
       [("bus_in",1,s,1)] ++ (if t.bool then [(s,1,out,1)] else [(s,1,r,1),(r,1,out,1)])⟩ := rfl

def packLane (n i : Nat) : Net :=
  let input := s!"in{i+1}"
  let r := s!"reinterpret{i+1}"
  ⟨[⟨input,"built-in/inport",[]⟩,⟨r,"xbsIndex_r4/Reinterpret",
      [("force_arith_type","on"),("arith_type","Unsigned"),("force_bin_pt","on"),("bin_pt","0")]⟩],
    [(input,1,r,1), if n > 1 then (r,1,"concatenate",i+1) else (r,1,"bus_out",1)]⟩

def createNet (n : Nat) := unionNet
  (⟨[⟨"bus_out","built-in/outport",[]⟩] ++
      (if n > 1 then [⟨"concatenate","xbsIndex_r4/Concat",[("num_inputs",toString n)]⟩] else []),
    if n > 1 then [("concatenate",1,"bus_out",1)] else []⟩ :: (List.range n).map (packLane n))

theorem create_inventory (n : Nat) :
    (createNet n).nodes = ([⟨"bus_out","built-in/outport",[]⟩] ++
      (if n > 1 then [⟨"concatenate","xbsIndex_r4/Concat",[("num_inputs",toString n)]⟩] else [])) ++
      (List.range n).flatMap (fun i => (packLane n i).nodes) ∧
    (createNet n).wires = (if n > 1 then [("concatenate",1,"bus_out",1)] else []) ++
      (List.range n).flatMap (fun i => (packLane n i).wires) := by
  simp [createNet,unionNet,List.flatMap_map]

theorem pack_routing (n i : Nat) :
    let r := "reinterpret" ++ toString (i+1)
    let a := "in" ++ toString (i+1)
    packLane n i =
      ⟨[⟨a,"built-in/inport",[]⟩,⟨r,"xbsIndex_r4/Reinterpret",
       [("force_arith_type","on"),("arith_type","Unsigned"),("force_bin_pt","on"),("bin_pt","0")]⟩],
       [(a,1,r,1),if n > 1 then (r,1,"concatenate",i+1) else (r,1,"bus_out",1)]⟩ := rfl

def logicNet (i : Nat) (p : LaneProgram) : Net :=
  let name := s!"logical{i+1}"
  ⟨[⟨name,"xbsIndex_r4/Logical",logicalParameters p⟩],
   [("a_debus",p.sourceA+1,name,1),("b_debus",p.sourceB+1,name,2)] ++
   (if p.enabled then [("en_debus",p.sourceEnable+1,name,3)] else []) ++
   [(name,1,"bussify",i+1)]⟩

theorem logic_routing (c : BusLogicalChecked) (j : Fin c.output.length) :
    let name := "logical" ++ toString (j.val+1)
    let t := c.output.get j
    logicNet j.val (compileLane c j) =
      ⟨[⟨name,"xbsIndex_r4/Logical",
        [("inputs","2"),("logical_function",c.operation.str),("latency",toString c.latency),
         ("en",if c.enabled then "on" else "off"),("precision","User Defined"),
         ("arith_type",if t.arith = .signed then "Signed" else "Unsigned"),
         ("align_bp",if c.alignBP then "on" else "off"),("n_bits",toString t.w),
         ("bin_pt",toString t.bp)]⟩],
       [("a_debus",j.val % c.a.length+1,name,1),("b_debus",j.val % c.b.length+1,name,2)] ++
       (if c.enabled then [("en_debus",(if c.cmplx then j.val/2 else j.val)+1,name,3)] else []) ++
       [(name,1,"bussify",j.val+1)]⟩ := rfl

def fixedNet (c : BusLogicalChecked) : Net :=
  let out := "a " ++ c.operation.str ++ " b"
  let input := fun (name : String) (n : Nat) =>
    Node.mk name "built-in/inport" [("Port",toString n)]
  let split := fun name => Node.mk name "casper_library_flow_control/bus_expand" []
  ⟨[input "a" 1,input "b" 2] ++ (if c.enabled then [input "en" 3] else []) ++
    (if c.misc then [input "misci" (if c.enabled then 4 else 3)] else []) ++
    [split "a_debus",split "b_debus"] ++ (if c.enabled then [split "en_debus"] else []) ++
    (if c.misc then [⟨"dmisc","xbsIndex_r4/Delay",[("latency",toString c.latency)]⟩] else []) ++
    [⟨"bussify","casper_library_flow_control/bus_create",[]⟩,⟨out,"built-in/outport",[("Port","1")]⟩] ++
    (if c.misc then [⟨"misco","built-in/outport",[("Port","2")]⟩] else []),
   [("a",1,"a_debus",1),("b",1,"b_debus",1)] ++
    (if c.enabled then [("en",1,"en_debus",1)] else []) ++
    [("bussify",1,out,1)] ++
    (if c.misc then [("misci",1,"dmisc",1),("dmisc",1,"misco",1)] else [])⟩

def top (c : BusLogicalChecked) :=
  unionNet (fixedNet c :: List.ofFn fun j => logicNet j.val (compileLane c j))

theorem top_inventory (c : BusLogicalChecked) :
    let name := "a " ++ c.operation.str ++ " b"
    let ops := List.ofFn (fun j => logicNet j.val (compileLane c j))
    (top c).nodes =
      [⟨"a","built-in/inport",[("Port","1")]⟩,⟨"b","built-in/inport",[("Port","2")]⟩] ++
      (if c.enabled then [⟨"en","built-in/inport",[("Port","3")]⟩] else []) ++
      (if c.misc then [⟨"misci","built-in/inport",[("Port",if c.enabled then "4" else "3")]⟩] else []) ++
      [⟨"a_debus","casper_library_flow_control/bus_expand",[]⟩,
       ⟨"b_debus","casper_library_flow_control/bus_expand",[]⟩] ++
      (if c.enabled then [⟨"en_debus","casper_library_flow_control/bus_expand",[]⟩] else []) ++
      (if c.misc then [⟨"dmisc","xbsIndex_r4/Delay",[("latency",toString c.latency)]⟩] else []) ++
      [⟨"bussify","casper_library_flow_control/bus_create",[]⟩,
       ⟨name,"built-in/outport",[("Port","1")]⟩] ++
      (if c.misc then [⟨"misco","built-in/outport",[("Port","2")]⟩] else []) ++
      ops.flatMap Net.nodes ∧
    (top c).wires =
      [("a",1,"a_debus",1),("b",1,"b_debus",1)] ++
      (if c.enabled then [("en",1,"en_debus",1)] else []) ++ [("bussify",1,name,1)] ++
      (if c.misc then [("misci",1,"dmisc",1),("dmisc",1,"misco",1)] else []) ++
      ops.flatMap Net.wires := by
  dsimp only
  cases he : c.enabled <;> simp only [top,unionNet,List.flatMap_cons,fixedNet,he] <;> exact ⟨rfl,trivial⟩

theorem compiled_inventory (c : BusLogicalChecked) :
    compile c = ⟨c.a.map (·.val.ty),c.b.map (·.val.ty),c.componentCount,
      List.ofFn (fun j : Fin c.output.length =>
        ⟨j.val % c.a.length,j.val % c.b.length,if c.cmplx then j.val/2 else j.val,
         c.output.get j,c.operation,c.latency,c.enabled,c.alignBP⟩),c.misc,c.latency⟩ ∧
    inputNames c = ["a","b"] ++ (if c.enabled then ["en"] else []) ++
      (if c.misc then ["misci"] else []) ∧
    outputNames c = ["a " ++ c.operation.str ++ " b"] ++ (if c.misc then ["misco"] else []) :=
  ⟨rfl,rfl,rfl⟩

structure Child where
  name : String
  args : Args
  exactCheck : Bool
  body : Net

structure Instance where
  child : Child
  cache : Saved

structure Graph where
  parent : Net
  children : List Instance

def prior (g : Graph) (name : String) := g.children.find? fun s => s.child.name == name

def inherited (g : Graph) (name : String) := (prior g name).bind fun s =>
  s.child.args.lookup "outputNum"

def children (c : BusLogicalChecked) (g : Graph) : List Child :=
  let n := (compile c).enableWidth
  let a := (compile c).aFormats
  let b := (compile c).bFormats
  [⟨"a_debus",dataArgs a (inherited g "a_debus"),true,expandNet a⟩,
   ⟨"b_debus",dataArgs b (inherited g "b_debus"),true,expandNet b⟩] ++
  (if c.enabled then [⟨"en_debus",enableArgs n,true,
    expandNet (List.replicate n {w := 1, bool := true})⟩] else []) ++
  [⟨"bussify",createArgs c.output.length,false,createNet c.output.length⟩]

theorem child_inventory (c : BusLogicalChecked) (g : Graph) :
    children c g =
      [⟨"a_debus",dataArgs c.aFormats ((prior g "a_debus").bind fun s => s.child.args.lookup "outputNum"),
        true,expandNet c.aFormats⟩,
       ⟨"b_debus",dataArgs c.bFormats ((prior g "b_debus").bind fun s => s.child.args.lookup "outputNum"),
        true,expandNet c.bFormats⟩] ++
      (if c.enabled then [⟨"en_debus",enableArgs c.componentCount,true,
        expandNet (List.replicate c.componentCount {w := 1, bool := true})⟩] else []) ++
      [⟨"bussify",createArgs c.output.length,false,createNet c.output.length⟩] := rfl

def install (hash : Hash) (lib : Bool) (g : Graph) (d : Child) : Instance :=
  let fresh := Instance.mk d (save hash lib d.args)
  match prior g d.name with
  | none => fresh
  | some s =>
    if (if d.exactCheck then sameExact else sameState) hash s.cache d.args then
      ⟨{d with body := s.child.body},s.cache⟩
    else fresh

def draw (hash : Hash) (lib : Bool) (c : BusLogicalChecked) (g : Graph) : Graph :=
  ⟨top c,(children c g).map (install hash lib g)⟩

theorem independent_children (h : Hash) (lib : Bool) (g : Graph) (c : BusLogicalChecked)
    (d : Child) :
    draw h lib c g = ⟨top c,(children c g).map (install h lib g)⟩ ∧
    install h lib g d =
      match g.children.find? (fun s => s.child.name == d.name) with
      | none => ⟨d,save h lib d.args⟩
      | some old =>
        if (if d.exactCheck then sameExact h old.cache d.args else sameState h old.cache d.args)
        then ⟨{d with body := old.child.body},old.cache⟩
        else ⟨d,save h lib d.args⟩ := by
  refine ⟨rfl,?_⟩
  unfold install prior
  cases d.exactCheck <;> rfl

end Drawing
end Casper.BusLogical

namespace Casper.BusLogical
namespace Simulink
open Casper.Simulink Casper.HW

open Casper.Blocks

variable (c : BusLogicalChecked) (miscTy : Ty)

def inputs : Ports :=
  { join (single (packed (totalWidth c.aFormats)))
      (join (single (packed (totalWidth c.bFormats)))
        (join (bus (Fin c.enabled.toNat) (packed c.componentCount))
          (bus (Fin c.misc.toNat) miscTy))) with hasSync := !c.enabled || c.latency == 0 }

def outputs : Ports :=
  { join (single (packed (totalWidth c.output))) (bus (Fin c.misc.toNat) miscTy)
    with hasSync := !c.enabled || c.latency == 0 }

def encode (x : Stream (inputs c miscTy)) : Inputs :=
  ⟨fun t => some ((x t).tv (.inl ())),
   fun t => some ((x t).tv (.inr (.inl ()))),
   fun t => if h : 0 < c.enabled.toNat then
     some ((x t).tv (.inr (.inr (.inl ⟨0, h⟩)))) else none,
   fun t => if h : 0 < c.misc.toNat then
     some ((x t).tv (.inr (.inr (.inr ⟨0, h⟩)))) else none⟩

def decode (x : Stream (inputs c miscTy)) (t : Nat) (data side : Option TV) :
    PortFrame (outputs c miscTy) :=
  ⟨fun i => Bridge.unpack ((outputs c miscTy).ty i)
    (Sum.elim (fun _ => data) (fun _ => side) i), shift c.latency false (pulses x) t⟩

def block : SimulinkBlock (inputs c miscTy) (outputs c miscTy) :=
  ⟨fun x t =>
    let ys := run c (encode c miscTy x) t
    decode c miscTy x t ((ys[0]?.getD #[])[t]?.getD none) ((ys[1]?.getD #[])[t]?.getD none)⟩

theorem spec (x : Stream (inputs c miscTy)) (t : Nat) :
    ∃ data side, DataContract c (encode c miscTy x) t data ∧
      (c.misc = true → MiscContract c.latency (encode c miscTy x).misc t side) ∧
      (block c miscTy).run x t = decode c miscTy x t data side := by
  obtain ⟨hd, hm⟩ := complete_contract c (encode c miscTy x) t t le_rfl
  exact ⟨_, _, hd, hm, rfl⟩

theorem sync (h : c.enabled = false ∨ c.latency = 0) :
    SyncContract (block c miscTy) c.latency := by
  have hs : (!c.enabled || c.latency == 0) = true := by simp [h]
  refine ⟨hs, hs, fun x => ?_⟩
  funext t
  simp only [pulses, PortFrame.sync, block, decode, outputs, inputs, hs, Bool.true_and]

end Simulink
end Casper.BusLogical
