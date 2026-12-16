import CasperLean.Blocks.BusConstantProofs
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Public value contract, stated without either interpreter. In addition to
the exact packed integer, every indexed source field is recovered separately. -/
def BusConstantWord (ls : List BusConstantLane) (y : TV) : Prop :=
  y.ty = {w := (ls.map fun l => l.numeric.width).sum} ∧
  y.bits = Casper.concat (ls.map fun l => (busConstantBits l, l.numeric.width)) ∧
  y.bits < 2^(ls.map fun l => l.numeric.width).sum ∧
  y.val = (y.bits : ℤ) ∧
  ∀ i (hi : i < ls.length),
    Casper.field (ls.map fun l => l.numeric.width) y.bits i = busConstantBits ls[i]

theorem busConstant_word (ls : List BusConstantLane) :
    BusConstantWord ls (busConstantOutput ls) := by
  have hf : Casper.Fits (ls.map fun l => (busConstantBits l, l.numeric.width)) := by
    intro p hp
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    exact busConstant_bits_lt l
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · simpa [busConstantOutput, List.map_map, Function.comp_def] using Casper.concat_lt _ hf
  · simp [busConstantOutput, TV.val, ofBits]
  · intro i hi
    have h := Casper.field_concat _ hf i (by simpa using hi)
    simpa [busConstantOutput, List.map_map, Function.comp_def] using h

/-- Bit identity for every field and every bit, at its MSB-first source offset.
Equal payloads cannot conceal a permutation because the index is explicit. -/
theorem busConstant_bit_order (ls : List BusConstantLane) (i : ℕ) (hi : i < ls.length)
    (j : ℕ) (hj : j < (ls[i]).numeric.width) :
    (busConstantOutput ls).bits.testBit
      (((ls.map fun l => l.numeric.width).drop (i+1)).sum + j) =
      (busConstantBits ls[i]).testBit j := by
  have h := congrArg (fun n : ℕ => n.testBit j) ((busConstant_word ls).2.2.2.2 i hi)
  unfold Casper.field at h
  rw [Nat.testBit_mod_two_pow] at h
  have hget : (ls.map fun l => l.numeric.width).getD i 0 = (ls[i]).numeric.width := by
    simp [List.getD_eq_getElem?_getD, hi]
  rw [hget] at h
  simpa [Nat.testBit_div_two_pow, hj, Nat.add_comm] using h

/-- Exact represented Constant metadata; integer rendering has the documented
frontend boundary and no optional controls are introduced. -/
theorem busConstant_primitive_parameters (l : BusConstantLane) :
    (busConstantPrimitive l).kind = "xbsIndex_r4/Constant" ∧
    (busConstantPrimitive l).params =
      [("const", l.request.valueText), ("arith_type", l.request.kind.text),
       ("n_bits", toString l.request.nBits), ("bin_pt", toString l.request.binPt),
       ("explicit_period", "on"), ("period", "1")] ∧
    (busConstantPrimitive l).arity = 0 ∧ (busConstantPrimitive l).outPorts = 1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem busConstant_node_count (ls : List BusConstantLane) :
    (busConstantCircuit ls).blocks.length = ls.length+2 := by
  simp [busConstantCircuit]

theorem busConstant_drawing_node_count (ls : List BusConstantLane) :
    (busConstantDrawing ls).blocks.length =
      if ls.isEmpty then 0 else ls.length+2 := by
  by_cases h : ls.isEmpty <;>
    simp [busConstantDrawing, h, busConstantEmpty, busConstant_node_count]

theorem busConstant_empty_structure :
    busConstantEmpty.blocks = [] ∧ busConstantEmpty.wires = [] := ⟨rfl, rfl⟩

/-- The represented structure contains exactly constant wrappers, the actual
bus_create child, and dout; in particular there are no input or control nodes. -/
theorem busConstant_nodes (ls : List BusConstantLane) (i : ℕ) (p : Prim)
    (h : (i,p) ∈ (busConstantCircuit ls).blocks) :
    (∃ l ∈ ls, p = busConstantPrimitive l) ∨ p = bussifyPrim ls.length ∨ p = .outport 1 := by
  simp only [busConstantCircuit, indexedDrawing, List.mem_map] at h
  obtain ⟨j, hj, he⟩ := h
  have hp : p = indexedPrim (busConstantPrims ls) j := by
    exact (congrArg Prod.snd he).symm
  rw [hp]
  have hj' : j < (busConstantPrims ls).size := List.mem_range.mp hj
  have hm : indexedPrim (busConstantPrims ls) j ∈ (busConstantPrims ls).toList := by
    simp only [indexedPrim, Array.getElem?_eq_getElem hj', Option.getD_some]
    exact Array.getElem_mem_toList hj'
  simp only [busConstantPrims, Array.toList_append,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm
  · obtain ⟨l, hl, he⟩ := List.mem_map.mp hm
    exact Or.inl ⟨l, hl, he.symm⟩
  · exact Or.inr hm

theorem busConstant_interface (ls : List BusConstantLane) (i : ℕ) (p : Prim)
    (h : (i,p) ∈ (busConstantCircuit ls).blocks) :
    p.stateful = false ∧ p.latency = 0 ∧ (∀ n, p ≠ .inport n) ∧
      (∀ n, p = .outport n → n = 1) := by
  rcases busConstant_nodes ls i p h with ⟨l, hl, rfl⟩ | rfl | rfl <;>
    simp [busConstantPrimitive, bussifyPrim, Prim.stateful, Prim.latency]

theorem busConstant_drawing_interface (ls : List BusConstantLane) (i : ℕ) (p : Prim)
    (h : (i,p) ∈ (busConstantDrawing ls).blocks) :
    p.stateful = false ∧ p.latency = 0 ∧ (∀ n, p ≠ .inport n) ∧
      (∀ n, p = .outport n → n = 1) := by
  by_cases he : ls.isEmpty
  · simp [busConstantDrawing, he, busConstantEmpty] at h
  · apply busConstant_interface ls i p
    simpa [busConstantDrawing, he] using h

/-- Complete output arrays, hence unconditional production from clock zero
through every finite horizon. Inputs (even malformed optional arrays) are ignored. -/
theorem busConstant_complete (ls : List BusConstantLane)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (busConstantDrawing ls).run ins T = busConstantSpec ls T ∧
    BusConstantWord ls (busConstantOutput ls) :=
  ⟨busConstant_run ls ins T, busConstant_word ls⟩

theorem busConstant_productive (ls : List BusConstantLane) (hn : 0 < ls.length)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    (((busConstantDrawing ls).run ins T)[0]?.bind (·[t]?)).getD none =
      some (busConstantOutput ls) := by
  rw [busConstant_run]
  have he : ls.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos hn)
  simp [busConstantSpec, he, show t < T+1 by omega]

theorem busConstant_output_shape (ls : List BusConstantLane) (hn : 0 < ls.length)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    ((busConstantDrawing ls).run ins T).size = 1 ∧
    (((busConstantDrawing ls).run ins T)[0]?.getD #[]).size = T+1 := by
  rw [busConstant_run]
  have he : ls.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos hn)
  simp [busConstantSpec, he]

/-- A finite-prefix-consistent unbounded stream: increasing the horizon or
changing any external array never changes an already produced sample. -/
theorem busConstant_prefix_consistent (ls : List BusConstantLane) (hn : 0 < ls.length)
    (ins other : Array (Array (Option TV))) (T U t : ℕ) (ht : t ≤ T) (hu : t ≤ U) :
    (((busConstantDrawing ls).run ins T)[0]?.bind (·[t]?)).getD none =
    (((busConstantDrawing ls).run other U)[0]?.bind (·[t]?)).getD none := by
  rw [busConstant_productive ls hn ins T t ht, busConstant_productive ls hn other U t hu]

/-- Output-event identity is the clock index itself: there is exactly one slot
per index and no startup, drain, enable, service, or fairness condition. -/
theorem busConstant_event_presence (ls : List BusConstantLane) (hn : 0 < ls.length)
    (ins : Array (Array (Option TV))) (T t : ℕ) :
    (((busConstantDrawing ls).run ins T)[0]?.bind (·[t]?)).getD none =
      if t ≤ T then some (busConstantOutput ls) else none := by
  rw [busConstant_run]
  have he : ls.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos hn)
  by_cases ht : t ≤ T <;> simp [busConstantSpec, he, ht, show (t < T+1 ↔ t ≤ T) by omega]

@[simp] theorem busConstantResolve_length (rs : List BusConstantRequest)
    (numeric : ℕ → BusConstantNumeric) :
    (busConstantResolve rs numeric).length = rs.length := by simp [busConstantResolve]

theorem busConstantResolve_requests (rs : List BusConstantRequest)
    (numeric : ℕ → BusConstantNumeric) :
    (busConstantResolve rs numeric).map (·.request) = rs := by
  simp [busConstantResolve, List.map_map, Function.comp_def]

/-- Source-to-model assembly preserves each request at its original lane index. -/
theorem busConstantResolve_lane (rs : List BusConstantRequest)
    (numeric : ℕ → BusConstantNumeric) (i : ℕ) (hi : i < rs.length) :
    (busConstantResolve rs numeric)[i]'(by simpa using hi) = ⟨rs[i], numeric i⟩ := by
  simp [busConstantResolve]

/-- Principal full-entry theorem. Its only premise is successful source planning;
numeric widths/BPs/raw codes are arbitrary explicit resolved parameters. No child
correctness, output contract, solver result, or run/eval equivalence is assumed. -/
theorem busConstant_full_complete (p : BusConstantP) (numeric : ℕ → BusConstantNumeric)
    (rs : List BusConstantRequest) (hp : busConstantPlan p = .draw rs)
    (ins : Array (Array (Option TV))) (fuel T : ℕ) :
    Netlist.sem fuel (busConstantFull p numeric) ins T =
      #[Array.replicate (T+1) (some (busConstantOutput (busConstantResolve rs numeric)))] ∧
    BusConstantWord (busConstantResolve rs numeric)
      (busConstantOutput (busConstantResolve rs numeric)) := by
  have hn : 0 < (busConstantResolve rs numeric).length := by
    simpa using (busConstantPlan_draw_length p rs hp).2
  refine ⟨?_, busConstant_word _⟩
  simp only [busConstantFull, hp, Netlist.sem]
  rw [busConstant_run]
  have he := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos hn)
  simp [busConstantSpec, he]

/-- Exhaustive normalized initialization, with both validation errors. -/
theorem busConstant_configuration_coverage (p : BusConstantP)
    (numeric : ℕ → BusConstantNumeric) (ins : Array (Array (Option TV))) (fuel T : ℕ) :
    (busConstantPlan p = .empty ∧ busConstantFull p numeric = .ok busConstantEmpty ∧
      Netlist.sem fuel (busConstantFull p numeric) ins T = #[]) ∨
    (busConstantPlan p = .dimensionError ∧ ∃ e, busConstantFull p numeric = .error e) ∨
    (∃ i e, busConstantPlan p = .arithError i ∧ busConstantFull p numeric = .error e) ∨
    ∃ rs, busConstantPlan p = .draw rs ∧ 0 < rs.length ∧
      Netlist.sem fuel (busConstantFull p numeric) ins T =
        #[Array.replicate (T+1) (some (busConstantOutput (busConstantResolve rs numeric)))] ∧
      BusConstantWord (busConstantResolve rs numeric)
        (busConstantOutput (busConstantResolve rs numeric)) := by
  rcases busConstantPlan_partition p with he | hu | ⟨i, ha⟩ | ⟨rs, hr⟩
  · left
    refine ⟨he, by simp [busConstantFull, he], ?_⟩
    simp [busConstantFull, he, Netlist.sem, busConstantEmpty, Netlist.run]
  · right; left
    exact ⟨hu, "conflicting component sizes",
      by simp [busConstantFull, hu]⟩
  · right; right; left
    exact ⟨i, _, ha, by rw [busConstantFull, ha]⟩
  · right; right; right
    exact ⟨rs, hr, (busConstantPlan_draw_length p rs hr).2,
      busConstant_full_complete p numeric rs hr ins fuel T⟩

/-- Requested negative metadata is retained; no toNat silently changes its
meaning. Its vendor elaboration is explicitly supplied as effective numeric data. -/
theorem busConstant_requested_metadata (r : BusConstantRequest) (n : BusConstantNumeric) :
    (busConstantPrimitive ⟨r,n⟩).params =
      [("const", r.valueText), ("arith_type", r.kind.text),
       ("n_bits", toString r.nBits), ("bin_pt", toString r.binPt),
       ("explicit_period", "on"), ("period", "1")] := rfl

/-- Parameterized nonzero productive witness at every positive lane count.
Each unsigned one-bit lane contributes one, from the first clock onwards. -/
def busConstantOnes (N : ℕ) : List BusConstantLane :=
  List.replicate N ⟨⟨"1",1,0,.unsigned⟩,⟨1,0,1⟩⟩

theorem busConstant_positive_witness (N : ℕ) (hN : 0 < N) (T t : ℕ) (ht : t ≤ T) :
    (((busConstantDrawing (busConstantOnes N)).run #[] T)[0]?.bind (·[t]?)).getD none =
      some (busConstantOutput (busConstantOnes N)) ∧
    (busConstantOutput (busConstantOnes N)).ty.w = N ∧
    0 < (busConstantOutput (busConstantOnes N)).bits := by
  refine ⟨busConstant_productive _ (by simpa [busConstantOnes] using hN) _ _ _ ht, ?_, ?_⟩
  · simp [busConstantOutput, busConstantOnes]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
    simp [busConstantOutput, busConstantOnes, List.replicate_succ, Casper.concat,
      busConstantBits, busConstantCode, busConstantSigned]

/-- Distinguishing arithmetic/ordering witness: signed -1 in two bits occupies
the high field, followed by unsigned 1 in three bits. Reversal would give 7. -/
theorem busConstant_sign_order_witness :
    busConstantOutput [⟨⟨"-1",2,0,.signed⟩,⟨2,0,-1⟩⟩,
      ⟨⟨"1",3,0,.unsigned⟩,⟨3,0,1⟩⟩] = ⟨{w:=5},25⟩ := by decide

theorem busConstant_saturation_witness :
    busConstantBits ⟨⟨"99",3,0,.signed⟩,⟨3,0,99⟩⟩ = 3 ∧
    busConstantBits ⟨⟨"-99",3,0,.signed⟩,⟨3,0,-99⟩⟩ = 4 ∧
    busConstantBits ⟨⟨"-1",3,0,.unsigned⟩,⟨3,0,-1⟩⟩ = 0 := by decide

/-- The one-lane bus_create path must erase all input type metadata. -/
theorem busConstant_single_metadata_witness :
    busConstantOutput [⟨⟨"-1",4,3,.signed⟩,⟨4,3,-8⟩⟩] = ⟨{w:=4},8⟩ ∧
    busConstantOutput [⟨⟨"1",16,14,.boolean⟩,⟨1,0,1⟩⟩] = ⟨{w:=1},1⟩ := by decide

/-- The positive-width hypothesis of decoded correctness is necessary for the
existing primitive's signed zero-width behavior. -/
theorem busConstant_zero_width_decode_obstruction :
    let l : BusConstantLane := ⟨⟨"-5",0,0,.signed⟩,⟨0,0,-5⟩⟩
    busConstantCode l = -1 ∧ busConstantBits l = 0 ∧
      (busConstantValue l).val = 0 := by decide

/-- An arbitrary resolved Boolean descriptor is not silently normalized to a
truth value. Whether a vendor admits it remains outside the resolved model. -/
theorem busConstant_boolean_resolution_witness :
    busConstantBits ⟨⟨"2",2,0,.boolean⟩,⟨2,0,2⟩⟩ = 2 := by decide

/-- All three arithmetic classes have nonzero productive histories at every
positive lane count; effective BP is unconstrained. Signed uses two bits so the
positive code one is representable, unsigned and Boolean use one bit. -/
def busConstantKindWitness (kind : BusConstantKind) (N : ℕ) (bp : ℤ) :
    List BusConstantLane :=
  let w : ℕ := if kind = .signed then 2 else 1
  List.replicate N ⟨⟨"1", w, bp, kind⟩, ⟨w, bp, 1⟩⟩

theorem busConstant_kind_productive (kind : BusConstantKind) (N : ℕ) (hN : 0 < N)
    (bp : ℤ) (T t : ℕ) (ht : t ≤ T) :
    (((busConstantDrawing (busConstantKindWitness kind N bp)).run #[] T)[0]?.bind
      (·[t]?)).getD none = some (busConstantOutput (busConstantKindWitness kind N bp)) ∧
    0 < (busConstantOutput (busConstantKindWitness kind N bp)).bits := by
  refine ⟨busConstant_productive _ (by simpa [busConstantKindWitness] using hN) _ _ _ ht, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  cases kind <;> simp [busConstantOutput, busConstantKindWitness,
    List.replicate_succ, Casper.concat, busConstantBits, busConstantCode, busConstantSigned]

/-- Concrete obstruction to inferring vendor numeric resolution from stored
parameter text: the formal resolved data are separate inputs. This is a boundary
witness, not a claim that both resolutions are accepted by the vendor. -/
theorem busConstant_resolution_not_inferred :
    let request : BusConstantRequest := ⟨"1", 8, 0, .unsigned⟩
    (⟨request, ⟨8,0,1⟩⟩ : BusConstantLane).request =
      (⟨request, ⟨8,0,2⟩⟩ : BusConstantLane).request ∧
    busConstantOutput [⟨request, ⟨8,0,1⟩⟩] ≠ busConstantOutput [⟨request, ⟨8,0,2⟩⟩] := by
  decide

/-- Optional vendor-resolution hypothesis: a non-Boolean lane is elaborated at
its requested (necessarily nonnegative) width and binary point; a Boolean lane
is one bit at BP 0. The principal theorems do not assume this; it only names
the faithful-format case so its width consequence can be used. -/
def BusConstantAsRequested (l : BusConstantLane) : Prop :=
  if l.request.kind = .boolean then l.numeric.width = 1 ∧ l.numeric.bp = 0
  else (l.numeric.width : ℤ) = l.request.nBits ∧ l.numeric.bp = l.request.binPt

/-- Requested effective width: one for Boolean, otherwise the source `n_bits`. -/
def busConstantRequestedWidth (r : BusConstantRequest) : ℤ :=
  if r.kind = .boolean then 1 else r.nBits

/-- Under faithful resolution, the packed output width is the sum of the
requested lane widths, in source order. -/
theorem busConstant_requested_width (ls : List BusConstantLane)
    (h : ∀ l ∈ ls, BusConstantAsRequested l) :
    ((busConstantOutput ls).ty.w : ℤ) =
      (ls.map fun l => busConstantRequestedWidth l.request).sum := by
  change (((ls.map fun l => l.numeric.width).sum : ℕ) : ℤ) = _
  induction ls with
  | nil => simp
  | cons l ls ih =>
    have hl : (l.numeric.width : ℤ) = busConstantRequestedWidth l.request := by
      have hr := h l (by simp)
      unfold BusConstantAsRequested at hr
      unfold busConstantRequestedWidth
      split_ifs at hr ⊢
      · simp [hr.1]
      · exact hr.1
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, hl, ht]

/-- A faithfully resolved non-Boolean lane cannot have a negative requested
width: such requests necessarily leave the faithful-resolution case. -/
theorem busConstant_requested_nonneg (l : BusConstantLane)
    (h : BusConstantAsRequested l) (hb : l.request.kind ≠ .boolean) :
    0 ≤ l.request.nBits := by
  unfold BusConstantAsRequested at h
  simp only [hb, ↓reduceIte] at h
  rw [← h.1]
  exact Int.natCast_nonneg _

/-- Source-entry form: after a successful plan, faithful resolution of every
drawn lane makes the output width the sum of the planned requested widths. -/
theorem busConstant_full_requested_width (rs : List BusConstantRequest)
    (numeric : ℕ → BusConstantNumeric)
    (h : ∀ l ∈ busConstantResolve rs numeric, BusConstantAsRequested l) :
    ((busConstantOutput (busConstantResolve rs numeric)).ty.w : ℤ) =
      (rs.map busConstantRequestedWidth).sum := by
  rw [busConstant_requested_width _ h]
  conv_rhs => rw [← busConstantResolve_requests rs numeric]
  rw [List.map_map]
  rfl

/-- The initializer fallback defaults, faithfully resolved, give a 17-bit word
(8 + 8 + 1) carrying signed 1 at BP 7, unsigned 1 and Boolean 1, MSB first. -/
theorem busConstant_initializer_defaults_witness :
    busConstantFull busConstantInitializerDefaults
      (fun i => if i = 0 then ⟨8,7,1⟩ else if i = 1 then ⟨8,0,1⟩ else ⟨1,0,1⟩) =
      .ok (busConstantDrawing
        [⟨⟨"1",8,7,.signed⟩,⟨8,7,1⟩⟩, ⟨⟨"1",8,0,.unsigned⟩,⟨8,0,1⟩⟩,
         ⟨⟨"1",1,0,.boolean⟩,⟨1,0,1⟩⟩]) ∧
    busConstantOutput
        [⟨⟨"1",8,7,.signed⟩,⟨8,7,1⟩⟩, ⟨⟨"1",8,0,.unsigned⟩,⟨8,0,1⟩⟩,
         ⟨⟨"1",1,0,.boolean⟩,⟨1,0,1⟩⟩] = ⟨{w:=17}, 515⟩ := by
  constructor
  · simp only [busConstantFull, busConstantPlan_initializer_defaults]
    rfl
  · decide


namespace BusConstant

/-- Reject nonvectors before consulting the existing drawing. Empty values
short-circuit every other descriptor check. -/
def build (print : Printer) (args : Args) (num : Nat → BusConstantNumeric) :
    Except String (Netlist Nat) :=
  let m := resolve args
  if m.values.data.isEmpty then .ok busConstantEmpty
  else if vectors m then busConstantFull (normalized print m) num
  else .error "Lane descriptors must be nonempty vectors"

structure Editor where
  cache : Saved
  graph : Netlist Nat

inductive Event where
  | reject (reason : String)
  | check | clear | munge | deleteLines | draw | clean | persist

/-- On interruption the mutable graph may be arbitrary. There is no rollback.
The success marker is cleared even before munge. -/
noncomputable def applyMask (print : Printer) (hash : Hash) (lib : Bool) (args : Args)
    (num : Nat → BusConstantNumeric) (old : Editor) (failure : Option (Netlist Nat)) :
    List Event × Editor := by
  classical
  exact match build print args num with
    | .error e => ([.reject e],old)
    | .ok g =>
      let ps := keyPairs print args
      if sameState hash old.cache ps then ([.check],old)
      else
        let start := [Event.check,.clear,.munge,.deleteLines]
        match failure with
        | some partialGraph => (start,⟨{old.cache with state := none},partialGraph⟩)
        | none =>
          let actions := if (resolve args).values.data.isEmpty then [] else [Event.draw]
          (start ++ actions ++ [.clean,.persist],⟨save hash lib ps,g⟩)

variable (print : Printer) (hash : Hash) (lib : Bool) (args : Args)
  (num : Nat → BusConstantNumeric) (old : Editor) (failure : Option (Netlist Nat))

theorem empty_first (h : (resolve args).values.data = []) :
    build print args num = .ok busConstantEmpty := by simp [build,h]

theorem empty_build (ds : List Nat) (h : 0 ∈ ds) :
    (resolve (emptyArgs ds)).values.isEmpty = true ∧
    build print (emptyArgs ds) num = .ok busConstantEmpty :=
  ⟨(empty_dimensions ds h).1, empty_first print (emptyArgs ds) num rfl⟩

theorem vector_entry (h : (resolve args).values.data ≠ []) (v : vectors (resolve args) = true) :
    build print args num = busConstantFull (normalized print (resolve args)) num := by
  simp [build,h,v]

theorem rejection (e : String) (h : build print args num = .error e) :
    applyMask print hash lib args num old failure = ([.reject e],old) := by
  simp [applyMask,h]

theorem nonvector_preserved (h : (resolve args).values.data ≠ []) (v : vectors (resolve args) = false) :
    applyMask print hash lib args num old failure =
      ([.reject "Lane descriptors must be nonempty vectors"],old) := by
  apply rejection
  simp [build,h,v]

theorem conflict_preserved (h : (resolve args).values.data ≠ []) (v : vectors (resolve args) = true)
    (hd : busConstantPlan (normalized print (resolve args)) = .dimensionError) :
    applyMask print hash lib args num old failure = ([.reject "conflicting component sizes"],old) := by
  apply rejection
  rw [vector_entry print args num h v, busConstantFull,hd]

theorem invalid_preserved (h : (resolve args).values.data ≠ []) (v : vectors (resolve args) = true)
    (i : Nat) (bad : busConstantBadLane (normalized print (resolve args)) = some i) :
    applyMask print hash lib args num old failure =
      ([.reject s!"Invalid types at lane {i+1}: {(normalized print (resolve args)).types.getD i 0}"],old) := by
  apply rejection
  have hp := (busConstantPlan_arithError_iff (normalized print (resolve args)) (i+1)).mpr
    ⟨by simp [normalized,literals,h], i,bad,rfl⟩
  simp only [vector_entry print args num h v, busConstantFull,hp,Nat.add_sub_cancel]

theorem hit (g : Netlist Nat) (ok : build print args num = .ok g)
    (same : sameState hash old.cache (keyPairs print args)) :
    applyMask print hash lib args num old failure = ([.check],old) := by
  simp [applyMask,ok,same]

theorem redraw (g : Netlist Nat) (ok : build print args num = .ok g)
    (miss : ¬ sameState hash old.cache (keyPairs print args)) :
    applyMask print hash lib args num old none =
      ([.check,.clear,.munge,.deleteLines] ++
        (if (resolve args).values.data.isEmpty then [] else [.draw]) ++ [.clean,.persist],
       ⟨save hash lib (keyPairs print args),g⟩) := by
  simp [applyMask,ok,miss]

theorem interrupted (g partialGraph : Netlist Nat) (ok : build print args num = .ok g)
    (miss : ¬ sameState hash old.cache (keyPairs print args)) :
    applyMask print hash lib args num old (some partialGraph) =
      ([.check,.clear,.munge,.deleteLines],⟨{old.cache with state := none},partialGraph⟩) := by
  simp [applyMask,ok,miss]

theorem retry (g partialGraph : Netlist Nat) (ok : build print args num = .ok g)
    (miss : ¬ sameState hash old.cache (keyPairs print args)) :
    let failed := (applyMask print hash lib args num old (some partialGraph)).2
    (∀ qs, ¬ sameState hash failed.cache qs) ∧
    (applyMask print hash lib args num failed none).2 =
      ⟨save hash lib (keyPairs print args),g⟩ := by
  rw [interrupted print hash lib args num old g partialGraph ok miss]
  have hm : ∀ qs, ¬ sameState hash {old.cache with state := none} qs := by
    simp [sameState]
  exact ⟨hm,congrArg Prod.snd (redraw print hash lib args num _ g ok (hm _))⟩

/-- A previously successful draw, an arbitrary failed validation and restoration.
The hit returns the original fully wired drawing with its original cache. -/
theorem restore (g : Netlist Nat) (ok : build print args num = .ok g)
    (bad : Args) (e : String) (err : build print bad num = .error e) :
    let good : Editor := ⟨save hash false (keyPairs print args),g⟩
    let after := (applyMask print hash false bad num good failure).2
    applyMask print hash false args num after none = ([.check],good) := by
  dsimp only
  rw [rejection print hash false bad num _ failure e err]
  exact hit print hash false args num _ none g ok (saved_hit _ _)

theorem restored_delivery (h : (resolve args).values.data ≠ []) (v : vectors (resolve args) = true)
    (rs : List BusConstantRequest) (hp : busConstantPlan (normalized print (resolve args)) = .draw rs)
    (bad : Args) (e : String) (err : build print bad num = .error e)
    (ins : Array (Array (Option TV))) (T : Nat) :
    let ls := busConstantResolve rs num
    let good : Editor := ⟨save hash false (keyPairs print args),busConstantDrawing ls⟩
    let after := (applyMask print hash false bad num good failure).2
    (applyMask print hash false args num after none).2.graph.run ins T =
      #[Array.replicate (T+1) (some (busConstantOutput ls))] := by
  have ok : build print args num = .ok (busConstantDrawing (busConstantResolve rs num)) := by
    rw [vector_entry print args num h v, busConstantFull,hp]
  dsimp only
  rw [restore print hash args num failure _ ok bad e err]
  have full := (busConstant_full_complete _ num rs hp ins 0 T).1
  rw [busConstantFull, hp] at full
  exact full

/-- Each rendered literal is taken from the unreplicated key and appears
at the exact source-indexed Constant in the executed graph. -/
theorem literal_delivery (m : Mask) (rs : List BusConstantRequest)
    (hp : busConstantPlan (normalized print m) = .draw rs)
    (i : Nat) (hi : i < rs.length) :
    let ls := busConstantResolve rs num
    let j := if m.values.data.length = 1 then 0 else i
    ∃ hj : j < m.values.data.length,
      (keyPairs print (callback m))[1]? = some ("constant_literals",
        Value.cell m.values.dims ((literals print m.values).map chars)) ∧
      (literals print m.values)[j]? = some (literal print m.values.cls m.values.data[j]) ∧
      (busConstantDrawing ls).blocks[i]? = some (i,busConstantPrimitive ⟨rs[i],num i⟩) ∧
      (busConstantPrimitive ⟨rs[i],num i⟩).params =
        [("const",literal print m.values.cls m.values.data[j]),
         ("arith_type",rs[i].kind.text), ("n_bits",toString rs[i].nBits),
         ("bin_pt",toString rs[i].binPt), ("explicit_period","on"),("period","1")] := by
  let ls := busConstantResolve rs num
  have hn := (busConstantPlan_draw_length _ rs hp).1
  have hd := (busConstantPlan_draw_iff _ rs).mp hp
  have hv := hd.2.1.1
  change (literals print m.values).length = 1 ∨ (literals print m.values).length = busConstantCount (normalized print m) at hv
  rw [literals,List.length_map] at hv
  have hj : (if m.values.data.length = 1 then 0 else i) < m.values.data.length := by
    split <;> omega
  have hl : i < ls.length := by simpa [ls] using hi
  have hs := (busConstantPlan_lane _ rs hp i hi).1
  simp only [normalized,literals,List.length_map,List.getD_eq_getElem?_getD,
    List.getElem?_map,List.getElem?_eq_getElem hj, Option.map_some,Option.getD_some] at hs
  refine ⟨hj,rfl,by simp [literals,hj],?_,?_⟩
  · have he : ls.isEmpty = false := List.isEmpty_eq_false_iff.mpr
      (List.ne_nil_of_length_pos (by omega))
    change (busConstantDrawing ls).blocks[i]? = _
    rw [busConstantDrawing, ite_eq_right (by simp [he]), (busConstant_lane_node ls i hl).1]
    simp [busConstantLaneAt, List.getD_eq_getElem?_getD, ls, hi, busConstantResolve_lane]
  · rw [busConstant_requested_metadata,hs]

end BusConstant
end Casper.Blocks

namespace Casper.Blocks.BusConstant
namespace Simulink
open Casper.Simulink

variable (ls : List BusConstantLane)

def inputs : Ports := Casper.Simulink.empty

def outputs : Ports :=
  noSync (bus (Fin (!ls.isEmpty).toNat) (packed (ls.map (·.numeric.width)).sum))

def block : SimulinkBlock inputs (outputs ls) :=
  Bridge.dataBlock (.ok (busConstantDrawing ls)) (fun _ _ => #[]) (fun _ => 0) 0

/-- Each active output carries the exact constant, including its packed type. -/
theorem spec (x : Stream inputs) (t : Nat) (i : (outputs ls).Lane) :
    (((block ls).run x t).tv i) = busConstantOutput ls ∧
      BusConstantWord ls (busConstantOutput ls) := by
  obtain ⟨hr, hw⟩ := busConstant_complete ls #[] t
  have hn : ls.isEmpty = false := by
    have hi : i.val < (!ls.isEmpty).toNat := i.isLt
    cases h : ls.isEmpty <;> simp_all
  refine ⟨Bridge.data_exact _ _ _ _ x t i _ ?_ hw.1 hw.2.2.1, hw⟩
  rw [Bridge.sample_run, hr]
  simp [Bridge.read, busConstantSpec, hn]

end Simulink
end Casper.Blocks.BusConstant
