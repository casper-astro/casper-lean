/-
  Runner correctness for arbitrary arithmetic `bus_expand` lanes.
-/
import CasperLean.Blocks.BusExpandProofs
import CasperLean.Core.BusAlgebra
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW

/-- Sum of field widths preceding `q`, as passed to the generated slice. -/
def busExpandOffset (lanes : List BusExpandLane) (q : ℕ) : ℕ :=
  ((busExpandWidths lanes).take q).sum

private theorem expandWidth_get (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    (busExpandWidths lanes).getD q 0 = (lanes[q]'hq).width := by
  simp [busExpandWidths, List.getElem?_eq_getElem hq]

private theorem expandOffset_width_le (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    busExpandOffset lanes q + (lanes[q]'hq).width ≤ (busExpandWidths lanes).sum := by
  let ws := busExpandWidths lanes
  have hq' : q < ws.length := by simp [ws, busExpandWidths, hq]
  have hsum := congrArg List.sum (List.take_append_drop (q+1) ws)
  rw [List.sum_append, List.sum_take_succ ws q hq'] at hsum
  have hwidth : ws[q]'hq' = (lanes[q]'hq).width := by simp [ws, busExpandWidths]
  rw [hwidth] at hsum
  change (ws.take q).sum + (lanes[q]'hq).width ≤ ws.sum
  omega

/-- The exact generated Slice primitive reads its MSB-first field. The raw input
bits need not fit their declared width: the primitive's modulo determines the field. -/
theorem busExpand_slice_comb (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length)
    (v : TV) (hw : v.ty.w = (busExpandWidths lanes).sum) :
    (Prim.sliceU (lanes[q]'hq).width (-(busExpandOffset lanes q : ℤ)) false).evalComb [v] =
      some ⟨{w := (lanes[q]'hq).width}, field (busExpandWidths lanes) v.bits q⟩ := by
  have hle := expandOffset_width_le lanes q hq
  have hneg : -(busExpandOffset lanes q : ℤ) ≤ 0 := by omega
  have hlo : 0 ≤ ((busExpandWidths lanes).sum : ℤ) + -(busExpandOffset lanes q : ℤ) -
      ((lanes[q]'hq).width : ℤ) := by omega
  have hnat : (((busExpandWidths lanes).sum : ℤ) + -(busExpandOffset lanes q : ℤ) -
      ((lanes[q]'hq).width : ℤ)).toNat =
        (busExpandWidths lanes).sum - busExpandOffset lanes q - (lanes[q]'hq).width := by omega
  simp only [Prim.evalComb, Prim.sliceTy, Bool.false_eq_true, ↓reduceIte, hw]
  rw [ite_eq_left (by exact ⟨hneg, hlo, Or.inl (by simp)⟩), hnat, ← Casper.sliceMSB_eq_field]
  simp only [Casper.sliceMSB, expandWidth_get lanes q hq, busExpandOffset]

/-- Slice followed by the generated reinterpret, with the requested lane type. -/
theorem busExpand_lane_comb (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length)
    (v : TV) (hw : v.ty.w = (busExpandWidths lanes).sum) :
    ((Prim.sliceU (lanes[q]'hq).width (-(busExpandOffset lanes q : ℤ)) false).evalComb [v]).bind
      (fun v => (Prim.reinterpret (if (lanes[q]'hq).signed then .signed else .unsigned)
        (lanes[q]'hq).bp).evalComb [v]) =
      some ⟨(lanes[q]'hq).ty, field (busExpandWidths lanes) v.bits q⟩ := by
  rw [busExpand_slice_comb lanes q hq v hw]
  simp [Prim.evalComb, BusExpandLane.ty]

private def beRunLane (lanes : List BusExpandLane) (q : ℕ) : BusExpandLane :=
  lanes.getD q ⟨0, 0, false⟩

private def beRunBlocks (lanes : List BusExpandLane) (q : ℕ) : List (BE × Prim) :=
  let k := lanes.length - q
  let a := beRunLane lanes q
  [(.slice k, .sliceU a.width (-(busExpandOffset lanes q : ℤ)) false),
   (.reint k, .reinterpret (if a.signed then .signed else .unsigned) a.bp),
   (.out k, .outport (q+1))]

private def beRunWires (lanes : List BusExpandLane) (q : ℕ) : List (Wire BE) :=
  let k := lanes.length-q
  [⟨.busIn,1,.slice k,1⟩, ⟨.slice k,1,.reint k,1⟩, ⟨.reint k,1,.out k,1⟩]

private theorem be_run_blocks (lanes : List BusExpandLane) :
    (busExpandDrawing lanes).blocks =
      [(.busIn, .inport 1)] ++ (List.range lanes.length).flatMap (beRunBlocks lanes) := by rfl

private theorem be_run_wires (lanes : List BusExpandLane) :
    (busExpandDrawing lanes).wires =
      (List.range lanes.length).flatMap (beRunWires lanes) := by rfl

private theorem be_run_block_mem (lanes : List BusExpandLane) (v : BE × Prim) :
    v ∈ (busExpandDrawing lanes).blocks ↔ v = (.busIn,.inport 1) ∨
      ∃ q < lanes.length,
        v = (.slice (lanes.length-q), .sliceU (beRunLane lanes q).width
          (-(busExpandOffset lanes q : ℤ)) false) ∨
        v = (.reint (lanes.length-q), .reinterpret
          (if (beRunLane lanes q).signed then .signed else .unsigned) (beRunLane lanes q).bp) ∨
        v = (.out (lanes.length-q), .outport (q+1)) := by
  simp [be_run_blocks, beRunBlocks, List.mem_flatMap, List.mem_range]

private theorem be_run_wire_mem (lanes : List BusExpandLane) (w : Wire BE) :
    w ∈ (busExpandDrawing lanes).wires ↔ ∃ q < lanes.length,
      w = ⟨.busIn,1,.slice (lanes.length-q),1⟩ ∨
      w = ⟨.slice (lanes.length-q),1,.reint (lanes.length-q),1⟩ ∨
      w = ⟨.reint (lanes.length-q),1,.out (lanes.length-q),1⟩ := by
  simp [be_run_wires, beRunWires, List.mem_flatMap, List.mem_range]

private theorem beRunLane_eq (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    beRunLane lanes q = lanes[q] := by
  simp [beRunLane, List.getElem?_eq_getElem hq]

/-- The per-cycle slice and reinterpret operations of a generated arithmetic lane,
including missing input values and invalid input widths. -/
def busExpandLaneCycle (lanes : List BusExpandLane) (q : ℕ)
    (input : Option TV) : Option TV := do
  let v ← input
  let a := lanes.getD q ⟨0,0,false⟩
  let x ← (Prim.sliceU a.width (-(busExpandOffset lanes q : ℤ)) false).evalComb [v]
  (Prim.reinterpret (if a.signed then .signed else .unsigned) a.bp).evalComb [x]

/-- Candidate output arrays, in physical port order, obtained by applying the
actual slice and reinterpret primitives to each observed input cycle. -/
def busExpandLaneStreams (lanes : List BusExpandLane)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  (List.range lanes.length).toArray.map fun q =>
    (List.range (T+1)).toArray.map fun t =>
      busExpandLaneCycle lanes q ((ins[0]?.bind (·[t]?)).getD none)

/-- A candidate lane stream on a width-correct current input has the declared
type and selects its field. The input bits are unrestricted. -/
theorem busExpandLaneStreams_value (lanes : List BusExpandLane) (q T t : ℕ)
    (hq : q < lanes.length) (ht : t ≤ T)
    (ins : Array (Array (Option TV))) (v : TV)
    (hw : v.ty.w = (busExpandWidths lanes).sum)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ((busExpandLaneStreams lanes ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨(lanes[q]'hq).ty, field (busExpandWidths lanes) v.bits q⟩ := by
  have ha : lanes.getD q ⟨0,0,false⟩ = lanes[q] := beRunLane_eq lanes q hq
  simp only [busExpandLaneStreams, Array.getElem?_map, List.getElem?_toArray,
    List.getElem?_range, hq, show t < T+1 by omega, Option.map_some,
    Option.bind_some, Option.getD_some, hx, busExpandLaneCycle, ha]
  exact busExpand_lane_comb lanes q hq v hw

private def beRunNodes (n q : ℕ) : List BE :=
  [.slice (n-q), .reint (n-q), .out (n-q)]

private theorem beRunNodes_nodup (n : ℕ) :
    ((List.range n).flatMap (beRunNodes n)).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro q hq
    simp [beRunNodes]
  · apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj hij
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    apply List.disjoint_left.mpr
    intro k hki hkj
    simp only [beRunNodes, List.mem_cons] at hki hkj
    rcases hki with hki | hki | hki <;> rcases hkj with hkj | hkj | hkj <;>
      simp_all <;> omega

/-- Every generated block identifier is unique, regardless of lane count. -/
theorem busExpandDrawing_nodup (lanes : List BusExpandLane) :
    ((busExpandDrawing lanes).blocks.map Prod.fst).Nodup := by
  rw [be_run_blocks]
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_flatMap]
  change (.busIn :: (List.range lanes.length).flatMap (beRunNodes lanes.length)).Nodup
  apply List.nodup_cons.mpr
  constructor
  · simp [List.mem_flatMap, beRunNodes]
  · exact beRunNodes_nodup lanes.length

private def beInputPrefix (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[0]?.bind (·[t]?)).getD none

private def beUnaryPrefix (p : Prim) (input : Array (Option TV)) (T : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => do
    let x ← input[t]?.getD none
    p.evalComb [x]

private def beSlicePrefix (lanes : List BusExpandLane) (q : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  let a := beRunLane lanes q
  beUnaryPrefix (.sliceU a.width (-(busExpandOffset lanes q : ℤ)) false) (beInputPrefix ins T) T

private def beLanePrefix (lanes : List BusExpandLane) (q : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  let a := beRunLane lanes q
  beUnaryPrefix (.reinterpret (if a.signed then .signed else .unsigned) a.bp)
    (beSlicePrefix lanes q ins T) T

/-- The lane prefix really is the pointwise primitive pipeline, including absent
input and primitive type/width failures. -/
private theorem beLanePrefix_eq (lanes : List BusExpandLane) (q T : ℕ)
    (ins : Array (Array (Option TV))) :
    beLanePrefix lanes q ins T =
      (List.range (T+1)).toArray.map fun t =>
        busExpandLaneCycle lanes q ((ins[0]?.bind (·[t]?)).getD none) := by
  unfold beLanePrefix beUnaryPrefix
  apply Array.map_congr_left
  intro t ht
  have ht' : t < T+1 := by simpa using ht
  simp [beSlicePrefix, beUnaryPrefix, beInputPrefix, ht', busExpandLaneCycle, beRunLane,
    Option.bind_assoc]

/-- Candidate block streams for the scheduler: every real block has one output
stream and each wire reads port one. -/
private def beNodePrefix (lanes : List BusExpandLane)
    (ins : Array (Array (Option TV))) (T : ℕ) : BE → Array (Array (Option TV))
  | .busIn => #[beInputPrefix ins T]
  | .slice k => #[beSlicePrefix lanes (lanes.length-k) ins T]
  | .reint k | .out k => #[beLanePrefix lanes (lanes.length-k) ins T]

private theorem beNodePrefix_slice (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    beNodePrefix lanes ins T (.slice (lanes.length-q)) = #[beSlicePrefix lanes q ins T] := by
  simp [beNodePrefix, show lanes.length-(lanes.length-q) = q by omega]

private theorem beNodePrefix_reint (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    beNodePrefix lanes ins T (.reint (lanes.length-q)) = #[beLanePrefix lanes q ins T] := by
  simp [beNodePrefix, show lanes.length-(lanes.length-q) = q by omega]

private theorem beNodePrefix_out (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    beNodePrefix lanes ins T (.out (lanes.length-q)) = #[beLanePrefix lanes q ins T] := by
  simp [beNodePrefix, show lanes.length-(lanes.length-q) = q by omega]

private theorem beFlat_length (lanes : List BusExpandLane) (n : ℕ) :
    ((List.range n).flatMap (beRunBlocks lanes)).length = 3*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, beRunBlocks, List.length_cons,
      List.length_nil] at *
    omega

private theorem beFlat_get (lanes : List BusExpandLane) (n q j : ℕ) (hq : q < n) (hj : j < 3) :
    ((List.range n).flatMap (beRunBlocks lanes))[3*q+j]? = (beRunBlocks lanes q)[j]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases hqn : q < n
    · rw [List.getElem?_append_left (by rw [beFlat_length]; omega)]
      exact ih hqn
    · have hqeq : q = n := by omega
      subst q
      rw [List.getElem?_append_right (by rw [beFlat_length]; omega), beFlat_length]
      congr 1
      omega

private theorem beBlocks_get (lanes : List BusExpandLane) (q j : ℕ)
    (hq : q < lanes.length) (hj : j < 3) :
    (busExpandDrawing lanes).blocks[1+3*q+j]? = (beRunBlocks lanes q)[j]? := by
  rw [be_run_blocks]
  have he : 1+3*q+j = (3*q+j)+1 := by omega
  rw [he]
  simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ]
  exact beFlat_get lanes lanes.length q j hq hj

private theorem beBlocks_find (lanes : List BusExpandLane) (i : ℕ) (v : BE × Prim)
    (hget : (busExpandDrawing lanes).blocks[i]? = some v) :
    (busExpandDrawing lanes).blocks.toArray.findIdx? (fun b => b.1 = v.1) = some i := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi, ?_, ?_⟩
  · simp [List.getElem_toArray, he]
  · intro j hj hjmatch
    have hj' : j < (busExpandDrawing lanes).blocks.length := by omega
    have hjEq : ((busExpandDrawing lanes).blocks[j]'hj').1 = v.1 := by
      simpa [List.getElem_toArray] using hjmatch
    have hids : (((busExpandDrawing lanes).blocks.map Prod.fst)[j]'(by simpa using hj')) =
        (((busExpandDrawing lanes).blocks.map Prod.fst)[i]'(by simpa using hi)) := by
      simpa [List.getElem_map, he] using hjEq
    have : j = i := (busExpandDrawing_nodup lanes).getElem_inj_iff.mp hids
    omega

private theorem beBlocks_get_in (lanes : List BusExpandLane) :
    (busExpandDrawing lanes).blocks[0]? = some (.busIn, .inport 1) := by
  simp [be_run_blocks]

private theorem beBlocks_get_slice (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    (busExpandDrawing lanes).blocks[1+3*q]? = some
      (.slice (lanes.length-q), .sliceU (beRunLane lanes q).width
        (-(busExpandOffset lanes q : ℤ)) false) := by
  simpa [beRunBlocks] using beBlocks_get lanes q 0 hq (by decide)

private theorem beBlocks_get_reint (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    (busExpandDrawing lanes).blocks[2+3*q]? = some
      (.reint (lanes.length-q), .reinterpret
        (if (beRunLane lanes q).signed then .signed else .unsigned) (beRunLane lanes q).bp) := by
  have he : 2+3*q = 1+3*q+1 := by omega
  rw [he]
  simpa [beRunBlocks] using beBlocks_get lanes q 1 hq (by decide)

private theorem beBlocks_get_out (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    (busExpandDrawing lanes).blocks[3+3*q]? = some
      (.out (lanes.length-q), .outport (q+1)) := by
  have he : 3+3*q = 1+3*q+2 := by omega
  rw [he]
  simpa [beRunBlocks] using beBlocks_get lanes q 2 hq (by decide)

private theorem beDriver_slice (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    (busExpandDrawing lanes).driver (.slice (lanes.length-q)) 1 = some (.busIn,1) := by
  apply Netlist.driver_of_unique
  · exact (be_run_wire_mem lanes _).mpr ⟨q,hq,Or.inl rfl⟩
  · intro w hw hdst hdp
    rcases (be_run_wire_mem lanes w).mp hw with ⟨i,hi,h|h|h⟩
    · cases h; rfl
    · cases h; cases hdst
    · cases h; cases hdst

private theorem beDriver_reint (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    (busExpandDrawing lanes).driver (.reint (lanes.length-q)) 1 = some (.slice (lanes.length-q),1) := by
  apply Netlist.driver_of_unique
  · exact (be_run_wire_mem lanes _).mpr ⟨q,hq,Or.inr (Or.inl rfl)⟩
  · intro w hw hdst hdp
    rcases (be_run_wire_mem lanes w).mp hw with ⟨i,hi,h|h|h⟩
    · cases h; cases hdst
    · cases h
      simp at hdst
      have : i = q := by omega
      subst i
      rfl
    · cases h; cases hdst

private theorem beDriver_out (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    (busExpandDrawing lanes).driver (.out (lanes.length-q)) 1 = some (.reint (lanes.length-q),1) := by
  apply Netlist.driver_of_unique
  · exact (be_run_wire_mem lanes _).mpr ⟨q,hq,Or.inr (Or.inr rfl)⟩
  · intro w hw hdst hdp
    rcases (be_run_wire_mem lanes w).mp hw with ⟨i,hi,h|h|h⟩
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h
      simp at hdst
      have : i = q := by omega
      subst i
      rfl

private theorem beFind_in (lanes : List BusExpandLane) :
    (busExpandDrawing lanes).blocks.toArray.findIdx? (fun b => b.1 = .busIn) = some 0 := by
  exact beBlocks_find lanes 0 _ (beBlocks_get_in lanes)

private theorem beFind_slice (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    (busExpandDrawing lanes).blocks.toArray.findIdx?
      (fun b => b.1 = .slice (lanes.length-q)) = some (1+3*q) := by
  exact beBlocks_find lanes _ _ (beBlocks_get_slice lanes q hq)

private theorem beFind_reint (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    (busExpandDrawing lanes).blocks.toArray.findIdx?
      (fun b => b.1 = .reint (lanes.length-q)) = some (2+3*q) := by
  exact beBlocks_find lanes _ _ (beBlocks_get_reint lanes q hq)

private theorem beFind_out (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    (busExpandDrawing lanes).blocks.toArray.findIdx?
      (fun b => b.1 = .out (lanes.length-q)) = some (3+3*q) := by
  exact beBlocks_find lanes _ _ (beBlocks_get_out lanes q hq)

private def beCandidate (lanes : List BusExpandLane) (ins : Array (Array (Option TV)))
    (T : ℕ) : Array (Array (Array (Option TV))) :=
  (busExpandDrawing lanes).blocks.toArray.map fun b => beNodePrefix lanes ins T b.1

private theorem beCandidate_size (lanes : List BusExpandLane) (ins : Array (Array (Option TV)))
    (T : ℕ) : (beCandidate lanes ins T).size = (busExpandDrawing lanes).blocks.length := by
  simp [beCandidate]

private theorem beCandidate_in (lanes : List BusExpandLane) (ins : Array (Array (Option TV))) (T : ℕ) :
    (beCandidate lanes ins T)[0]? = some #[beInputPrefix ins T] := by
  simp [beCandidate, beBlocks_get_in, beNodePrefix]

private theorem beCandidate_slice (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (beCandidate lanes ins T)[1+3*q]? = some #[beSlicePrefix lanes q ins T] := by
  simp [beCandidate, beBlocks_get_slice lanes q hq, beNodePrefix_slice lanes q hq]

private theorem beCandidate_reint (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (beCandidate lanes ins T)[2+3*q]? = some #[beLanePrefix lanes q ins T] := by
  simp [beCandidate, beBlocks_get_reint lanes q hq, beNodePrefix_reint lanes q hq]

private theorem beCandidate_out (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (beCandidate lanes ins T)[3+3*q]? = some #[beLanePrefix lanes q ins T] := by
  simp [beCandidate, beBlocks_get_out lanes q hq, beNodePrefix_out lanes q hq]

private theorem beBlocks_length (lanes : List BusExpandLane) :
    (busExpandDrawing lanes).blocks.length = 1+3*lanes.length := by
  rw [be_run_blocks, List.length_append, beFlat_length]
  simp

private theorem beBlocks_index_cases (lanes : List BusExpandLane) (i : ℕ)
    (hi : i < (busExpandDrawing lanes).blocks.length) :
    i = 0 ∨ ∃ q < lanes.length, i = 1+3*q ∨ i = 2+3*q ∨ i = 3+3*q := by
  rw [beBlocks_length] at hi
  by_cases h0 : i = 0
  · exact Or.inl h0
  · refine Or.inr ⟨(i-1)/3, ?_, ?_⟩ <;> omega

private theorem le_foldl_max_seed (xs : List ℕ) (z : ℕ) : z ≤ xs.foldl max z := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact le_trans (Nat.le_max_left _ _) (ih _)

private theorem le_foldl_max_of_mem (xs : List ℕ) (z x : ℕ) (hx : x ∈ xs) :
    x ≤ xs.foldl max z := by
  induction xs generalizing z with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldl_cons]
    rcases hx with rfl | hx
    · exact le_trans (Nat.le_max_right _ _) (le_foldl_max_seed ys _)
    · exact ih _ hx

private def beIsOutput (q : ℕ) : Prim → Bool
  | .outport k => k = q+1
  | _ => false

private theorem beOutput_match (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length)
    (v : BE × Prim) (hv : v ∈ (busExpandDrawing lanes).blocks) :
    beIsOutput q v.2 = true ↔ v.1 = .out (lanes.length-q) := by
  rcases (be_run_block_mem lanes v).mp hv with h | ⟨i,hi,h|h|h⟩
  · cases h; simp [beIsOutput]
  · cases h; simp [beIsOutput]
  · cases h; simp [beIsOutput]
  · cases h
    simp only [beIsOutput, decide_eq_true_eq, BE.out.injEq]
    omega

private theorem beRunPrim_in (lanes : List BusExpandLane) :
    (busExpandDrawing lanes).runPrim 0 = .inport 1 := by
  simp [Netlist.runPrim, beBlocks_get_in]

private theorem beRunPrim_slice (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    (busExpandDrawing lanes).runPrim (1+3*q) =
      .sliceU (beRunLane lanes q).width (-(busExpandOffset lanes q : ℤ)) false := by
  simp [Netlist.runPrim, beBlocks_get_slice lanes q hq]

private theorem beRunPrim_reint (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    (busExpandDrawing lanes).runPrim (2+3*q) =
      .reinterpret (if (beRunLane lanes q).signed then .signed else .unsigned) (beRunLane lanes q).bp := by
  simp [Netlist.runPrim, beBlocks_get_reint lanes q hq]

private theorem beRunPrim_out (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    (busExpandDrawing lanes).runPrim (3+3*q) = .outport (q+1) := by
  simp [Netlist.runPrim, beBlocks_get_out lanes q hq]

private theorem beRunDrivers_in (lanes : List BusExpandLane) :
    ((busExpandDrawing lanes).runDrivers)[0]! = #[] := by
  simp [Netlist.runDrivers, beBlocks_get_in, Prim.arity, Array.getElem!_eq_getD,
    Array.getD_eq_getD_getElem?]

private theorem beRunDrivers_slice (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    ((busExpandDrawing lanes).runDrivers)[1+3*q]! = #[some (0,1)] := by
  have hf : (busExpandDrawing lanes).blocks.findIdx? (fun b => b.1 = .busIn) = some 0 := by
    simpa using beFind_in lanes
  simp [Netlist.runDrivers, beBlocks_get_slice lanes q hq, beDriver_slice lanes q hq,
    hf, Prim.arity, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, List.range_succ]

private theorem beRunDrivers_reint (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    ((busExpandDrawing lanes).runDrivers)[2+3*q]! = #[some (1+3*q,1)] := by
  have hf : (busExpandDrawing lanes).blocks.findIdx?
      (fun b => b.1 = .slice (lanes.length-q)) = some (1+3*q) := by
    simpa using beFind_slice lanes q hq
  simp [Netlist.runDrivers, beBlocks_get_reint lanes q hq, beDriver_reint lanes q hq,
    hf, Prim.arity, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, List.range_succ]

private theorem beRunDrivers_out (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    ((busExpandDrawing lanes).runDrivers)[3+3*q]! = #[some (2+3*q,1)] := by
  have hf : (busExpandDrawing lanes).blocks.findIdx?
      (fun b => b.1 = .reint (lanes.length-q)) = some (2+3*q) := by
    simpa using beFind_reint lanes q hq
  simp [Netlist.runDrivers, beBlocks_get_out lanes q hq, beDriver_out lanes q hq,
    hf, Prim.arity, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, List.range_succ]

private def beState (lanes : List BusExpandLane) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.RunState := (beCandidate lanes ins T).map some

private theorem beRunInputs_in (lanes : List BusExpandLane) (ins : Array (Array (Option TV))) (T : ℕ) :
    (busExpandDrawing lanes).runInputs T (beState lanes ins T) 0 = some [] := by
  simp [Netlist.runInputs, beRunPrim_in, Prim.arity]

private theorem beRunInputs_slice (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (busExpandDrawing lanes).runInputs T (beState lanes ins T) (1+3*q) =
      some [beInputPrefix ins T] := by
  simp [Netlist.runInputs, beRunPrim_slice lanes q hq, Prim.arity,
    beRunDrivers_slice lanes q hq, beState, beCandidate_in,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, List.range_succ]

private theorem beRunInputs_reint (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (busExpandDrawing lanes).runInputs T (beState lanes ins T) (2+3*q) =
      some [beSlicePrefix lanes q ins T] := by
  simp [Netlist.runInputs, beRunPrim_reint lanes q hq, Prim.arity,
    beRunDrivers_reint lanes q hq, beState, beCandidate_slice lanes q hq,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, List.range_succ]

private theorem beRunInputs_out (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (busExpandDrawing lanes).runInputs T (beState lanes ins T) (3+3*q) =
      some [beLanePrefix lanes q ins T] := by
  simp [Netlist.runInputs, beRunPrim_out lanes q hq, Prim.arity,
    beRunDrivers_out lanes q hq, beState, beCandidate_reint lanes q hq,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, List.range_succ]

private theorem beBlock_in (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runBlockStreams ins T (.inport 1) [] = #[beInputPrefix ins T] := by
  rfl

private theorem beBlock_slice (lanes : List BusExpandLane) (q : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runBlockStreams ins T
      (.sliceU (beRunLane lanes q).width (-(busExpandOffset lanes q : ℤ)) false)
      [beInputPrefix ins T] = #[beSlicePrefix lanes q ins T] := by
  simp [Netlist.runBlockStreams, Prim.stateful, Prim.latency, beSlicePrefix, beUnaryPrefix,
    List.range_succ, Option.bind_assoc]

private theorem beBlock_reint (lanes : List BusExpandLane) (q : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runBlockStreams ins T
      (.reinterpret (if (beRunLane lanes q).signed then .signed else .unsigned) (beRunLane lanes q).bp)
      [beSlicePrefix lanes q ins T] = #[beLanePrefix lanes q ins T] := by
  simp [Netlist.runBlockStreams, Prim.stateful, Prim.latency, beLanePrefix, beUnaryPrefix,
    List.range_succ, Option.bind_assoc]

private theorem beBlock_out (lanes : List BusExpandLane) (q : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runBlockStreams ins T (.outport (q+1)) [beLanePrefix lanes q ins T] =
      #[beLanePrefix lanes q ins T] := by rfl

private theorem beCandidate_equations (lanes : List BusExpandLane)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    ∀ i < (busExpandDrawing lanes).blocks.length,
      ∃ srcs, (busExpandDrawing lanes).runInputs T (beState lanes ins T) i = some srcs ∧
        (beCandidate lanes ins T)[i]? = some
          (Netlist.runBlockStreams ins T ((busExpandDrawing lanes).runPrim i) srcs) := by
  intro i hi
  rcases beBlocks_index_cases lanes i hi with h0 | ⟨q,hq,hs|hr|ho⟩
  · subst i
    refine ⟨[], beRunInputs_in lanes ins T, ?_⟩
    rw [beRunPrim_in, beBlock_in]
    exact beCandidate_in lanes ins T
  · subst i
    refine ⟨[beInputPrefix ins T], beRunInputs_slice lanes q hq ins T, ?_⟩
    rw [beRunPrim_slice lanes q hq, beBlock_slice]
    exact beCandidate_slice lanes q hq ins T
  · subst i
    refine ⟨[beSlicePrefix lanes q ins T], beRunInputs_reint lanes q hq ins T, ?_⟩
    rw [beRunPrim_reint lanes q hq, beBlock_reint]
    exact beCandidate_reint lanes q hq ins T
  · subst i
    refine ⟨[beLanePrefix lanes q ins T], beRunInputs_out lanes q hq ins T, ?_⟩
    rw [beRunPrim_out lanes q hq, beBlock_out]
    exact beCandidate_out lanes q hq ins T

private theorem beDrivers_topological (lanes : List BusExpandLane) :
    ∀ i < (busExpandDrawing lanes).blocks.length, ∀ (j s port : ℕ),
      (((busExpandDrawing lanes).runDrivers)[i]!)[j]? = some (some (s,port)) → s < i := by
  intro i hi j s port hd
  rcases beBlocks_index_cases lanes i hi with h0 | ⟨q,hq,hs|hr|ho⟩
  · subst i
    rw [beRunDrivers_in] at hd
    simp at hd
  · subst i
    rw [beRunDrivers_slice lanes q hq] at hd
    cases j with
    | zero => simp at hd; rcases hd with ⟨rfl,rfl⟩; omega
    | succ j => simp at hd
  · subst i
    rw [beRunDrivers_reint lanes q hq] at hd
    cases j with
    | zero => simp at hd; rcases hd with ⟨rfl,rfl⟩; omega
    | succ j => simp at hd
  · subst i
    rw [beRunDrivers_out lanes q hq] at hd
    cases j with
    | zero => simp at hd; rcases hd with ⟨rfl,rfl⟩; omega
    | succ j => simp at hd

private theorem beFind_outputport (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    ((busExpandDrawing lanes).blocks.toArray.map Prod.snd).findIdx? (beIsOutput q) = some (3+3*q) := by
  have hget := beBlocks_get_out lanes q hq
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi, ?_, ?_⟩
  · simp [beIsOutput, List.getElem_toArray, he]
  · intro j hj hmatch
    have hj' : j < (busExpandDrawing lanes).blocks.length := by omega
    have hmember : (busExpandDrawing lanes).blocks[j]'hj' ∈ (busExpandDrawing lanes).blocks :=
      List.getElem_mem _
    have hmatch' : beIsOutput q ((busExpandDrawing lanes).blocks[j]'hj').2 = true := by
      simpa [List.getElem_toArray] using hmatch
    have hid := (beOutput_match lanes q hq _ hmember).mp hmatch'
    have hids : (((busExpandDrawing lanes).blocks.map Prod.fst)[j]'(by simpa using hj')) =
        (((busExpandDrawing lanes).blocks.map Prod.fst)[3+3*q]'(by simpa using hi)) := by
      simpa [List.getElem_map, he] using hid
    have : j = 3+3*q := (busExpandDrawing_nodup lanes).getElem_inj_iff.mp hids
    omega

private def beOutNum : Prim → ℕ
  | .outport k => k
  | .tap b _ _ nin _ => b+nin-1
  | _ => 0

private theorem beOutput_count_gt (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    q < (((busExpandDrawing lanes).blocks.toArray.map Prod.snd).toList.map beOutNum).foldl max 0 := by
  have hget := beBlocks_get_out lanes q hq
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
  have hb : (.out (lanes.length-q), .outport (q+1)) ∈ (busExpandDrawing lanes).blocks := by
    rw [← he]
    exact List.getElem_mem _
  have hm : q+1 ∈ (((busExpandDrawing lanes).blocks.toArray.map Prod.snd).toList.map beOutNum) := by
    simp only [Array.toList_map]
    apply List.mem_map.mpr
    refine ⟨.outport (q+1), ?_, rfl⟩
    exact List.mem_map.mpr ⟨(.out (lanes.length-q), .outport (q+1)), hb, rfl⟩
  have := le_foldl_max_of_mem _ 0 _ hm
  omega

private theorem beRunCollect_lane (lanes : List BusExpandLane) (q T : ℕ) (hq : q < lanes.length)
    (ins : Array (Array (Option TV))) :
    ((Netlist.runCollect (busExpandDrawing lanes) T (beState lanes ins T))[q]?) =
      some (beLanePrefix lanes q ins T) := by
  have hf : ((busExpandDrawing lanes).blocks.toArray.map Prod.snd).findIdx?
      (beIsOutput q) = some (3+3*q) := beFind_outputport lanes q hq
  have hn := beOutput_count_gt lanes q hq
  unfold Netlist.runCollect
  simp only [Array.getElem?_map, List.getElem?_toArray]
  change Option.map _ ((List.range ((((busExpandDrawing lanes).blocks.toArray.map Prod.snd).toList.map beOutNum).foldl max 0))[q]?) = _
  rw [List.getElem?_range hn]
  simp only [Option.map_some]
  change some (match ((busExpandDrawing lanes).blocks.toArray.map Prod.snd).findIdx? (beIsOutput q) with
    | some i => ((beState lanes ins T)[i]!.bind (·[0]?)).getD (Array.replicate (T+1) none)
    | none => _) = _
  rw [hf]
  simp [beState, beCandidate_out lanes q hq, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]

private theorem beState_complete (lanes : List BusExpandLane) (ins : Array (Array (Option TV)))
    (T : ℕ) : (beState lanes ins T).size = (busExpandDrawing lanes).blocks.length ∧
      ∀ i < (busExpandDrawing lanes).blocks.length, ((beState lanes ins T)[i]!).isSome = true := by
  constructor
  · simp [beState, beCandidate_size]
  · intro i hi
    have hi' : i < (beCandidate lanes ins T).size := by rw [beCandidate_size]; exact hi
    simp [beState, hi']

private theorem foldl_max_le (xs : List ℕ) (z B : ℕ) (hz : z ≤ B)
    (hx : ∀ x ∈ xs, x ≤ B) : xs.foldl max z ≤ B := by
  induction xs generalizing z with
  | nil => simpa using hz
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (max z x) (max_le hz (hx x (by simp)))
      (fun a ha => hx a (by simp [ha]))

private theorem beOutput_count_le (lanes : List BusExpandLane) :
    (((busExpandDrawing lanes).blocks.toArray.map Prod.snd).toList.map beOutNum).foldl max 0 ≤
      lanes.length := by
  apply foldl_max_le _ _ _ (by omega)
  intro x hx
  simp only [Array.toList_map] at hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
  rcases (be_run_block_mem lanes v).mp hv with h | ⟨q,hq,h|h|h⟩
  · cases h; simp [beOutNum]
  · cases h; simp [beOutNum]
  · cases h; simp [beOutNum]
  · cases h; simp [beOutNum]; omega

private theorem beOutput_count_eq (lanes : List BusExpandLane) :
    (((busExpandDrawing lanes).blocks.toArray.map Prod.snd).toList.map beOutNum).foldl max 0 =
      lanes.length := by
  have hle := beOutput_count_le lanes
  by_cases hn : lanes.length = 0
  · omega
  · have hq : lanes.length-1 < lanes.length := by omega
    have hge := beOutput_count_gt lanes (lanes.length-1) hq
    omega

private theorem beRunCollect_size (lanes : List BusExpandLane) (ins : Array (Array (Option TV)))
    (T : ℕ) : (Netlist.runCollect (busExpandDrawing lanes) T (beState lanes ins T)).size = lanes.length := by
  unfold Netlist.runCollect
  change ((List.range ((((busExpandDrawing lanes).blocks.toArray.map Prod.snd).toList.map beOutNum).foldl max 0)).toArray.map _).size = _
  simp only [Array.size_map, List.size_toArray, List.length_range]
  exact beOutput_count_eq lanes

private theorem beRunCollect_eq (lanes : List BusExpandLane)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runCollect (busExpandDrawing lanes) T (beState lanes ins T) = busExpandLaneStreams lanes ins T := by
  apply Array.ext
  · simp [beRunCollect_size, busExpandLaneStreams]
  · intro q hq hq'
    have hql : q < lanes.length := by simpa [beRunCollect_size] using hq
    have h1 := beRunCollect_lane lanes q T hql ins
    have h2 : (busExpandLaneStreams lanes ins T)[q]? = some (beLanePrefix lanes q ins T) := by
      simp [busExpandLaneStreams, hql, beLanePrefix_eq lanes q T ins]
    have := h1.trans h2.symm
    simpa [Array.getElem?_eq_getElem hq, Array.getElem?_eq_getElem hq'] using this

private theorem beTopology (lanes : List BusExpandLane) : (busExpandDrawing lanes).RunTopological := by
  intro i hi j hj s q hd
  have hidx : (((busExpandDrawing lanes).runDrivers)[i]!)[j]? = some (some (s,q)) := by
    cases h : (((busExpandDrawing lanes).runDrivers)[i]!)[j]? with
    | none => simp [h] at hd
    | some v =>
      cases v with
      | none => simp [h] at hd
      | some sq =>
        simp only [h, Option.getD_some] at hd
        have hs : sq = (s,q) := Option.some.inj hd
        simp [hs]
  exact beDrivers_topological lanes i hi j s q hidx

private theorem beEquations (lanes : List BusExpandLane) (ins : Array (Array (Option TV))) (T : ℕ) :
    (busExpandDrawing lanes).RunEquations ins T (beCandidate lanes ins T) := by
  intro i hi
  have hi' : i < (busExpandDrawing lanes).blocks.length := by rwa [beCandidate_size] at hi
  obtain ⟨srcs, hs, hv⟩ := beCandidate_equations lanes ins T i hi'
  refine ⟨srcs, hs, ?_⟩
  rw [Array.getElem?_eq_getElem hi] at hv
  exact Option.some.inj hv

private theorem beSchedule (lanes : List BusExpandLane) (ins : Array (Array (Option TV))) (T : ℕ) :
    (busExpandDrawing lanes).runSchedule ins T = beState lanes ins T := by
  let nl := busExpandDrawing lanes
  let initial : Netlist.RunState := Array.replicate nl.blocks.length none
  let states : ℕ → Netlist.RunState := fun k => if k = 0 then initial else beState lanes ins T
  have hn : 0 < nl.blocks.length := by simp [nl, beBlocks_length]
  have hscan : nl.runScan ins T initial = (beState lanes ins T,true) := by
    exact Netlist.runScan_of_topological nl ins T (beCandidate lanes ins T)
      (beCandidate_size lanes ins T) (beTopology lanes) (beEquations lanes ins T) hn
  have h := Netlist.runSchedule_of_scans nl ins T 1 states (by omega)
    (by simp [states, initial])
    (by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simpa [states] using hscan)
    (by simpa [states] using (beState_complete lanes ins T).1)
    (by simpa [states] using (beState_complete lanes ins T).2)
  simpa [states] using h

/-- The actual optimized runner of the arbitrary-width arithmetic drawing
produces the complete array of physical output streams. Inputs may be missing,
have different types at different cycles, or fail a slice's width checks. -/
theorem busExpandDrawing_run (lanes : List BusExpandLane)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (busExpandDrawing lanes).run ins T = busExpandLaneStreams lanes ins T := by
  rw [Netlist.run_eq_schedule, beSchedule, beRunCollect_eq]

/-- The actual arbitrary-width generator returns a drawing whose optimized
runner has precisely the primitive lane-stream behavior, at every horizon. -/
theorem busExpand_run (lanes : List BusExpandLane) (hn : 0 < lanes.length)
    (hval : ∀ a ∈ lanes, a.Valid) (ins : Array (Array (Option TV))) (T : ℕ) :
    ∃ nl, busExpand (busExpandParams lanes) = .ok nl ∧
      nl.run ins T = busExpandLaneStreams lanes ins T :=
  ⟨busExpandDrawing lanes, busExpand_generate lanes hn hval, busExpandDrawing_run lanes ins T⟩

/-- The nested library semantics uses the actual optimized runner and returns
all arithmetic lane streams, in physical port order. -/
theorem busExpand_sem (lanes : List BusExpandLane) (hn : 0 < lanes.length)
    (hval : ∀ a ∈ lanes, a.Valid) (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busExpand (busExpandParams lanes)) ins T = busExpandLaneStreams lanes ins T := by
  rw [busExpand_generate lanes hn hval]
  exact busExpandDrawing_run lanes ins T

/-- On any present current input with the declared aggregate width, physical
port `q+1` returns the lane's declared type and the corresponding MSB-first
field. Raw bits need not fit the declared width. -/
theorem busExpand_sem_value (lanes : List BusExpandLane) (hn : 0 < lanes.length)
    (hval : ∀ a ∈ lanes, a.Valid) (q fuel T t : ℕ) (hq : q < lanes.length) (ht : t ≤ T)
    (ins : Array (Array (Option TV))) (v : TV)
    (hw : v.ty.w = (busExpandWidths lanes).sum)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ((Netlist.sem fuel (busExpand (busExpandParams lanes)) ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨(lanes[q]'hq).ty, field (busExpandWidths lanes) v.bits q⟩ := by
  rw [busExpand_sem lanes hn hval fuel T ins]
  exact busExpandLaneStreams_value lanes q T t hq ht ins v hw hx

private theorem beInport_count (lanes : List BusExpandLane) :
    ((busExpandDrawing lanes).blocks.filterMap fun v =>
      match v.2 with | .inport n => some n | _ => none).foldl max 0 = 1 := by
  have hz (xs : List ℕ) : xs.flatMap (fun _ => ([] : List ℕ)) = [] := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp [be_run_blocks, List.filterMap_flatMap, beRunBlocks, hz]

/-- The public optimized `out` interface returns every generated lane at its
one-based physical port, for arbitrary input bits. -/
theorem busExpand_out_value (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length)
    (inp : ℕ → ℕ → Option TV) (v : TV) (t fuel : ℕ)
    (hw : v.ty.w = (busExpandWidths lanes).sum) (hx : inp 1 t = some v) :
    (busExpandDrawing lanes).out inp fuel (q+1) t =
      some ⟨(lanes[q]'hq).ty, field (busExpandWidths lanes) v.bits q⟩ := by
  unfold Netlist.out
  dsimp only
  simp only [Nat.add_sub_cancel]
  change (((busExpandDrawing lanes).run
    ((List.range (((busExpandDrawing lanes).blocks.filterMap (fun v =>
      match v.2 with | .inport n => some n | _ => none)).foldl max 0)).toArray.map
        (fun k => (List.range (t+1)).toArray.map (fun s => inp (k+1) s))) t)[q]?.bind
          (·[t]?)).getD none = _
  rw [beInport_count, busExpandDrawing_run]
  apply busExpandLaneStreams_value lanes q t t hq (Nat.le_refl t) _ v hw
  simpa using hx

end Casper.Blocks
