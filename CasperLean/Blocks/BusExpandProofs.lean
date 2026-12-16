/-
  Universal correctness of generated `bus_expand` drawings for arbitrary-size,
  full-length arithmetic vectors.  This proves the reference `Netlist.eval`
  semantics of the drawing returned by `busExpand`.
-/
import CasperLean.Core.EvalLemmas
import CasperLean.Core.StructureLemmas
import CasperLean.Blocks.Bus

namespace Casper.Blocks
open Casper.HW

/-- One arithmetic output division, listed from most to least significant. -/
structure BusExpandLane where
  width : ℕ
  bp : ℤ
  signed : Bool
  deriving Repr

/-- Widths and binary points are those accepted by the generator. -/
def BusExpandLane.Valid (a : BusExpandLane) : Prop :=
  0 < a.width ∧ a.bp ≤ a.width

/-- SysGen output type for the selected signed or unsigned arithmetic lane. -/
def BusExpandLane.ty (a : BusExpandLane) : Ty :=
  { w := a.width, arith := if a.signed then .signed else .unsigned, bp := a.bp }

/-- Full-length generator vectors, in arbitrary-size mode. -/
def busExpandParams (lanes : List BusExpandLane) : BusExpandP :=
  ⟨false, 0, lanes.map (fun a => (a.width : ℤ)), lanes.map (·.bp),
    lanes.map (fun a => if a.signed then 1 else 0)⟩

def busExpandWidths (lanes : List BusExpandLane) : List ℕ := lanes.map (·.width)

private def beLane (lanes : List BusExpandLane) (q : ℕ) : BusExpandLane :=
  lanes.getD q ⟨0,0,false⟩
private def beWidth (lanes : List BusExpandLane) (q : ℕ) : ℕ := (beLane lanes q).width
private def beArith (a : BusExpandLane) : Arith := if a.signed then .signed else .unsigned
private def beOffset (lanes : List BusExpandLane) (q : ℕ) : ℕ :=
  ((busExpandWidths lanes).take q).sum
private def beName (N : ℕ) : BE → String
  | .busIn => "bus_in"
  | .slice k => s!"slice{k}"
  | .reint k => s!"reinterpret{k}"
  | .out k =>
    let s := s!"out{k}"
    let s := if k = 1 then "lsb_" ++ s else s
    if k = N then "msb_" ++ s else s
private def beBlocks (lanes : List BusExpandLane) (q : ℕ) : List (BE × Prim) :=
  let k := lanes.length - q
  let a := beLane lanes q
  [(.slice k, .sliceU a.width (-(beOffset lanes q : ℤ)) false),
   (.reint k, .reinterpret (beArith a) a.bp), (.out k, .outport (q+1))]
private def beWires (lanes : List BusExpandLane) (q : ℕ) : List (Wire BE) :=
  let k := lanes.length - q
  [⟨.busIn, 1, .slice k, 1⟩, ⟨.slice k, 1, .reint k, 1⟩, ⟨.reint k, 1, .out k, 1⟩]
private def beBase (lanes : List BusExpandLane) : Netlist BE :=
  { blocks := [(.busIn, .inport 1)] ++ (List.range lanes.length).flatMap (beBlocks lanes)
    wires := (List.range lanes.length).flatMap (beWires lanes)
    name := beName lanes.length }

private theorem singleton_broadcast {α : Type} [OfNat α 0] (xs : List α) :
    (if xs.length = 1 then List.replicate xs.length (xs.getD 0 0) else xs) = xs := by
  split_ifs with h
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp h; rfl
  · rfl

private theorem be_lane_get (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    lanes[q]? = some (beLane lanes q) := by
  simp [List.getElem?_eq_getElem hq, beLane]

private theorem be_lane_valid (lanes : List BusExpandLane) (q : ℕ)
    (h : ∀ a ∈ lanes, a.Valid) (hq : q < lanes.length) : (beLane lanes q).Valid := by
  apply h
  simp [beLane, List.getElem?_eq_getElem hq]

private theorem be_width_get (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    (busExpandWidths lanes).getD q 0 = beWidth lanes q := by
  simp [busExpandWidths, beWidth, beLane, List.getElem?_eq_getElem hq]

private theorem forIn_congr_mem {α β : Type} (l : List α)
    (f g : α → β → Except String (ForInStep β)) (init : β)
    (h : ∀ a ∈ l, ∀ s, f a s = g a s) : forIn l init f = forIn l init g := by
  induction l generalizing init with
  | nil => rfl
  | cons a as ih =>
    simp only [List.forIn_cons]
    rw [h a (by simp)]
    congr 1
    funext s
    cases s with
    | done s => rfl
    | yield s => exact ih s (fun x hx => h x (by simp [hx]))

private def beAt (l : List ℤ) (i : ℕ) : Except String ℤ :=
  match l[i]? with | some v => pure v | none => throw "Index exceeds the number of array elements"

private def beValidStep (lanes : List BusExpandLane) (d : ℕ) (_ : PUnit) :
    Except String (ForInStep PUnit) := do
  let w ← beAt (lanes.map (fun a => (a.width : ℤ))) d
  let bp ← beAt (lanes.map (·.bp)) d
  let t ← beAt (lanes.map (fun a => if a.signed then (1 : ℤ) else 0)) d
  if w ≤ 0 then throw "Need non-zero output width!"
  if bp > w then throw "Binary point > output width makes no sense!"
  if t ∉ [9, 2, 1, 0] then throw "Arithmetic type must be one of 0,1,2,9!"
  if t = 2 ∧ (w ≠ 1 ∨ bp ≠ 0) then throw "Division width must be 1 and binary point 0 for Boolean"
  return .yield PUnit.unit

private abbrev BeState := List (BE × Prim) × List (Wire BE) × ℤ × ℕ
private def beMakeStep (lanes : List BusExpandLane) (q : ℕ) (s : BeState) :
    Except String (ForInStep BeState) := do
  let mut blocks := s.1
  let mut wires := s.2.1
  let mut acc := s.2.2.1
  let mut port := s.2.2.2
  let w ← beAt (lanes.map (fun a => (a.width : ℤ))) q
  let bp ← beAt (lanes.map (·.bp)) q
  let t ← beAt (lanes.map (fun a => if a.signed then (1 : ℤ) else 0)) q
  if t ≠ 9 then
    let k := lanes.length - q
    blocks := blocks ++ [(.slice k, .sliceU w.toNat (-acc) (t = 2))]
    wires := wires ++ [⟨.busIn, 1, .slice k, 1⟩]
    let src := if t = 2 then BE.slice k else BE.reint k
    if t ≠ 2 then
      blocks := blocks ++ [(.reint k, .reinterpret (if t = 1 then .signed else .unsigned) bp)]
      wires := wires ++ [⟨.slice k, 1, .reint k, 1⟩]
    blocks := blocks ++ [(.out k, .outport port)]
    wires := wires ++ [⟨src, 1, .out k, 1⟩]
    port := port + 1
  acc := acc + w
  return .yield (blocks, wires, acc, port)

private def beProgram (lanes : List BusExpandLane) : Except String (Netlist BE) := do
  let _ ← forIn (List.range lanes.length) PUnit.unit (beValidStep lanes)
  let s ← forIn (List.range lanes.length) ([(BE.busIn, Prim.inport 1)], [], 0, 1)
    (beMakeStep lanes)
  return (Netlist.mk s.1 s.2.1 (beName lanes.length)).clean

private theorem busExpand_eq_program (lanes : List BusExpandLane) :
    busExpand (busExpandParams lanes) = beProgram lanes := by
  by_cases h1 : lanes.length = 1
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
    cases a with
    | mk w bp s =>
      cases s <;> simp [busExpand, busExpandParams, beProgram, beValidStep,
        beMakeStep, beAt, List.forIn_cons] <;> rfl
  · simp only [busExpand, busExpandParams, beProgram, Bool.not_false, Bool.false_eq_true,
      List.length_map, ne_eq, not_true_eq_false, false_and, false_or, ↓reduceIte,
      Int.toNat_natCast, h1]
    rfl

private theorem be_valid_step (lanes : List BusExpandLane)
    (hval : ∀ a ∈ lanes, a.Valid) (q : ℕ) (hq : q < lanes.length) (s : PUnit) :
    beValidStep lanes q s = .ok (.yield s) := by
  have ha := be_lane_valid lanes q hval hq
  have hb : ¬ (beLane lanes q).bp > ((beLane lanes q).width : ℤ) := not_lt.mpr ha.2
  cases s
  cases hs : (beLane lanes q).signed <;>
    simp [beValidStep, beAt, List.getElem?_map, be_lane_get lanes q hq, hb, hs, ha.1.ne'] <;> rfl

private def beDrawStep (lanes : List BusExpandLane) (q : ℕ) (s : BeState) : BeState :=
  let a := beLane lanes q
  let k := lanes.length - q
  (s.1 ++ [(.slice k, .sliceU a.width (-s.2.2.1) false),
    (.reint k, .reinterpret (beArith a) a.bp), (.out k, .outport s.2.2.2)],
   s.2.1 ++ [⟨.busIn, 1, .slice k, 1⟩, ⟨.slice k, 1, .reint k, 1⟩,
    ⟨.reint k, 1, .out k, 1⟩], s.2.2.1 + a.width, s.2.2.2 + 1)

private theorem be_make_step (lanes : List BusExpandLane) (q : ℕ)
    (hq : q < lanes.length) (s : BeState) :
    beMakeStep lanes q s = .ok (.yield (beDrawStep lanes q s)) := by
  cases hs : (beLane lanes q).signed <;>
    simp [beMakeStep, beDrawStep, beAt, List.getElem?_map, be_lane_get lanes q hq,
      beArith, hs, List.append_assoc] <;> rfl

private theorem be_validation (lanes : List BusExpandLane)
    (hval : ∀ a ∈ lanes, a.Valid) :
    forIn (List.range lanes.length) PUnit.unit (beValidStep lanes) =
      .ok PUnit.unit := by
  rw [forIn_congr_mem _ _ (fun _ s => pure (.yield s)) _
    (by intro q hq s; exact be_valid_step lanes hval q (List.mem_range.mp hq) s)]
  simp [List.forIn_pure_yield_eq_foldl]
  rfl

private theorem be_offset_succ (lanes : List BusExpandLane) (q : ℕ)
    (hq : q < lanes.length) :
    beOffset lanes (q+1) = beOffset lanes q + beWidth lanes q := by
  have hqw : q < (busExpandWidths lanes).length := by simpa [busExpandWidths] using hq
  unfold beOffset
  rw [List.sum_take_succ _ q hqw, ← List.getD_eq_getElem (busExpandWidths lanes) 0 hqw,
    be_width_get lanes q hq]

private theorem be_fold (lanes : List BusExpandLane) (n : ℕ) (hn : n ≤ lanes.length) :
    (List.range n).foldl (fun s q => beDrawStep lanes q s)
        ([(BE.busIn, Prim.inport 1)], [], 0, 1) =
      ([(BE.busIn, Prim.inport 1)] ++ (List.range n).flatMap (beBlocks lanes),
       (List.range n).flatMap (beWires lanes), (beOffset lanes n : ℤ), n+1) := by
  induction n with
  | zero => simp [beOffset]
  | succ n ih =>
    have hq : n < lanes.length := by omega
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp [beDrawStep, beBlocks, beWires, be_offset_succ lanes n hq,
      beWidth, List.flatMap_append, Nat.cast_add]

private theorem busExpand_eq_base (lanes : List BusExpandLane)
    (hval : ∀ a ∈ lanes, a.Valid) :
    busExpand (busExpandParams lanes) = .ok (beBase lanes).clean := by
  rw [busExpand_eq_program]
  unfold beProgram
  rw [be_validation lanes hval]
  change (do
    let s ← forIn (List.range lanes.length) ([(BE.busIn, Prim.inport 1)], [], 0, 1)
      (beMakeStep lanes)
    pure (Netlist.mk s.1 s.2.1 (beName lanes.length)).clean) = _
  rw [forIn_congr_mem _ _ (fun q s => pure (.yield (beDrawStep lanes q s))) _
    (by intro q hq s; exact be_make_step lanes q (List.mem_range.mp hq) s)]
  rw [List.forIn_pure_yield_eq_foldl]
  rw [be_fold lanes lanes.length (by omega)]
  rfl

private theorem be_mem_blocks (lanes : List BusExpandLane) (v : BE × Prim) :
    v ∈ (beBase lanes).blocks ↔ v = (.busIn, .inport 1) ∨
      ∃ q < lanes.length,
        v = (.slice (lanes.length-q), .sliceU (beLane lanes q).width
          (-(beOffset lanes q : ℤ)) false) ∨
        v = (.reint (lanes.length-q), .reinterpret (beArith (beLane lanes q)) (beLane lanes q).bp) ∨
        v = (.out (lanes.length-q), .outport (q+1)) := by
  simp [beBase, beBlocks, List.mem_flatMap, List.mem_range]

private theorem be_mem_wires (lanes : List BusExpandLane) (w : Wire BE) :
    w ∈ (beBase lanes).wires ↔ ∃ q < lanes.length,
      w = ⟨.busIn, 1, .slice (lanes.length-q), 1⟩ ∨
      w = ⟨.slice (lanes.length-q), 1, .reint (lanes.length-q), 1⟩ ∨
      w = ⟨.reint (lanes.length-q), 1, .out (lanes.length-q), 1⟩ := by
  simp [beBase, beWires, List.mem_flatMap, List.mem_range]

private theorem be_prim_in (lanes : List BusExpandLane) :
    (beBase lanes).prim .busIn = some (.inport 1) := by
  apply Netlist.prim_of_unique
  · exact (be_mem_blocks lanes _).mpr (Or.inl rfl)
  · intro v hv heq
    rcases (be_mem_blocks lanes v).mp hv with h | ⟨i,hi,h|h|h⟩
    · cases h; rfl
    · cases h; cases heq
    · cases h; cases heq
    · cases h; cases heq

private theorem be_prim_slice (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    (beBase lanes).prim (.slice (lanes.length-q)) = some
      (.sliceU (beLane lanes q).width (-(beOffset lanes q : ℤ)) false) := by
  apply Netlist.prim_of_unique
  · exact (be_mem_blocks lanes _).mpr (Or.inr ⟨q,hq,Or.inl rfl⟩)
  · intro v hv heq
    rcases (be_mem_blocks lanes v).mp hv with h | ⟨i,hi,h|h|h⟩
    · cases h; cases heq
    · cases h
      simp at heq
      have : i = q := by omega
      subst i
      rfl
    · cases h; cases heq
    · cases h; cases heq

private theorem be_prim_reint (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    (beBase lanes).prim (.reint (lanes.length-q)) = some
      (.reinterpret (beArith (beLane lanes q)) (beLane lanes q).bp) := by
  apply Netlist.prim_of_unique
  · exact (be_mem_blocks lanes _).mpr (Or.inr ⟨q,hq,Or.inr (Or.inl rfl)⟩)
  · intro v hv heq
    rcases (be_mem_blocks lanes v).mp hv with h | ⟨i,hi,h|h|h⟩
    · cases h; cases heq
    · cases h; cases heq
    · cases h
      simp at heq
      have : i = q := by omega
      subst i
      rfl
    · cases h; cases heq

private theorem be_prim_out (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    (beBase lanes).prim (.out (lanes.length-q)) = some (.outport (q+1)) := by
  apply Netlist.prim_of_unique
  · exact (be_mem_blocks lanes _).mpr (Or.inr ⟨q,hq,Or.inr (Or.inr rfl)⟩)
  · intro v hv heq
    rcases (be_mem_blocks lanes v).mp hv with h | ⟨i,hi,h|h|h⟩
    · cases h; cases heq
    · cases h; cases heq
    · cases h; cases heq
    · cases h
      simp at heq
      have : i = q := by omega
      subst i
      rfl

private theorem be_driver_slice (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    (beBase lanes).driver (.slice (lanes.length-q)) 1 = some (.busIn,1) := by
  apply Netlist.driver_of_unique
  · exact (be_mem_wires lanes _).mpr ⟨q,hq,Or.inl rfl⟩
  · intro w hw hdst hdp
    rcases (be_mem_wires lanes w).mp hw with ⟨i,hi,h|h|h⟩
    · cases h; rfl
    · cases h; cases hdst
    · cases h; cases hdst

private theorem be_driver_reint (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    (beBase lanes).driver (.reint (lanes.length-q)) 1 = some (.slice (lanes.length-q),1) := by
  apply Netlist.driver_of_unique
  · exact (be_mem_wires lanes _).mpr ⟨q,hq,Or.inr (Or.inl rfl)⟩
  · intro w hw hdst hdp
    rcases (be_mem_wires lanes w).mp hw with ⟨i,hi,h|h|h⟩
    · cases h; cases hdst
    · cases h
      simp at hdst
      have : i = q := by omega
      subst i
      rfl
    · cases h; cases hdst

private theorem be_driver_out (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length) :
    (beBase lanes).driver (.out (lanes.length-q)) 1 = some (.reint (lanes.length-q),1) := by
  apply Netlist.driver_of_unique
  · exact (be_mem_wires lanes _).mpr ⟨q,hq,Or.inr (Or.inr rfl)⟩
  · intro w hw hdst hdp
    rcases (be_mem_wires lanes w).mp hw with ⟨i,hi,h|h|h⟩
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h
      simp at hdst
      have : i = q := by omega
      subst i
      rfl

private theorem be_clean (lanes : List BusExpandLane) (hn : 0 < lanes.length) :
    (beBase lanes).clean = beBase lanes := by
  apply Netlist.clean_eq_self
  · intro b p hb j hj
    rcases (be_mem_blocks lanes (b,p)).mp hb with h | ⟨q,hq,h|h|h⟩
    · cases h
      simp [Prim.arity] at hj
    · cases h
      have hj0 : j = 0 := by simp [Prim.arity] at hj; omega
      subst j
      simp [be_driver_slice lanes q hq]
    · cases h
      have hj0 : j = 0 := by simp [Prim.arity] at hj; omega
      subst j
      simp [be_driver_reint lanes q hq]
    · cases h
      have hj0 : j = 0 := by simp [Prim.arity] at hj; omega
      subst j
      simp [be_driver_out lanes q hq]
  · intro b p hb
    rcases (be_mem_blocks lanes (b,p)).mp hb with h | ⟨q,hq,h|h|h⟩
    · cases h
      refine ⟨⟨.busIn,1,.slice (lanes.length-0),1⟩, ?_, ?_⟩
      · exact (be_mem_wires lanes _).mpr ⟨0,hn,Or.inl rfl⟩
      · simp
    · cases h
      refine ⟨⟨.busIn,1,.slice (lanes.length-q),1⟩, ?_, ?_⟩
      · exact (be_mem_wires lanes _).mpr ⟨q,hq,Or.inl rfl⟩
      · simp
    · cases h
      refine ⟨⟨.slice (lanes.length-q),1,.reint (lanes.length-q),1⟩, ?_, ?_⟩
      · exact (be_mem_wires lanes _).mpr ⟨q,hq,Or.inr (Or.inl rfl)⟩
      · simp
    · cases h
      refine ⟨⟨.reint (lanes.length-q),1,.out (lanes.length-q),1⟩, ?_, ?_⟩
      · exact (be_mem_wires lanes _).mpr ⟨q,hq,Or.inr (Or.inr rfl)⟩
      · simp

/-- The explicit pre-cleanup drawing generated for the canonical arithmetic lanes. -/
def busExpandDrawing (lanes : List BusExpandLane) : Netlist BE := beBase lanes

/-- All blocks in the nonempty drawing are connected and driven, so cleanup does not
remove or change any of them. -/
theorem busExpand_drawing_clean (lanes : List BusExpandLane) (hn : 0 < lanes.length) :
    (busExpandDrawing lanes).clean = busExpandDrawing lanes := be_clean lanes hn

/-- The actual arbitrary-size generator succeeds and returns the pre-cleanup drawing. -/
theorem busExpand_generate (lanes : List BusExpandLane) (hn : 0 < lanes.length)
    (hval : ∀ a ∈ lanes, a.Valid) :
    busExpand (busExpandParams lanes) = .ok (busExpandDrawing lanes) := by
  rw [busExpand_eq_base lanes hval, be_clean lanes hn]
  rfl

private theorem be_offset_width_le (lanes : List BusExpandLane) (q : ℕ)
    (hq : q < lanes.length) :
    beOffset lanes q + beWidth lanes q ≤ (busExpandWidths lanes).sum := by
  have he : ((busExpandWidths lanes).take (q+1)).sum +
      ((busExpandWidths lanes).drop (q+1)).sum = (busExpandWidths lanes).sum := by
    rw [← List.sum_append, List.take_append_drop]
  rw [← be_offset_succ lanes q hq]
  simp only [beOffset] at *
  omega

private theorem be_eval_slice (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x t g : ℕ)
    (hw : ty.w = (busExpandWidths lanes).sum) (hx : inp 1 t = some ⟨ty,x⟩) :
    (beBase lanes).eval inp (g+2) t (.slice (lanes.length-q)) 1 =
      some ⟨{w := (beLane lanes q).width}, Casper.field (busExpandWidths lanes) x q⟩ := by
  have hle := be_offset_width_le lanes q hq
  have hneg : -(beOffset lanes q : ℤ) ≤ 0 := by omega
  have hlo : 0 ≤ ((busExpandWidths lanes).sum : ℤ) + -(beOffset lanes q : ℤ) -
      (beWidth lanes q : ℤ) := by omega
  have hnat : (((busExpandWidths lanes).sum : ℤ) + -(beOffset lanes q : ℤ) -
      (beWidth lanes q : ℤ)).toNat =
        (busExpandWidths lanes).sum - beOffset lanes q - beWidth lanes q := by omega
  rw [(beBase lanes).eval_unary0 inp (be_prim_slice lanes q hq)
    (be_driver_slice lanes q hq) rfl rfl rfl rfl (by intro n h; cases h)]
  rw [(beBase lanes).eval_inport inp (be_prim_in lanes), hx]
  simp only [Option.bind_some]
  simp only [Prim.evalComb, Prim.sliceTy, Bool.false_eq_true, ↓reduceIte, hw]
  change (((busExpandWidths lanes).sum : ℤ) + -(beOffset lanes q : ℤ) -
      ((beLane lanes q).width : ℤ)).toNat =
        (busExpandWidths lanes).sum - beOffset lanes q - (beLane lanes q).width at hnat
  rw [ite_eq_left (by exact ⟨hneg, hlo, Or.inl (by simp)⟩), hnat, ← Casper.sliceMSB_eq_field]
  simp only [Casper.sliceMSB, be_width_get lanes q hq]
  rfl

private theorem be_eval_out (lanes : List BusExpandLane) (q : ℕ) (hq : q < lanes.length)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x t g : ℕ)
    (hw : ty.w = (busExpandWidths lanes).sum) (hx : inp 1 t = some ⟨ty,x⟩) :
    (beBase lanes).eval inp (g+4) t (.out (lanes.length-q)) 1 =
      some ⟨(lanes[q]'hq).ty, Casper.field (busExpandWidths lanes) x q⟩ := by
  rw [(beBase lanes).eval_outport inp (be_prim_out lanes q hq) (be_driver_out lanes q hq)]
  rw [(beBase lanes).eval_unary0 inp (be_prim_reint lanes q hq)
    (be_driver_reint lanes q hq) rfl rfl rfl rfl (by intro n h; cases h)]
  rw [be_eval_slice lanes q hq inp ty x t g hw hx]
  simp [Prim.evalComb, BusExpandLane.ty, beArith, beLane, List.getElem?_eq_getElem hq]

/-- For arbitrary-size arithmetic lanes, the actual generator succeeds; cleanup leaves
its drawing intact. Each declared output has physical port `q+1` and carries field
`q` from the packed input, in the lane's declared type. The input word may contain
any natural-number bits; its type's width is exactly the sum of the lane widths. -/
theorem busExpand_correct (lanes : List BusExpandLane) (hn : 0 < lanes.length)
    (hval : ∀ a ∈ lanes, a.Valid) (inp : ℕ → ℕ → Option TV) (ty : Ty) (x t f : ℕ)
    (hw : ty.w = (busExpandWidths lanes).sum) (hx : inp 1 t = some ⟨ty,x⟩) (hf : 4 ≤ f) :
    ∃ nl, busExpand (busExpandParams lanes) = .ok nl ∧
      (∀ q (hq : q < lanes.length),
        nl.prim (.out (lanes.length-q)) = some (.outport (q+1)) ∧
        nl.eval inp f t (.out (lanes.length-q)) 1 =
          some ⟨(lanes[q]'hq).ty, Casper.field (busExpandWidths lanes) x q⟩) := by
  refine ⟨beBase lanes, ?_, ?_⟩
  · rw [busExpand_eq_base lanes hval, be_clean lanes hn]
  · intro q hq
    refine ⟨be_prim_out lanes q hq, ?_⟩
    obtain ⟨g,rfl⟩ : ∃ g, f = g+4 := ⟨f-4, by omega⟩
    exact be_eval_out lanes q hq inp ty x t g hw hx

/-- The same per-output contract for any netlist returned by the generator. -/
theorem busExpand_eval (lanes : List BusExpandLane) (hn : 0 < lanes.length)
    (hval : ∀ a ∈ lanes, a.Valid) (inp : ℕ → ℕ → Option TV) (ty : Ty) (x t f : ℕ)
    (hw : ty.w = (busExpandWidths lanes).sum) (hx : inp 1 t = some ⟨ty,x⟩) (hf : 4 ≤ f)
    (nl : Netlist BE) (hg : busExpand (busExpandParams lanes) = .ok nl) :
    ∀ q (hq : q < lanes.length),
      nl.prim (.out (lanes.length-q)) = some (.outport (q+1)) ∧
      nl.eval inp f t (.out (lanes.length-q)) 1 =
        some ⟨(lanes[q]'hq).ty, Casper.field (busExpandWidths lanes) x q⟩ := by
  obtain ⟨nl', hg', ho⟩ := busExpand_correct lanes hn hval inp ty x t f hw hx hf
  have h : nl' = nl := Except.ok.inj (hg'.symm.trans hg)
  simpa [h] using ho

end Casper.Blocks
