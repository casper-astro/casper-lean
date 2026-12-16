/- Proof preparation for the generated positive-width `munge` drawing. -/
import CasperLean.Blocks.Bus
import CasperLean.Core.StructureLemmas
import CasperLean.Core.LibraryLemmas
import CasperLean.Blocks.BusExpandRunProofs
import CasperLean.Blocks.BusCreateRunProofs

namespace Casper.Blocks
open Casper.HW

/-- Explicit positive-width divisions and zero-based output selection order. -/
def mungeParams (widths order : List ℕ) (a : Arith) (bp : ℤ) : MungeP :=
  ⟨widths.length, widths.map (fun (w : ℕ) => (w : ℤ)), order.map (fun (q : ℕ) => (q : ℤ)), a, bp⟩

private theorem mg_widths_nonzero (widths : List ℕ) (hw : ∀ w ∈ widths, 0 < w) :
    (widths.map (fun (w : ℕ) => (w : ℤ))).filter (· ≠ 0) = widths.map (fun (w : ℕ) => (w : ℤ)) := by
  apply List.filter_eq_self.mpr
  intro v hv
  obtain ⟨w, hmem, rfl⟩ := List.mem_map.mp hv
  have h : w ≠ 0 := (hw w hmem).ne'
  simp [h]

private theorem mg_zero_indices_empty (widths : List ℕ) (hw : ∀ w ∈ widths, 0 < w) :
    (List.range widths.length).filter
      (fun i => (widths.map (fun (w : ℕ) => (w : ℤ))).getD i 0 = 0) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro i hi
  have hi' : i < widths.length := List.mem_range.mp hi
  have hmem : widths[i] ∈ widths := List.getElem_mem _
  have hw' := hw widths[i] hmem
  simp [List.getElem?_eq_getElem hi', hw'.ne']

/-- With positive widths, the generator's zero-removal phase leaves every width
and every requested output index unchanged. -/
theorem munge_positive_bookkeeping (widths order : List ℕ)
    (hw : ∀ w ∈ widths, 0 < w) :
    ((mungeParams widths order .unsigned 0).divSize.filter (· ≠ 0)) =
      widths.map (fun (w : ℕ) => (w : ℤ)) ∧
    Casper.Munge.orderMod
      ((List.range (mungeParams widths order .unsigned 0).divSize.length).filter
        (fun i => (mungeParams widths order .unsigned 0).divSize.getD i 0 = 0))
      (mungeParams widths order .unsigned 0).order = some (order.map (fun (q : ℕ) => (q : ℤ))) := by
  constructor
  · exact mg_widths_nonzero widths hw
  · simp only [mungeParams, List.length_map]
    change Casper.Munge.orderMod
      ((List.range widths.length).filter
        (fun i => (widths.map (fun (w : ℕ) => (w : ℤ))).getD i 0 = 0))
      (order.map (fun (q : ℕ) => (q : ℤ))) = _
    rw [mg_zero_indices_empty widths hw]
    rfl

/-- `munge`'s split is an unsigned, zero-binary-point lane for each width. -/
def mungeLanes (widths : List ℕ) : List BusExpandLane :=
  widths.map fun w => ⟨w, 0, false⟩

private theorem mungeLanes_valid (widths : List ℕ) (hw : ∀ w ∈ widths, 0 < w) :
    ∀ lane ∈ mungeLanes widths, lane.Valid := by
  intro lane hlane
  obtain ⟨w, hmem, rfl⟩ := List.mem_map.mp hlane
  exact ⟨hw w hmem, by simp⟩

/-- In arbitrary-width mode the generator ignores its `outputNum` field. -/
theorem busExpand_arbitrary_outputNum (ws bps ats : List ℤ) (n m : ℤ) :
    busExpand ⟨false,n,ws,bps,ats⟩ = busExpand ⟨false,m,ws,bps,ats⟩ := by
  rfl

/-- The nested splitter configured by positive-width `munge` is the same
actual arbitrary-lane drawing as the general bus-expand proof. -/
theorem munge_split_generate (widths : List ℕ) (hn : 0 < widths.length)
    (hw : ∀ w ∈ widths, 0 < w) :
    busExpand ⟨false, widths.length, widths.map (fun (w : ℕ) => (w : ℤ)),
      List.replicate widths.length 0, List.replicate widths.length 0⟩ =
      .ok (busExpandDrawing (mungeLanes widths)) := by
  have he : busExpandParams (mungeLanes widths) =
      ⟨false, 0, widths.map (fun (w : ℕ) => (w : ℤ)),
        List.replicate widths.length 0, List.replicate widths.length 0⟩ := by
    simp [busExpandParams, mungeLanes, List.map_map, Function.comp_def]
  rw [busExpand_arbitrary_outputNum _ _ _ _ 0, ← he]
  apply busExpand_generate
  · simpa [mungeLanes] using hn
  · exact mungeLanes_valid widths hw

/-- The width of the bus after selecting fields in the requested order. -/
def mungeSelectedWidth (widths order : List ℕ) : ℕ :=
  (Casper.Munge.outWidths widths order).sum

private def mgCountStep (ds : List ℤ) (o z : ℤ) : Except String (ForInStep ℤ) := do
  if o < 0 then throw "Index in position 1 is invalid (order entry < 0 after zero removal)"
  if ds.length = 1 then
    return .yield (z + ds.getD 0 0 * (o+1))
  else
    match ds[(o + 1 - 1).toNat]? with
    | some v => return .yield (z+v)
    | none => throw "Index exceeds the number of array elements"

private theorem mgCountStep_of_nat (widths : List ℕ) (q : ℕ) (hq : q < widths.length)
    (hn : 1 < widths.length) (z : ℤ) :
    mgCountStep (widths.map (fun (w : ℕ) => (w : ℤ))) q z =
      .ok (.yield (z + (widths[q]'hq : ℤ))) := by
  have hpos : ¬(q : ℤ) < 0 := by omega
  have hlen' : widths.length ≠ 1 := by omega
  simp [mgCountStep, hpos, hlen', List.getElem?_eq_getElem hq]
  rfl

private theorem mgCount_forIn (widths order : List ℕ) (hn : 1 < widths.length)
    (ho : ∀ q ∈ order, q < widths.length) (z : ℤ) :
    forIn (order.map (fun (q : ℕ) => (q : ℤ))) z
        (mgCountStep (widths.map (fun (w : ℕ) => (w : ℤ)))) =
      .ok (z + (mungeSelectedWidth widths order : ℤ)) := by
  induction order generalizing z with
  | nil => simp [mungeSelectedWidth, Casper.Munge.outWidths]; rfl
  | cons q qs ih =>
    have hq : q < widths.length := ho q (by simp)
    have hs : ∀ k ∈ qs, k < widths.length := by intro k hk; exact ho k (by simp [hk])
    simp only [List.map_cons, List.forIn_cons]
    rw [mgCountStep_of_nat widths q hq hn z]
    have he : (widths[q]'hq : ℤ) = (widths.getD q 0 : ℤ) := by
      rw [List.getD_eq_getElem _ _ hq]
    change forIn (qs.map (fun (k : ℕ) => (k : ℤ)))
      (z + (widths[q]'hq : ℤ)) (mgCountStep (widths.map (fun (w : ℕ) => (w : ℤ)))) = _
    rw [ih hs]
    simp [mungeSelectedWidth, Casper.Munge.outWidths, he, Nat.cast_add, add_assoc]

private def mgName : MG → String
  | .din => "din" | .reinterpretOut => "reinterpret_out" | .dout => "dout"
  | .reinterpret => "reinterpret" | .split => "split" | .join => "join"

private def mgSplit (widths : List ℕ) : Prim :=
  let ds := widths.map (fun (w : ℕ) => (w : ℤ))
  let zs := List.replicate widths.length (0 : ℤ)
  .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of arbitrary size"), ("outputNum", toString widths.length),
     ("outputWidth", mat2str ds), ("outputBinaryPt", mat2str zs), ("outputArithmeticType", mat2str zs)]
    1 widths.length (Netlist.sem 64 (busExpand ⟨false, widths.length, ds, zs, zs⟩))

private def mgJoin (order : List ℕ) : Prim :=
  .lib "casper_library_flow_control/bus_create" [("inputNum", toString order.length)]
    order.length 1 (Netlist.sem 64 (busCreate order.length))

private def mgOrderWires (order : List ℕ) : List (Wire MG) :=
  (order.zip (List.range order.length)).map fun (q,d) => ⟨.split, q+1, .join, d+1⟩

/-- Explicit positive-width, multi-division drawing before `clean_blocks`. -/
def mungePositiveRaw (widths order : List ℕ) (a : Arith) (bp : ℤ) : Netlist MG :=
  Netlist.mk
    [(.din,.inport 1), (.reinterpretOut,.reinterpret a bp), (.dout,.outport 1),
     (.reinterpret,.reinterpret .unsigned 0), (.split,mgSplit widths), (.join,mgJoin order)]
    ([⟨.reinterpretOut,1,.dout,1⟩, ⟨.din,1,.reinterpret,1⟩, ⟨.reinterpret,1,.split,1⟩,
      ⟨.join,1,.reinterpretOut,1⟩] ++ mgOrderWires order)
    mgName

/-- The same drawing after the generator's cleanup pass. -/
def mungePositiveDrawing (widths order : List ℕ) (a : Arith) (bp : ℤ) : Netlist MG :=
  (mungePositiveRaw widths order a bp).clean

private def mgWireStep (n count : ℕ) (od : ℤ × ℕ) (ws : List (Wire MG)) :
    Except String (ForInStep (List (Wire MG))) := do
  let (o,d) := od
  let sp := (o+1).toNat
  if sp > n then throw s!"Invalid Simulink object name: split/{sp}"
  if d+1 > count then throw s!"Invalid Simulink object name: join/{d+1}"
  return .yield (ws ++ [⟨.split,sp,.join,d+1⟩])

private theorem mgWireStep_nat (n count q d : ℕ) (hq : q < n) (hd : d < count)
    (ws : List (Wire MG)) : mgWireStep n count (q,d) ws =
      .ok (.yield (ws ++ [⟨.split,q+1,.join,d+1⟩])) := by
  have hsp : ((q : ℤ)+1).toNat = q+1 := by omega
  simp [mgWireStep, hsp, show ¬q+1 > n by omega, show ¬d+1 > count by omega]
  rfl

private theorem mgWire_forIn_aux (order : List ℕ) (start n count : ℕ)
    (hord : ∀ q ∈ order, q < n) (hc : start+order.length ≤ count)
    (ws : List (Wire MG)) :
    forIn ((order.map (fun (q : ℕ) => (q : ℤ))).zip (List.range' start order.length)) ws
      (mgWireStep n count) =
      .ok (ws ++ (order.zip (List.range' start order.length)).map
        (fun (q,d) => ⟨.split,q+1,.join,d+1⟩)) := by
  induction order generalizing start ws with
  | nil => simp; rfl
  | cons q qs ih =>
    have hq : q < n := hord q (by simp)
    have htail : ∀ k ∈ qs, k < n := by intro k hk; exact hord k (by simp [hk])
    have hc' : start+1+qs.length ≤ count := by simp at hc; omega
    have hstart : start < count := by simp at hc; omega
    simp only [List.length_cons, List.map_cons, List.range'_succ, List.zip_cons_cons, List.forIn_cons]
    rw [mgWireStep_nat n count q start hq hstart ws]
    change forIn ((qs.map (fun (k : ℕ) => (k : ℤ))).zip (List.range' (start+1) qs.length))
      (ws ++ [⟨.split,q+1,.join,start+1⟩]) (mgWireStep n count) = _
    simpa [List.append_assoc] using
      ih (start+1) htail hc' (ws ++ [(⟨.split,q+1,.join,start+1⟩ : Wire MG)])

private theorem mgWire_forIn (order : List ℕ) (n : ℕ)
    (hord : ∀ q ∈ order, q < n) (ws : List (Wire MG)) :
    forIn ((order.map (fun (q : ℕ) => (q : ℤ))).zip (List.range order.length)) ws
      (mgWireStep n order.length) = .ok (ws ++ mgOrderWires order) := by
  simpa only [List.range_eq_range', zero_add, mgOrderWires] using
    mgWire_forIn_aux order 0 n order.length hord (by omega) ws

/-- The actual nested `munge` splitter returns each selected unsigned field
at its physical port, at every horizon. -/
theorem munge_split_sem_value (widths : List ℕ) (hn : 0 < widths.length)
    (hw : ∀ w ∈ widths, 0 < w) (q fuel T t : ℕ) (hq : q < widths.length) (ht : t ≤ T)
    (ins : Array (Array (Option TV))) (v : TV) (hwidth : v.ty.w = widths.sum)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ((Netlist.sem fuel
      (busExpand ⟨false, widths.length, widths.map (fun (w : ℕ) => (w : ℤ)),
        List.replicate widths.length 0, List.replicate widths.length 0⟩) ins T)[q]?.bind
          (·[t]?)).getD none = some ⟨{w := widths[q]}, field widths v.bits q⟩ := by
  rw [munge_split_generate widths hn hw]
  change (((busExpandDrawing (mungeLanes widths)).run ins T)[q]?.bind (·[t]?)).getD none = _
  rw [busExpandDrawing_run]
  have hq' : q < (mungeLanes widths).length := by simpa [mungeLanes] using hq
  have hwidth' : v.ty.w = (busExpandWidths (mungeLanes widths)).sum := by
    simpa [busExpandWidths, mungeLanes, List.map_map, Function.comp_def] using hwidth
  have h := busExpandLaneStreams_value (mungeLanes widths) q T t hq' ht ins v hwidth' hx
  simpa [busExpandWidths, mungeLanes, List.map_map, Function.comp_def, BusExpandLane.ty] using h


private def mgCountMulti (ds : List ℤ) (o z : ℤ) : Except String (ForInStep ℤ) := do
  if o < 0 then throw "Index in position 1 is invalid (order entry < 0 after zero removal)"
  match ds[(o+1-1).toNat]? with
  | some v => return .yield (z+v)
  | none => throw "Index exceeds the number of array elements"

private theorem mgCountMulti_forIn (widths order : List ℕ) (hn : 1 < widths.length)
    (ho : ∀ q ∈ order, q < widths.length) (z : ℤ) :
    forIn (order.map (fun (q : ℕ) => (q : ℤ))) z
        (mgCountMulti (widths.map (fun (w : ℕ) => (w : ℤ)))) =
      .ok (z + (mungeSelectedWidth widths order : ℤ)) := by
  have h := mgCount_forIn widths order hn ho z
  have he : mgCountStep (widths.map (fun (w : ℕ) => (w : ℤ))) =
      mgCountMulti (widths.map (fun (w : ℕ) => (w : ℤ))) := by
    funext o z
    have hne : widths.length ≠ 1 := by omega
    simp [mgCountStep, mgCountMulti, hne]
  rw [he] at h
  exact h


theorem munge_positive_generate (widths order : List ℕ) (a : Arith) (bp : ℤ)
    (hn : 1 < widths.length) (hw : ∀ w ∈ widths, 0 < w)
    (ho : ∀ q ∈ order, q < widths.length)
    (hb : bp ≤ (mungeSelectedWidth widths order : ℤ)) :
    munge (mungeParams widths order a bp) = .ok (mungePositiveDrawing widths order a bp) := by
  have hf := mg_widths_nonzero widths hw
  have hz := mg_zero_indices_empty widths hw
  have hno : ((order.map (fun (q : ℕ) => (q : ℤ))).any
      (fun o => o < 0 ∨ o > (widths.length : ℤ)-1)) = false := by
    rw [List.any_eq_false]
    intro v hv
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
    have hq' := ho q hq
    simp only [decide_eq_true_eq]
    omega
  have hn0 : ¬(widths.length : ℤ) < 1 := by omega
  have hn2 : ¬(widths.length : ℤ) < 2 := by omega
  have hne : widths.length ≠ 1 := by omega
  have hall : (widths.map (fun (w : ℕ) => (w : ℤ))).all (fun x => x < 1) = false := by
    rw [List.all_eq_false]
    have hpos : 0 < widths.length := by omega
    refine ⟨(widths[0]'hpos : ℤ), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨widths[0], List.getElem_mem _, rfl⟩
    · have hwidth := hw widths[0] (List.getElem_mem hpos)
      simp only [decide_eq_true_eq]
      omega
  change munge ⟨widths.length, widths.map (fun (w : ℕ) => (w : ℤ)),
    order.map (fun (q : ℕ) => (q : ℤ)), a, bp⟩ = _
  unfold munge
  dsimp
  simp only [List.length_map, hn0, hn2, hne, hall, hno, Bool.false_eq_true,
    not_true_eq_false, and_false, ↓reduceIte, hf, hz, Casper.Munge.orderMod]
  dsimp
  simp only [List.flatMap_nil, List.foldl_nil, List.foldlM_nil]
  dsimp
  change (do
    let n ← forIn (order.map (fun (q : ℕ) => (q : ℤ))) 0
      (mgCountMulti (widths.map (fun (w : ℕ) => (w : ℤ))))
    _) = _
  rw [mgCountMulti_forIn widths order hn ho 0]
  have hb' : ¬(mungeSelectedWidth widths order : ℤ) < bp := by omega
  simp only [zero_add, List.length_map]
  change (if (mungeSelectedWidth widths order : ℤ) < bp then _ else _) = _
  rw [ite_eq_right hb']
  change (do
    let wires ← forIn ((order.map (fun (q : ℕ) => (q : ℤ))).zip (List.range order.length))
      ([⟨.reinterpretOut,1,.dout,1⟩, ⟨.din,1,.reinterpret,1⟩,
       ⟨.reinterpret,1,.split,1⟩, ⟨.join,1,.reinterpretOut,1⟩] : List (Wire MG))
      (mgWireStep widths.length order.length)
    _) = _
  rw [mgWire_forIn order widths.length ho]
  rfl


private theorem mgOrderWires_mem (order : List ℕ) (w : Wire MG) :
    w ∈ mgOrderWires order ↔ ∃ (j : ℕ) (hj : j < order.length),
      w = ⟨.split, order[j]+1, .join, j+1⟩ := by
  unfold mgOrderWires
  constructor
  · intro hw
    obtain ⟨⟨q,j⟩, hmem, rfl⟩ := List.mem_map.mp hw
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hmem
    have hi' : i < order.length := by simpa [List.length_zip] using hi
    have hz : (order.zip (List.range order.length))[i] = (order[i], i) := by
      simp [List.getElem_zip, List.getElem_range]
    have hp : (order[i]'hi', i) = (q,j) := hz.symm.trans he
    cases hp
    exact ⟨j,hi',rfl⟩
  · rintro ⟨j,hj,rfl⟩
    apply List.mem_map.mpr
    refine ⟨(order[j],j), ?_, rfl⟩
    have hj' : j < (order.zip (List.range order.length)).length := by simp [List.length_zip, hj]
    have hz : (order.zip (List.range order.length))[j] = (order[j],j) := by
      simp [List.getElem_zip, List.getElem_range]
    rw [← hz]
    exact List.getElem_mem hj'

private theorem mgRaw_wire_mem (widths order : List ℕ) (a : Arith) (bp : ℤ) (w : Wire MG) :
    w ∈ (mungePositiveRaw widths order a bp).wires ↔
      w = ⟨.reinterpretOut,1,.dout,1⟩ ∨ w = ⟨.din,1,.reinterpret,1⟩ ∨
      w = ⟨.reinterpret,1,.split,1⟩ ∨ w = ⟨.join,1,.reinterpretOut,1⟩ ∨
      ∃ (j : ℕ) (hj : j < order.length), w = ⟨.split,order[j]+1,.join,j+1⟩ := by
  simp [mungePositiveRaw, mgOrderWires_mem]

private theorem mgDriver_join (widths order : List ℕ) (a : Arith) (bp : ℤ)
    (j : ℕ) (hj : j < order.length) :
    (mungePositiveRaw widths order a bp).driver .join (j+1) = some (.split,order[j]+1) := by
  apply Netlist.driver_of_unique
  · exact (mgRaw_wire_mem widths order a bp _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,hj,rfl⟩))))
  · intro w hw hdst hdp
    rcases (mgRaw_wire_mem widths order a bp w).mp hw with h | h | h | h | ⟨k,hk,h⟩
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h
      simp at hdp
      have : k = j := by omega
      subst k
      rfl

/-- Every block of the generated multi-division graph survives cleanup; this
includes empty order vectors, where the join has zero inputs. -/
theorem mungePositive_clean (widths order : List ℕ) (a : Arith) (bp : ℤ) :
    mungePositiveDrawing widths order a bp = mungePositiveRaw widths order a bp := by
  unfold mungePositiveDrawing
  apply Netlist.clean_eq_self
  · intro blk p hblk j hj
    simp only [mungePositiveRaw, List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with h | h | h | h | h | h
    · cases h; simp [Prim.arity] at hj
    · cases h
      have hj0 : j = 0 := by simp [Prim.arity] at hj; omega
      subst j
      simp [mungePositiveRaw, Netlist.driver]
    · cases h
      have hj0 : j = 0 := by simp [Prim.arity] at hj; omega
      subst j
      simp [mungePositiveRaw, Netlist.driver]
    · cases h
      have hj0 : j = 0 := by simp [Prim.arity] at hj; omega
      subst j
      simp [mungePositiveRaw, Netlist.driver]
    · cases h
      have hj0 : j = 0 := by simp [mgSplit, Prim.arity] at hj; omega
      subst j
      simp [mungePositiveRaw, Netlist.driver]
    · cases h
      have hj' : j < order.length := by simpa [mgJoin, Prim.arity] using hj
      simp [mgDriver_join widths order a bp j hj']
  · intro blk p hblk
    simp only [mungePositiveRaw, List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with h | h | h | h | h | h <;> cases h <;>
      simp [mungePositiveRaw]

/-- Under positive explicit widths, cleanup is inert and the actual generator
returns the displayed split-and-rejoin drawing. -/
theorem munge_positive_eq (widths order : List ℕ) (a : Arith) (bp : ℤ)
    (hn : 1 < widths.length) (hw : ∀ w ∈ widths, 0 < w)
    (ho : ∀ q ∈ order, q < widths.length)
    (hb : bp ≤ (mungeSelectedWidth widths order : ℤ)) :
    munge (mungeParams widths order a bp) = .ok (mungePositiveRaw widths order a bp) := by
  rw [munge_positive_generate widths order a bp hn hw ho hb, mungePositive_clean]

private theorem mgPrim_din (widths order : List ℕ) (a : Arith) (bp : ℤ) :
    (mungePositiveRaw widths order a bp).prim .din = some (.inport 1) := by
  simp [mungePositiveRaw, Netlist.prim]
private theorem mgPrim_reinterpret (widths order : List ℕ) (a : Arith) (bp : ℤ) :
    (mungePositiveRaw widths order a bp).prim .reinterpret = some (.reinterpret .unsigned 0) := by
  simp [mungePositiveRaw, Netlist.prim]
private theorem mgPrim_split (widths order : List ℕ) (a : Arith) (bp : ℤ) :
    (mungePositiveRaw widths order a bp).prim .split = some (mgSplit widths) := by
  simp [mungePositiveRaw, Netlist.prim]
private theorem mgPrim_join (widths order : List ℕ) (a : Arith) (bp : ℤ) :
    (mungePositiveRaw widths order a bp).prim .join = some (mgJoin order) := by
  simp [mungePositiveRaw, Netlist.prim]
private theorem mgPrim_reinterpretOut (widths order : List ℕ) (a : Arith) (bp : ℤ) :
    (mungePositiveRaw widths order a bp).prim .reinterpretOut = some (.reinterpret a bp) := by
  simp [mungePositiveRaw, Netlist.prim]
private theorem mgPrim_dout (widths order : List ℕ) (a : Arith) (bp : ℤ) :
    (mungePositiveRaw widths order a bp).prim .dout = some (.outport 1) := by
  simp [mungePositiveRaw, Netlist.prim]

private theorem mgDriver_reinterpret (widths order : List ℕ) (a : Arith) (bp : ℤ) :
    (mungePositiveRaw widths order a bp).driver .reinterpret 1 = some (.din,1) := by
  simp [mungePositiveRaw, Netlist.driver]
private theorem mgDriver_split (widths order : List ℕ) (a : Arith) (bp : ℤ) :
    (mungePositiveRaw widths order a bp).driver .split 1 = some (.reinterpret,1) := by
  simp [mungePositiveRaw, Netlist.driver]
private theorem mgDriver_reinterpretOut (widths order : List ℕ) (a : Arith) (bp : ℤ) :
    (mungePositiveRaw widths order a bp).driver .reinterpretOut 1 = some (.join,1) := by
  simp [mungePositiveRaw, Netlist.driver]
private theorem mgDriver_dout (widths order : List ℕ) (a : Arith) (bp : ℤ) :
    (mungePositiveRaw widths order a bp).driver .dout 1 = some (.reinterpretOut,1) := by
  simp [mungePositiveRaw, Netlist.driver]

private def mgUnsigned (v : TV) : TV := ⟨{w := v.ty.w}, v.bits⟩

private theorem mgEval_reinterpret (widths order : List ℕ) (a : Arith) (bp : ℤ)
    (inp : ℕ → ℕ → Option TV) (v : TV) (t g : ℕ) (hx : inp 1 t = some v) :
    (mungePositiveRaw widths order a bp).eval inp (g+2) t .reinterpret 1 = some (mgUnsigned v) := by
  rw [(mungePositiveRaw widths order a bp).eval_unary0 inp
    (mgPrim_reinterpret widths order a bp) (mgDriver_reinterpret widths order a bp)
    rfl rfl rfl rfl (by intro n h; cases h)]
  rw [(mungePositiveRaw widths order a bp).eval_inport inp (mgPrim_din widths order a bp), hx]
  cases v with | mk ty bits => cases ty; rfl

private theorem mgEval_split (widths order : List ℕ) (a : Arith) (bp : ℤ)
    (hn : 0 < widths.length) (hw : ∀ w ∈ widths, 0 < w) (q : ℕ) (hq : q < widths.length)
    (inp : ℕ → ℕ → Option TV) (v : TV) (t g : ℕ) (hwidth : v.ty.w = widths.sum)
    (hx : inp 1 t = some v) :
    (mungePositiveRaw widths order a bp).eval inp (g+3) t .split (q+1) =
      some ⟨{w := widths[q]}, field widths v.bits q⟩ := by
  apply (mungePositiveRaw widths order a bp).eval_lib_unary_value inp
    (mgPrim_split widths order a bp) (mgDriver_split widths order a bp) (g+2) t (q+1)
    (mgUnsigned v) _ (mgEval_reinterpret widths order a bp inp v t g hx)
  intro ins hv
  have hr := munge_split_sem_value widths hn hw q 64 t t hq (Nat.le_refl t)
    ins (mgUnsigned v) (by simpa [mgUnsigned] using hwidth) hv
  simpa [mgSplit, mgUnsigned] using hr

private def mgSelected (widths order : List ℕ) (x j : ℕ) : TV :=
  let q := order.getD j 0
  ⟨{w := widths.getD q 0}, field widths x q⟩

private theorem mgMap_order {α : Type} (order : List ℕ) (f : ℕ → α) :
    (List.range order.length).map (fun j => f (order.getD j 0)) = order.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < order.length := by simpa using h2
    simp [List.getElem?_eq_getElem hi]

private theorem mgSelected_fields (widths order : List ℕ) (x : ℕ) :
    (List.range order.length).map (fun j => ((mgSelected widths order x j).bits,
      (mgSelected widths order x j).ty.w)) =
      order.map (fun q => (field widths x q, widths.getD q 0)) := by
  simpa [mgSelected] using mgMap_order order (fun q => (field widths x q, widths.getD q 0))

private theorem mgSelected_width (widths order : List ℕ) (x : ℕ) :
    ((List.range order.length).map (fun j => (mgSelected widths order x j).ty.w)).sum =
      mungeSelectedWidth widths order := by
  simpa [mgSelected, mungeSelectedWidth, Casper.Munge.outWidths] using
    congrArg List.sum (mgMap_order order (fun q => widths.getD q 0))

/-- Compose a proved arbitrary-arity library contract with the actual drivers
of its generated parent drawing. -/
private theorem mgEval_lib_many {ι : Type} [DecidableEq ι] (nl : Netlist ι)
    (inp : ℕ → ℕ → Option TV) {b : ι} {ref : String} {ps : List (String × String)}
    {nin nout : ℕ} {sem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))}
    (hp : nl.prim b = some (.lib ref ps nin nout sem)) (f t sp : ℕ)
    (v : ℕ → TV) (z : TV)
    (hdrivers : ∀ j < nin, ∃ s q, nl.driver b (j+1) = some (s,q) ∧
      nl.eval inp f t s q = some (v j))
    (hsem : ∀ ins : Array (Array (Option TV)),
      (∀ j < nin, (ins[j]?.bind (·[t]?)).getD none = some (v j)) →
      ((sem ins t)[sp-1]?.bind (·[t]?)).getD none = some z) :
    nl.eval inp (f+1) t b sp = some z := by
  rw [nl.eval_lib inp hp]
  apply hsem
  intro j hj
  obtain ⟨s,q,hd,he⟩ := hdrivers j hj
  simp [hj, hd, he]

private theorem mgEval_join_of_sem (widths order : List ℕ) (a : Arith) (bp : ℤ)
    (hn : 0 < widths.length) (hw : ∀ w ∈ widths, 0 < w)
    (ho : ∀ q ∈ order, q < widths.length)
    (inp : ℕ → ℕ → Option TV) (v : TV) (t g : ℕ) (hwidth : v.ty.w = widths.sum)
    (hx : inp 1 t = some v)
    (hsem : ∀ ins : Array (Array (Option TV)),
      (∀ j < order.length, (ins[j]?.bind (·[t]?)).getD none = some (mgSelected widths order v.bits j)) →
      ((Netlist.sem 64 (busCreate order.length) ins t)[0]?.bind (·[t]?)).getD none =
        some ⟨{w := mungeSelectedWidth widths order}, Casper.Munge.out widths order v.bits⟩) :
    (mungePositiveRaw widths order a bp).eval inp (g+4) t .join 1 =
      some ⟨{w := mungeSelectedWidth widths order}, Casper.Munge.out widths order v.bits⟩ := by
  apply mgEval_lib_many (mungePositiveRaw widths order a bp) inp
    (mgPrim_join widths order a bp) (g+3) t 1 (mgSelected widths order v.bits) _
  · intro j hj
    have hq : order[j] < widths.length := ho order[j] (List.getElem_mem hj)
    refine ⟨.split, order[j]+1, mgDriver_join widths order a bp j hj, ?_⟩
    have hh := mgEval_split widths order a bp hn hw order[j] hq inp v t g hwidth hx
    simpa [mgSelected, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hq] using hh
  · intro ins hv
    exact hsem ins hv

/-- Expected typed output of the positive-width munge drawing. -/
def mungeOutput (widths order : List ℕ) (a : Arith) (bp : ℤ) (x : ℕ) : TV :=
  ⟨{w := mungeSelectedWidth widths order, arith := a, bp := bp}, Casper.Munge.out widths order x⟩

private theorem mgEval_out_of_sem (widths order : List ℕ) (a : Arith) (bp : ℤ)
    (hn : 0 < widths.length) (hw : ∀ w ∈ widths, 0 < w)
    (ho : ∀ q ∈ order, q < widths.length)
    (inp : ℕ → ℕ → Option TV) (v : TV) (t g : ℕ) (hwidth : v.ty.w = widths.sum)
    (hx : inp 1 t = some v)
    (hsem : ∀ ins : Array (Array (Option TV)),
      (∀ j < order.length, (ins[j]?.bind (·[t]?)).getD none = some (mgSelected widths order v.bits j)) →
      ((Netlist.sem 64 (busCreate order.length) ins t)[0]?.bind (·[t]?)).getD none =
        some ⟨{w := mungeSelectedWidth widths order}, Casper.Munge.out widths order v.bits⟩) :
    (mungePositiveRaw widths order a bp).eval inp (g+6) t .dout 1 =
      some (mungeOutput widths order a bp v.bits) := by
  rw [(mungePositiveRaw widths order a bp).eval_outport inp
    (mgPrim_dout widths order a bp) (mgDriver_dout widths order a bp)]
  rw [(mungePositiveRaw widths order a bp).eval_unary0 inp
    (mgPrim_reinterpretOut widths order a bp) (mgDriver_reinterpretOut widths order a bp)
    rfl rfl rfl rfl (by intro n h; cases h)]
  rw [mgEval_join_of_sem widths order a bp hn hw ho inp v t g hwidth hx hsem]
  rfl

/-- Every selected output field equals the corresponding input field, even when
the order contains repeated selections. -/
theorem mungeOutput_field (widths order : List ℕ) (a : Arith) (bp : ℤ) (x i : ℕ)
    (hi : i < order.length) :
    field (Casper.Munge.outWidths widths order) (mungeOutput widths order a bp x).bits i =
      field widths x order[i] := by
  exact Casper.Munge.munge_field widths order x i hi

/-- The selected output bits always fit the sum of the selected field widths. -/
theorem mungeOutput_fitted (widths order : List ℕ) (a : Arith) (bp : ℤ) (x : ℕ) :
    (mungeOutput widths order a bp x).bits < 2^(mungeOutput widths order a bp x).ty.w := by
  exact Casper.Munge.out_lt widths order x


private theorem mgJoin_sem_value (widths order : List ℕ) (x : ℕ) (horder : 0 < order.length)
    (t : ℕ) (ins : Array (Array (Option TV)))
    (hv : ∀ j < order.length, (ins[j]?.bind (·[t]?)).getD none = some (mgSelected widths order x j)) :
    ((Netlist.sem 64 (busCreate order.length) ins t)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := mungeSelectedWidth widths order}, Casper.Munge.out widths order x⟩ := by
  have h := busCreate_sem_value order.length (by omega) 64 t t ins
    (mgSelected widths order x) (Nat.le_refl t) hv
  simpa [mgSelected_width, mgSelected_fields, Casper.Munge.out] using h

/-- For every legal nonempty selection order and positive multi-division widths,
the actual generated drawing's output is the requested permutation (or repeated
selection) of fields, packed MSB first and reinterpreted to the requested type.
The input bits need not fit their declared width. This is a top-level `eval`
contract using actual optimized runner semantics for both nested libraries. -/
theorem munge_positive_correct (widths order : List ℕ) (a : Arith) (bp : ℤ)
    (hn : 1 < widths.length) (hw : ∀ w ∈ widths, 0 < w)
    (horder : 0 < order.length) (ho : ∀ q ∈ order, q < widths.length)
    (hb : bp ≤ (mungeSelectedWidth widths order : ℤ))
    (inp : ℕ → ℕ → Option TV) (v : TV) (t f : ℕ)
    (hwidth : v.ty.w = widths.sum) (hx : inp 1 t = some v) (hf : 6 ≤ f) :
    ∃ nl, munge (mungeParams widths order a bp) = .ok nl ∧
      nl.eval inp f t .dout 1 = some (mungeOutput widths order a bp v.bits) := by
  refine ⟨mungePositiveRaw widths order a bp, munge_positive_eq widths order a bp hn hw ho hb, ?_⟩
  obtain ⟨g,rfl⟩ : ∃ g, f = g+6 := ⟨f-6, by omega⟩
  exact mgEval_out_of_sem widths order a bp (by omega) hw ho inp v t g hwidth hx
    (fun ins hv => mgJoin_sem_value widths order v.bits horder t ins hv)

/-- The same result for any netlist returned by the actual generator. -/
theorem munge_positive_eval (widths order : List ℕ) (a : Arith) (bp : ℤ)
    (hn : 1 < widths.length) (hw : ∀ w ∈ widths, 0 < w)
    (horder : 0 < order.length) (ho : ∀ q ∈ order, q < widths.length)
    (hb : bp ≤ (mungeSelectedWidth widths order : ℤ))
    (inp : ℕ → ℕ → Option TV) (v : TV) (t f : ℕ)
    (hwidth : v.ty.w = widths.sum) (hx : inp 1 t = some v) (hf : 6 ≤ f)
    (nl : Netlist MG) (hg : munge (mungeParams widths order a bp) = .ok nl) :
    nl.eval inp f t .dout 1 = some (mungeOutput widths order a bp v.bits) := by
  obtain ⟨nl',hg',he⟩ := munge_positive_correct widths order a bp hn hw horder ho hb inp v t f hwidth hx hf
  have h : nl' = nl := Except.ok.inj (hg'.symm.trans hg)
  simpa [h] using he

/-- Every field decoded from the actual generated output comes from the input
field specified by its selection order; repetitions are allowed. -/
theorem munge_positive_eval_field (widths order : List ℕ) (a : Arith) (bp : ℤ)
    (hn : 1 < widths.length) (hw : ∀ w ∈ widths, 0 < w)
    (horder : 0 < order.length) (ho : ∀ q ∈ order, q < widths.length)
    (hb : bp ≤ (mungeSelectedWidth widths order : ℤ))
    (inp : ℕ → ℕ → Option TV) (v : TV) (t f i : ℕ)
    (hwidth : v.ty.w = widths.sum) (hx : inp 1 t = some v) (hf : 6 ≤ f) (hi : i < order.length)
    (nl : Netlist MG) (hg : munge (mungeParams widths order a bp) = .ok nl) :
    (nl.eval inp f t .dout 1).map (fun out => field (Casper.Munge.outWidths widths order) out.bits i) =
      some (field widths v.bits order[i]) := by
  rw [munge_positive_eval widths order a bp hn hw horder ho hb inp v t f hwidth hx hf nl hg]
  simp only [Option.map_some]
  rw [mungeOutput_field widths order a bp v.bits i hi]

end Casper.Blocks
