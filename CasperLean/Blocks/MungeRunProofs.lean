/- Actual optimized runner and nested-library semantics of positive-width munge. -/
import CasperLean.Blocks.MungeProofs
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW

private def mgrSplit (widths : List ℕ) : Prim :=
  let ds := widths.map (fun (w : ℕ) => (w : ℤ))
  let zs := List.replicate widths.length (0 : ℤ)
  .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of arbitrary size"), ("outputNum", toString widths.length),
     ("outputWidth", mat2str ds), ("outputBinaryPt", mat2str zs), ("outputArithmeticType", mat2str zs)]
    1 widths.length (Netlist.sem 64 (busExpand ⟨false, widths.length, ds, zs, zs⟩))

private def mgrJoin (order : List ℕ) : Prim :=
  .lib "casper_library_flow_control/bus_create" [("inputNum", toString order.length)]
    order.length 1 (Netlist.sem 64 (busCreate order.length))

private def mgrOrderWires (order : List ℕ) : List (Wire MG) :=
  (order.zip (List.range order.length)).map fun (q,d) => ⟨.split,q+1,.join,d+1⟩

private theorem mgr_blocks (widths order : List ℕ) (a : Arith) (bp : ℤ) :
    (mungePositiveRaw widths order a bp).blocks =
      [(.din,.inport 1),(.reinterpretOut,.reinterpret a bp),(.dout,.outport 1),
       (.reinterpret,.reinterpret .unsigned 0),(.split,mgrSplit widths),(.join,mgrJoin order)] := rfl

private theorem mgr_wires (widths order : List ℕ) (a : Arith) (bp : ℤ) :
    (mungePositiveRaw widths order a bp).wires =
      [⟨.reinterpretOut,1,.dout,1⟩,⟨.din,1,.reinterpret,1⟩,⟨.reinterpret,1,.split,1⟩,
       ⟨.join,1,.reinterpretOut,1⟩] ++ mgrOrderWires order := rfl

private theorem mgrOrderWires_mem (order : List ℕ) (w : Wire MG) :
    w ∈ mgrOrderWires order ↔ ∃ (j : ℕ) (hj : j < order.length),
      w = ⟨.split, order[j]+1, .join, j+1⟩ := by
  unfold mgrOrderWires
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

private theorem mgrRaw_wire_mem (widths order : List ℕ) (a : Arith) (bp : ℤ) (w : Wire MG) :
    w ∈ (mungePositiveRaw widths order a bp).wires ↔
      w = ⟨.reinterpretOut,1,.dout,1⟩ ∨ w = ⟨.din,1,.reinterpret,1⟩ ∨
      w = ⟨.reinterpret,1,.split,1⟩ ∨ w = ⟨.join,1,.reinterpretOut,1⟩ ∨
      ∃ (j : ℕ) (hj : j < order.length), w = ⟨.split,order[j]+1,.join,j+1⟩ := by
  simp [mgr_wires, mgrOrderWires_mem]

private theorem mgrDriver_join (widths order : List ℕ) (a : Arith) (bp : ℤ)
    (j : ℕ) (hj : j < order.length) :
    (mungePositiveRaw widths order a bp).driver .join (j+1) = some (.split,order[j]+1) := by
  apply Netlist.driver_of_unique
  · exact (mgrRaw_wire_mem widths order a bp _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,hj,rfl⟩))))
  · intro w hw hdst hdp
    rcases (mgrRaw_wire_mem widths order a bp w).mp hw with h | h | h | h | ⟨k,hk,h⟩
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h
      simp at hdp
      have : k = j := by omega
      subst k
      rfl


private def mgrInput (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[0]?.bind (·[t]?)).getD none

private def mgrReinterpret (a : Arith) (bp : ℤ) (xs : Array (Option TV)) (T : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t =>
    (xs[t]?.getD none).bind fun v => (Prim.reinterpret a bp).evalComb [v]

private def mgrUnsigned (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  mgrReinterpret .unsigned 0 (mgrInput ins T) T

private def mgrSplitStreams (widths : List ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Option TV)) :=
  let raw := Netlist.sem 64 (busExpand ⟨false,widths.length,widths.map (fun w => (w:ℤ)),
    List.replicate widths.length 0,List.replicate widths.length 0⟩) #[mgrUnsigned ins T] T
  (List.range widths.length).toArray.map fun q => raw[q]?.getD (Array.replicate (T+1) none)

private def mgrSelectedStreams (widths order : List ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    List (Array (Option TV)) :=
  (List.range order.length).map fun j =>
    (mgrSplitStreams widths ins T)[order.getD j 0]?.getD (Array.replicate (T+1) none)

private def mgrJoined (widths order : List ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Option TV) :=
  ((Netlist.sem 64 (busCreate order.length) (mgrSelectedStreams widths order ins T).toArray T)[0]?).getD
    (Array.replicate (T+1) none)

/-- Exact optional output stream: actual split and pack libraries, followed by
the emitted final reinterpret. Both missing values and slice failures are retained. -/
def mungeRunStream (widths order : List ℕ) (a : Arith) (bp : ℤ)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  mgrReinterpret a bp (mgrJoined widths order ins T) T

private theorem mgrPrim (widths order : List ℕ) (a : Arith) (bp : ℤ) (i : ℕ) :
    (mungePositiveRaw widths order a bp).runPrim i =
      #[.inport 1,.reinterpret a bp,.outport 1,.reinterpret .unsigned 0,mgrSplit widths,mgrJoin order][i]?.getD
        (.inport 0) := by simp [Netlist.runPrim,mgr_blocks]

private theorem mgrDrivers (widths order : List ℕ) (a : Arith) (bp : ℤ) :
    (mungePositiveRaw widths order a bp).runDrivers =
      #[#[],#[some (5,1)],#[some (1,1)],#[some (0,1)],#[some (3,1)],
        ((List.range order.length).map fun j => some (4,order.getD j 0+1)).toArray] := by
  have hd1 : (mungePositiveRaw widths order a bp).driver .reinterpretOut 1 = some (.join,1) := by
    simp [Netlist.driver,mgr_wires]
  have hd2 : (mungePositiveRaw widths order a bp).driver .dout 1 = some (.reinterpretOut,1) := by
    simp [Netlist.driver,mgr_wires]
  have hd3 : (mungePositiveRaw widths order a bp).driver .reinterpret 1 = some (.din,1) := by
    simp [Netlist.driver,mgr_wires]
  have hd4 : (mungePositiveRaw widths order a bp).driver .split 1 = some (.reinterpret,1) := by
    simp [Netlist.driver,mgr_wires]
  simp [Netlist.runDrivers,mgr_blocks,mgrSplit,mgrJoin,Prim.arity,hd1,hd2,hd3,hd4,
    List.findIdx?_cons]
  intro j hj
  rw [mgrDriver_join widths order a bp j hj]
  simp [List.getElem?_eq_getElem hj]

private theorem mgrBlock_reinterpret (a : Arith) (bp : ℤ) (xs : Array (Option TV))
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runBlockStreams ins T (.reinterpret a bp) [xs] = #[mgrReinterpret a bp xs T] := by
  simp [Netlist.runBlockStreams,Prim.stateful,Prim.latency,mgrReinterpret,List.range_succ,
    Option.bind_assoc]

private theorem mgrBlock_split (widths : List ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runBlockStreams ins T (mgrSplit widths) [mgrUnsigned ins T] =
      mgrSplitStreams widths ins T := by
  simp [Netlist.runBlockStreams,mgrSplit,mgrSplitStreams, ← List.map_eq_flatMap, Function.comp_def]

private theorem mgrBlock_join (widths order : List ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runBlockStreams ins T (mgrJoin order) (mgrSelectedStreams widths order ins T) =
      #[mgrJoined widths order ins T] := by
  simp [Netlist.runBlockStreams,mgrJoin,mgrJoined]

private theorem mgrInputs_join (widths order : List ℕ) (a : Arith) (bp : ℤ) (T : ℕ)
    (st : Netlist.RunState) (outs : Array (Array (Option TV))) (hs : st[4]! = some outs) :
    (mungePositiveRaw widths order a bp).runInputs T st 5 =
      some ((List.range order.length).map fun j =>
        outs[order.getD j 0]?.getD (Array.replicate (T+1) none)) := by
  unfold Netlist.runInputs
  simp only [mgrPrim,mgrJoin,Prim.arity]
  apply bc_mapM_some
  intro j hj
  have hj' : j < order.length := List.mem_range.mp hj
  simp [mgrDrivers,hj',hs]

private def mgrFirst (widths order : List ℕ) (_a : Arith) (_bp : ℤ)
    (ins : Array (Array (Option TV))) (T : ℕ) : Netlist.RunState :=
  #[some #[mgrInput ins T],none,none,some #[mgrUnsigned ins T],
    some (mgrSplitStreams widths ins T),some #[mgrJoined widths order ins T]]

private def mgrComplete (widths order : List ℕ) (a : Arith) (bp : ℤ)
    (ins : Array (Array (Option TV))) (T : ℕ) : Netlist.RunState :=
  #[some #[mgrInput ins T],some #[mungeRunStream widths order a bp ins T],
    some #[mungeRunStream widths order a bp ins T],some #[mgrUnsigned ins T],
    some (mgrSplitStreams widths ins T),some #[mgrJoined widths order ins T]]

private theorem mgrBlock_input (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runBlockStreams ins T (.inport 1) [] = #[mgrInput ins T] := rfl

private theorem mgrSplit_arity (ws : List ℕ) : (mgrSplit ws).arity = 1 := rfl
private theorem mgrJoin_arity (order : List ℕ) : (mgrJoin order).arity = order.length := rfl

private theorem mgrScan_first (widths order : List ℕ) (a : Arith) (bp : ℤ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (mungePositiveRaw widths order a bp).runScan ins T (Array.replicate 6 none) =
      (mgrFirst widths order a bp ins T,true) := by
  let i := #[mgrInput ins T]
  let u := #[mgrUnsigned ins T]
  let sp := mgrSplitStreams widths ins T
  let states : ℕ → Netlist.RunState × Bool
    | 0 => (#[none,none,none,none,none,none],false)
    | 1 | 2 | 3 => (#[some i,none,none,none,none,none],true)
    | 4 => (#[some i,none,none,some u,none,none],true)
    | 5 => (#[some i,none,none,some u,some sp,none],true)
    | _ => (mgrFirst widths order a bp ins T,true)
  have hs : ∀ k < (mungePositiveRaw widths order a bp).blocks.length,
      (mungePositiveRaw widths order a bp).runStep ins T (states k) k = states (k+1) := by
    intro k hk
    have hk6 : k < 6 := by simpa [mgr_blocks] using hk
    interval_cases k
    · simp [states,Netlist.runStep,Netlist.runInputs,mgrPrim,mgrDrivers,
        Prim.arity,mgrBlock_input,i]
    · simp [states,Netlist.runStep,Netlist.runInputs,mgrPrim,mgrDrivers,Prim.arity]
    · simp [states,Netlist.runStep,Netlist.runInputs,mgrPrim,mgrDrivers,Prim.arity]
    · simp [states,Netlist.runStep,Netlist.runInputs,mgrPrim,mgrDrivers,
        Prim.arity,mgrBlock_reinterpret,i,u,mgrUnsigned]
    · have hh : (mungePositiveRaw widths order a bp).runInputs T (states 4).1 4 =
          some [mgrUnsigned ins T] := by
        simp [states,Netlist.runInputs,mgrPrim,mgrDrivers,mgrSplit,Prim.arity,u]
      simp only [Netlist.runStep,hh]
      simp [states,mgrPrim,mgrBlock_split,sp]
    · have hh : (mungePositiveRaw widths order a bp).runInputs T (states 5).1 5 =
          some (mgrSelectedStreams widths order ins T) := by
        exact mgrInputs_join widths order a bp T _ _ (by rfl)
      simp only [Netlist.runStep,hh]
      simp [states,mgrPrim,mgrBlock_join,mgrFirst,i,u,sp]
  have h := Netlist.runScan_of_steps (mungePositiveRaw widths order a bp) ins T
    (Array.replicate 6 none) states (by rfl) hs
  simpa [mgr_blocks,states] using h

private theorem mgrBlock_out (xs : Array (Option TV)) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runBlockStreams ins T (.outport 1) [xs] = #[xs] := rfl

private theorem mgrScan_second (widths order : List ℕ) (a : Arith) (bp : ℤ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (mungePositiveRaw widths order a bp).runScan ins T (mgrFirst widths order a bp ins T) =
      (mgrComplete widths order a bp ins T,true) := by
  rw [Netlist.runScan_eq_foldl]
  simp only [mgr_blocks,List.length_cons,List.length_nil]
  change [0,1,2,3,4,5].foldl _ _ = _
  simp [List.foldl,Netlist.runStep,mgrFirst,mgrComplete,Netlist.runInputs,
    mgrPrim,mgrDrivers,Prim.arity,mgrBlock_reinterpret,mgrBlock_out,mungeRunStream]

/-- Exact full optional-stream runner for the emitted six-block drawing. -/
theorem mungePositiveRaw_run (widths order : List ℕ) (a : Arith) (bp : ℤ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (mungePositiveRaw widths order a bp).run ins T = #[mungeRunStream widths order a bp ins T] := by
  let states : ℕ → Netlist.RunState
    | 0 => Array.replicate 6 none
    | 1 => mgrFirst widths order a bp ins T
    | _ => mgrComplete widths order a bp ins T
  have hsteps : ∀ k < 2, (mungePositiveRaw widths order a bp).runScan ins T (states k) =
      (states (k+1),true) := by
    intro k hk
    interval_cases k
    · exact mgrScan_first widths order a bp ins T
    · exact mgrScan_second widths order a bp ins T
  have hc : ∀ i < (mungePositiveRaw widths order a bp).blocks.length,
      ((states 2)[i]!).isSome = true := by
    intro i hi
    have hi6 : i < 6 := by simpa [mgr_blocks] using hi
    interval_cases i <;> simp [states,mgrComplete]
  have hs := Netlist.runSchedule_of_scans (mungePositiveRaw widths order a bp) ins T 2 states
    (by simp [mgr_blocks]) (by rfl) hsteps (by rfl) hc
  rw [Netlist.run_eq_schedule,hs]
  simp [Netlist.runCollect,mgr_blocks,mgrSplit,mgrJoin,states,mgrComplete,List.findIdx?_cons]

/-- Actual generated munge uses the same full optional-stream runner. -/
theorem munge_positive_sem (widths order : List ℕ) (a : Arith) (bp : ℤ)
    (hn : 1 < widths.length) (hw : ∀ w ∈ widths, 0 < w)
    (ho : ∀ q ∈ order, q < widths.length)
    (hb : bp ≤ (mungeSelectedWidth widths order : ℤ))
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (munge (mungeParams widths order a bp)) ins T =
      #[mungeRunStream widths order a bp ins T] := by
  rw [munge_positive_eq widths order a bp hn hw ho hb]
  exact mungePositiveRaw_run widths order a bp ins T

private theorem mgrFallback (raw : Array (Array (Option TV))) (q t T : ℕ) :
    ((raw[q]?.getD (Array.replicate (T+1) none))[t]?).getD none =
      (raw[q]?.bind (·[t]?)).getD none := by
  cases raw[q]?
  · by_cases ht : t < T+1 <;> simp [ht]
  · rfl

private theorem mgrUnsigned_value (ins : Array (Array (Option TV))) (T t : ℕ)
    (v : TV) (ht : t ≤ T) (hv : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ((mgrUnsigned ins T)[t]?).getD none = some ⟨{w:=v.ty.w},v.bits⟩ := by
  simp [mgrUnsigned,mgrReinterpret,mgrInput,show t < T+1 by omega,hv,Prim.evalComb]

private def mgrSelected (widths order : List ℕ) (x j : ℕ) : TV :=
  ⟨{w := widths.getD (order.getD j 0) 0},field widths x (order.getD j 0)⟩

private theorem mgrSelected_value (widths order : List ℕ)
    (hn : 0 < widths.length) (hw : ∀ w ∈ widths, 0 < w)
    (ho : ∀ q ∈ order, q < widths.length) (ins : Array (Array (Option TV)))
    (T t j : ℕ) (v : TV) (ht : t ≤ T) (hj : j < order.length)
    (hwidth : v.ty.w = widths.sum) (hv : (ins[0]?.bind (·[t]?)).getD none = some v) :
    (((mgrSelectedStreams widths order ins T).toArray[j]?).bind (·[t]?)).getD none =
      some (mgrSelected widths order v.bits j) := by
  have hq : order[j] < widths.length := ho _ (List.getElem_mem hj)
  have hu : (#[mgrUnsigned ins T][0]?.bind (·[t]?)).getD none =
      some (⟨{w:=v.ty.w},v.bits⟩ : TV) := by
    simpa using mgrUnsigned_value ins T t v ht hv
  have hs := munge_split_sem_value widths hn hw order[j] 64 T t hq ht
    #[mgrUnsigned ins T] ⟨{w:=v.ty.w},v.bits⟩ hwidth hu
  simp only [mgrSelectedStreams,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_range,hj,Option.map_some,Option.bind_some]
  simp only [mgrSplitStreams,Array.getElem?_map,List.getElem?_toArray,
    List.getD,List.getElem?_eq_getElem hj,Option.getD_some,List.getElem?_range,hq,Option.map_some]
  rw [mgrFallback]
  simpa [mgrSelected,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hq,
    ← List.map_eq_flatMap,Function.comp_def] using hs

private theorem mgrMap_order {α : Type} (order : List ℕ) (f : ℕ → α) :
    (List.range order.length).map (fun j => f (order.getD j 0)) = order.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < order.length := by simpa using h2
    simp [List.getElem?_eq_getElem hi]

private theorem mgrSelected_fields (widths order : List ℕ) (x : ℕ) :
    (List.range order.length).map (fun j => ((mgrSelected widths order x j).bits,
      (mgrSelected widths order x j).ty.w)) =
      order.map (fun q => (field widths x q,widths.getD q 0)) := by
  simpa [mgrSelected] using mgrMap_order order (fun q => (field widths x q,widths.getD q 0))

private theorem mgrSelected_width (widths order : List ℕ) (x : ℕ) :
    ((List.range order.length).map (fun j => (mgrSelected widths order x j).ty.w)).sum =
      mungeSelectedWidth widths order := by
  simpa [mgrSelected,mungeSelectedWidth,Casper.Munge.outWidths] using
    congrArg List.sum (mgrMap_order order (fun q => widths.getD q 0))

/-- The combinational stream value uses only the current input sample. Raw input
bits are unrestricted; selected fields may be repeated. -/
theorem mungeRunStream_value (widths order : List ℕ) (a : Arith) (bp : ℤ)
    (hn : 0 < widths.length) (hw : ∀ w ∈ widths, 0 < w)
    (ho : ∀ q ∈ order, q < widths.length) (horder : 0 < order.length)
    (T t : ℕ) (ins : Array (Array (Option TV))) (v : TV)
    (hwidth : v.ty.w = widths.sum) (hv : (ins[0]?.bind (·[t]?)).getD none = some v)
    (ht : t ≤ T) :
    ((mungeRunStream widths order a bp ins T)[t]?).getD none =
      some (mungeOutput widths order a bp v.bits) := by
  have hp := busCreate_sem_value order.length (by omega) 64 T t
    (mgrSelectedStreams widths order ins T).toArray (mgrSelected widths order v.bits) ht
    (fun j hj => mgrSelected_value widths order hn hw ho ins T t j v ht hj hwidth hv)
  have hp' : ((mgrJoined widths order ins T)[t]?).getD none =
      some (⟨{w:=mungeSelectedWidth widths order},Casper.Munge.out widths order v.bits⟩ : TV) := by
    rw [mgrJoined,mgrFallback]
    simpa [mgrSelected_width,mgrSelected_fields,Casper.Munge.out] using hp
  simp [mungeRunStream,mgrReinterpret,show t < T+1 by omega,hp',Prim.evalComb,mungeOutput]

/-- Actual generated, run-backed semantics: only this cycle's input is required. -/
theorem munge_positive_sem_value (widths order : List ℕ) (a : Arith) (bp : ℤ)
    (hn : 1 < widths.length) (hw : ∀ w ∈ widths, 0 < w)
    (ho : ∀ q ∈ order, q < widths.length)
    (hb : bp ≤ (mungeSelectedWidth widths order : ℤ)) (horder : 0 < order.length)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (v : TV)
    (hwidth : v.ty.w = widths.sum) (hv : (ins[0]?.bind (·[t]?)).getD none = some v)
    (ht : t ≤ T) :
    ((Netlist.sem fuel (munge (mungeParams widths order a bp)) ins T)[0]?.bind (·[t]?)).getD none =
      some (mungeOutput widths order a bp v.bits) := by
  rw [munge_positive_sem widths order a bp hn hw ho hb]
  simpa using mungeRunStream_value widths order a bp (by omega) hw ho horder T t ins v hwidth hv ht

end Casper.Blocks
