/- Actual enclosing runner for overflow-enabled bus_convert. -/
import CasperLean.Blocks.BusConvertOfBroadcast
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.RunScheduleLemmas
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.Convert

private def bvorExtra (m : Bool) : ℕ := if m then 1 else 0
private def bvorDebus (m : Bool) : ℕ := 1+bvorExtra m
private def bvorConv (m : Bool) (i : ℕ) : ℕ := 2+bvorExtra m+i
private def bvorDmisc (ls : List BusConvertLane) (m : Bool) : ℕ := 2+bvorExtra m+ls.length
private def bvorData (ls : List BusConvertLane) (m : Bool) : ℕ := 2+2*bvorExtra m+ls.length
private def bvorFlag (ls : List BusConvertLane) (m : Bool) : ℕ := 3+2*bvorExtra m+ls.length
private def bvorDout (ls : List BusConvertLane) (m : Bool) : ℕ := 4+2*bvorExtra m+ls.length
private def bvorOverflow (ls : List BusConvertLane) (m : Bool) : ℕ := 5+2*bvorExtra m+ls.length
private def bvorMisco (ls : List BusConvertLane) (m : Bool) : ℕ := 6+2*bvorExtra m+ls.length

@[simp] private theorem bvor_length (ls : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertOfDrawing ls L m).blocks.length = 6+3*bvorExtra m+ls.length := by
  cases m <;> simp [busConvertOfDrawing,bvorExtra] <;> omega
private theorem bvor_get_din (ls : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertOfDrawing ls L m).blocks[0]? = some (.din,.inport 1) := by
  cases m <;> simp [busConvertOfDrawing]
private theorem bvor_get_misci (ls : List BusConvertLane) (L : ℕ) :
    (busConvertOfDrawing ls L true).blocks[1]? = some (.misci,.inport 2) := by simp [busConvertOfDrawing]
private theorem bvor_get_debus (ls : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertOfDrawing ls L m).blocks[bvorDebus m]? = some (.debus,busConvertOfExpand ls) := by
  cases m <;> simp [busConvertOfDrawing,bvorDebus,bvorExtra]
private theorem bvor_get_conv (ls : List BusConvertLane) (L : ℕ) (m : Bool) (i : ℕ) (hi : i < ls.length) :
    (busConvertOfDrawing ls L m).blocks[bvorConv m i]? = some (.conv (i+1),(ls[i]'hi).convertOfPrim L) := by
  cases m <;> simp [busConvertOfDrawing,bvorConv,bvorExtra,Nat.add_comm]
  all_goals rw [List.getElem?_append_left (by simpa using hi)]
  all_goals simp [hi,busConvertOfAt]
private theorem bvor_get_dmisc (ls : List BusConvertLane) (L : ℕ) :
    (busConvertOfDrawing ls L true).blocks[bvorDmisc ls true]? = some (.dmisc,.delay L true) := by
  simp [busConvertOfDrawing,bvorDmisc,bvorExtra,Nat.add_comm]
private theorem bvor_get_data (ls : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertOfDrawing ls L m).blocks[bvorData ls m]? = some (.bussify,busConvertOfCreate ls) := by
  cases m <;> simp [busConvertOfDrawing,bvorData,bvorExtra,Nat.add_comm]
private theorem bvor_get_flag (ls : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertOfDrawing ls L m).blocks[bvorFlag ls m]? = some (.ofBussify,busConvertOfCreate ls) := by
  cases m <;> simp [busConvertOfDrawing,bvorFlag,bvorExtra,Nat.add_comm]
private theorem bvor_get_dout (ls : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertOfDrawing ls L m).blocks[bvorDout ls m]? = some (.dout,.outport 1) := by
  cases m <;> simp [busConvertOfDrawing,bvorDout,bvorExtra,Nat.add_comm]
private theorem bvor_get_overflow (ls : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertOfDrawing ls L m).blocks[bvorOverflow ls m]? = some (.overflow,.outport 2) := by
  cases m <;> simp [busConvertOfDrawing,bvorOverflow,bvorExtra,Nat.add_comm]
private theorem bvor_get_misco (ls : List BusConvertLane) (L : ℕ) :
    (busConvertOfDrawing ls L true).blocks[bvorMisco ls true]? = some (.misco,.outport 3) := by
  simp [busConvertOfDrawing,bvorMisco,bvorExtra,Nat.add_comm]

private theorem bvor_nodup (ls : List BusConvertLane) (L : ℕ) (m : Bool) :
    ((busConvertOfDrawing ls L m).blocks.map Prod.fst).Nodup := by
  have hinj : Function.Injective (fun i : ℕ => BV.conv (i+1)) := by
    intro i j h
    have h' := BV.conv.inj h
    omega
  have hn : ((List.range ls.length).map (fun i => BV.conv (i+1))).Nodup :=
    List.Nodup.map hinj List.nodup_range
  cases m <;> simp [busConvertOfDrawing,List.map_append,List.map_map,Function.comp_def,List.nodup_append,hn]
private theorem bvor_find (ls : List BusConvertLane) (L : ℕ) (m : Bool)
    (i : ℕ) (v : BV × Prim) (hget : (busConvertOfDrawing ls L m).blocks[i]? = some v) :
    (busConvertOfDrawing ls L m).blocks.toArray.findIdx? (fun b => b.1 = v.1) = some i := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hget
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi, ?_, ?_⟩
  · simp [List.getElem_toArray,he]
  · intro j hj hjmatch
    have hj' : j < (busConvertOfDrawing ls L m).blocks.length := by omega
    have hjEq : ((busConvertOfDrawing ls L m).blocks[j]'hj').1 = v.1 := by
      simpa [List.getElem_toArray] using hjmatch
    have hids : (((busConvertOfDrawing ls L m).blocks.map Prod.fst)[j]'(by simpa using hj')) =
        (((busConvertOfDrawing ls L m).blocks.map Prod.fst)[i]'(by simpa using hi)) := by
      simpa [List.getElem_map,he] using hjEq
    have : j = i := (bvor_nodup ls L m).getElem_inj_iff.mp hids
    omega

private theorem bvor_find_din (ls : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertOfDrawing ls L m).blocks.toArray.findIdx? (fun v => v.1 = .din) = some (0) := by
  exact bvor_find ls L m _ _ (bvor_get_din ls L m)
private theorem bvor_find_debus (ls : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertOfDrawing ls L m).blocks.toArray.findIdx? (fun v => v.1 = .debus) = some (bvorDebus m) := by
  exact bvor_find ls L m _ _ (bvor_get_debus ls L m)
private theorem bvor_find_data (ls : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertOfDrawing ls L m).blocks.toArray.findIdx? (fun v => v.1 = .bussify) = some (bvorData ls m) := by
  exact bvor_find ls L m _ _ (bvor_get_data ls L m)
private theorem bvor_find_flag (ls : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertOfDrawing ls L m).blocks.toArray.findIdx? (fun v => v.1 = .ofBussify) = some (bvorFlag ls m) := by
  exact bvor_find ls L m _ _ (bvor_get_flag ls L m)
private theorem bvor_find_misci (ls : List BusConvertLane) (L : ℕ) :
    (busConvertOfDrawing ls L true).blocks.toArray.findIdx? (fun v => v.1 = .misci) = some 1 := by
  exact bvor_find ls L true _ _ (bvor_get_misci ls L)
private theorem bvor_find_dmisc (ls : List BusConvertLane) (L : ℕ) :
    (busConvertOfDrawing ls L true).blocks.toArray.findIdx? (fun v => v.1 = .dmisc) = some (bvorDmisc ls true) := by
  exact bvor_find ls L true _ _ (bvor_get_dmisc ls L)
private theorem bvor_find_conv (ls : List BusConvertLane) (L : ℕ) (m : Bool) (i : ℕ) (hi : i < ls.length) :
    (busConvertOfDrawing ls L m).blocks.toArray.findIdx? (fun v => v.1 = .conv (i+1)) = some (bvorConv m i) := by
  exact bvor_find ls L m _ _ (bvor_get_conv ls L m i hi)

private theorem bvor_prim_din (ls : List BusConvertLane) (L : ℕ) (m : Bool) :
    runPrim (busConvertOfDrawing ls L m) (0) = .inport 1 := by
  cases m <;> simp [runPrim,busConvertOfDrawing]
private theorem bvor_prim_debus (ls : List BusConvertLane) (L : ℕ) (m : Bool) :
    runPrim (busConvertOfDrawing ls L m) (bvorDebus m) = busConvertOfExpand ls := by
  simp [runPrim,bvor_get_debus ls L m]
private theorem bvor_prim_data (ls : List BusConvertLane) (L : ℕ) (m : Bool) :
    runPrim (busConvertOfDrawing ls L m) (bvorData ls m) = busConvertOfCreate ls := by
  simp [runPrim,bvor_get_data ls L m]
private theorem bvor_prim_flag (ls : List BusConvertLane) (L : ℕ) (m : Bool) :
    runPrim (busConvertOfDrawing ls L m) (bvorFlag ls m) = busConvertOfCreate ls := by
  simp [runPrim,bvor_get_flag ls L m]
private theorem bvor_prim_dout (ls : List BusConvertLane) (L : ℕ) (m : Bool) :
    runPrim (busConvertOfDrawing ls L m) (bvorDout ls m) = .outport 1 := by
  simp [runPrim,bvor_get_dout ls L m]
private theorem bvor_prim_overflow (ls : List BusConvertLane) (L : ℕ) (m : Bool) :
    runPrim (busConvertOfDrawing ls L m) (bvorOverflow ls m) = .outport 2 := by
  simp [runPrim,bvor_get_overflow ls L m]
private theorem bvor_prim_misci (ls : List BusConvertLane) (L : ℕ) :
    runPrim (busConvertOfDrawing ls L true) 1 = .inport 2 := by simp [runPrim,bvor_get_misci ls L]
private theorem bvor_prim_dmisc (ls : List BusConvertLane) (L : ℕ) :
    runPrim (busConvertOfDrawing ls L true) (bvorDmisc ls true) = .delay L true := by simp [runPrim,bvor_get_dmisc ls L]
private theorem bvor_prim_misco (ls : List BusConvertLane) (L : ℕ) :
    runPrim (busConvertOfDrawing ls L true) (bvorMisco ls true) = .outport 3 := by simp [runPrim,bvor_get_misco ls L]
private theorem bvor_prim_conv (ls : List BusConvertLane) (L : ℕ) (m : Bool) (i : ℕ) (hi : i < ls.length) :
    runPrim (busConvertOfDrawing ls L m) (bvorConv m i) = (ls[i]'hi).convertOfPrim L := by
  simp [runPrim,bvor_get_conv ls L m i hi]

private theorem bvor_drivers_din (ls : List BusConvertLane) (L : ℕ) (m : Bool) :
    ((runDrivers (busConvertOfDrawing ls L m))[0]!) = #[] := by
  cases m <;> simp [runDrivers,busConvertOfDrawing,Prim.arity]
private theorem bvor_drivers_misci (ls : List BusConvertLane) (L : ℕ) :
    ((runDrivers (busConvertOfDrawing ls L true))[1]!) = #[] := by
  simp [runDrivers,busConvertOfDrawing,Prim.arity]
private theorem bvor_drivers_debus (ls : List BusConvertLane) (L : ℕ) (m : Bool) :
    ((runDrivers (busConvertOfDrawing ls L m))[bvorDebus m]!) = #[some (0,1)] := by
  have hf : (busConvertOfDrawing ls L m).blocks.findIdx? (fun v => v.1 = .din) = some (0) := by
    simpa using bvor_find_din ls L m
  simp [runDrivers,bvor_get_debus ls L m,busConvertOf_driver_debus ls L m,hf,
    busConvertOfExpand,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bvor_drivers_dout (ls : List BusConvertLane) (L : ℕ) (m : Bool) :
    ((runDrivers (busConvertOfDrawing ls L m))[bvorDout ls m]!) = #[some (bvorData ls m,1)] := by
  have hf : (busConvertOfDrawing ls L m).blocks.findIdx? (fun v => v.1 = .bussify) = some (bvorData ls m) := by
    simpa using bvor_find_data ls L m
  simp [runDrivers,bvor_get_dout ls L m,busConvertOf_driver_dout ls L m,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bvor_drivers_overflow (ls : List BusConvertLane) (L : ℕ) (m : Bool) :
    ((runDrivers (busConvertOfDrawing ls L m))[bvorOverflow ls m]!) = #[some (bvorFlag ls m,1)] := by
  have hf : (busConvertOfDrawing ls L m).blocks.findIdx? (fun v => v.1 = .ofBussify) = some (bvorFlag ls m) := by
    simpa using bvor_find_flag ls L m
  simp [runDrivers,bvor_get_overflow ls L m,busConvertOf_driver_overflow ls L m,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bvor_drivers_conv (ls : List BusConvertLane) (L : ℕ) (m : Bool) (i : ℕ) (hi : i < ls.length) :
    ((runDrivers (busConvertOfDrawing ls L m))[bvorConv m i]!) = #[some (bvorDebus m,i+1)] := by
  have hf : (busConvertOfDrawing ls L m).blocks.findIdx? (fun v => v.1 = .debus) = some (bvorDebus m) := by
    simpa using bvor_find_debus ls L m
  simp [runDrivers,bvor_get_conv ls L m i hi,busConvertOf_driver_conv ls L m i hi,hf,
    BusConvertLane.convertOfPrim,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bvor_drivers_dmisc (ls : List BusConvertLane) (L : ℕ) :
    ((runDrivers (busConvertOfDrawing ls L true))[bvorDmisc ls true]!) = #[some (1,1)] := by
  have hf : (busConvertOfDrawing ls L true).blocks.findIdx? (fun v => v.1 = .misci) = some 1 := by
    simpa using bvor_find_misci ls L
  simp [runDrivers,bvor_get_dmisc ls L,busConvertOf_driver_dmisc ls L,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bvor_drivers_data (ls : List BusConvertLane) (L : ℕ) (m : Bool) (i : ℕ) (hi : i < ls.length) :
    (((runDrivers (busConvertOfDrawing ls L m))[bvorData ls m]!)[i]?).getD none = some (bvorConv m i,1) := by
  have hf : (busConvertOfDrawing ls L m).blocks.findIdx? (fun v => v.1 = .conv (i+1)) = some (bvorConv m i) := by
    simpa using bvor_find_conv ls L m i hi
  simp [runDrivers,bvor_get_data ls L m,busConvertOf_driver_bussify ls L m i hi,hf,
    busConvertOfCreate,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hi]
private theorem bvor_drivers_flag (ls : List BusConvertLane) (L : ℕ) (m : Bool) (i : ℕ) (hi : i < ls.length) :
    (((runDrivers (busConvertOfDrawing ls L m))[bvorFlag ls m]!)[i]?).getD none = some (bvorConv m i,2) := by
  have hf : (busConvertOfDrawing ls L m).blocks.findIdx? (fun v => v.1 = .conv (i+1)) = some (bvorConv m i) := by
    simpa using bvor_find_conv ls L m i hi
  simp [runDrivers,bvor_get_flag ls L m,busConvertOf_driver_ofBussify ls L m i hi,hf,
    busConvertOfCreate,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hi]
private theorem bvor_drivers_misco (ls : List BusConvertLane) (L : ℕ) :
    ((runDrivers (busConvertOfDrawing ls L true))[bvorMisco ls true]!) = #[some (bvorDmisc ls true,1)] := by
  have hf : (busConvertOfDrawing ls L true).blocks.findIdx? (fun v => v.1 = .dmisc) = some (bvorDmisc ls true) := by
    simpa using bvor_find_dmisc ls L
  simp [runDrivers,bvor_get_misco ls L,busConvertOf_driver_misco ls L,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]

private theorem bvor_cases (ls : List BusConvertLane) (L : ℕ) (m : Bool) (i : ℕ)
    (hi : i < (busConvertOfDrawing ls L m).blocks.length) :
    i = 0 ∨ (m = true ∧ i = 1) ∨ i = bvorDebus m ∨
      (∃ q, q < ls.length ∧ i = bvorConv m q) ∨ (m = true ∧ i = bvorDmisc ls m) ∨
      i = bvorData ls m ∨ i = bvorFlag ls m ∨ i = bvorDout ls m ∨ i = bvorOverflow ls m ∨
      (m = true ∧ i = bvorMisco ls m) := by
  rw [bvor_length] at hi
  cases m with
  | false =>
    simp only [bvorExtra,Bool.false_eq_true,ite_false,false_and,false_or,Nat.mul_zero,add_zero,or_false,
      bvorDebus,bvorConv,bvorDmisc,bvorData,bvorFlag,bvorDout,bvorOverflow,bvorMisco] at hi ⊢
    by_cases hq : i < 2+ls.length
    · by_cases hs : 2 ≤ i
      · have hex : ∃ q, q < ls.length ∧ i = 2+q := ⟨i-2,by omega,by omega⟩
        simp [hex]
      · omega
    · omega
  | true =>
    simp only [bvorExtra,ite_true,true_and,Nat.mul_one,bvorDebus,bvorConv,bvorDmisc,bvorData,
      bvorFlag,bvorDout,bvorOverflow,bvorMisco] at hi ⊢
    by_cases hq : i < 3+ls.length
    · by_cases hs : 3 ≤ i
      · have hex : ∃ q, q < ls.length ∧ i = 3+q := ⟨i-3,by omega,by omega⟩
        simp [hex]
      · omega
    · omega

private theorem bvor_topological (ls : List BusConvertLane) (L : ℕ) (m : Bool) :
    RunTopological (busConvertOfDrawing ls L m) := by
  intro i hi j hj src port hd
  rcases bvor_cases ls L m i hi with h | ⟨hm,h⟩ | h | ⟨q,hq,h⟩ | ⟨hm,h⟩ |
    h | h | h | h | ⟨hm,h⟩
  · subst i; simp [bvor_prim_din,Prim.arity] at hj
  · subst m; subst i; simp [bvor_prim_misci,Prim.arity] at hj
  · subst i
    rw [bvor_drivers_debus ls L m] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bvorDebus,bvorExtra]
    | succ j => simp at hd
  · subst i
    rw [bvor_drivers_conv ls L m q hq] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bvorDebus,bvorConv,bvorExtra] <;> omega
    | succ j => simp at hd
  · subst m; subst i
    rw [bvor_drivers_dmisc ls L] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; simp [bvorDmisc,bvorExtra]; omega
    | succ j => simp at hd
  · subst i
    have hj' : j < ls.length := by simpa [bvor_prim_data,busConvertOfCreate,Prim.arity] using hj
    rw [bvor_drivers_data ls L m j hj'] at hd
    obtain ⟨rfl,rfl⟩ := Option.some.inj hd
    cases m <;> simp [bvorConv,bvorData,bvorExtra] <;> omega
  · subst i
    have hj' : j < ls.length := by simpa [bvor_prim_flag,busConvertOfCreate,Prim.arity] using hj
    rw [bvor_drivers_flag ls L m j hj'] at hd
    obtain ⟨rfl,rfl⟩ := Option.some.inj hd
    cases m <;> simp [bvorConv,bvorFlag,bvorExtra] <;> omega
  · subst i
    rw [bvor_drivers_dout ls L m] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bvorData,bvorDout,bvorExtra]
    | succ j => simp at hd
  · subst i
    rw [bvor_drivers_overflow ls L m] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bvorFlag,bvorOverflow,bvorExtra]
    | succ j => simp at hd
  · subst m; subst i
    rw [bvor_drivers_misco ls L] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; simp [bvorDmisc,bvorMisco,bvorExtra]
    | succ j => simp at hd

abbrev BusConvertOfStream := Array (Option TV)
abbrev BusConvertOfOutputs := Array BusConvertOfStream

def busConvertOfRunNone (T : ℕ) : BusConvertOfStream := Array.replicate (T+1) none

def busConvertOfRunInput (ins : Array BusConvertOfStream) (T k : ℕ) : BusConvertOfStream :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none

def busConvertOfRunSplit (ls : List BusConvertLane) (ins : Array BusConvertOfStream) (T : ℕ) : BusConvertOfOutputs :=
  runBlockStreams ins T (busConvertOfExpand ls) [busConvertOfRunInput ins T 0]

def busConvertOfRunConvert (ls : List BusConvertLane) (L : ℕ) (ins : Array BusConvertOfStream) (T i : ℕ) : BusConvertOfOutputs :=
  runBlockStreams ins T ((busConvertOfAt ls i).convertOfPrim L)
    [(busConvertOfRunSplit ls ins T)[i]?.getD (busConvertOfRunNone T)]

def busConvertOfRunPack (ls : List BusConvertLane) (L : ℕ) (ins : Array BusConvertOfStream) (T port : ℕ) : BusConvertOfOutputs :=
  runBlockStreams ins T (busConvertOfCreate ls)
    ((List.range ls.length).map fun i => (busConvertOfRunConvert ls L ins T i)[port]?.getD (busConvertOfRunNone T))

def busConvertOfRunMisc (L : ℕ) (ins : Array BusConvertOfStream) (T : ℕ) : BusConvertOfOutputs :=
  runBlockStreams ins T (.delay L true) [busConvertOfRunInput ins T 1]

/-- Exact two or three physical streams, retaining each actual child runner. -/
def busConvertOfRunStreams (ls : List BusConvertLane) (L : ℕ) (m : Bool)
    (ins : Array BusConvertOfStream) (T : ℕ) : Array BusConvertOfStream :=
  if m then #[(busConvertOfRunPack ls L ins T 0)[0]?.getD (busConvertOfRunNone T),
    (busConvertOfRunPack ls L ins T 1)[0]?.getD (busConvertOfRunNone T),
    (busConvertOfRunMisc L ins T)[0]?.getD (busConvertOfRunNone T)]
  else #[(busConvertOfRunPack ls L ins T 0)[0]?.getD (busConvertOfRunNone T),
    (busConvertOfRunPack ls L ins T 1)[0]?.getD (busConvertOfRunNone T)]

private def bvorNode (ls : List BusConvertLane) (L : ℕ) (ins : Array BusConvertOfStream) (T : ℕ) : BV → BusConvertOfOutputs
  | .din => #[busConvertOfRunInput ins T 0]
  | .misci => #[busConvertOfRunInput ins T 1]
  | .debus => busConvertOfRunSplit ls ins T
  | .conv i => busConvertOfRunConvert ls L ins T (i-1)
  | .dmisc => busConvertOfRunMisc L ins T
  | .bussify => busConvertOfRunPack ls L ins T 0
  | .ofBussify => busConvertOfRunPack ls L ins T 1
  | .dout => #[(busConvertOfRunPack ls L ins T 0)[0]?.getD (busConvertOfRunNone T)]
  | .overflow => #[(busConvertOfRunPack ls L ins T 1)[0]?.getD (busConvertOfRunNone T)]
  | .misco => #[(busConvertOfRunMisc L ins T)[0]?.getD (busConvertOfRunNone T)]
private def bvorTable (ls : List BusConvertLane) (L : ℕ) (m : Bool)
    (ins : Array BusConvertOfStream) (T : ℕ) : Array BusConvertOfOutputs :=
  (busConvertOfDrawing ls L m).blocks.toArray.map fun v => bvorNode ls L ins T v.1
@[simp] private theorem bvorTable_size (ls : List BusConvertLane) (L : ℕ) (m : Bool)
    (ins : Array BusConvertOfStream) (T : ℕ) :
    (bvorTable ls L m ins T).size = (busConvertOfDrawing ls L m).blocks.length := by simp [bvorTable]

private theorem bvorTable_din (ls : List BusConvertLane) (L : ℕ) (m : Bool)
    (ins : Array BusConvertOfStream) (T : ℕ) : (bvorTable ls L m ins T)[0]? = some (#[busConvertOfRunInput ins T 0]) := by
  cases m <;> simp [bvorTable,bvorNode,busConvertOfDrawing]
private theorem bvorTable_debus (ls : List BusConvertLane) (L : ℕ) (m : Bool)
    (ins : Array BusConvertOfStream) (T : ℕ) : (bvorTable ls L m ins T)[bvorDebus m]? = some (busConvertOfRunSplit ls ins T) := by
  simp [bvorTable,bvorNode,bvor_get_debus ls L m]
private theorem bvorTable_data (ls : List BusConvertLane) (L : ℕ) (m : Bool)
    (ins : Array BusConvertOfStream) (T : ℕ) : (bvorTable ls L m ins T)[bvorData ls m]? = some (busConvertOfRunPack ls L ins T 0) := by
  simp [bvorTable,bvorNode,bvor_get_data ls L m]
private theorem bvorTable_flag (ls : List BusConvertLane) (L : ℕ) (m : Bool)
    (ins : Array BusConvertOfStream) (T : ℕ) : (bvorTable ls L m ins T)[bvorFlag ls m]? = some (busConvertOfRunPack ls L ins T 1) := by
  simp [bvorTable,bvorNode,bvor_get_flag ls L m]
private theorem bvorTable_dout (ls : List BusConvertLane) (L : ℕ) (m : Bool)
    (ins : Array BusConvertOfStream) (T : ℕ) : (bvorTable ls L m ins T)[bvorDout ls m]? = some (#[((busConvertOfRunPack ls L ins T 0)[0]?).getD (busConvertOfRunNone T)]) := by
  simp [bvorTable,bvorNode,bvor_get_dout ls L m]
private theorem bvorTable_overflow (ls : List BusConvertLane) (L : ℕ) (m : Bool)
    (ins : Array BusConvertOfStream) (T : ℕ) : (bvorTable ls L m ins T)[bvorOverflow ls m]? = some (#[((busConvertOfRunPack ls L ins T 1)[0]?).getD (busConvertOfRunNone T)]) := by
  simp [bvorTable,bvorNode,bvor_get_overflow ls L m]
private theorem bvorTable_misci (ls : List BusConvertLane) (L : ℕ) (ins : Array BusConvertOfStream) (T : ℕ) :
    (bvorTable ls L true ins T)[1]? = some #[busConvertOfRunInput ins T 1] := by
  simp [bvorTable,bvorNode,bvor_get_misci ls L]
private theorem bvorTable_conv (ls : List BusConvertLane) (L : ℕ) (m : Bool)
    (ins : Array BusConvertOfStream) (T i : ℕ) (hi : i < ls.length) :
    (bvorTable ls L m ins T)[bvorConv m i]? = some (busConvertOfRunConvert ls L ins T i) := by
  simp [bvorTable,bvorNode,bvor_get_conv ls L m i hi]
private theorem bvorTable_dmisc (ls : List BusConvertLane) (L : ℕ) (ins : Array BusConvertOfStream) (T : ℕ) :
    (bvorTable ls L true ins T)[bvorDmisc ls true]? = some (busConvertOfRunMisc L ins T) := by
  simp [bvorTable,bvorNode,bvor_get_dmisc ls L]
private theorem bvorTable_misco (ls : List BusConvertLane) (L : ℕ) (ins : Array BusConvertOfStream) (T : ℕ) :
    (bvorTable ls L true ins T)[bvorMisco ls true]? =
      some #[(busConvertOfRunMisc L ins T)[0]?.getD (busConvertOfRunNone T)] := by
  simp [bvorTable,bvorNode,bvor_get_misco ls L]

private theorem bvorInputs_din (ls : List BusConvertLane) (L T : ℕ) (m : Bool) (st : RunState) :
    runInputs (busConvertOfDrawing ls L m) T st 0 = some [] := by
  simp [runInputs,bvor_prim_din,Prim.arity]
private theorem bvorInputs_misci (ls : List BusConvertLane) (L T : ℕ) (st : RunState) :
    runInputs (busConvertOfDrawing ls L true) T st 1 = some [] := by
  simp [runInputs,bvor_prim_misci,Prim.arity]
private theorem bvorInputs_debus (ls : List BusConvertLane) (L T : ℕ) (m : Bool) (st : RunState) :
    runInputs (busConvertOfDrawing ls L m) T st (bvorDebus m) = (do
      let x ← st[0]!
      pure [x[0]?.getD (busConvertOfRunNone T)]) := by
  simp [runInputs,bvor_prim_debus,busConvertOfExpand,Prim.arity,bvor_drivers_debus,
    busConvertOfRunNone]
  cases st[0]! <;> rfl
private theorem bvorInputs_conv (ls : List BusConvertLane) (L T : ℕ) (m : Bool) (i : ℕ) (hi : i < ls.length) (st : RunState) :
    runInputs (busConvertOfDrawing ls L m) T st (bvorConv m i) = (do
      let x ← st[bvorDebus m]!
      pure [x[i]?.getD (busConvertOfRunNone T)]) := by
  simp [runInputs,bvor_prim_conv ls L m i hi,BusConvertLane.convertOfPrim,Prim.arity,
    bvor_drivers_conv ls L m i hi,busConvertOfRunNone]
  cases st[bvorDebus m]! <;> rfl
private theorem bvorInputs_dmisc (ls : List BusConvertLane) (L T : ℕ) (st : RunState) :
    runInputs (busConvertOfDrawing ls L true) T st (bvorDmisc ls true) = (do
      let x ← st[1]!
      pure [x[0]?.getD (busConvertOfRunNone T)]) := by
  simp [runInputs,bvor_prim_dmisc,Prim.arity,bvor_drivers_dmisc,busConvertOfRunNone]
  cases st[1]! <;> rfl
private theorem bvorMapM_congr {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons,List.mapM_cons,h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]
private theorem bvorInputs_data (ls : List BusConvertLane) (L T : ℕ) (m : Bool) (st : RunState) :
    runInputs (busConvertOfDrawing ls L m) T st (bvorData ls m) =
      (List.range ls.length).mapM fun i =>
        st[bvorConv m i]!.map fun x => x[0]?.getD (busConvertOfRunNone T) := by
  unfold runInputs
  rw [bvor_prim_data]
  simp only [busConvertOfCreate,Prim.arity]
  apply bvorMapM_congr
  intro i hi
  rw [bvor_drivers_data ls L m i (List.mem_range.mp hi)]
  simp [busConvertOfRunNone]
private theorem bvorInputs_flag (ls : List BusConvertLane) (L T : ℕ) (m : Bool) (st : RunState) :
    runInputs (busConvertOfDrawing ls L m) T st (bvorFlag ls m) =
      (List.range ls.length).mapM fun i =>
        st[bvorConv m i]!.map fun x => x[1]?.getD (busConvertOfRunNone T) := by
  unfold runInputs
  rw [bvor_prim_flag]
  simp only [busConvertOfCreate,Prim.arity]
  apply bvorMapM_congr
  intro i hi
  rw [bvor_drivers_flag ls L m i (List.mem_range.mp hi)]
  simp [busConvertOfRunNone]
private theorem bvorInputs_dout (ls : List BusConvertLane) (L T : ℕ) (m : Bool) (st : RunState) :
    runInputs (busConvertOfDrawing ls L m) T st (bvorDout ls m) = (do
      let x ← st[bvorData ls m]!
      pure [x[0]?.getD (busConvertOfRunNone T)]) := by
  simp [runInputs,bvor_prim_dout,Prim.arity,bvor_drivers_dout,busConvertOfRunNone]
  cases st[bvorData ls m]! <;> rfl
private theorem bvorInputs_overflow (ls : List BusConvertLane) (L T : ℕ) (m : Bool) (st : RunState) :
    runInputs (busConvertOfDrawing ls L m) T st (bvorOverflow ls m) = (do
      let x ← st[bvorFlag ls m]!
      pure [x[0]?.getD (busConvertOfRunNone T)]) := by
  simp [runInputs,bvor_prim_overflow,Prim.arity,bvor_drivers_overflow,busConvertOfRunNone]
  cases st[bvorFlag ls m]! <;> rfl
private theorem bvorInputs_misco (ls : List BusConvertLane) (L T : ℕ) (st : RunState) :
    runInputs (busConvertOfDrawing ls L true) T st (bvorMisco ls true) = (do
      let x ← st[bvorDmisc ls true]!
      pure [x[0]?.getD (busConvertOfRunNone T)]) := by
  simp [runInputs,bvor_prim_misco,Prim.arity,bvor_drivers_misco,busConvertOfRunNone]
  cases st[bvorDmisc ls true]! <;> rfl

private theorem bvorEquations (ls : List BusConvertLane) (L : ℕ) (m : Bool)
    (ins : Array BusConvertOfStream) (T : ℕ) :
    RunEquations (busConvertOfDrawing ls L m) ins T (bvorTable ls L m ins T) := by
  intro i hi
  have hi' : i < (busConvertOfDrawing ls L m).blocks.length := by simpa using hi
  rcases bvor_cases ls L m i hi' with h | ⟨hm,h⟩ | h | ⟨q,hq,h⟩ |
    ⟨hm,h⟩ | h | h | h | h | ⟨hm,h⟩
  · subst i
    refine ⟨[],bvorInputs_din ls L T m _,?_⟩
    rw [bvor_prim_din]
    have hv := (Array.getElem?_eq_some_iff.mp (bvorTable_din ls L m ins T)).choose_spec
    simpa [runBlockStreams,busConvertOfRunInput] using hv
  · subst m; subst i
    refine ⟨[],bvorInputs_misci ls L T _,?_⟩
    rw [bvor_prim_misci]
    have hv := (Array.getElem?_eq_some_iff.mp (bvorTable_misci ls L ins T)).choose_spec
    simpa [runBlockStreams,busConvertOfRunInput] using hv
  · subst i
    refine ⟨[busConvertOfRunInput ins T 0],?_,?_⟩
    · rw [bvorInputs_debus]
      have hv := (Array.getElem?_eq_some_iff.mp (bvorTable_din ls L m ins T)).choose_spec
      simp [hv]
    · rw [bvor_prim_debus]
      exact (Array.getElem?_eq_some_iff.mp (bvorTable_debus ls L m ins T)).choose_spec
  · subst i
    refine ⟨[(busConvertOfRunSplit ls ins T)[q]?.getD (busConvertOfRunNone T)],?_,?_⟩
    · rw [bvorInputs_conv ls L T m q hq]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bvorTable_debus]
    · rw [bvor_prim_conv ls L m q hq]
      have hv := (Array.getElem?_eq_some_iff.mp (bvorTable_conv ls L m ins T q hq)).choose_spec
      simpa [busConvertOfRunConvert,busConvertOfAt,List.getElem?_eq_getElem hq] using hv
  · subst m; subst i
    refine ⟨[busConvertOfRunInput ins T 1],?_,?_⟩
    · rw [bvorInputs_dmisc]
      have hv := (Array.getElem?_eq_some_iff.mp (bvorTable_misci ls L ins T)).choose_spec
      rw [getElem!_pos _ 1 (by simp [bvorExtra]; omega)]
      simp [hv]
    · rw [bvor_prim_dmisc]
      exact (Array.getElem?_eq_some_iff.mp (bvorTable_dmisc ls L ins T)).choose_spec
  · subst i
    refine ⟨(List.range ls.length).map (fun i => (busConvertOfRunConvert ls L ins T i)[0]?.getD (busConvertOfRunNone T)),?_,?_⟩
    · rw [bvorInputs_data]
      apply bc_mapM_some
      intro q hq
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
        bvorTable_conv ls L m ins T q (List.mem_range.mp hq)]
    · rw [bvor_prim_data]
      exact (Array.getElem?_eq_some_iff.mp (bvorTable_data ls L m ins T)).choose_spec
  · subst i
    refine ⟨(List.range ls.length).map (fun i => (busConvertOfRunConvert ls L ins T i)[1]?.getD (busConvertOfRunNone T)),?_,?_⟩
    · rw [bvorInputs_flag]
      apply bc_mapM_some
      intro q hq
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
        bvorTable_conv ls L m ins T q (List.mem_range.mp hq)]
    · rw [bvor_prim_flag]
      exact (Array.getElem?_eq_some_iff.mp (bvorTable_flag ls L m ins T)).choose_spec
  · subst i
    refine ⟨[(busConvertOfRunPack ls L ins T 0)[0]?.getD (busConvertOfRunNone T)],?_,?_⟩
    · rw [bvorInputs_dout]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bvorTable_data]
    · rw [bvor_prim_dout]
      exact (Array.getElem?_eq_some_iff.mp (bvorTable_dout ls L m ins T)).choose_spec
  · subst i
    refine ⟨[(busConvertOfRunPack ls L ins T 1)[0]?.getD (busConvertOfRunNone T)],?_,?_⟩
    · rw [bvorInputs_overflow]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bvorTable_flag]
    · rw [bvor_prim_overflow]
      exact (Array.getElem?_eq_some_iff.mp (bvorTable_overflow ls L m ins T)).choose_spec
  · subst m; subst i
    refine ⟨[(busConvertOfRunMisc L ins T)[0]?.getD (busConvertOfRunNone T)],?_,?_⟩
    · rw [bvorInputs_misco]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bvorTable_dmisc]
    · rw [bvor_prim_misco]
      exact (Array.getElem?_eq_some_iff.mp (bvorTable_misco ls L ins T)).choose_spec

private theorem bvorSchedule (ls : List BusConvertLane) (L : ℕ) (m : Bool)
    (ins : Array BusConvertOfStream) (T : ℕ) :
    runSchedule (busConvertOfDrawing ls L m) ins T = (bvorTable ls L m ins T).map some := by
  let table := bvorTable ls L m ins T
  let states : ℕ → RunState := fun i => if i = 0 then
    Array.replicate (busConvertOfDrawing ls L m).blocks.length none else table.map some
  have hs := runSchedule_of_scans (busConvertOfDrawing ls L m) ins T 1 states
    (by omega) (by simp [states])
    (by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simpa [states,table] using runScan_of_topological (busConvertOfDrawing ls L m) ins T table
        (by simp [table]) (bvor_topological ls L m) (bvorEquations ls L m ins T)
        (by rw [bvor_length]; cases m <;> simp [bvorExtra]))
    (by simp [states,table])
    (by
      intro i hi
      change ((table.map some)[i]!).isSome = true
      rw [getElem!_pos _ i (by simpa [table] using hi)]
      simp)
  simpa [states,table] using hs

private theorem bvorFoldZeros (n z : ℕ) : (List.replicate n (0:ℕ)).foldl max z = z := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih
private theorem bvorCollect (ls : List BusConvertLane) (L T : ℕ) (m : Bool) (st : RunState) :
    runCollect (busConvertOfDrawing ls L m) T st =
      (if m then #[((st[bvorDout ls m]!).bind (·[0]?)).getD (busConvertOfRunNone T),
        ((st[bvorOverflow ls m]!).bind (·[0]?)).getD (busConvertOfRunNone T),
        ((st[bvorMisco ls m]!).bind (·[0]?)).getD (busConvertOfRunNone T)]
       else #[((st[bvorDout ls m]!).bind (·[0]?)).getD (busConvertOfRunNone T),
        ((st[bvorOverflow ls m]!).bind (·[0]?)).getD (busConvertOfRunNone T)]) := by
  have hn : (List.range ls.length).findIdx? (fun _ => false) = none := by
    apply List.findIdx?_eq_none_iff.mpr
    simp
  cases m <;> simp [runCollect,busConvertOfDrawing,bvorDout,bvorOverflow,bvorMisco,bvorExtra,
    busConvertOfRunNone,busConvertOfExpand,busConvertOfCreate,BusConvertLane.convertOfPrim,
    List.map_map,Function.comp_def,List.findIdx?_cons,bvorFoldZeros,hn,Nat.add_comm,List.range_succ]
  all_goals
    have h2 : 1+(1+(ls.length+2)) = ls.length+4 := by omega
    have h5 : 1+(1+(1+(ls.length+4))) = ls.length+7 := by omega
    have h6 : 1+(1+(ls.length+3)) = ls.length+5 := by omega
    have h8 : 1+(ls.length+5) = ls.length+6 := by omega
    have h9 : 1+(1+(ls.length+6)) = ls.length+8 := by omega
    simp [h2,h5,h6,h8,h9]

/-- The original scheduler evaluates the generated hierarchy with all optional
samples and per-cycle types preserved. -/
theorem busConvertOfDrawing_run (ls : List BusConvertLane) (L : ℕ) (m : Bool)
    (ins : Array BusConvertOfStream) (T : ℕ) :
    (busConvertOfDrawing ls L m).run ins T = busConvertOfRunStreams ls L m ins T := by
  rw [run_eq_schedule,bvorSchedule ls L m ins T,bvorCollect]
  cases m <;> simp [busConvertOfRunStreams,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    bvorTable_dout,bvorTable_overflow,bvorTable_misco]

/-- Exact semantics of the original overflow-enabled generated bus converter. -/
theorem busConvertOf_sem (ls : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < ls.length) (fuel : ℕ) (ins : Array BusConvertOfStream) (T : ℕ) :
    Netlist.sem fuel (busConvert (busConvertOfParams ls L m)) ins T =
      busConvertOfRunStreams ls L m ins T := by
  rw [busConvertOf_generate ls L m hn]
  exact busConvertOfDrawing_run ls L m ins T

end Casper.Blocks
