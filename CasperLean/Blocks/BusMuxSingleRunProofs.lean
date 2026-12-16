/- Actual optional-stream runner of single-data-input bus_mux.
The one-field failure below concerns the existing Lean child-generator model;
it is not a new Simulink-validated behavioral claim. -/
import CasperLean.Blocks.BusMuxSingleProofs
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.RunScheduleLemmas
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private def bmsrSel (n : ℕ) : Prim :=
  .lib "casper_library_flow_control/bus_expand"
    [("mode","divisions of equal size"),("outputNum","1"),
     ("outputWidth",toString (clog2 n)),("outputBinaryPt","0"),("outputArithmeticType","0")]
    1 1 (Netlist.sem 64 (busExpand ⟨true,1,[clog2 n],[0],[0]⟩))
private def bmsrSplit (ws : List ℕ) : Prim :=
  debusPrim (ws.map (fun w => (w : ℤ))) (List.replicate ws.length 0)
    (List.replicate ws.length 0) bracketNum mat2str

private def bmsrAt (outs : Array (Array (Option TV))) (T q : ℕ) : Array (Option TV) :=
  outs[q]?.getD (Array.replicate (T+1) none)

def busMuxSingleRunInput (ins : Array (Array (Option TV))) (T k : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none

def busMuxSingleRunSelector (ws : List ℕ) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  runBlockStreams ins T (bmsrSel ws.length) [busMuxSingleRunInput ins T 0]

def busMuxSingleRunSplit (ws : List ℕ) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  runBlockStreams ins T (bmsrSplit ws) [busMuxSingleRunInput ins T 1]

private def bmsrMuxInputs (ws : List ℕ) (ins : Array (Array (Option TV))) (T : ℕ) : List (Array (Option TV)) :=
  bmsrAt (busMuxSingleRunSelector ws ins T) T 0 ::
    (List.range ws.length).map (fun q => bmsrAt (busMuxSingleRunSplit ws ins T) T q)

def busMuxSingleRunMux (ws : List ℕ) (L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  runBlockStreams ins T (.mux ws.length L) (bmsrMuxInputs ws ins T)

def busMuxSingleRunPack (ws : List ℕ) (L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  runBlockStreams ins T (bussifyPrim 1) [bmsrAt (busMuxSingleRunMux ws L ins T) T 0]

def busMuxSingleRunMisc (L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  runBlockStreams ins T (.delay L true) [busMuxSingleRunInput ins T 2]

/-- Physical output streams of the original nested libraries and primitive mux. -/
def busMuxSingleRunStreams (ws : List ℕ) (L : ℕ) (m : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  if m then #[bmsrAt (busMuxSingleRunPack ws L ins T) T 0,bmsrAt (busMuxSingleRunMisc L ins T) T 0]
  else #[bmsrAt (busMuxSingleRunPack ws L ins T) T 0]

private def bmsrTable (ws : List ℕ) (L : ℕ) (m : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Array (Option TV))) :=
  if m then
    #[#[busMuxSingleRunInput ins T 0],#[busMuxSingleRunInput ins T 1],#[busMuxSingleRunInput ins T 2],
      busMuxSingleRunSelector ws ins T,busMuxSingleRunSplit ws ins T,busMuxSingleRunMux ws L ins T,
      busMuxSingleRunMisc L ins T,busMuxSingleRunPack ws L ins T,
      #[bmsrAt (busMuxSingleRunPack ws L ins T) T 0],#[bmsrAt (busMuxSingleRunMisc L ins T) T 0]]
  else
    #[#[busMuxSingleRunInput ins T 0],#[busMuxSingleRunInput ins T 1],
      busMuxSingleRunSelector ws ins T,busMuxSingleRunSplit ws ins T,busMuxSingleRunMux ws L ins T,
      busMuxSingleRunPack ws L ins T,#[bmsrAt (busMuxSingleRunPack ws L ins T) T 0]]

private theorem bmsr_blocks (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxSingleDrawing ws L m).blocks =
      if m then [(.sel,.inport 1),(.d 0,.inport 2),(.misci,.inport 3),
        (.selExpand,bmsrSel ws.length),(.expand 0,bmsrSplit ws),(.mux 0,.mux ws.length L),
        (.dmisc,.delay L true),(.bussify,bussifyPrim 1),(.out,.outport 1),(.misco,.outport 2)]
      else [(.sel,.inport 1),(.d 0,.inport 2),(.selExpand,bmsrSel ws.length),(.expand 0,bmsrSplit ws),
        (.mux 0,.mux ws.length L),(.bussify,bussifyPrim 1),(.out,.outport 1)] := by
  cases m <;> rfl

private theorem bmsr_length (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxSingleDrawing ws L m).blocks.length = if m then 10 else 7 := by
  cases m <;> rfl

private theorem bmsr_prim (ws : List ℕ) (L : ℕ) (m : Bool) (i : ℕ) :
    runPrim (busMuxSingleDrawing ws L m) i =
      (if m then #[.inport 1,.inport 2,.inport 3,bmsrSel ws.length,bmsrSplit ws,
        .mux ws.length L,.delay L true,bussifyPrim 1,.outport 1,.outport 2]
      else #[.inport 1,.inport 2,bmsrSel ws.length,bmsrSplit ws,.mux ws.length L,
        bussifyPrim 1,.outport 1])[i]?.getD (.inport 0) := by
  cases m <;> simp [runPrim,busMuxSingleDrawing] <;> rfl

private theorem bmsr_mem_wires (ws : List ℕ) (L : ℕ) (m : Bool) (v : Wire BM) :
    v ∈ (busMuxSingleDrawing ws L m).wires ↔
      v = ⟨.sel,1,.selExpand,1⟩ ∨
      v = ⟨.d 0,1,.expand 0,1⟩ ∨
      v = ⟨.selExpand,1,.mux 0,1⟩ ∨
      (∃ i < ws.length, v = ⟨.expand 0,i+1,.mux 0,i+2⟩) ∨
      (m = true ∧ v = ⟨.misci,1,.dmisc,1⟩) ∨
      v = ⟨.mux 0,1,.bussify,1⟩ ∨
      v = ⟨.bussify,1,.out,1⟩ ∨
      (m = true ∧ v = ⟨.dmisc,1,.misco,1⟩) := by
  cases m <;> simp [busMuxSingleDrawing,List.mem_map,List.mem_range] <;> aesop


private def bmsrDriverSpec : BM → ℕ → Option (BM × ℕ)
  | .selExpand, _ => some (.sel,1)
  | .expand 0, _ => some (.d 0,1)
  | .mux 0, j => if j = 1 then some (.selExpand,1) else some (.expand 0,j-1)
  | .dmisc, _ => some (.misci,1)
  | .bussify, _ => some (.mux 0,1)
  | .out, _ => some (.bussify,1)
  | .misco, _ => some (.dmisc,1)
  | _, _ => none

private theorem bmsr_wire_spec (ws : List ℕ) (L : ℕ) (m : Bool) (v : Wire BM)
    (hv : v ∈ (busMuxSingleDrawing ws L m).wires) :
    bmsrDriverSpec v.dst v.dp = some (v.src,v.sp) := by
  rcases (bmsr_mem_wires ws L m v).mp hv with
    rfl|rfl|rfl|⟨i,_,rfl⟩|⟨_,rfl⟩|rfl|rfl|⟨_,rfl⟩ <;>
    simp [bmsrDriverSpec]

private theorem bmsr_driver (ws : List ℕ) (L : ℕ) (m : Bool) (v : Wire BM)
    (hv : v ∈ (busMuxSingleDrawing ws L m).wires) :
    (busMuxSingleDrawing ws L m).driver v.dst v.dp = some (v.src,v.sp) := by
  apply Netlist.driver_of_unique _ _ _ _ _ hv
  intro w hw hd hp
  have h := bmsr_wire_spec ws L m w hw
  rw [hd,hp] at h
  exact Option.some.inj (h.symm.trans (bmsr_wire_spec ws L m v hv))


private theorem bmsr_w_selExpand (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxSingleDrawing ws L m).driver .selExpand 1 = some (.sel,1) := by
  apply bmsr_driver ws L m ⟨.sel,1,.selExpand,1⟩
  simp [bmsr_mem_wires]
private theorem bmsr_w_expand (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxSingleDrawing ws L m).driver (.expand 0) 1 = some (.d 0,1) := by
  apply bmsr_driver ws L m ⟨.d 0,1,.expand 0,1⟩
  simp [bmsr_mem_wires]
private theorem bmsr_w_mux_sel (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxSingleDrawing ws L m).driver (.mux 0) 1 = some (.selExpand,1) := by
  apply bmsr_driver ws L m ⟨.selExpand,1,.mux 0,1⟩
  simp [bmsr_mem_wires]
private theorem bmsr_w_mux_data (ws : List ℕ) (L : ℕ) (m : Bool)
    (i : ℕ) (hi : i < ws.length) :
    (busMuxSingleDrawing ws L m).driver (.mux 0) (i+2) = some (.expand 0,i+1) := by
  apply bmsr_driver ws L m ⟨.expand 0,i+1,.mux 0,i+2⟩
  exact (bmsr_mem_wires ws L m _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi,rfl⟩))))
private theorem bmsr_w_pack (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxSingleDrawing ws L m).driver .bussify 1 = some (.mux 0,1) := by
  apply bmsr_driver ws L m ⟨.mux 0,1,.bussify,1⟩
  simp [bmsr_mem_wires]
private theorem bmsr_w_out (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxSingleDrawing ws L m).driver .out 1 = some (.bussify,1) := by
  apply bmsr_driver ws L m ⟨.bussify,1,.out,1⟩
  simp [bmsr_mem_wires]
private theorem bmsr_w_dmisc (ws : List ℕ) (L : ℕ) :
    (busMuxSingleDrawing ws L true).driver .dmisc 1 = some (.misci,1) := by
  apply bmsr_driver ws L true ⟨.misci,1,.dmisc,1⟩
  simp [bmsr_mem_wires]
private theorem bmsr_w_misco (ws : List ℕ) (L : ℕ) :
    (busMuxSingleDrawing ws L true).driver .misco 1 = some (.dmisc,1) := by
  apply bmsr_driver ws L true ⟨.dmisc,1,.misco,1⟩
  simp [bmsr_mem_wires]

private def bmsrMuxDrivers (N s d : ℕ) : Array (Option (ℕ × ℕ)) :=
  (some (s,1) :: (List.range N).map (fun q => some (d,q+1))).toArray

private theorem bmsr_drivers (ws : List ℕ) (L : ℕ) (m : Bool) :
    runDrivers (busMuxSingleDrawing ws L m) =
      if m then #[#[],#[],#[],#[some (0,1)],#[some (1,1)],bmsrMuxDrivers ws.length 3 4,
        #[some (2,1)],#[some (5,1)],#[some (7,1)],#[some (6,1)]]
      else #[#[],#[],#[some (0,1)],#[some (1,1)],bmsrMuxDrivers ws.length 2 3,
        #[some (4,1)],#[some (5,1)]] := by
  cases m <;>
    simp [runDrivers,bmsr_blocks,bmsrSel,bmsrSplit,bussifyPrim,debusPrim,
      Prim.arity,List.findIdx?_cons,List.range_succ_eq_map,bmsrMuxDrivers,
      bmsr_w_selExpand,bmsr_w_expand,bmsr_w_mux_sel,bmsr_w_pack,bmsr_w_out,
      bmsr_w_dmisc,bmsr_w_misco]
  all_goals
    intro q hq
    rw [bmsr_w_mux_data ws L _ q hq]
    simp

private theorem bmsr_topological (ws : List ℕ) (L : ℕ) (m : Bool) :
    RunTopological (busMuxSingleDrawing ws L m) := by
  intro i hi j _ src port hd
  cases m <;> simp only [bmsr_length,Bool.false_eq_true,ite_false,ite_true] at hi
  all_goals interval_cases i
  all_goals cases j with
  | zero =>
    first
    | solve | simp [bmsr_drivers,bmsrMuxDrivers] at hd
    | simp [bmsr_drivers,bmsrMuxDrivers] at hd
      omega
  | succ j =>
    by_cases hj : j < ws.length
    all_goals first
      | solve | simp [bmsr_drivers,bmsrMuxDrivers,hj] at hd
      | simp [bmsr_drivers,bmsrMuxDrivers,hj] at hd
        omega

private theorem bmsr_mux_inputs (ws : List ℕ) (L : ℕ) (m : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runInputs (busMuxSingleDrawing ws L m) T ((bmsrTable ws L m ins T).map some)
      (if m then 5 else 4) = some (bmsrMuxInputs ws ins T) := by
  let v (j : ℕ) := if j = 0 then bmsrAt (busMuxSingleRunSelector ws ins T) T 0
    else bmsrAt (busMuxSingleRunSplit ws ins T) T (j-1)
  have hh : runInputs (busMuxSingleDrawing ws L m) T ((bmsrTable ws L m ins T).map some)
      (if m then 5 else 4) = some ((List.range (ws.length+1)).map v) := by
    unfold runInputs
    have hp : (runPrim (busMuxSingleDrawing ws L m) (if m then 5 else 4)).arity = ws.length+1 := by
      cases m <;> simp [bmsr_prim,Prim.arity]
    rw [hp]
    apply bc_mapM_some
    intro j hj
    have hj' : j < ws.length+1 := List.mem_range.mp hj
    cases j with
    | zero => cases m <;> simp [bmsr_drivers,bmsrMuxDrivers,bmsrTable,bmsrAt,v]
    | succ j =>
      have hq : j < ws.length := by omega
      cases m <;> simp [bmsr_drivers,bmsrMuxDrivers,bmsrTable,bmsrAt,v,hq]
  simpa [bmsrMuxInputs,List.range_succ_eq_map,List.map_map,Function.comp_def,v] using hh

private def bmsrSources (ws : List ℕ) (L : ℕ) (m : Bool)
    (ins : Array (Array (Option TV))) (T i : ℕ) : List (Array (Option TV)) :=
  (if m then #[[],[],[],[busMuxSingleRunInput ins T 0],[busMuxSingleRunInput ins T 1],
    bmsrMuxInputs ws ins T,[busMuxSingleRunInput ins T 2],
    [bmsrAt (busMuxSingleRunMux ws L ins T) T 0],
    [bmsrAt (busMuxSingleRunPack ws L ins T) T 0],[bmsrAt (busMuxSingleRunMisc L ins T) T 0]]
  else #[[],[],[busMuxSingleRunInput ins T 0],[busMuxSingleRunInput ins T 1],
    bmsrMuxInputs ws ins T,[bmsrAt (busMuxSingleRunMux ws L ins T) T 0],
    [bmsrAt (busMuxSingleRunPack ws L ins T) T 0]])[i]!

private theorem bmsr_equations (ws : List ℕ) (L : ℕ) (m : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    RunEquations (busMuxSingleDrawing ws L m) ins T (bmsrTable ws L m ins T) := by
  intro i hi
  refine ⟨bmsrSources ws L m ins T i,?_,?_⟩
  · cases m
    · have hi7 : i < 7 := by simpa [bmsrTable] using hi
      interval_cases i
      all_goals first
        | exact bmsr_mux_inputs ws L false ins T
        | solve | simp [bmsrSources,runInputs,bmsr_prim,bmsr_drivers,bmsrTable,
            bmsrSel,bmsrSplit,debusPrim,bussifyPrim,Prim.arity,List.range_succ,bmsrAt]
    · have hi10 : i < 10 := by simpa [bmsrTable] using hi
      interval_cases i
      all_goals first
        | exact bmsr_mux_inputs ws L true ins T
        | solve | simp [bmsrSources,runInputs,bmsr_prim,bmsr_drivers,bmsrTable,
            bmsrSel,bmsrSplit,debusPrim,bussifyPrim,Prim.arity,List.range_succ,bmsrAt]
  · cases m
    · have hi7 : i < 7 := by simpa [bmsrTable] using hi
      interval_cases i <;> simp [bmsrSources,bmsrTable,bmsr_prim] <;> rfl
    · have hi10 : i < 10 := by simpa [bmsrTable] using hi
      interval_cases i <;> simp [bmsrSources,bmsrTable,bmsr_prim] <;> rfl

private theorem bmsr_schedule (ws : List ℕ) (L : ℕ) (m : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (busMuxSingleDrawing ws L m) ins T = (bmsrTable ws L m ins T).map some := by
  let table := bmsrTable ws L m ins T
  let states : ℕ → RunState := fun i => if i = 0 then
    Array.replicate (busMuxSingleDrawing ws L m).blocks.length none else table.map some
  have hs := runSchedule_of_scans (busMuxSingleDrawing ws L m) ins T 1 states
    (by omega) (by simp [states])
    (by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simpa [states,table] using runScan_of_topological (busMuxSingleDrawing ws L m) ins T table
        (by cases m <;> rfl) (bmsr_topological ws L m) (bmsr_equations ws L m ins T)
        (by cases m <;> simp [bmsr_length]))
    (by cases m <;> simp [states,table,bmsrTable,bmsr_length])
    (by
      intro i hi
      cases m
      · have hi7 : i < 7 := by simpa [bmsr_length] using hi
        interval_cases i <;> simp [states,table,bmsrTable]
      · have hi10 : i < 10 := by simpa [bmsr_length] using hi
        interval_cases i <;> simp [states,table,bmsrTable])
  simpa [states,table] using hs

private theorem bmsr_collect (ws : List ℕ) (L : ℕ) (m : Bool) (T : ℕ) (st : RunState) :
    runCollect (busMuxSingleDrawing ws L m) T st =
      if m then #[((st[8]!).bind (·[0]?)).getD (Array.replicate (T+1) none),
        ((st[9]!).bind (·[0]?)).getD (Array.replicate (T+1) none)]
      else #[((st[6]!).bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  cases m <;> simp [runCollect,bmsr_blocks,bmsrSel,bmsrSplit,debusPrim,bussifyPrim,List.findIdx?_cons,
    show List.range 2 = [0,1] from rfl]

/-- The enclosing drawing's actual scheduler preserves arbitrary missing samples
and changing input types for every field list and natural latency. -/
theorem busMuxSingleDrawing_run (ws : List ℕ) (L : ℕ) (m : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (busMuxSingleDrawing ws L m).run ins T = busMuxSingleRunStreams ws L m ins T := by
  rw [run_eq_schedule,bmsr_schedule,bmsr_collect]
  cases m <;> simp [bmsrTable,busMuxSingleRunStreams]

/-- Full optional-stream semantics of the actual single-data-input generator. -/
theorem busMux_single_sem (ws : List ℕ) (L : ℕ) (m : Bool)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busMux (busMuxParams 1 ws L m)) ins T = busMuxSingleRunStreams ws L m ins T := by
  rw [busMux_single_eq]
  exact busMuxSingleDrawing_run ws L m ins T

/-- A single field gives the modeled selector child width zero, which its
actual generator rejects. This is a model-level failure statement. -/
theorem busMux_single_selector_one_error :
    busExpand ⟨true,1,[clog2 1],[0],[0]⟩ = .error "Need non-zero output width!" := by
  rfl

theorem busMuxSingleRunSelector_one (w : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    busMuxSingleRunSelector [w] ins T = #[Array.replicate (T+1) none] := by
  simp [busMuxSingleRunSelector,bmsrSel,runBlockStreams,
    busMux_single_selector_one_error,Netlist.sem,List.range_succ]

theorem busMuxSingleRunMux_one (w L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    busMuxSingleRunMux [w] L ins T = #[Array.replicate (T+1) none] := by
  simp [busMuxSingleRunMux,bmsrMuxInputs,busMuxSingleRunSelector_one,bmsrAt,
    runBlockStreams,Prim.stateful,List.mapM_cons]
  apply Array.ext
  · simp
  · intro i hi hi'
    simp at hi
    simp [hi]

theorem busMuxSingleRunPack_one (w L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    busMuxSingleRunPack [w] L ins T = #[Array.replicate (T+1) none] := by
  simp only [busMuxSingleRunPack,busMuxSingleRunMux_one,bmsrAt,
    Array.getElem?_singleton]
  simp only [bussifyPrim,runBlockStreams]
  rw [busCreate_sem 1 (by omega)]
  simp [busCreateRunStreams,show List.range 1 = [0] from rfl]
  change (List.range (T+1)).toArray.map (fun t => do
    (Prim.reinterpret .unsigned 0).evalComb (← [( ((List.range (T+1)).toArray.map
      (fun s => (Array.replicate (T+1) (none : Option TV))[s]?.getD none))[t]?.getD none)].mapM id)) = _
  apply Array.ext
  · simp
  · intro i hi hi'
    simp at hi
    simp [hi]

/-- The existing Lean selector generator rejects the one-field case. Its
missing selector propagates through every mux latency and the actual packer. -/
theorem busMux_single_one_sem_none (w L : ℕ) (m : Bool) (fuel T t : ℕ)
    (ins : Array (Array (Option TV))) :
    (((Netlist.sem fuel (busMux (busMuxParams 1 [w] L m)) ins T)[0]?).bind (·[t]?)).getD none = none := by
  rw [busMux_single_sem]
  by_cases ht : t < T+1 <;> cases m <;> simp [busMuxSingleRunStreams,busMuxSingleRunPack_one,bmsrAt,ht]

/-- Materialized physical input prefixes, including misc only when present. -/
def busMuxSingleOutInputs (m : Bool) (inp : ℕ → ℕ → Option TV) (T : ℕ) : Array (Array (Option TV)) :=
  if m then #[(List.range (T+1)).toArray.map (inp 1),(List.range (T+1)).toArray.map (inp 2),
    (List.range (T+1)).toArray.map (inp 3)]
  else #[(List.range (T+1)).toArray.map (inp 1),(List.range (T+1)).toArray.map (inp 2)]

/-- Every physical output port of the enclosing drawing uses the actual runner. -/
theorem busMuxSingleDrawing_out (ws : List ℕ) (L : ℕ) (m : Bool)
    (inp : ℕ → ℕ → Option TV) (fuel n t : ℕ) :
    (busMuxSingleDrawing ws L m).out inp fuel n t =
      (((busMuxSingleRunStreams ws L m (busMuxSingleOutInputs m inp t) t)[n-1]?).bind (·[t]?)).getD none := by
  have h : (busMuxSingleDrawing ws L m).out inp fuel n t =
      ((((busMuxSingleDrawing ws L m).run (busMuxSingleOutInputs m inp t) t)[n-1]?).bind (·[t]?)).getD none := by
    cases m <;> simp [Netlist.out,bmsr_blocks,bmsrSel,bmsrSplit,bussifyPrim,debusPrim,
      busMuxSingleOutInputs,show List.range 2 = [0,1] from rfl,show List.range 3 = [0,1,2] from rfl]
  rw [h,busMuxSingleDrawing_run]

theorem busMuxSingleDrawing_one_out_none (w L : ℕ) (m : Bool)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) :
    (busMuxSingleDrawing [w] L m).out inp fuel 1 t = none := by
  rw [busMuxSingleDrawing_out]
  cases m <;> simp [busMuxSingleRunStreams,busMuxSingleRunPack_one,bmsrAt]

end Casper.Blocks
