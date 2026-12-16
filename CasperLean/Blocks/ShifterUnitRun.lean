import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts
/- Actual Netlist.run refinement for the complete optional typed shifter family.
The latest-capture specification is independent of the scheduler and primitive
transition; all three child computations and all eight scheduling equations
are discharged below for arbitrary input arrays and arbitrary finite clocks. -/
import CasperLean.Blocks.ShifterUnit
import CasperLean.Blocks.ShifterUnitArithmetic
import CasperLean.Blocks.ShifterUnitHistory

namespace Casper.Blocks.ShifterUnit
open Casper.HW Casper.HW.Netlist

/-- Public inputs use zero-based array positions, unlike the drawing's port numbers. -/
def raw (ins : Array (Array (Option TV))) (port t : ℕ) : Option TV :=
  (ins[port]?.bind (·[t]?)).getD none

/-- Observation clocks `0, ..., n-1`; this is an empty prefix exactly when `n=0`. -/
def samplePrefix (f : ℕ → Option TV) (n : ℕ) : Array (Option TV) :=
  (List.range n).toArray.map f

@[simp] theorem prefix_size (f : ℕ → Option TV) (n : ℕ) :
    (samplePrefix f n).size = n := by simp [samplePrefix]

@[simp] theorem prefix_sample (f : ℕ → Option TV) (n t : ℕ) (ht : t < n) :
    (samplePrefix f n)[t]?.getD none = f t := by simp [samplePrefix,ht]

@[simp] theorem prefix_zero (f : ℕ → Option TV) : samplePrefix f 0 = #[] := by simp [samplePrefix]

/-- Raw pin bit-field extraction, including absent data and invalid ranges. -/
def slicedSample (width : ℕ) (offset : ℤ) (ins : Array (Array (Option TV)))
    (t : ℕ) : Option TV := raw ins 2 t >>= sliceValue width offset

/-- Complete combinational public contract. All three inputs must be present,
including the unselected branch, as required by the repository interpreter. -/
def selectedSample (width : ℕ) (offset : ℤ) (ins : Array (Array (Option TV)))
    (t : ℕ) : Option TV := do
  let sel ← raw ins 0 t
  let prev ← raw ins 1 t
  let sliced ← slicedSample width offset ins t
  selectValue sel prev sliced

private theorem run_slice (ins : Array (Array (Option TV))) (T width : ℕ)
    (offset : ℤ) (x : ℕ → Option TV) :
    runBlockStreams ins T (.sliceL width offset false) [samplePrefix x (T+1)] =
      #[samplePrefix (fun t => x t >>= sliceValue width offset) (T+1)] := by
  have hraw (src : Array (Option TV)) :
      runBlockStreams ins T (.sliceL width offset false) [src] =
        #[samplePrefix (fun t => (src[t]?.getD none) >>= sliceValue width offset) (T+1)] := by
    simp only [runBlockStreams,samplePrefix,Prim.stateful,Bool.false_eq_true,↓reduceIte,
      Prim.latency,List.map_cons,List.map_nil,List.mapM_cons,List.mapM_nil]
    congr 2
    congr 1
    funext t
    cases src[t]?.getD none <;> simp [slice_evalComb,samplePrefix]
  rw [hraw]
  simp [samplePrefix]
  intro t ht
  simp [show t < T+1 by omega]

private theorem run_mux (ins : Array (Array (Option TV))) (T : ℕ)
    (s p x : ℕ → Option TV) :
    runBlockStreams ins T (.mux 2 0) [samplePrefix s (T+1),samplePrefix p (T+1),samplePrefix x (T+1)] =
      #[samplePrefix (fun t => do
        let sel ← s t
        let prev ← p t
        let sliced ← x t
        selectValue sel prev sliced) (T+1)] := by
  have hraw (ss ps xs : Array (Option TV)) :
      runBlockStreams ins T (.mux 2 0) [ss,ps,xs] =
        #[samplePrefix (fun t => do
          let sel ← ss[t]?.getD none
          let prev ← ps[t]?.getD none
          let sliced ← xs[t]?.getD none
          selectValue sel prev sliced) (T+1)] := by
    simp only [runBlockStreams,samplePrefix,Prim.stateful,Bool.false_eq_true,↓reduceIte,
      Prim.latency,List.map_cons,List.map_nil,List.mapM_cons,List.mapM_nil]
    congr 2
    congr 1
    funext t
    cases ss[t]?.getD none <;> cases ps[t]?.getD none <;> cases xs[t]?.getD none <;>
      simp [mux_evalComb,samplePrefix]
  rw [hraw]
  simp [samplePrefix]
  intro t ht
  simp [show t < T+1 by omega]

private theorem fold_states {α : Type} (state : ℕ → α) (step : ℕ → α → α)
    (n : ℕ) (hs : ∀ t < n, step t (state t) = state (t+1)) :
    (List.range n).foldl
      (fun acc t => (step t acc.1,acc.2.push acc.1)) (state 0,#[]) =
      (state n,(List.range n).toArray.map state) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,ih (fun t ht => hs t (by omega))]
    simp only [List.foldl_cons,List.foldl_nil,hs n (by omega)]
    congr 1
    apply Array.toList_inj.mp
    simp

private theorem run_register (ins : Array (Array (Option TV))) (T : ℕ)
    (d e : ℕ → Option TV) :
    runBlockStreams ins T (.regRE false true 0) [samplePrefix d (T+1),samplePrefix e (T+1)] =
      #[samplePrefix (historySpec d e) (T+1)] := by
  let atD := fun (t : ℕ) => (samplePrefix d (T+1))[t]?.getD none
  let atE := fun (t : ℕ) => (samplePrefix e (T+1))[t]?.getD none
  let step := fun (t : ℕ) (q : Option TV) => (Prim.regRE false true 0).stepState q [atD t,atE t]
  have hs : ∀ t < T+1, step t (historySpec d e t) = historySpec d e (t+1) := by
    intro t ht
    simpa [step,atD,atE,prefix_sample _ _ _ ht] using historySpec_step d e t
  have hz : (Prim.regRE false true 0).initState [atD 0,atE 0] =
      historySpec d e 0 := by
    simp only [atD,atE,prefix_sample _ _ _ (show 0 < T+1 by omega),
      Prim.initState,historySpec_zero]
    cases d 0 <;> simp [Casper.Fixed.toBits]
  simp only [runBlockStreams,Prim.stateful,↓reduceIte,List.map_cons,List.map_nil,
    List.forIn_pure_yield_eq_foldl]
  change #[((List.range (T+1)).foldl
    (fun acc t => (step t acc.1,acc.2.push acc.1))
    ((Prim.regRE false true 0).initState [atD 0,atE 0],#[])).2] = _
  rw [hz,fold_states (historySpec d e) step (T+1) hs]
  rfl

private def completeState (width : ℕ) (offset : ℤ)
    (ins : Array (Array (Option TV))) (T : ℕ) : RunState :=
  let data := selectedSample width offset ins
  let q := samplePrefix (historySpec data (raw ins 3)) (T+1)
  #[some #[samplePrefix (raw ins 0) (T+1)],some #[samplePrefix (raw ins 1) (T+1)],
    some #[samplePrefix (raw ins 2) (T+1)],some #[samplePrefix (raw ins 3) (T+1)],
    some #[samplePrefix (slicedSample width offset ins) (T+1)],
    some #[samplePrefix data (T+1)],some #[q],some #[q]]

/-- Each concrete source node is computed by the actual runner's first scan.
The exact Slice, Mux and Register laws above discharge its internal equations. -/
private theorem scan_complete (width : ℕ) (offset : ℤ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runScan (drawing width offset) ins T (Array.replicate 8 none) =
      (completeState width offset ins T,true) := by
  have hin (k : ℕ) : runBlockStreams ins T (.inport (k+1)) [] =
      #[samplePrefix (raw ins k) (T+1)] := by simp [runBlockStreams,samplePrefix,raw]
  have hout (xs : List (Array (Option TV))) : runBlockStreams ins T (.outport 1) xs =
      #[xs.headD (Array.replicate (T+1) none)] := rfl
  have hs : runBlockStreams ins T (.sliceL width offset false)
      [samplePrefix (raw ins 2) (T+1)] = #[samplePrefix (slicedSample width offset ins) (T+1)] :=
    run_slice ins T width offset (raw ins 2)
  have hm : runBlockStreams ins T (.mux 2 0)
      [samplePrefix (raw ins 0) (T+1),samplePrefix (raw ins 1) (T+1),
       samplePrefix (slicedSample width offset ins) (T+1)] =
      #[samplePrefix (selectedSample width offset ins) (T+1)] :=
    run_mux ins T (raw ins 0) (raw ins 1) (slicedSample width offset ins)
  have hr := run_register ins T (selectedSample width offset ins) (raw ins 3)
  rw [runScan_eq_foldl]
  simp [runStep,runInputs,runPrim,runDrivers,Netlist.driver,
    drawing_blocks,drawing_wires,Prim.arity,List.findIdx?_cons,List.range_succ,
    hin,hout,hs,hm,hr,completeState,
    show (Array.replicate 8 none : RunState) =
      #[none,none,none,none,none,none,none,none] from rfl]

private theorem schedule_complete (width : ℕ) (offset : ℤ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (drawing width offset) ins T = completeState width offset ins T := by
  let states := fun k => if k = 0 then Array.replicate 8 none
    else completeState width offset ins T
  have h := runSchedule_of_scans (drawing width offset) ins T 1 states
    (by simp [drawing_blocks]) (by simp [states,drawing_blocks]) (by
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      simpa [states] using scan_complete width offset ins T)
    (by simp [states,completeState,drawing_blocks]) (by
      intro i hi
      have hi : i < 8 := by simpa [drawing_blocks] using hi
      interval_cases i <;> simp [states,completeState])
  simpa [states] using h

/-- Complete unconditional contract for the actual public Netlist.run entry point.
It covers every width, every signed offset, arbitrary typed optional input arrays,
all missing/error histories, and every finite observation horizon. -/
theorem run_eq_contract (width : ℕ) (offset : ℤ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (drawing width offset).run ins T =
      #[samplePrefix (historySpec (selectedSample width offset ins) (raw ins 3)) (T+1)] := by
  rw [run_eq_schedule,schedule_complete]
  simp [runCollect,drawing_blocks,completeState,List.findIdx?_cons,List.range_succ]

/-- The horizon argument is the last included clock: one output, exactly T+1 samples. -/
theorem run_shape (width : ℕ) (offset : ℤ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    ((drawing width offset).run ins T).size = 1 ∧
      (((drawing width offset).run ins T)[0]?.getD #[]).size = T+1 := by
  simp [run_eq_contract]

theorem run_sample (width : ℕ) (offset : ℤ)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    (((drawing width offset).run ins T)[0]?.bind (·[t]?)).getD none =
      historySpec (selectedSample width offset ins) (raw ins 3) t := by
  simp [run_eq_contract,samplePrefix,show t < T+1 by omega]

/-- Longer runs agree at every already-observed clock, supporting unbounded histories
through compatible arbitrary finite prefixes. -/
theorem run_prefix_consistency (width : ℕ) (offset : ℤ)
    (ins : Array (Array (Option TV))) (T U t : ℕ) (htu : T ≤ U) (ht : t ≤ T) :
    (((drawing width offset).run ins T)[0]?.bind (·[t]?)).getD none =
      (((drawing width offset).run ins U)[0]?.bind (·[t]?)).getD none := by
  rw [run_sample width offset ins T t ht,run_sample width offset ins U t (by omega)]

/-- Extending or changing inputs after an observed finite prefix cannot affect
that prefix. Every condition names a public input sample, never an output law. -/
theorem run_input_prefix (width : ℕ) (offset : ℤ)
    (ins ins' : Array (Array (Option TV))) (T U t : ℕ)
    (ht : t ≤ T) (hu : t ≤ U)
    (h : ∀ port < 4, ∀ j ≤ t, raw ins port j = raw ins' port j) :
    (((drawing width offset).run ins T)[0]?.bind (·[t]?)).getD none =
      (((drawing width offset).run ins' U)[0]?.bind (·[t]?)).getD none := by
  rw [run_sample width offset ins T t ht,run_sample width offset ins' U t hu]
  have hd (j : ℕ) (hj : j ≤ t) :
      selectedSample width offset ins j = selectedSample width offset ins' j := by
    simp only [selectedSample,slicedSample,h 0 (by omega) j hj,
      h 1 (by omega) j hj,h 2 (by omega) j hj]
  exact historySpec_prefix _ _ _ _ t (hd 0 (by omega))
    (fun j hj => hd j (by omega)) (fun j hj => h 3 (by omega) j (by omega))

end Casper.Blocks.ShifterUnit

namespace Casper.Blocks.ShifterUnit
namespace Simulink
open Casper.Simulink Casper.HW

inductive Pin | sel | prev | pin | regEn

def inputs (width pinWidth : Nat) : Ports :=
  ⟨Pin, fun
    | .sel | .regEn => flagTy
    | .prev => packed width
    | .pin => packed pinWidth, false⟩

def outputs (width : Nat) : Ports := noSync (single (packed width))

def encode {w p : Nat} (x : Stream (inputs w p)) (t : Nat) : Bridge.Bank :=
  #[.sel, .prev, .pin, .regEn].map fun i => Bridge.history (fun k => (x k).tv (i : Pin)) t

def block (w p : Nat) (offset : Int) : SimulinkBlock (inputs w p) (outputs w) :=
  Bridge.lift (.ok (drawing w offset)) encode fun _ _ y =>
    ⟨fun _ => Bridge.unpack (packed w) (y 0), false⟩

theorem spec (w p : Nat) (offset : Int) (x : Stream (inputs w p)) (t : Nat) :
    let ins := encode x t
    ((block w p offset).run x t).data () =
      Bridge.unpack (packed w) (historySpec (selectedSample w offset ins) (raw ins 3) t) := by
  change Bridge.unpack (packed w) (Bridge.read ((drawing w offset).run (encode x t) t) 0 t) = _
  rw [run_eq_contract]
  simp [Bridge.read, samplePrefix]

end Simulink
end Casper.Blocks.ShifterUnit
