import CasperLean.Blocks.BusRegisterRun
import CasperLean.Blocks.BusRegisterChildren
import CasperLean.Blocks.BusRegisterHistory

namespace Casper.Blocks.BusRegister
open Casper.HW Casper.HW.Netlist

/-- Public arrays are indexed by one-based port and zero-based clock. Missing
ports, short arrays and explicit none all use the same documented convention. -/
def sample (ins : Outputs) (p t : ℕ) : Option TV :=
  (ins[p-1]?.bind (·[t]?)).getD none

def dataHistory (ws : List ℕ) (ins : Outputs) (q t : ℕ) : Option TV :=
  dataSample ws q (sample ins 1 t)
def resetHistory (N : ℕ) (ins : Outputs) (q t : ℕ) : Option TV :=
  controlSample N q (sample ins resetPort t)
def enableHistory (N : ℕ) (r : Bool) (ins : Outputs) (q t : ℕ) : Option TV :=
  controlSample N q (sample ins (enablePort r) t)

/-- Independent lane specification: inspect the complete prior control history,
select its latest reset/load event, and read that event's input field. -/
def laneSpec (ws : List ℕ) (r e : Bool) (ins : Outputs) (q t : ℕ) : Option TV :=
  BusRegisterHistory.historySpec r e (dataHistory ws ins q) (resetHistory ws.length ins q)
    (enableHistory ws.length r ins q) t

/-- Identity certificate for the contributing event, independent of payload. -/
def laneOrigin (N : ℕ) (r e : Bool) (ins : Outputs) (q t : ℕ) : BusRegisterHistory.Origin :=
  BusRegisterHistory.origin r e (resetHistory N ins q) (enableHistory N r ins q) t

def dataSpec (ws : List ℕ) (r e : Bool) (ins : Outputs) (t : ℕ) : Option TV :=
  packSample ((List.range ws.length).map fun q => laneSpec ws r e ins q t)

/-- Misc has the ordinary Delay optional-current-presence guard and one-clock
latency. It has no data-lane reset or enable dependency. -/
def miscSpec (r e : Bool) (ins : Outputs) (t : ℕ) : Option TV := do
  let now ← sample ins (miscPort r e) t
  if t=0 then some {now with bits:=0} else sample ins (miscPort r e) (t-1)

def specStreams (ws : List ℕ) (r e m : Bool) (ins : Outputs) (T : ℕ) : Outputs :=
  #[(List.range (T+1)).toArray.map (dataSpec ws r e ins)] ++
  if m then #[(List.range (T+1)).toArray.map (miscSpec r e ins)] else #[]

theorem input_sample (ins : Outputs) (T p t : ℕ) (ht : t≤T) :
    (input ins T p)[t]?.getD none=sample ins p t := by
  simp [input,sample,show t<T+1 by omega]

theorem splitData_sample (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (ins : Outputs) (T q t : ℕ) (hq : q<ws.length) (ht : t≤T) :
    (port T (splitData ws ins T) (q+1))[t]?.getD none=dataHistory ws ins q t := by
  rw [splitData,dataPrim_run ws hn hw]
  simp [port,dataStreams,hq,show t<T+1 by omega,input_sample ins T 1 t ht,dataHistory]

theorem splitControl_sample (N : ℕ) (hN : 0<N) (ins : Outputs) (T p q t : ℕ)
    (hq : q<N) (ht : t≤T) :
    (port T (splitControl N ins T p) (q+1))[t]?.getD none=
      controlSample N q (sample ins p t) := by
  rw [splitControl,controlPrim_run N hN]
  simp [port,controlStreams,hq,show t<T+1 by omega,input_sample ins T p t ht]

/-- The generated primitive's entire stream, including startup and permanently
missing states, agrees with the independent history search at every clock. -/
theorem lane_run (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (r e : Bool) (ins : Outputs) (T q : ℕ) (hq : q<ws.length) :
    lane ws r e ins T q =
      #[(List.range (T+1)).toArray.map (laneSpec ws r e ins q)] := by
  have hp : ([port T (splitData ws ins T) (q+1)] ++
      (if r then [port T (splitControl ws.length ins T resetPort) (q+1)] else []) ++
      (if e then [port T (splitControl ws.length ins T (enablePort r)) (q+1)] else [])) =
      BusRegisterHistory.portInputs r e (port T (splitData ws ins T) (q+1))
        (port T (splitControl ws.length ins T resetPort) (q+1))
        (port T (splitControl ws.length ins T (enablePort r)) (q+1)) := by
    cases r <;> cases e <;> rfl
  rw [lane,hp,BusRegisterHistory.runBlockStreams_regRE]
  apply Array.singleton_inj.mpr
  apply Array.map_congr_left
  intro t ht
  have ht' : t≤T := by
    have h : t<T+1 := by simpa using ht
    omega
  rw [BusRegisterHistory.registerState_eq_historySpec]
  unfold laneSpec
  apply BusRegisterHistory.historySpec_congr_prefix
  · intro s hs
    exact splitData_sample ws hn hw ins T q s hq (by omega)
  · intro s hs
    exact splitControl_sample ws.length hn ins T resetPort q s hq (by omega)
  · intro s hs
    exact splitControl_sample ws.length hn ins T (enablePort r) q s hq (by omega)

theorem lane_sample (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (r e : Bool) (ins : Outputs) (T q t : ℕ) (hq : q<ws.length) (ht : t≤T) :
    (port T (lane ws r e ins T q) 1)[t]?.getD none=laneSpec ws r e ins q t := by
  rw [lane_run ws hn hw r e ins T q hq]
  simp [port,show t<T+1 by omega]

theorem joinData_run (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (r e : Bool) (ins : Outputs) (T : ℕ) :
    joinData ws r e ins T=#[(List.range (T+1)).toArray.map (dataSpec ws r e ins)] := by
  unfold joinData
  rw [packPrim_run ws hn r e ins T _ (by simp)]
  unfold packStreams
  apply Array.singleton_inj.mpr
  apply Array.map_congr_left
  intro t ht
  have ht' : t≤T := by
    have h : t<T+1 := by simpa using ht
    omega
  unfold dataSpec
  congr 1
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro q hq
  exact lane_sample ws hn hw r e ins T q t (List.mem_range.mp hq) ht'

theorem delayedMisc_run (r e : Bool) (ins : Outputs) (T : ℕ) :
    delayedMisc r e ins T=#[(List.range (T+1)).toArray.map (miscSpec r e ins)] := by
  unfold delayedMisc runBlockStreams
  apply Array.singleton_inj.mpr
  apply Array.map_congr_left
  intro t ht
  have ht' : t≤T := by
    have h : t<T+1 := by simpa using ht
    omega
  have hp : t-1≤T := by omega
  simp only [List.headD_cons,input_sample ins T (miscPort r e) t ht',
    input_sample ins T (miscPort r e) (t-1) hp]
  unfold miscSpec
  cases hs : sample ins (miscPort r e) t
  · rfl
  · by_cases hz : t=0
    · simp [hz]
    · simp [hz,show 1≤t by omega]

/-- Principal whole-parent refinement. It quantifies over every nonempty
positive effective width vector, all control/sideband modes, all optional input
arrays and arbitrary horizons. It executes the existing Netlist.run, including
both expander children, every register state, and the bus_create child. -/
theorem drawing_run_contract (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (r e m : Bool) (ins : Outputs) (T : ℕ) :
    (drawing ws r e m).run ins T=specStreams ws r e m ins T := by
  rw [drawing_run]
  simp [outputs,joinData_run ws hn hw,delayedMisc_run,port,specStreams]

/-- Output dimensions and slot production require no presence assumption. -/
theorem output_shape (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (r e m : Bool) (ins : Outputs) (T : ℕ) :
    ((drawing ws r e m).run ins T).size=(if m then 2 else 1) ∧
    ∀ s∈(drawing ws r e m).run ins T, s.size=T+1 := by
  rw [drawing_run_contract ws hn hw]
  cases m <;> simp [specStreams]

theorem data_output (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (r e m : Bool) (ins : Outputs) (T t : ℕ) (ht : t≤T) :
    (((drawing ws r e m).run ins T)[0]?.bind (·[t]?)).getD none=dataSpec ws r e ins t := by
  rw [drawing_run_contract ws hn hw]
  cases m <;> simp [specStreams,show t<T+1 by omega]

theorem misc_output (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (r e : Bool) (ins : Outputs) (T t : ℕ) (ht : t≤T) :
    (((drawing ws r e true).run ins T)[1]?.bind (·[t]?)).getD none=miscSpec r e ins t := by
  rw [drawing_run_contract ws hn hw]
  simp [specStreams,show t<T+1 by omega]

/-- Prefix extension is consistent at every observed clock. This is quantified
over arbitrary horizons and hence supplies unbounded stream operation. -/
theorem horizon_consistent (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (r e m : Bool) (ins : Outputs) (T U p t : ℕ) (ht : t≤T) (hu : t≤U) :
    (((drawing ws r e m).run ins T)[p]?.bind (·[t]?)).getD none=
      (((drawing ws r e m).run ins U)[p]?.bind (·[t]?)).getD none := by
  rw [drawing_run_contract ws hn hw,drawing_run_contract ws hn hw]
  cases m <;> cases p <;> simp [specStreams,show t<T+1 by omega,show t<U+1 by omega]
  all_goals rename_i p
  all_goals cases p <;> simp [show t<T+1 by omega,show t<U+1 by omega]

end Casper.Blocks.BusRegister
