import CasperLean.Blocks.BusRegisterStructure

namespace Casper.Blocks.BusRegister
open Casper.HW Casper.HW.Netlist

abbrev Stream := Array (Option TV)
abbrev Outputs := Array Stream
def absent (T : ℕ) : Stream := Array.replicate (T+1) none
def input (ins : Outputs) (T port : ℕ) : Stream :=
  (List.range (T+1)).toArray.map fun t => (ins[port-1]?.bind (·[t]?)).getD none
def port (T : ℕ) (outs : Outputs) (p : ℕ) : Stream := outs[p-1]?.getD (absent T)

def splitData (ws : List ℕ) (ins : Outputs) (T : ℕ) : Outputs :=
  runBlockStreams ins T (dataPrim ws) [input ins T 1]
def splitControl (N : ℕ) (ins : Outputs) (T p : ℕ) : Outputs :=
  runBlockStreams ins T (controlPrim N) [input ins T p]
def lane (ws : List ℕ) (r e : Bool) (ins : Outputs) (T q : ℕ) : Outputs :=
  runBlockStreams ins T (.regRE r e 0)
    ([port T (splitData ws ins T) (q+1)] ++
     (if r then [port T (splitControl ws.length ins T resetPort) (q+1)] else []) ++
     (if e then [port T (splitControl ws.length ins T (enablePort r)) (q+1)] else []))
def delayedMisc (r e : Bool) (ins : Outputs) (T : ℕ) : Outputs :=
  runBlockStreams ins T (.delay 1 true) [input ins T (miscPort r e)]
def joinData (ws : List ℕ) (r e : Bool) (ins : Outputs) (T : ℕ) : Outputs :=
  runBlockStreams ins T (prim ws r e .doutCompress)
    ((List.range ws.length).map fun q => port T (lane ws r e ins T q) 1)

/-- Internal operational streams, deliberately expressed in the existing child
callbacks. These are an intermediate composition result, not the public spec. -/
def streams (ws : List ℕ) (r e : Bool) (ins : Outputs) (T : ℕ) : Node → Outputs
  | .din => #[input ins T 1] | .rst => #[input ins T resetPort]
  | .en => #[input ins T (enablePort r)] | .misci => #[input ins T (miscPort r e)]
  | .dinExpand => splitData ws ins T
  | .rstExpand => splitControl ws.length ins T resetPort
  | .enExpand => splitControl ws.length ins T (enablePort r)
  | .reg q => lane ws r e ins T q | .dmisc => delayedMisc r e ins T
  | .doutCompress => joinData ws r e ins T
  | .dout => #[port T (joinData ws r e ins T) 1]
  | .misco => #[port T (delayedMisc r e ins T) 1]

def table (ws : List ℕ) (r e m : Bool) (ins : Outputs) (T : ℕ) : Array Outputs :=
  (nodes ws r e m).toArray.map (streams ws r e ins T)
def outputs (ws : List ℕ) (r e m : Bool) (ins : Outputs) (T : ℕ) : Outputs :=
  #[port T (joinData ws r e ins T) 1] ++
    if m then #[port T (delayedMisc r e ins T) 1] else #[]

theorem streams_equation (ws : List ℕ) (r e : Bool) (ins : Outputs) (T : ℕ) (k : Node) :
    streams ws r e ins T k = runBlockStreams ins T (prim ws r e k)
      ((deps ws r e k).map fun d => port T (streams ws r e ins T d.1) d.2) := by
  cases k <;> first
    | rfl
    | (solve | simp only [streams,joinData,deps,List.map_map,Function.comp_def])
    | (cases r <;> cases e <;> rfl)

private theorem mapM_some {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x∈xs, f x=some (g x)) : xs.mapM f=some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem mapM_congr_mem {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ x∈xs, f x=g x) : xs.mapM f=xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem range_get (xs : List (Node × ℕ)) :
    (List.range xs.length).map (fun j => xs.getD j (.din,1))=xs := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'; simp [List.getD,List.getElem?_eq_getElem hj']

theorem inputs_eq (ws : List ℕ) (r e m : Bool) (T : ℕ) (st : RunState)
    (key : Node) (hk : key∈nodes ws r e m) :
    runInputs (drawing ws r e m) T st (index ws r e m key)=
      (deps ws r e key).mapM (fun d => (st[index ws r e m d.1]!).map
        fun outs => port T outs d.2) := by
  unfold runInputs
  rw [runPrim_eq ws r e m key hk,←arity ws r e]
  conv_rhs => rw [←range_get (deps ws r e key)]
  simp only [List.mapM_map]
  apply mapM_congr_mem
  intro j hj
  have hj' : j<(deps ws r e key).length := List.mem_range.mp hj
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    runDrivers_eq ws r e m key hk,List.getD,List.getElem?_eq_getElem hj',port,absent]

theorem table_size (ws : List ℕ) (r e m : Bool) (ins : Outputs) (T : ℕ) :
    (table ws r e m ins T).size=(drawing ws r e m).blocks.length := by
  simp [table,drawing]

theorem table_get (ws : List ℕ) (r e m : Bool) (ins : Outputs) (T : ℕ)
    (key : Node) (hk : key∈nodes ws r e m) :
    (table ws r e m ins T)[index ws r e m key]?=some (streams ws r e ins T key) := by
  simp [table,index_get ws r e m key hk]

theorem equations (ws : List ℕ) (r e m : Bool) (ins : Outputs) (T : ℕ) :
    RunEquations (drawing ws r e m) ins T (table ws r e m ins T) := by
  intro i hi
  have hiN : i<(nodes ws r e m).length := by simpa [table] using hi
  let key := (nodes ws r e m)[i]
  have hk : key∈nodes ws r e m := List.getElem_mem hiN
  have hidx : index ws r e m key=i := node_index ws r e m i hiN
  have hin : runInputs (drawing ws r e m) T ((table ws r e m ins T).map some) i =
      some ((deps ws r e key).map fun d => port T (streams ws r e ins T d.1) d.2) := by
    rw [←hidx,inputs_eq ws r e m T _ key hk]
    apply mapM_some
    intro d hd
    have hs := (before ws r e m key hk d hd).1
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,table_get ws r e m ins T _ hs]
  refine ⟨_,hin,?_⟩
  have hval : (table ws r e m ins T)[i]=streams ws r e ins T key := by simp [table,key]
  rw [hval,←hidx,runPrim_eq ws r e m key hk]
  exact streams_equation ws r e ins T key

/-- The exact original runner schedule is proved from the generated graph and
primitive equations. No child correctness or scheduling premise is exported. -/
theorem schedule (ws : List ℕ) (r e m : Bool) (ins : Outputs) (T : ℕ) :
    runSchedule (drawing ws r e m) ins T=(table ws r e m ins T).map some := by
  let tb := table ws r e m ins T
  let states : ℕ → RunState := fun k =>
    if k=0 then Array.replicate (drawing ws r e m).blocks.length none else tb.map some
  have hsize : tb.size=(drawing ws r e m).blocks.length := table_size ws r e m ins T
  have hn : 0<(drawing ws r e m).blocks.length := by simp [drawing,nodes_length]
  have h := runSchedule_of_scans (drawing ws r e m) ins T 1 states (by omega)
    (by simp [states])
    (by intro k hk
        have hz : k=0 := by omega
        subst k
        simpa [states] using runScan_of_topological (drawing ws r e m) ins T tb hsize
          (topological ws r e m) (equations ws r e m ins T) hn)
    (by simp [states,hsize])
    (by intro i hi
        change ((tb.map some)[i]!).isSome=true
        rw [getElem!_pos _ i (by simpa [hsize] using hi)]
        simp)
  simpa [states,tb] using h

private theorem fold_max_zero (n : ℕ) : (List.replicate n 0).foldl max 0=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,List.foldl_cons,Nat.max_self] using ih

theorem collect (ws : List ℕ) (r e m : Bool) (T : ℕ) (st : RunState) :
    runCollect (drawing ws r e m) T st =
      #[(st[index ws r e m .dout]!.bind (·[0]?)).getD (absent T)] ++
        if m then #[(st[index ws r e m .misco]!.bind (·[0]?)).getD (absent T)] else #[] := by
  cases r <;> cases e <;> cases m <;>
    simp [runCollect,drawing,nodes,prim,dataPrim,controlPrim,index,absent,
      List.findIdx?_cons,Function.comp_def,fold_max_zero,Array.range_succ,Nat.add_comm]
  all_goals simp [←Nat.add_assoc,show Array.range 0=(#[] : Array ℕ) from rfl]
  all_goals simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals trivial

/-- Exact Netlist.run composition through the two/three splitters, every
resettable register, independent misc delay and actual bus_create child. -/
theorem drawing_run (ws : List ℕ) (r e m : Bool) (ins : Outputs) (T : ℕ) :
    (drawing ws r e m).run ins T=outputs ws r e m ins T := by
  rw [run_eq_schedule,schedule,collect]
  cases m <;> simp [outputs,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    table_get ws r e _ ins T .dout (by simp [nodes]),streams,
    table_get ws r e true ins T .misco (by simp [nodes])]

end Casper.Blocks.BusRegister
