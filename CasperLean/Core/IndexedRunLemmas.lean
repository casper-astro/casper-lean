import CasperLean.Core.RunScheduleLemmas
import CasperLean.Core.StructureLemmas

namespace Casper.HW.Netlist

abbrev IndexedDrivers := ℕ → ℕ → Option (ℕ × ℕ)

def indexedPrim (prims : Array Prim) (i : ℕ) : Prim := prims[i]?.getD (.inport 0)

/-- Canonical resolved indexed drawing. Destination port j is emitted once;
None means exactly an unconnected input. Source ports remain one-based. -/
def indexedDrawing (prims : Array Prim) (drivers : IndexedDrivers)
    (name : ℕ → String) : Netlist ℕ :=
  { blocks := (List.range prims.size).map fun i => (i,indexedPrim prims i)
    wires := (List.range prims.size).flatMap fun i =>
      (List.range (indexedPrim prims i).arity).filterMap fun j =>
        (drivers i j).map fun (s,q) => ⟨s,q,i,j+1⟩
    name := name }

@[simp] theorem indexedDrawing_length (prims drivers name) :
    (indexedDrawing prims drivers name).blocks.length=prims.size := by simp [indexedDrawing]

private theorem indexedDrawing_wires (prims drivers name) (w : Wire ℕ) :
    w ∈ (indexedDrawing prims drivers name).wires ↔
      ∃ i<prims.size, ∃ j<(indexedPrim prims i).arity,
        ∃ s q, drivers i j=some (s,q) ∧ w=⟨s,q,i,j+1⟩ := by
  simp [indexedDrawing,List.mem_flatMap,List.mem_filterMap]
  aesop

@[simp] theorem indexedDrawing_driver (prims drivers name) (i : ℕ) (hi : i<prims.size)
    (j : ℕ) (hj : j<(indexedPrim prims i).arity) :
    (indexedDrawing prims drivers name).driver i (j+1)=drivers i j := by
  cases hd : drivers i j with
  | none =>
    unfold driver
    have hf : ((indexedDrawing prims drivers name).wires.find?
        (fun w => decide (w.dst=i ∧ w.dp=j+1)))=none := by
      apply List.find?_eq_none.mpr
      intro w hw
      obtain ⟨k,hk,l,hl,s,q,hv,rfl⟩ := (indexedDrawing_wires prims drivers name w).mp hw
      simp only [Bool.not_eq_true,decide_eq_false_iff_not]
      intro h
      have hk' : k=i := h.1
      have hl' : l=j := by simpa using h.2
      subst k
      subst l
      rw [hd] at hv
      contradiction
    rw [hf]
    rfl
  | some sq =>
    obtain ⟨s,q⟩ := sq
    apply driver_of_unique
    · exact (indexedDrawing_wires prims drivers name _).mpr ⟨i,hi,j,hj,s,q,hd,rfl⟩
    · intro w hw hdst hdp
      obtain ⟨k,hk,l,hl,s',q',hv,rfl⟩ := (indexedDrawing_wires prims drivers name w).mp hw
      dsimp at hdst hdp ⊢
      subst k
      have hl' : l=j := by omega
      subst l
      rw [hd] at hv
      exact (Option.some.inj hv).symm

@[simp] theorem runPrim_indexedDrawing (prims drivers name) (i : ℕ) :
    runPrim (indexedDrawing prims drivers name) i=indexedPrim prims i := by
  by_cases hi : i<prims.size
  · simp [runPrim,indexedDrawing,indexedPrim,hi,Function.comp_def]
  · simp [runPrim,indexedDrawing,indexedPrim,hi,Function.comp_def,
      Array.getElem?_eq_none (show prims.size ≤ i by omega)]

private theorem indexed_findIdx (prims : Array Prim) (s : ℕ) (hs : s<prims.size) :
    ((List.range prims.size).map fun i => (i,indexedPrim prims i)).findIdx?
      (fun x => decide (x.1=s))=some s := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨by simpa using hs,?_,?_⟩
  · simp
  · intro j hj
    simp
    omega

@[simp] theorem runDrivers_indexedDrawing (prims drivers name) (i : ℕ)
    (hi : i<prims.size) (j : ℕ) (hj : j<(indexedPrim prims i).arity)
    (hb : ∀ s q,drivers i j=some (s,q) → s<prims.size) :
    ((runDrivers (indexedDrawing prims drivers name))[i]!)[j]?.getD none=drivers i j := by
  have hd := indexedDrawing_driver prims drivers name i hi j hj
  simp only [runDrivers,indexedDrawing,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    Array.getElem?_map,List.getElem?_toArray,List.getElem?_map,List.getElem?_range hi,
    Option.map_some,Option.getD_some,Prod.fst,Prod.snd,List.getElem?_range hj,List.findIdx?_toArray]
  change (((indexedDrawing prims drivers name).driver i (j+1)).bind fun sq =>
    (((List.range prims.size).map fun k => (k,indexedPrim prims k)).findIdx?
      (fun x => decide (x.1=sq.1))).bind fun k => some (k,sq.2))=drivers i j
  rw [hd]
  cases hv : drivers i j with
  | none => rfl
  | some sq =>
    obtain ⟨s,q⟩ := sq
    change ((((List.range prims.size).map fun k => (k,indexedPrim prims k)).findIdx?
      (fun x => decide (x.1=s))).bind fun k => some (k,q))=some (s,q)
    rw [indexed_findIdx prims s (hb s q hv)]
    rfl

/-- Pure source-index condition. No callback, output, or semantic contract is
required: every connected input must name a strictly earlier source slot. -/
def IndexedTopological (prims : Array Prim) (drivers : IndexedDrivers) : Prop :=
  ∀ i<prims.size, ∀ j<(indexedPrim prims i).arity, ∀ s q,
    drivers i j = some (s,q) → s < i

theorem indexedDrawing_topological (prims drivers name)
    (ht : IndexedTopological prims drivers) : RunTopological (indexedDrawing prims drivers name) := by
  intro i hi j hj s q hd
  simp only [indexedDrawing_length] at hi
  simp only [runPrim_indexedDrawing] at hj
  rw [runDrivers_indexedDrawing prims drivers name i hi j hj
    (fun s q h => Nat.lt_trans (ht i hi j hj s q h) hi)] at hd
  exact ht i hi j hj s q hd

variable {ι : Type} [DecidableEq ι]

def forwardRead (T : ℕ) (table : Array (Array (Array (Option TV)))) :
    Option (ℕ × ℕ) → Array (Option TV)
  | none => Array.replicate (T+1) none
  | some (i,q) => ((table[i]?.getD #[])[q-1]?).getD (Array.replicate (T+1) none)

def forwardSources (nl : Netlist ι) (T : ℕ) (table : Array (Array (Array (Option TV))))
    (i : ℕ) : List (Array (Option TV)) :=
  (List.range (runPrim nl i).arity).map fun j => forwardRead T table (((runDrivers nl)[i]!)[j]?.getD none)

/-- Straight-line executable evaluation: each actual block callback runs once,
with source streams read from the preceding prefix. No schedule or output law
appears among its arguments. -/
def forwardPrefix (nl : Netlist ι) (ins : Array (Array (Option TV))) (T : ℕ) :
    ℕ → Array (Array (Array (Option TV)))
  | 0 => #[]
  | i+1 => let table := forwardPrefix nl ins T i
           table.push (runBlockStreams ins T (runPrim nl i) (forwardSources nl T table i))

@[simp] theorem forwardPrefix_size (nl : Netlist ι) (ins T n) :
    (forwardPrefix nl ins T n).size=n := by induction n <;> simp [forwardPrefix, *]

theorem forwardPrefix_get (nl : Netlist ι) (ins T n i) (hi : i<n) :
    (forwardPrefix nl ins T n)[i]? = some
      (runBlockStreams ins T (runPrim nl i) (forwardSources nl T (forwardPrefix nl ins T i) i)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : i=n
    · subst i
      rw [forwardPrefix,Array.getElem?_push,forwardPrefix_size]
      simp
    · have hil : i<n := by omega
      simpa [forwardPrefix,Array.getElem?_push,hil,he] using ih hil

private theorem forwardSources_prefix (nl : Netlist ι) (ins T n i)
    (hi : i<n) (hn : n=nl.blocks.length) (htop : RunTopological nl) :
    forwardSources nl T (forwardPrefix nl ins T n) i =
      forwardSources nl T (forwardPrefix nl ins T i) i := by
  unfold forwardSources
  apply List.map_congr_left
  intro j hj
  cases hd : ((runDrivers nl)[i]!)[j]?.getD none with
  | none => rfl
  | some sq =>
    obtain ⟨s,q⟩ := sq
    have hs := htop i (by omega) j (List.mem_range.mp hj) s q hd
    simp [forwardRead,forwardPrefix_get nl ins T n s (by omega),forwardPrefix_get nl ins T i s hs]

private theorem forward_mapM {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x∈xs,f x=some (g x)) : xs.mapM f=some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mapM_cons,List.map_cons,h a (by simp)]
    rw [ih (by intro x hx; exact h x (by simp [hx]))]
    rfl

private theorem forwardPrefix_inputs (nl : Netlist ι) (ins T n i)
    (hi : i<n) (hn : n=nl.blocks.length) (htop : RunTopological nl) :
    runInputs nl T ((forwardPrefix nl ins T n).map some) i =
      some (forwardSources nl T (forwardPrefix nl ins T n) i) := by
  unfold runInputs forwardSources
  apply forward_mapM
  intro j hj
  cases hd : ((runDrivers nl)[i]!)[j]?.getD none with
  | none => rfl
  | some sq =>
    obtain ⟨s,q⟩ := sq
    have hs := htop i (by omega) j (List.mem_range.mp hj) s q hd
    simp [forwardRead,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      forwardPrefix_get nl ins T n s (by omega)]

/-- The complete forward table satisfies the runner's own equations as a
proved consequence of source-index order, never as an input correctness axiom. -/
theorem forwardPrefix_equations (nl : Netlist ι) (ins T) (htop : RunTopological nl) :
    RunEquations nl ins T (forwardPrefix nl ins T nl.blocks.length) := by
  intro i hi
  have hib : i<nl.blocks.length := by simpa using hi
  refine ⟨forwardSources nl T (forwardPrefix nl ins T nl.blocks.length) i,
    forwardPrefix_inputs nl ins T nl.blocks.length i hib rfl htop,?_⟩
  have hget := forwardPrefix_get nl ins T nl.blocks.length i hib
  rw [Array.getElem?_eq_getElem hi] at hget
  rw [Option.some.inj hget]
  rw [forwardSources_prefix nl ins T nl.blocks.length i hib rfl htop]

/-- Acyclic source order alone makes the existing multi-pass/residual runner
identical to one direct forward evaluation of the actual primitive callbacks. -/
theorem runSchedule_forwardPrefix (nl : Netlist ι) (ins T)
    (htop : RunTopological nl) (hn : 0<nl.blocks.length) :
    runSchedule nl ins T=(forwardPrefix nl ins T nl.blocks.length).map some := by
  let table := forwardPrefix nl ins T nl.blocks.length
  let states : ℕ → RunState := fun k =>
    if k=0 then Array.replicate nl.blocks.length none else table.map some
  have heq := forwardPrefix_equations nl ins T htop
  have hfirst := runScan_of_topological nl ins T table (by simp [table]) htop heq hn
  apply runSchedule_of_scans nl ins T 1 states (by omega) (by simp [states])
  · intro i hi
    have hz : i=0 := by omega
    subst i
    simpa [states] using hfirst
  · simp [states,table]
  · intro i hi
    simp [states,table,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      forwardPrefix_get nl ins T nl.blocks.length i hi]

theorem indexedDrawing_runSchedule (prims drivers name) (ins T)
    (ht : IndexedTopological prims drivers) (hn : 0<prims.size) :
    runSchedule (indexedDrawing prims drivers name) ins T =
      (forwardPrefix (indexedDrawing prims drivers name) ins T prims.size).map some := by
  simpa only [indexedDrawing_length] using
    runSchedule_forwardPrefix (indexedDrawing prims drivers name) ins T
      (indexedDrawing_topological prims drivers name ht) (by simpa using hn)

theorem indexedDrawing_run (prims drivers name) (ins T)
    (ht : IndexedTopological prims drivers) (hn : 0<prims.size) :
    (indexedDrawing prims drivers name).run ins T =
      runCollect (indexedDrawing prims drivers name) T
        ((forwardPrefix (indexedDrawing prims drivers name) ins T prims.size).map some) := by
  rw [run_eq_schedule,indexedDrawing_runSchedule prims drivers name ins T ht hn]

/-- Explicit driver-map form of a forward step, avoiding compiled-table proof
boilerplate in generated families. -/
theorem forwardSources_indexedDrawing (prims drivers name) (T table i)
    (hi : i<prims.size) (ht : IndexedTopological prims drivers) :
    forwardSources (indexedDrawing prims drivers name) T table i =
      (List.range (indexedPrim prims i).arity).map fun j => forwardRead T table (drivers i j) := by
  simp only [forwardSources,runPrim_indexedDrawing]
  apply List.map_congr_left
  intro j hj
  rw [runDrivers_indexedDrawing prims drivers name i hi j (List.mem_range.mp hj)
    (fun s q h => Nat.lt_trans (ht i hi j (List.mem_range.mp hj) s q h) hi)]

end Casper.HW.Netlist
