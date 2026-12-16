import CasperLean.Core.Netlist

namespace Casper.HW.Netlist

abbrev RunState := Array (Option (Array (Array (Option TV))))

variable {ι : Type} [DecidableEq ι]

def runBlockStreams (ins : Array (Array (Option TV))) (T : ℕ)
    (p : Prim) (srcs : List (Array (Option TV))) : Array (Array (Option TV)) :=
  let none' : Array (Option TV) := Array.replicate (T+1) none
  let inStream (k t : ℕ) : Option TV := (ins[k-1]?.bind (·[t]?)).getD none
  let at_ (t : ℕ) : List (Option TV) := srcs.map fun x => x[t]?.getD none
  match p with
    | .inport k | .ext k .. => #[(List.range (T + 1)).toArray.map (inStream k)]
    | .outport _ | .sink .. => #[srcs.headD none']
    | .tap _ _ _ _ nout => (List.replicate nout none').toArray ++ srcs.toArray
    | .delay L _ => #[(List.range (T + 1)).toArray.map fun t => do
        let now ← (srcs.headD none')[t]?.getD none
        if L ≤ t then (srcs.headD none')[t - L]?.getD none else pure { now with bits := 0 }]
    | .lib _ _ _ nout sem =>
        let r := sem srcs.toArray T
        (List.range nout).toArray.map fun k => r[k]?.getD none'
    | p =>
      if p.stateful then Id.run do
        let mut c : Option TV := p.initState (at_ 0)
        let mut o : Array (Option TV) := #[]
        for t in List.range (T + 1) do
          o := o.push c
          c := p.stepState c (at_ t)
        return #[o]
      else #[(List.range (T + 1)).toArray.map fun t => do
        let now ← p.evalComb (← (at_ t).mapM id)
        if p.latency = 0 then pure now
        else if p.latency ≤ t then p.evalComb (← (at_ (t - p.latency)).mapM id)
        else pure { now with bits := 0 }]

/-- Primitive table compiled by `Netlist.run`. -/
def runPrim (nl : Netlist ι) (i : ℕ) : Prim :=
  (nl.blocks.toArray.map (·.2))[i]?.getD (.inport 0)

/-- Indexed driver table compiled by `Netlist.run`. -/
def runDrivers (nl : Netlist ι) : Array (Array (Option (ℕ × ℕ))) :=
  nl.blocks.toArray.map fun (b,p) =>
    ((List.range p.arity).map fun j => do
      let (s,q) ← nl.driver b (j+1)
      let k ← nl.blocks.toArray.findIdx? (·.1 = s)
      pure (k,q)).toArray

/-- Ready input streams for a block, or `none` while a driver is unavailable. -/
def runInputs (nl : Netlist ι) (T : ℕ) (st : RunState) (i : ℕ) :
    Option (List (Array (Option TV))) :=
  (List.range (runPrim nl i).arity).mapM fun j =>
    match ((runDrivers nl)[i]!)[j]?.getD none with
    | some (s,q) => st[s]!.map fun o => o[q-1]?.getD (Array.replicate (T+1) none)
    | none => some (Array.replicate (T+1) none)

/-- One forward scheduling step of the existing runner. -/
def runStep (nl : Netlist ι) (ins : Array (Array (Option TV))) (T : ℕ)
    (acc : RunState × Bool) (i : ℕ) : RunState × Bool :=
  if (acc.1[i]!).isSome then acc
  else match runInputs nl T acc.1 i with
    | none => acc
    | some srcs => (acc.1.set! i (some (runBlockStreams ins T (runPrim nl i) srcs)), true)

def runScan (nl : Netlist ι) (ins : Array (Array (Option TV))) (T : ℕ)
    (initial : RunState) : RunState × Bool := Id.run do
  let bs := nl.blocks.toArray
  let n := bs.size
  let prims := bs.map (·.2)
  let prim (i : ℕ) : Prim := prims[i]?.getD (.inport 0)
  let idx (b : ι) : Option ℕ := bs.findIdx? (·.1 = b)
  let drv : Array (Array (Option (ℕ × ℕ))) := bs.map fun (b, p) =>
    ((List.range p.arity).map fun j => do
      let (s, q) ← nl.driver b (j + 1)
      pure ((← idx s), q)).toArray
  let none' : Array (Option TV) := Array.replicate (T + 1) none
  let mut st := initial
  let mut changed := false
  for i in List.range n do
    if (st[i]!).isSome then continue
    let p := prim i
    let ds := drv[i]!
    let inS (j : ℕ) : Option (Array (Option TV)) :=
      match ds[j]?.getD none with
      | some (s, q) => (st[s]!).map fun o => o[q - 1]?.getD none'
      | none => some none'
    let some srcs := (List.range p.arity).mapM inS | continue
    st := st.set! i (some (runBlockStreams ins T p srcs))
    changed := true
  return (st, changed)

def runResidual (nl : Netlist ι) (_ins : Array (Array (Option TV))) (T : ℕ)
    (initial : RunState) : ForInStep RunState := Id.run do
  let bs := nl.blocks.toArray
  let n := bs.size
  let prims := bs.map (·.2)
  let prim (i : ℕ) : Prim := prims[i]?.getD (.inport 0)
  let idx (b : ι) : Option ℕ := bs.findIdx? (·.1 = b)
  let drv : Array (Array (Option (ℕ × ℕ))) := bs.map fun (b, p) =>
    ((List.range p.arity).map fun j => do
      let (s, q) ← nl.driver b (j + 1)
      pure ((← idx s), q)).toArray
  let none' : Array (Option TV) := Array.replicate (T + 1) none
  let nPorts (p : Prim) : ℕ := max 1 p.outPorts
  let mut st := initial
  let mut R : Array Bool := (List.range n).toArray.map fun i => (st[i]!).isNone
  for _ in List.range (n + 1) do
    let mut ch := false
    for i in List.range n do
      if R[i]! then
        let ok := (drv[i]!).all fun d => match d with
          | some (s, _) => (st[s]!).isSome || R[s]!
          | none => true
        if !ok then
          R := R.set! i false
          ch := true
    if !ch then break
  if !(R.any id) then return .done st
  -- `v[i][k][t]`: `none` while not computed, `some x` once computed (`x` may itself be `none`)
  let mut v : Array (Array (Array (Option (Option TV)))) := (List.range n).toArray.map fun i =>
    Array.replicate (nPorts (prim i)) (Array.replicate (T + 1) none)
  for t in List.range (T + 1) do
    for _ in List.range (n + 1) do
      let mut ch := false
      for i in List.range n do
        if !R[i]! || ((v[i]!)[0]!)[t]!.isSome then continue
        let vv := v
        let src (j t' : ℕ) : Option (Option TV) :=
          match (drv[i]!)[j]?.getD none with
          | none => some none
          | some (s, q) =>
            match st[s]! with
            | some o => some ((o[q - 1]?.getD none')[t']?.getD none)
            | none => ((vv[s]!)[q - 1]?.getD #[])[t']?.getD none
        let p := prim i
        let r : Option (Array (Option TV)) := match p with
          | .outport _ | .sink .. => (src 0 t).map (#[·])
          | .delay L _ =>
            if L ≤ t then (src 0 (t - L)).map (#[·])
            else (src 0 t).map fun x => #[x.map fun x => { x with bits := 0 }]
          | .lib _ _ nin nout sem => do
            -- all inputs known up to `t`: rerun on the prefix
            let streams ← (List.range nin).mapM fun j => (List.range (t + 1)).mapM (src j)
            let r := sem (streams.map (·.toArray)).toArray t
            pure ((List.range nout).toArray.map fun k => (r[k]?.bind (·[t]?)).getD none)
          | .tap .. => some #[none]
          | .romLoop tbl ty L _ =>
            if t < L then some #[some ⟨ty, 0⟩]
            else (src 0 (t - L)).map fun x => #[x.map fun x => ⟨ty, tbl.getD (x.bits % tbl.length) 0⟩]
          | p =>
            if p.stateful then
              if t = 0 then do
                let xs ← (List.range p.initNeeds).mapM fun j => src j 0
                pure #[p.initState xs]
              else do
                let xs ← (List.range p.arity).mapM fun j => src j (t - 1)
                let prev ← ((vv[i]!)[0]!)[t - 1]!
                pure #[p.stepState prev xs]
            else if 0 < p.latency ∧ p.latency ≤ t then do
              let xs ← (List.range p.arity).mapM fun j => src j (t - p.latency)
              pure #[do p.evalComb (← xs.mapM id)]
            else do
              let xs ← (List.range p.arity).mapM fun j => src j t
              pure #[do
                let now ← p.evalComb (← xs.mapM id)
                if p.latency = 0 then pure now else pure { now with bits := 0 }]
        if let some r := r then
          let row := (List.range (nPorts p)).foldl (fun (a : Array (Array (Option (Option TV)))) k =>
            a.set! k ((a[k]!).set! t (some (r[k]?.getD none)))) (v[i]!)
          v := v.set! i row
          ch := true
      if !ch then break
  for i in List.range n do
    if R[i]! then
      let outs := (v[i]!).map fun s => s.map (·.getD none)
      -- a tap's inputs, for reporting
      let outs := match prim i with
        | .tap _ _ _ nin nout => (outs.extract 0 nout) ++ (List.range nin).toArray.map fun j =>
            (List.range (T + 1)).toArray.map fun t =>
              match (drv[i]!)[j]?.getD none with
              | some (s, q) => match st[s]! with
                | some o => (o[q - 1]?.getD none')[t]?.getD none
                | none => ((((v[s]!)[q - 1]?.getD #[])[t]?).getD none).getD none
              | none => none
        | _ => outs
      st := st.set! i (some outs)
  return .yield st

def runCollect (nl : Netlist ι) (T : ℕ) (st : RunState) : Array (Array (Option TV)) :=
  let bs := nl.blocks.toArray
  let prims := bs.map (·.2)
  let prim (i : ℕ) : Prim := prims[i]?.getD (.inport 0)
  let none' : Array (Option TV) := Array.replicate (T+1) none
  let outNum (p : Prim) : ℕ := match p with
    | .outport k => k
    | .tap b _ _ nin _ => b + nin - 1
    | _ => 0
  let nOut := (prims.toList.map outNum).foldl max 0
  (List.range nOut).toArray.map fun k =>
    match prims.findIdx? (fun p => match p with | .outport m => m = k + 1 | _ => false) with
    | some i => ((st[i]!).bind (·[0]?)).getD none'
    | none =>
      match prims.findIdx? (fun p => match p with
          | .tap b _ _ nin _ => b ≤ k + 1 ∧ k + 1 < b + nin | _ => false) with
      | some i => match prim i with
        | .tap b _ _ _ nout => ((st[i]!).bind (·[nout + (k + 1 - b)]?)).getD none'
        | _ => none'
      | none => none'

def runSchedule (nl : Netlist ι) (ins : Array (Array (Option TV))) (T : ℕ) : RunState :=
  (forIn (List.range (nl.blocks.toArray.size + 2))
    (Array.replicate nl.blocks.toArray.size none : RunState) fun _ st =>
      let r := runScan nl ins T st
      if r.2 then (pure (.yield r.1) : Id (ForInStep RunState))
      else pure (runResidual nl ins T r.1)).run

/-- Exact decomposition of the existing optimized runner. -/
theorem run_eq_schedule (nl : Netlist ι) (ins : Array (Array (Option TV))) (T : ℕ) :
    nl.run ins T = runCollect nl T (runSchedule nl ins T) := by
  rfl

theorem runScan_eq_foldl (nl : Netlist ι) (ins : Array (Array (Option TV))) (T : ℕ) (st : RunState) :
 runScan nl ins T st = (List.range nl.blocks.length).foldl (runStep nl ins T) (st,false) := by
  calc
    _ = (forIn (List.range nl.blocks.length) (st,false)
        (fun i acc => (pure (.yield (runStep nl ins T acc i)) : Id (ForInStep (RunState × Bool))))).run := by
      unfold runScan
      simp only [List.size_toArray]
      dsimp only [Id.run, Bind.bind, Pure.pure]
      congr 3
      all_goals
        funext i acc
        by_cases hs : (acc.1[i]!).isSome = true
        · simp [runStep, hs]
        · cases hx : runInputs nl T acc.1 i <;>
            simp_all [runStep, runInputs, runDrivers, runPrim, Bind.bind, Pure.pure]
    _ = _ := List.forIn_pure_yield_eq_foldl (fun i acc => runStep nl ins T acc i) (st,false)

/-- Candidate table restricted to a computed prefix of block indices. -/
def runPartial (table : Array (Array (Array (Option TV)))) (k : ℕ) : RunState :=
  (List.range table.size).toArray.map fun i => if i < k then table[i]? else none

@[simp] theorem runPartial_size (table : Array (Array (Array (Option TV)))) (k : ℕ) :
    (runPartial table k).size = table.size := by simp [runPartial]

@[simp] theorem runPartial_get (table : Array (Array (Array (Option TV)))) (k i : ℕ) :
    (runPartial table k)[i]! = if i < k then table[i]? else none := by
  by_cases hi : i < table.size
  · simp [runPartial, hi]
  · have hn : table[i]? = none := by simp [hi]
    simp [runPartial, hi]
    rfl

@[simp] theorem runPartial_zero (table : Array (Array (Array (Option TV)))) :
    runPartial table 0 = Array.replicate table.size none := by
  apply Array.ext
  · simp
  · intro i hi hj
    simp [runPartial]

theorem runPartial_full (table : Array (Array (Array (Option TV)))) :
    runPartial table table.size = table.map some := by
  apply Array.ext
  · simp
  · intro i hi hj
    have hi' : i < table.size := by simpa using hi
    simp [runPartial, hi']

theorem runPartial_set (table : Array (Array (Array (Option TV)))) (i : ℕ)
    (hi : i < table.size) :
    (runPartial table i).set! i (some table[i]) = runPartial table (i+1) := by
  apply Array.ext_getElem?
  intro j
  by_cases hj : j < table.size
  · rw [Array.getElem?_eq_some_getElem! _ j (by simpa [Array.size_set!] using hj),
      Array.getElem?_eq_some_getElem! _ j (by simpa using hj)]
    apply congrArg some
    by_cases hji : j = i
    · subst j
      rw [Array.getElem!_set!_self _ _ _ (by simpa using hi)]
      have hget : table[i]! = table[i] := getElem!_pos table i hi
      simp [runPartial_get, Array.getElem?_eq_some_getElem! _ _ hi, hget]
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hji)]
      simp only [runPartial_get]
      have hlt : j < i+1 ↔ j < i := by omega
      simp only [hlt]
  · rw [Array.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj),
      Array.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj)]
private theorem mapM_congr_mem {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]

/-- A scan may read only the already-computed drivers of its current block. -/
theorem runInputs_congr (nl : Netlist ι) (T : ℕ) (st st' : RunState) (i : ℕ)
    (h : ∀ j < (runPrim nl i).arity, ∀ s q,
      ((runDrivers nl)[i]!)[j]?.getD none = some (s,q) → st[s]! = st'[s]!) :
    runInputs nl T st i = runInputs nl T st' i := by
  unfold runInputs
  apply mapM_congr_mem
  intro j hj
  cases hd : ((runDrivers nl)[i]!)[j]?.getD none with
  | none => rfl
  | some sq =>
    obtain ⟨s,q⟩ := sq
    change (st[s]!).map (fun o => o[q-1]?.getD (Array.replicate (T+1) none)) =
      (st'[s]!).map (fun o => o[q-1]?.getD (Array.replicate (T+1) none))
    exact congrArg _ (h j (List.mem_range.mp hj) s q hd)

/-- Indexed topological order for the driver's compiled table. -/
def RunTopological (nl : Netlist ι) : Prop :=
  ∀ i < nl.blocks.length, ∀ j < (runPrim nl i).arity, ∀ s q,
    ((runDrivers nl)[i]!)[j]?.getD none = some (s,q) → s < i

/-- Candidate block outputs satisfy the exact stream computation of the runner. -/
def RunEquations (nl : Netlist ι) (ins : Array (Array (Option TV))) (T : ℕ)
    (table : Array (Array (Array (Option TV)))) : Prop :=
  ∀ i, ∀ hi : i < table.size, ∃ srcs,
    runInputs nl T (table.map some) i = some srcs ∧
    table[i] = runBlockStreams ins T (runPrim nl i) srcs

theorem runStep_partial (nl : Netlist ι) (ins : Array (Array (Option TV))) (T : ℕ)
    (table : Array (Array (Array (Option TV))))
    (hsize : table.size = nl.blocks.length) (htop : RunTopological nl)
    (heq : RunEquations nl ins T table) (i : ℕ) (hi : i < table.size) (changed : Bool) :
    runStep nl ins T (runPartial table i,changed) i = (runPartial table (i+1),true) := by
  have hin : runInputs nl T (runPartial table i) i = runInputs nl T (table.map some) i := by
    apply runInputs_congr
    intro j hj s q hd
    have hs := htop i (by simpa [hsize] using hi) j hj s q hd
    have hst : s < table.size := by omega
    rw [runPartial_get]
    simp [hs, hst]
  obtain ⟨srcs,hsrc,hval⟩ := heq i hi
  simp only [runStep, runPartial_get, Nat.lt_irrefl, ↓reduceIte, Option.isSome_none,
    Bool.false_eq_true, hin, hsrc]
  rw [← hval, runPartial_set table i hi]

private theorem foldl_range_steps {α : Type} (n : ℕ) (states : ℕ → α)
    (f : α → ℕ → α) (h : ∀ i < n, f (states i) i = states (i+1)) :
    (List.range n).foldl f (states 0) = states n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih (fun i hi => h i (by omega))]
    exact h n (by omega)

/-- A per-index state invariant certifies an entire actual forward pass. -/
theorem runScan_of_steps (nl : Netlist ι) (ins : Array (Array (Option TV))) (T : ℕ)
    (initial : RunState) (states : ℕ → RunState × Bool)
    (h0 : states 0 = (initial,false))
    (hstep : ∀ i < nl.blocks.length,
      runStep nl ins T (states i) i = states (i+1)) :
    runScan nl ins T initial = states nl.blocks.length := by
  rw [runScan_eq_foldl, ← h0]
  exact foldl_range_steps nl.blocks.length states (runStep nl ins T) hstep

/-- One forward pass fills every block of a topologically ordered drawing. -/
theorem runScan_of_topological (nl : Netlist ι) (ins : Array (Array (Option TV))) (T : ℕ)
    (table : Array (Array (Array (Option TV)))) (hsize : table.size = nl.blocks.length)
    (htop : RunTopological nl) (heq : RunEquations nl ins T table)
    (hn : 0 < nl.blocks.length) :
    runScan nl ins T (Array.replicate nl.blocks.length none) = (table.map some,true) := by
  rw [runScan_eq_foldl]
  let states := fun i => (runPartial table i, decide (0 < i))
  have hz : states 0 = (Array.replicate nl.blocks.length none,false) := by
    simp [states, hsize]
  rw [← hz]
  rw [foldl_range_steps nl.blocks.length states (runStep nl ins T)]
  · change (runPartial table nl.blocks.length, decide (0 < nl.blocks.length)) = _
    rw [← hsize, runPartial_full]
    simp [hsize, hn]
  · intro i hi
    have h := runStep_partial nl ins T table hsize htop heq i (by simpa [hsize] using hi)
      (decide (0 < i))
    simpa [states] using h


end Casper.HW.Netlist
