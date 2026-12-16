import CasperLean.Core.AcyclicRunLemmas

namespace Casper.HW.Netlist
variable {ι : Type} [DecidableEq ι]

/-- Only the external output projection changes. IDs, wires, and every other
primitive (including taps) are preserved. -/
def sinkOutputPrim (ref : String) (params : List (String × String)) : Prim → Prim
  | .outport _ => .sink ref params
  | p => p

def sinkOutPorts (nl : Netlist ι) (ref : String) (params : List (String × String)) : Netlist ι :=
  { nl with blocks := nl.blocks.map fun (b,p) => (b,sinkOutputPrim ref params p) }

@[simp] theorem sinkOutputPrim_arity (ref params) (p : Prim) :
    (sinkOutputPrim ref params p).arity=p.arity := by cases p <;> rfl
@[simp] theorem sinkOutputPrim_outPorts (ref params) (p : Prim) :
    (sinkOutputPrim ref params p).outPorts=p.outPorts := by cases p <;> rfl
@[simp] theorem sinkOutputPrim_runBlockStreams (ref params) (p : Prim) (ins T srcs) :
    runBlockStreams ins T (sinkOutputPrim ref params p) srcs = runBlockStreams ins T p srcs := by
  cases p <;> rfl

private def outputSinkEval (p : Prim) (src : ℕ → ℕ → Option (Option TV))
    (prev : Option (Option TV)) (t : ℕ) : Option (Array (Option TV)) :=
  match p with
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
                let prev ← prev
                pure #[p.stepState prev xs]
            else if 0 < p.latency ∧ p.latency ≤ t then do
              let xs ← (List.range p.arity).mapM fun j => src j (t - p.latency)
              pure #[do p.evalComb (← xs.mapM id)]
            else do
              let xs ← (List.range p.arity).mapM fun j => src j t
              pure #[do
                let now ← p.evalComb (← xs.mapM id)
                if p.latency = 0 then pure now else pure { now with bits := 0 }]

@[simp] private theorem outputSinkEval_map (ref params) (p : Prim) (src prev t) :
    outputSinkEval (sinkOutputPrim ref params p) src prev t = outputSinkEval p src prev t := by
  cases p <;> rfl

private def outputSinkReport (p : Prim) (outs : Array (Array (Option TV)))
    (read : ℕ → ℕ → Option TV) (T : ℕ) : Array (Array (Option TV)) :=
  match p with
        | .tap _ _ _ nin nout => (outs.extract 0 nout) ++ (List.range nin).toArray.map fun j =>
            (List.range (T + 1)).toArray.map (read j)
        | _ => outs

@[simp] private theorem outputSinkReport_map (ref params) (p : Prim) (outs read T) :
    outputSinkReport (sinkOutputPrim ref params p) outs read T = outputSinkReport p outs read T := by
  cases p <;> rfl

private def outputSinkResidualCore (n : ℕ) (drv : Array (Array (Option (ℕ × ℕ))))
    (prim : ℕ → Prim) (T : ℕ) (initial : RunState) : ForInStep RunState := Id.run do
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
        let r := outputSinkEval (prim i) src (((vv[i]!)[0]!)[t-1]!) t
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
      let outs := outputSinkReport (prim i) outs (fun j t =>
              match (drv[i]!)[j]?.getD none with
              | some (s, q) => match st[s]! with
                | some o => (o[q - 1]?.getD none')[t]?.getD none
                | none => ((((v[s]!)[q - 1]?.getD #[])[t]?).getD none).getD none
              | none => none) T
      st := st.set! i (some outs)
  return .yield st

private theorem runResidual_core (nl : Netlist ι) (ins T st) :
    runResidual nl ins T st =
      outputSinkResidualCore nl.blocks.length (runDrivers nl) (runPrim nl) T st := by rfl

private theorem outputSinkResidualCore_map (n drv prim T st ref params) :
    outputSinkResidualCore n drv (fun i => sinkOutputPrim ref params (prim i)) T st =
      outputSinkResidualCore n drv prim T st := by
  simp only [outputSinkResidualCore,sinkOutputPrim_outPorts,outputSinkEval_map,outputSinkReport_map]

@[simp] theorem sinkOutPorts_length (nl : Netlist ι) (ref params) :
    (sinkOutPorts nl ref params).blocks.length=nl.blocks.length := by simp [sinkOutPorts]

@[simp] theorem sinkOutPorts_driver (nl : Netlist ι) (ref params) (b port) :
    (sinkOutPorts nl ref params).driver b port=nl.driver b port := by rfl

@[simp] theorem runPrim_sinkOutPorts (nl : Netlist ι) (ref params) (i : ℕ) :
    runPrim (sinkOutPorts nl ref params) i = sinkOutputPrim ref params (runPrim nl i) := by
  simp only [runPrim,sinkOutPorts,Array.map_map,Function.comp_def,
    Array.getElem?_map,List.getElem?_toArray,List.getElem?_map]
  cases h : nl.blocks[i]? <;> simp [h,sinkOutputPrim]

@[simp] theorem runDrivers_sinkOutPorts (nl : Netlist ι) (ref params) :
    runDrivers (sinkOutPorts nl ref params)=runDrivers nl := by
  simp [runDrivers,sinkOutPorts,Netlist.driver,Array.map_map,Function.comp_def]

@[simp] theorem runInputs_sinkOutPorts (nl : Netlist ι) (ref params) (T st i) :
    runInputs (sinkOutPorts nl ref params) T st i=runInputs nl T st i := by
  simp [runInputs]

@[simp] theorem runStep_sinkOutPorts (nl : Netlist ι) (ref params) (ins T st i) :
    runStep (sinkOutPorts nl ref params) ins T st i=runStep nl ins T st i := by
  simp [runStep]

@[simp] theorem runScan_sinkOutPorts (nl : Netlist ι) (ref params) (ins T st) :
    runScan (sinkOutPorts nl ref params) ins T st=runScan nl ins T st := by
  simp only [runScan_eq_foldl,sinkOutPorts_length]
  have he : runStep (sinkOutPorts nl ref params) ins T=runStep nl ins T := by
    funext a i; exact runStep_sinkOutPorts nl ref params ins T a i
  rw [he]

@[simp] theorem runResidual_sinkOutPorts (nl : Netlist ι) (ref params) (ins T st) :
    runResidual (sinkOutPorts nl ref params) ins T st=runResidual nl ins T st := by
  rw [runResidual_core,runResidual_core]
  have hp : runPrim (sinkOutPorts nl ref params)=fun i => sinkOutputPrim ref params (runPrim nl i) := by
    funext i; exact runPrim_sinkOutPorts nl ref params i
  rw [sinkOutPorts_length,runDrivers_sinkOutPorts,hp,outputSinkResidualCore_map]

/-- Actual internal execution is unchanged for every graph, including feedback,
stateful primitives, taps, missing samples and arbitrary finite horizons. -/
theorem runSchedule_sinkOutPorts (nl : Netlist ι) (ins : Array (Array (Option TV)))
    (T : ℕ) (ref : String) (params : List (String × String)) :
    runSchedule (sinkOutPorts nl ref params) ins T=runSchedule nl ins T := by
  simp only [runSchedule,List.size_toArray,sinkOutPorts_length,
    runScan_sinkOutPorts,runResidual_sinkOutPorts]

/-- Logging reads the internal execution of the transformed actual graph at the
original IDs. The theorem does not substitute a separately executed graph. -/
theorem runCollect_sinkOutPorts_trace (nl : Netlist ι) (ins : Array (Array (Option TV)))
    (T : ℕ) (ref : String) (params : List (String × String)) :
    runCollect nl T (runSchedule (sinkOutPorts nl ref params) ins T)=nl.run ins T := by
  rw [runSchedule_sinkOutPorts,run_eq_schedule]

end Casper.HW.Netlist
