/- Factoring the original feedback scheduler into its actual pruning and replay loops. -/
import CasperLean.Blocks.SyncDelayRunStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

abbrev SDRDrivers := Array (Array (Option (ℕ × ℕ)))
abbrev SDRTrace := Array (Array (Array (Option (Option TV))))

def sdrPrune (n : ℕ) (drv : SDRDrivers) (st : RunState) : Array Bool := Id.run do
  let mut R : Array Bool := (List.range n).toArray.map fun i => (st[i]!).isNone
  for _ in List.range (n+1) do
    let mut ch := false
    for i in List.range n do
      if R[i]! then
        let ok := (drv[i]!).all fun d => match d with
          | some (s,_) => (st[s]!).isSome || R[s]!
          | none => true
        if !ok then
          R := R.set! i false
          ch := true
    if !ch then break
  return R

def sdrReplay (n : ℕ) (prim : ℕ → Prim) (drv : SDRDrivers) (T : ℕ)
    (st : RunState) (R : Array Bool) : SDRTrace := Id.run do
  let none' : Array (Option TV) := Array.replicate (T+1) none
  let nPorts (p : Prim) : ℕ := max 1 p.outPorts
  let mut v : SDRTrace := (List.range n).toArray.map fun i =>
    Array.replicate (nPorts (prim i)) (Array.replicate (T+1) none)
  for t in List.range (T+1) do
    for _ in List.range (n+1) do
      let mut ch := false
      for i in List.range n do
        if !R[i]! || ((v[i]!)[0]!)[t]!.isSome then continue
        let vv := v
        let src (j t' : ℕ) : Option (Option TV) :=
          match (drv[i]!)[j]?.getD none with
          | none => some none
          | some (s,q) =>
            match st[s]! with
            | some o => some ((o[q-1]?.getD none')[t']?.getD none)
            | none => ((vv[s]!)[q-1]?.getD #[])[t']?.getD none
        let p := prim i
        let r : Option (Array (Option TV)) := match p with
          | .outport _ | .sink .. => (src 0 t).map (#[·])
          | .delay L _ =>
            if L≤t then (src 0 (t-L)).map (#[·])
            else (src 0 t).map fun x => #[x.map fun x => {x with bits:=0}]
          | .lib _ _ nin nout sem => do
            let streams ← (List.range nin).mapM fun j => (List.range (t+1)).mapM (src j)
            let r := sem (streams.map (·.toArray)).toArray t
            pure ((List.range nout).toArray.map fun k => (r[k]?.bind (·[t]?)).getD none)
          | .tap .. => some #[none]
          | .romLoop tbl ty L _ =>
            if t<L then some #[some ⟨ty,0⟩]
            else (src 0 (t-L)).map fun x => #[x.map fun x => ⟨ty,tbl.getD (x.bits % tbl.length) 0⟩]
          | p =>
            if p.stateful then
              if t=0 then do
                let xs ← (List.range p.initNeeds).mapM fun j => src j 0
                pure #[p.initState xs]
              else do
                let xs ← (List.range p.arity).mapM fun j => src j (t-1)
                let prev ← ((vv[i]!)[0]!)[t-1]!
                pure #[p.stepState prev xs]
            else if 0<p.latency ∧ p.latency≤t then do
              let xs ← (List.range p.arity).mapM fun j => src j (t-p.latency)
              pure #[do p.evalComb (← xs.mapM id)]
            else do
              let xs ← (List.range p.arity).mapM fun j => src j t
              pure #[do
                let now ← p.evalComb (← xs.mapM id)
                if p.latency=0 then pure now else pure {now with bits:=0}]
        if let some r := r then
          let row := (List.range (nPorts p)).foldl (fun (a : Array (Array (Option (Option TV)))) k =>
            a.set! k ((a[k]!).set! t (some (r[k]?.getD none)))) (v[i]!)
          v := v.set! i row
          ch := true
      if !ch then break
  return v

def sdrCommit (n : ℕ) (prim : ℕ → Prim) (drv : SDRDrivers) (T : ℕ) (st : RunState)
    (R : Array Bool) (v : SDRTrace) : RunState := Id.run do
  let mut st := st
  let none' : Array (Option TV) := Array.replicate (T+1) none
  for i in List.range n do
    if R[i]! then
      let outs := (v[i]!).map fun s => s.map (·.getD none)
      let outs := match prim i with
        | .tap _ _ _ nin nout => (outs.extract 0 nout) ++ (List.range nin).toArray.map fun j =>
            (List.range (T+1)).toArray.map fun t =>
              match (drv[i]!)[j]?.getD none with
              | some (s,q) => match st[s]! with
                | some o => (o[q-1]?.getD none')[t]?.getD none
                | none => ((((v[s]!)[q-1]?.getD #[])[t]?).getD none).getD none
              | none => none
        | _ => outs
      st := st.set! i (some outs)
  return st

/-- Exact decomposition, definitionally equal to the existing `runResidual`. -/
def sdrResidualFactor {ι : Type} [DecidableEq ι] (nl : Netlist ι) (T : ℕ) (st : RunState) : ForInStep RunState :=
  let n := nl.blocks.toArray.size
  let prim := runPrim nl
  let drv := runDrivers nl
  let R := sdrPrune n drv st
  if !(R.any id) then .done st
  else .yield (sdrCommit n prim drv T st R (sdrReplay n prim drv T st R))

theorem sdrResidualFactor_eq {ι : Type} [DecidableEq ι] (nl : Netlist ι)
    (ins : Array SDRStream) (T : ℕ) (st : RunState) :
    runResidual nl ins T st = sdrResidualFactor nl T st := by
  rfl

end Casper.Blocks
