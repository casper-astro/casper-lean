/- Separating the original feedback replay into its actual per-node scan. -/
import CasperLean.Blocks.SyncDelayRunFeedback
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def sdrInitialTrace (n : ℕ) (prim : ℕ → Prim) (T : ℕ) : SDRTrace :=
  (List.range n).toArray.map fun i => Array.replicate (max 1 (prim i).outPorts) (Array.replicate (T+1) none)

def sdrVisit (prim : ℕ → Prim) (drv : SDRDrivers) (T : ℕ) (st : RunState)
    (R : Array Bool) (t : ℕ) (acc : SDRTrace × Bool) (i : ℕ) : Id (ForInStep (SDRTrace × Bool)) := Id.run do
  let none' : Array (Option TV) := Array.replicate (T+1) none
  let (v,ch) := acc
  if !R[i]! || ((v[i]!)[0]!)[t]!.isSome then return .yield (v,ch)
  let src (j t' : ℕ) : Option (Option TV) :=
    match (drv[i]!)[j]?.getD none with
    | none => some none
    | some (s,q) =>
      match st[s]! with
      | some o => some ((o[q-1]?.getD none')[t']?.getD none)
      | none => ((v[s]!)[q-1]?.getD #[])[t']?.getD none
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
          let prev ← ((v[i]!)[0]!)[t-1]!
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
    let row := (List.range (max 1 p.outPorts)).foldl (fun (a : Array (Array (Option (Option TV)))) k =>
      a.set! k ((a[k]!).set! t (some (r[k]?.getD none)))) (v[i]!)
    return .yield (v.set! i row,true)
  else return .yield (v,ch)

def sdrPass (n : ℕ) (prim : ℕ → Prim) (drv : SDRDrivers) (T : ℕ) (st : RunState)
    (R : Array Bool) (t : ℕ) (v : SDRTrace) : Id (SDRTrace × Bool) :=
  forIn (List.range n) (v,false) fun i acc => sdrVisit prim drv T st R t acc i

def sdrReplayFactor (n : ℕ) (prim : ℕ → Prim) (drv : SDRDrivers) (T : ℕ)
    (st : RunState) (R : Array Bool) : SDRTrace := Id.run do
  let mut v := sdrInitialTrace n prim T
  for t in List.range (T+1) do
    for _ in List.range (n+1) do
      let (vv,ch) ← sdrPass n prim drv T st R t v
      v := vv
      if !ch then break
  return v

/-- Exact extracted per-node form of the original residual replay. -/
theorem sdrReplayFactor_eq (n : ℕ) (prim : ℕ → Prim) (drv : SDRDrivers) (T : ℕ)
    (st : RunState) (R : Array Bool) : sdrReplay n prim drv T st R = sdrReplayFactor n prim drv T st R := by
  rfl

end Casper.Blocks
