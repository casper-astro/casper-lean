/- Causal optional-stream candidate for the positive-map-latency in-place reorder.
Every library value below is computed by the actual source child semantics. -/
import CasperLean.Blocks.ReorderRunInPlacePrune
import CasperLean.Blocks.ReorderBusDpramTrace
import CasperLean.Blocks.SyncDelayRunTrace

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- One cycle of the nine residual nodes. The current-map node has two
physical outputs; `term` is the computed missing output of a zero-output
Terminator. `none` is an actual missing sample, not an uncomputed cell. -/
structure ReorderInPlaceCycle where
  dout : Option TV := none
  addrRep : Option TV := none
  addrExpand : Option TV := none
  buf : Option TV := none
  mux : Option TV := none
  currentA : Option TV := none
  currentB : Option TV := none
  term : Option TV := none
  rom : Option TV := none
  dnew : Option TV := none
  deriving Inhabited

/-- A source-order node that the first forward scan already computed. -/
def reorderInPlaceSourceSample (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T i q t : ℕ) : Option TV :=
  let st := reorderInPlaceStart map ml bl fl bramMap ins T
  let outs := (st[i]!).getD #[]
  let stream := reorderInPlacePort T outs q
  stream[t]?.getD none

/-- Materialize exactly the samples requested by an actual library-prefix call. -/
def reorderInPlaceSamplePrefix (t : ℕ) (f : ℕ → Option TV) : Array (Option TV) :=
  (List.range (t+1)).toArray.map f

/-- Physical output sample of an actual child semantic result. -/
def reorderInPlaceChildSample (outs : Array (Array (Option TV))) (q t : ℕ) : Option TV :=
  (outs[q]?.bind (·[t]?)).getD none

/-- Apply the actual combinational primitive only when all input samples exist. -/
def reorderInPlaceComb (p : Prim) (xs : List (Option TV)) : Option TV := do
  let vs ← xs.mapM id
  p.evalComb vs

/-- A selected field in a prior-cycle history, defaulting to missing when the
index has not been computed. -/
def reorderInPlaceHistorySample (history : Array ReorderInPlaceCycle)
    (f : ReorderInPlaceCycle → Option TV) (t : ℕ) : Option TV :=
  (history[t]?.map f).getD none

/-- One causal cycle from already-computed earlier records. The caller uses
positive map latency when connecting this recurrence to residual execution.
The mux's initial cycle uses all current inputs to determine the output type;
later cycles use the previous inputs, as the residual scheduler does. -/
def reorderInPlacePositiveNext (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ)
    (history : Array ReorderInPlaceCycle) (t : ℕ) : ReorderInPlaceCycle := Id.run do
  let w := Nat.log2 (map.length-1)+1
  let e := reorderInPlaceExtra bramMap
  let ty : Ty := {w:=w}
  let src (i q s : ℕ) := reorderInPlaceSourceSample map ml bl fl bramMap ins T i q s
  let prev (f : ReorderInPlaceCycle → Option TV) (s : ℕ) :=
    reorderInPlaceHistorySample history f s
  let table := map.map Int.toNat
  let rom : Option TV := if t < ml then some ⟨ty,0⟩ else
    (prev (·.mux) (t-ml)).map fun v => ⟨ty,table.getD (v.bits % table.length) 0⟩
  let dnew := if t=0 then rom.map (fun v => {v with bits:=0}) else prev (·.rom) (t-1)
  let addrA := reorderInPlaceSamplePrefix t (src (31+e) 1)
  let dataA := (history.map (·.dnew)).push dnew
  let weA := reorderInPlaceSamplePrefix t (src (30+e) 1)
  let addrB := reorderInPlaceSamplePrefix t (src 27 1)
  let extra := if bramMap then #[reorderInPlaceSamplePrefix t (src 30 1),
    reorderInPlaceSamplePrefix t (src 31 1)] else #[]
  let currentInputs := #[addrA,dataA,weA,addrB] ++ extra
  let current := busDpramSem (reorderCm0 (2^w)) ty ml (1+ml+1) currentInputs t
  let currentA := reorderInPlaceChildSample current 0 t
  let currentB := reorderInPlaceChildSample current 1 t
  let muxInput (s : ℕ) (b : Option TV) :=
    [src 25 1 s,src (31+e) 1 s,b]
  let mux := if t=0 then
      (reorderInPlaceComb (.mux 2 1) (muxInput 0 currentB)).map (fun v => {v with bits:=0})
    else reorderInPlaceComb (.mux 2 1) (muxInput (t-1) (prev (·.currentB) (t-1)))
  let muxStream := (history.map (·.mux)).push mux
  let repRaw := Netlist.sem 64 (busReplicate ⟨1,0,false,false⟩) #[muxStream] t
  let addrRep := reorderInPlaceChildSample repRaw 0 t
  let repStream := (history.map (·.addrRep)).push addrRep
  let expRaw := Netlist.sem 64 (busExpand ⟨true,1,[w],[0],[0]⟩) #[repStream] t
  let addrExpand := reorderInPlaceChildSample expRaw 0 t
  let expStream := (history.map (·.addrExpand)).push addrExpand
  let bufInputs := #[expStream,reorderInPlaceSamplePrefix t (src 15 1),
    reorderInPlaceSamplePrefix t (src 7 1)]
  let bufRaw := spramInitSem (2^w) (bl+fl) (spramDefaultInit (2^w)) bufInputs t
  let buf := reorderInPlaceChildSample bufRaw 0 t
  return ⟨buf,addrRep,addrExpand,buf,mux,currentA,currentB,none,rom,dnew⟩

/-- The initial empty history and causal successor construction. -/
def reorderInPlacePositiveHistory (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : ℕ → Array ReorderInPlaceCycle
  | 0 => #[]
  | t+1 =>
      let h := reorderInPlacePositiveHistory map ml bl fl bramMap ins T t
      h.push (reorderInPlacePositiveNext map ml bl fl bramMap ins T h t)

/-- The record computed for an individual cycle. -/
def reorderInPlacePositiveAt (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) : ReorderInPlaceCycle :=
  reorderInPlacePositiveNext map ml bl fl bramMap ins T
    (reorderInPlacePositiveHistory map ml bl fl bramMap ins T t) t

/-- Candidate residual table after `t` cycles; the outer `some` in `sdrPast`
distinguishes a computed missing sample from a cell not yet evaluated. -/
def reorderInPlacePositiveExpected (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) : SDRTrace :=
  let n := 34+reorderInPlaceExtra bramMap
  let e := reorderInPlaceExtra bramMap
  let at_ (f : ReorderInPlaceCycle → Option TV) (s : ℕ) :=
    f (reorderInPlacePositiveAt map ml bl fl bramMap ins T s)
  let z : Array (Option (Option TV)) := Array.replicate (T+1) none
  (List.range n).toArray.map fun i =>
    if i=16 then #[sdrPast T t (at_ (·.dout))]
    else if i=17 then #[sdrPast T t (at_ (·.addrRep))]
    else if i=18 then #[sdrPast T t (at_ (·.addrExpand))]
    else if i=19 then #[sdrPast T t (at_ (·.buf))]
    else if i=26 then #[sdrPast T t (at_ (·.mux))]
    else if i=28 then #[sdrPast T t (at_ (·.currentA)),sdrPast T t (at_ (·.currentB))]
    else if i=29 then #[sdrPast T t (at_ (·.term))]
    else if i=32+e then #[sdrPast T t (at_ (·.rom))]
    else if i=33+e then #[sdrPast T t (at_ (·.dnew))]
    else #[z]

/-- Each recursive history contains exactly the cycles already computed. -/
theorem reorderInPlacePositiveHistory_size (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) :
    (reorderInPlacePositiveHistory map ml bl fl bramMap ins T t).size=t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [reorderInPlacePositiveHistory,ih]

/-- Successor history appends precisely the current record. -/
theorem reorderInPlacePositiveHistory_succ (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) :
    reorderInPlacePositiveHistory map ml bl fl bramMap ins T (t+1) =
      (reorderInPlacePositiveHistory map ml bl fl bramMap ins T t).push
        (reorderInPlacePositiveAt map ml bl fl bramMap ins T t) := rfl

end Casper.Blocks
