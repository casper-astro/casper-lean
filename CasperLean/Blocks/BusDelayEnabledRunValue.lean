/- Finite physical-input contracts for the actual enabled bus_delay runner. -/
import CasperLean.Blocks.BusDelayEnabledRunProofs
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem input_sample (ins : Array BdeStream) (T port t : ℕ) (ht : t≤T) :
    (bdeRunInput ins T port)[t]?.getD none=(ins[port-1]?.bind (·[t]?)).getD none := by
  simp [bdeRunInput,show t<T+1 by omega]

private theorem port_sample (outs : BdeOutputs) (T q t : ℕ) :
    (bdeRunPort T outs (q+1))[t]?.getD none=(outs[q]?.bind (·[t]?)).getD none := by
  simpa [bdeRunPort,bdeRunNone] using run_sample_default outs q T t

theorem bdeRunSplit_value (ws : List ℕ) (L : ℕ) (r : Bool)
    (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w) (ins : Array BdeStream) (T t i : ℕ)
    (ht : t≤T) (hi : i<ws.length) (v : TV) (hwidth : v.ty.w=ws.sum)
    (hx : (ins[0]?.bind (·[t]?)).getD none=some v) :
    (bdeRunPort T (bdeRunSplit ws L r ins T) (i+1))[t]?.getD none=
      some ⟨{w:=ws[i]},Casper.field ws v.bits i⟩ := by
  let lanes : List BusExpandLane := ws.map fun w => ⟨w,0,false⟩
  have hv : ∀ a∈lanes, a.Valid := by
    intro a ha
    obtain ⟨w,hwm,rfl⟩ := List.mem_map.mp ha
    exact ⟨hw w hwm,by simp⟩
  have hs := busExpand_sem_value lanes (by simpa [lanes] using hn) hv i 64 T t
    (by simpa [lanes] using hi) ht #[bdeRunInput ins T 1] v
    (by simpa [busExpandWidths,lanes,List.map_map,Function.comp_def] using hwidth)
    (by simpa [input_sample ins T 1 t ht] using hx)
  simpa [bdeRunPort,bdeRunSplit,bdeRunPrim,runBlockStreams,debusPrim,bdeRunNone,
    lanes,busExpandParams,busExpandWidths,BusExpandLane.ty,List.map_map,Function.comp_def,
    ← List.map_eq_flatMap,hi,run_sample_default] using hs

theorem bdeRunEnSplit_value (ws : List ℕ) (L : ℕ) (r : Bool)
    (hn : 0<ws.length) (ins : Array BdeStream) (T t i : ℕ)
    (ht : t≤T) (hi : i<ws.length) (v : TV) (hwidth : v.ty.w=ws.length)
    (hx : (ins[1]?.bind (·[t]?)).getD none=some v) :
    (bdeRunPort T (bdeRunEnSplit ws L r ins T) (i+1))[t]?.getD none=
      some ⟨{w:=1,bool:=true},v.bits / 2^(ws.length-1-i) % 2⟩ := by
  have hs := busExpandEqualBool_sem_value ws.length hn i 64 T t hi ht
    #[bdeRunInput ins T 2] v hwidth (by simpa [input_sample ins T 2 t ht] using hx)
  simpa [bdeRunPort,bdeRunEnSplit,bdeRunPrim,runBlockStreams,bdeRunNone,hi,run_sample_default] using hs

/-- Each lane advances only under its own source enable bit. Data metadata may
vary; the splitter fixes the lane type before the enabled register chain. -/
theorem bdeRunLane_value (ws : List ℕ) (L : ℕ) (r : Bool)
    (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w) (ins : Array BdeStream) (T t i : ℕ)
    (ht : t≤T) (hi : i<ws.length) (x e : ℕ → TV)
    (hxw : ∀ s≤T, (x s).ty.w=ws.sum) (hew : ∀ s≤T, (e s).ty.w=ws.length)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some (x s))
    (he : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some (e s)) :
    (bdeRunPort T (bdeRunLane ws L r ins T (i+1)) 1)[t]?.getD none=
      some (busDelayEnabledLaneValue ws L x e t i) := by
  let src := #[bdeRunPort T (bdeRunSplit ws L r ins T) (i+1),
    bdeRunPort T (bdeRunEnSplit ws L r ins T) (i+1)]
  have hdata : ∀ s≤T, delayEnInput src 0 s=some ⟨{w:=ws[i]},Casper.field ws (x s).bits i⟩ := by
    intro s hs
    simpa [delayEnInput,src,Array.getD_eq_getD_getElem?] using
      bdeRunSplit_value ws L r hn hw ins T s i hs hi (x s) (hxw s hs) (hx s hs)
  have hen : ∀ s≤T, delayEnEnabled src s=busDelayEnabledEnable ws e i s := by
    intro s hs
    have h := bdeRunEnSplit_value ws L r hn ins T s i hs hi (e s) (hew s hs) (he s hs)
    simp [delayEnEnabled,delayEnInput,src,Array.getD_eq_getD_getElem?,h,busDelayEnabledEnable]
  have hs := delayEnLSem_value L src T {w:=ws[i]} (fun s => Casper.field ws (x s).bits i)
    (busDelayEnabledEnable ws e i) hdata hen t ht
  simpa [bdeRunPort,bdeRunLane,bdeRunPrim,runBlockStreams,bdeRunNone,run_sample_default,
    busDelayEnabledLaneValue,List.getElem?_eq_getElem hi,src] using hs

theorem bdeRunJoin_value (ws : List ℕ) (L : ℕ) (r : Bool)
    (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w) (ins : Array BdeStream) (T t : ℕ)
    (ht : t≤T) (x e : ℕ → TV)
    (hxw : ∀ s≤T, (x s).ty.w=ws.sum) (hew : ∀ s≤T, (e s).ty.w=ws.length)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some (x s))
    (he : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some (e s)) :
    (bdeRunPort T (bdeRunJoin ws L r ins T) 1)[t]?.getD none=
      some (busDelayEnabledOutput ws L x e t) := by
  let src := ((List.range ws.length).map fun i => bdeRunPort T (bdeRunLane ws L r ins T (i+1)) 1).toArray
  have hs := busCreate_sem_value ws.length hn 64 T t src (busDelayEnabledLaneValue ws L x e t) ht
    (by intro i hi
        simpa [src,hi] using bdeRunLane_value ws L r hn hw ins T t i ht hi x e hxw hew hx he)
  simpa [bdeRunPort,bdeRunJoin,bdeRunPrim,runBlockStreams,bussifyPrim,bdeRunNone,run_sample_default,
    busDelayEnabledOutput,List.map_map,Function.comp_def,src] using hs

/-- Actual generated data output under only finite physical-input assumptions. -/
theorem busDelayEnabled_sem_value (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hL : 0<L) (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (fuel T t : ℕ) (ins : Array BdeStream) (ht : t≤T) (x e : ℕ → TV)
    (hxw : ∀ s≤T, (x s).ty.w=ws.sum) (hew : ∀ s≤T, (e s).ty.w=ws.length)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some (x s))
    (he : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some (e s)) :
    ((Netlist.sem fuel (busDelay (busDelayEnabledParams ws L m r)) ins T)[0]?.bind (·[t]?)).getD none=
      some (busDelayEnabledOutput ws L x e t) := by
  rw [busDelayEnabled_sem ws L m r hL fuel T ins]
  cases m <;> simpa [bdeRunOutputs] using bdeRunJoin_value ws L r hn hw ins T t ht x e hxw hew hx he

theorem bdeRunMisc_value (ws : List ℕ) (L : ℕ) (r : Bool)
    (ins : Array BdeStream) (T t : ℕ) (ht : t≤T) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩) :
    (bdeRunPort T (bdeRunMisc ws L r ins T) 1)[t]?.getD none=some ⟨ty,delayed L 0 x t⟩ := by
  have hp (s : ℕ) (hs : s≤T) : (bdeRunInput ins T 3)[s]?.getD none=some ⟨ty,x s⟩ := by
    simpa [input_sample ins T 3 s hs] using hx s hs
  by_cases h : L≤t
  · simp [bdeRunPort,bdeRunMisc,bdeRunPrim,runBlockStreams,bdeRunNone,show t<T+1 by omega,
      hp t ht,hp (t-L) (by omega),delayed,h]
  · simp [bdeRunPort,bdeRunMisc,bdeRunPrim,runBlockStreams,bdeRunNone,show t<T+1 by omega,
      hp t ht,delayed,h]

/-- Misc remains an ordinary clock delay, independent of every lane enable. -/
theorem busDelayEnabled_sem_misc_value (ws : List ℕ) (L : ℕ) (r : Bool) (hL : 0<L)
    (fuel T t : ℕ) (ins : Array BdeStream) (ht : t≤T) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busDelay (busDelayEnabledParams ws L true r)) ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨ty,delayed L 0 x t⟩ := by
  rw [busDelayEnabled_sem ws L true r hL fuel T ins]
  simpa [bdeRunOutputs] using bdeRunMisc_value ws L r ins T t ht ty x hx

end Casper.Blocks
