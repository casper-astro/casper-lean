import CasperLean.Blocks.BusDelayComplete
import CasperLean.Blocks.BusDelayCompleteOptional
import CasperLean.Blocks.BusMuxCompletePacking

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Raw slice position is measured from the ACTUAL input MSB, including wider
input buses. A short input can invalidate later fields without invalidating an
earlier field. Missing input is never silently converted into physical zero. -/
def busDelaySourceField (ws : List ℕ) (q : ℕ) (input : Option TV) : Option TV := do
  let v ← input
  let offset := (ws.take q).sum
  let width := ws.getD q 0
  if offset+width≤v.ty.w then
    some ⟨{w:=width},v.bits / 2^(v.ty.w-offset-width) % 2^width⟩
  else none

def busDelaySourceEnable (q : ℕ) (input : Option TV) : Option TV := do
  let v ← input
  if q+1≤v.ty.w then
    some ⟨{w:=1,bool:=true},v.bits / 2^(v.ty.w-q-1) % 2⟩
  else none

private def bdaLanes (ws : List ℕ) : List BusExpandLane := ws.map fun w => ⟨w,0,false⟩
private theorem bdaLanes_valid (ws : List ℕ) (hw : ∀ w∈ws,0<w) :
    ∀ l∈bdaLanes ws,l.Valid := by
  intro l hl
  obtain ⟨w,hw',rfl⟩ := List.mem_map.mp hl
  exact ⟨hw w hw',by simp⟩

private theorem bda_arithmetic_cycle (lanes : List BusExpandLane) (q : ℕ)
    (hq : q<lanes.length) (input : Option TV) :
    busExpandLaneCycle lanes q input = (do
      let v ← input
      let a := lanes[q]
      if busExpandOffset lanes q+a.width≤v.ty.w then
        some ⟨a.ty,v.bits / 2^(v.ty.w-busExpandOffset lanes q-a.width) % 2^a.width⟩
      else none) := by
  cases input with
  | none => rfl
  | some v =>
    simp only [busExpandLaneCycle,List.getD,List.getElem?_eq_getElem hq,
      Option.getD_some,Option.bind_eq_bind,Option.bind_some]
    by_cases hw : busExpandOffset lanes q+(lanes[q]).width≤v.ty.w
    · have hneg : -(busExpandOffset lanes q:ℤ)≤0 := by omega
      have hlo : 0≤(v.ty.w:ℤ)+ -(busExpandOffset lanes q:ℤ)-(lanes[q]).width := by omega
      have hnat : ((v.ty.w:ℤ)+ -(busExpandOffset lanes q:ℤ)-(lanes[q]).width).toNat =
          v.ty.w-busExpandOffset lanes q-(lanes[q]).width := by omega
      simp only [Prim.evalComb,Prim.sliceTy,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,Option.bind_some]
      rw [if_pos (show -(busExpandOffset lanes q:ℤ)≤0 ∧
        0≤(v.ty.w:ℤ)+ -(busExpandOffset lanes q:ℤ)-(lanes[q]).width ∧
        (¬False ∨ (lanes[q]).width=1) from ⟨hneg,hlo,Or.inl (by simp)⟩)]
      simp only [Option.bind_eq_bind,Option.bind_some,Prim.evalComb,hnat,hw,↓reduceIte]
      rfl
    · have hlo : ¬0≤(v.ty.w:ℤ)+ -(busExpandOffset lanes q:ℤ)-(lanes[q]).width := by omega
      simp only [Prim.evalComb,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,Option.bind_some]
      rw [if_neg (by rintro ⟨_,h,_⟩; exact hlo h)]
      simp [hw]

theorem busDelay_field_cycle (ws : List ℕ) (q : ℕ) (hq : q<ws.length) (input : Option TV) :
    busExpandLaneCycle (bdaLanes ws) q input = busDelaySourceField ws q input := by
  rw [bda_arithmetic_cycle (bdaLanes ws) q (by simpa [bdaLanes] using hq)]
  cases input <;>
    simp [bdaLanes,busExpandOffset,busExpandWidths,BusExpandLane.ty,List.map_map,
      Function.comp_def,List.getD,List.getElem?_eq_getElem hq,busDelaySourceField]

theorem busDelay_enable_cycle (n q : ℕ) (input : Option TV) :
    busExpandEqualBoolCycle n q input = busDelaySourceEnable q input := by
  cases input with
  | none => rfl
  | some v =>
    simp only [busExpandEqualBoolCycle,busDelaySourceEnable,Option.bind_eq_bind,Option.bind_some]
    have hneg : -(q:ℤ)≤0 := by omega
    by_cases hw : q+1≤v.ty.w
    · have hlo : 0≤(v.ty.w:ℤ)+ -(q:ℤ)-1 := by omega
      have hnat : ((v.ty.w:ℤ)+ -(q:ℤ)-1).toNat = v.ty.w-q-1 := by omega
      have hc : (1:ℤ)+(q:ℤ)≤v.ty.w := by omega
      have ho : q<v.ty.w := by omega
      have hnadd : ((v.ty.w:ℤ)+ -(q:ℤ)).toNat = v.ty.w-q := by omega
      simp [Prim.evalComb,Prim.sliceTy,hneg,hlo,hnat,hw,hc,ho,hnadd]
    · have hlo : ¬0≤(v.ty.w:ℤ)+ -(q:ℤ)-1 := by omega
      have hc : ¬(1:ℤ)+(q:ℤ)≤v.ty.w := by omega
      have ho : ¬q<v.ty.w := by omega
      simp [Prim.evalComb,hw,hlo,hc,ho]

/-- Full arbitrary-width/missing input bridge through the actual real splitter. -/
theorem busDelay_split_sample_all (ws : List ℕ) (L : ℕ) (r : Bool)
    (hn : 0<ws.length) (hw : ∀ w∈ws,0<w) (ins : Array BdeStream)
    (T t q : ℕ) (ht : t≤T) (hq : q<ws.length) :
    (bdeRunPort T (bdeRunSplit ws L r ins T) (q+1))[t]?.getD none =
      busDelaySourceField ws q ((ins[0]?.bind (·[t]?)).getD none) := by
  have hs := busExpand_sem (bdaLanes ws) (by simpa [bdaLanes] using hn)
    (bdaLanes_valid ws hw) 64 T #[bdeRunInput ins T 1]
  have hs' := congrArg (fun outs : Array (Array (Option TV)) =>
    (outs[q]?.bind (·[t]?)).getD none) hs
  have he : ((busExpandLaneStreams (bdaLanes ws) #[bdeRunInput ins T 1] T)[q]?.bind
      (·[t]?)).getD none = busDelaySourceField ws q ((ins[0]?.bind (·[t]?)).getD none) := by
    simp [busExpandLaneStreams,bdaLanes,hq,show t<T+1 by omega,bdeRunInput,
      ← busDelay_field_cycle ws q hq]
  rw [he] at hs'
  simpa [bdeRunPort,bdeRunSplit,bdeRunPrim,runBlockStreams,debusPrim,bdeRunNone,
    run_sample_default,hq,bdaLanes,busExpandParams,busExpandWidths,BusExpandLane.ty,
    List.map_map,Function.comp_def,← List.map_eq_flatMap] using hs'

/-- Enable bits also come from the actual MSB, not the declared lane-count LSB. -/
theorem busDelay_en_split_sample_all (ws : List ℕ) (L : ℕ) (r : Bool)
    (hn : 0<ws.length) (ins : Array BdeStream) (T t q : ℕ) (ht : t≤T) (hq : q<ws.length) :
    (bdeRunPort T (bdeRunEnSplit ws L r ins T) (q+1))[t]?.getD none =
      busDelaySourceEnable q ((ins[1]?.bind (·[t]?)).getD none) := by
  have hs := busExpandEqualBool_sem ws.length hn 64 T #[bdeRunInput ins T 2]
  have hs' := congrArg (fun outs : Array (Array (Option TV)) =>
    (outs[q]?.bind (·[t]?)).getD none) hs
  have he : ((busExpandEqualBoolStreams ws.length #[bdeRunInput ins T 2] T)[q]?.bind
      (·[t]?)).getD none = busDelaySourceEnable q ((ins[1]?.bind (·[t]?)).getD none) := by
    simp [busExpandEqualBoolStreams,hq,show t<T+1 by omega,bdeRunInput,busDelay_enable_cycle]
  rw [he] at hs'
  simpa [bdeRunPort,bdeRunEnSplit,bdeRunPrim,runBlockStreams,bdeRunNone,run_sample_default,hq] using hs'

/-- Exact independent ordinary clock delay, retaining optional-value gating. -/
def busDelayClockSample (L : ℕ) (data : ℕ → Option TV) (t : ℕ) : Option TV := do
  let now ← data t
  if L≤t then data (t-L) else pure {now with bits:=0}

def busDelayDataHistory (ws : List ℕ) (ins : Array BdeStream) (q t : ℕ) : Option TV :=
  busDelaySourceField ws q ((ins[0]?.bind (·[t]?)).getD none)
def busDelayControlHistory (ins : Array BdeStream) (q t : ℕ) : Bool :=
  match busDelaySourceEnable q ((ins[1]?.bind (·[t]?)).getD none) with
  | some v => v.bits != 0 | none => false

def busDelayLaneSampleSpec (ws : List ℕ) (L : ℕ) (enabled : Bool)
    (ins : Array BdeStream) (q t : ℕ) : Option TV :=
  let data := busDelayDataHistory ws ins q
  if enabled then servicedOutput L (some ⟨optionalBootTy (data 0),0⟩)
    data (busDelayControlHistory ins q) t else busDelayClockSample L data t

theorem busDelay_enabled_lane_sample_all (ws : List ℕ) (L : ℕ) (r : Bool)
    (hn : 0<ws.length) (hw : ∀ w∈ws,0<w) (ins : Array BdeStream)
    (T t q : ℕ) (ht : t≤T) (hq : q<ws.length) :
    (bdeRunPort T (bdeRunLane ws L r ins T (q+1)) 1)[t]?.getD none =
      busDelayLaneSampleSpec ws L true ins q t := by
  let src := #[bdeRunPort T (bdeRunSplit ws L r ins T) (q+1),
    bdeRunPort T (bdeRunEnSplit ws L r ins T) (q+1)]
  have hd : ∀ s≤T, delayEnInput src 0 s = busDelayDataHistory ws ins q s := by
    intro s hs
    simpa [delayEnInput,src,Array.getD_eq_getD_getElem?,busDelayDataHistory] using
      busDelay_split_sample_all ws L r hn hw ins T s q hs hq
  have he : ∀ s≤T, delayEnEnabled src s = busDelayControlHistory ins q s := by
    intro s hs
    have hx : delayEnInput src 1 s = busDelaySourceEnable q ((ins[1]?.bind (·[s]?)).getD none) := by
      simpa [delayEnInput,src,Array.getD_eq_getD_getElem?] using
        busDelay_en_split_sample_all ws L r hn ins T s q hs hq
    simp only [delayEnEnabled,hx,busDelayControlHistory]
    rfl
  have hstate := delayEnLSem_serviced L src T t ht
  have hsample : ((delayEnLSem L src T)[0]?.bind (·[t]?)).getD none =
      busDelayLaneSampleSpec ws L true ins q t := by
    rw [← delayEnInput_eq_sample,hstate]
    unfold busDelayLaneSampleSpec
    simp only [↓reduceIte,hd 0 (by omega)]
    apply servicedOutput_congr
    · intro s hs
      exact hd s (by omega)
    · intro s hs
      exact he s (by omega)
  simpa [bdeRunPort,bdeRunLane,bdeRunPrim,runBlockStreams,bdeRunNone,
    run_sample_default,src] using hsample

private def bdaSyncLane (ws : List ℕ) (L : ℕ) (r : Bool)
    (ins : Array BdeStream) (T q : ℕ) : BdeOutputs :=
  runBlockStreams ins T (.delay L false)
    [bdeRunPort T (bdeRunSplit ws L r ins T) (q+1)]

theorem busDelay_sync_lane_sample_all (ws : List ℕ) (L : ℕ) (r : Bool)
    (hn : 0<ws.length) (hw : ∀ w∈ws,0<w) (ins : Array BdeStream)
    (T t q : ℕ) (ht : t≤T) (hq : q<ws.length) :
    (bdeRunPort T (bdaSyncLane ws L r ins T q) 1)[t]?.getD none =
      busDelayLaneSampleSpec ws L false ins q t := by
  have hc := busDelay_split_sample_all ws L r hn hw ins T t q ht hq
  have hp := busDelay_split_sample_all ws L r hn hw ins T (t-L) q (by omega) hq
  simp only [bdeRunPort,bdeRunNone,Nat.add_sub_cancel] at hc hp
  simp [bdeRunPort,bdaSyncLane,bdeRunNone,runBlockStreams,show t<T+1 by omega,
    hc,hp,busDelayLaneSampleSpec,busDelayClockSample,busDelayDataHistory]

def busDelayDataSampleSpec (ws : List ℕ) (L : ℕ) (enabled : Bool)
    (ins : Array BdeStream) (t : ℕ) : Option TV :=
  if ws=[] then none else busPackOptional
    ((List.range ws.length).map fun q => busDelayLaneSampleSpec ws L enabled ins q t)

/-- Total independent data contract for ordinary real bus_delay: every actual
input width, missing sample, metadata choice and short-field failure. -/
theorem busDelay_sync_optional_allwidth (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0<ws.length) (hw : ∀ w∈ws,0<w) (fuel T t : ℕ)
    (ins : Array BdeStream) (ht : t≤T) :
    ((Netlist.sem fuel (busDelay (busDelaySyncParams ws L m r)) ins T)[0]?.bind
      (·[t]?)).getD none = busDelayDataSampleSpec ws L false ins t := by
  let srcs := (List.range ws.length).map fun q => bdeRunPort T (bdaSyncLane ws L r ins T q) 1
  have hsrc : (List.range ws.length).map (fun q => (srcs.toArray[q]?.bind (·[t]?)).getD none) =
      (List.range ws.length).map (fun q => busDelayLaneSampleSpec ws L false ins q t) := by
    apply List.map_congr_left
    intro q hq
    have hq' := List.mem_range.mp hq
    simpa [srcs,hq'] using busDelay_sync_lane_sample_all ws L r hn hw ins T t q ht hq'
  have hp := busCreate_optional_sample ws.length hn 64 T t srcs.toArray ht
  rw [hsrc] at hp
  have hc : ((runBlockStreams ins T (bussifyPrim ws.length) srcs)[0]?.bind
      (·[t]?)).getD none = busDelayDataSampleSpec ws L false ins t := by
    unfold bussifyPrim
    rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by decide : 0<1)]
    simpa [busDelayDataSampleSpec,show ws≠[] by intro he; simp [he] at hn] using hp
  rw [busDelaySync_sem]
  cases m <;>
    change ((runBlockStreams ins T (bussifyPrim ws.length) srcs)[0]?.getD
      (Array.replicate (T+1) none))[t]?.getD none = _
  all_goals rw [run_sample_default]; exact hc

/-- Total independent enabled data contract. It includes missing/short controls
as false enables, admitted missing data, and the actual typed initialization of
all stages even when the first source field is absent. -/
theorem busDelay_enabled_optional_allwidth (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hL : 0<L) (hn : 0<ws.length) (hw : ∀ w∈ws,0<w) (fuel T t : ℕ)
    (ins : Array BdeStream) (ht : t≤T) :
    ((Netlist.sem fuel (busDelay (busDelayEnabledParams ws L m r)) ins T)[0]?.bind
      (·[t]?)).getD none = busDelayDataSampleSpec ws L true ins t := by
  let srcs := (List.range ws.length).map fun q =>
    bdeRunPort T (bdeRunLane ws L r ins T (q+1)) 1
  have hsrc : (List.range ws.length).map (fun q => (srcs.toArray[q]?.bind (·[t]?)).getD none) =
      (List.range ws.length).map (fun q => busDelayLaneSampleSpec ws L true ins q t) := by
    apply List.map_congr_left
    intro q hq
    have hq' := List.mem_range.mp hq
    simpa [srcs,hq'] using busDelay_enabled_lane_sample_all ws L r hn hw ins T t q ht hq'
  have hp := busCreate_optional_sample ws.length hn 64 T t srcs.toArray ht
  rw [hsrc] at hp
  have hc : (bdeRunPort T (bdeRunJoin ws L r ins T) 1)[t]?.getD none =
      busDelayDataSampleSpec ws L true ins t := by
    unfold bdeRunPort bdeRunJoin bdeRunNone
    rw [run_sample_default]
    change ((runBlockStreams ins T (bussifyPrim ws.length) srcs)[0]?.bind (·[t]?)).getD none = _
    unfold bussifyPrim
    rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by decide : 0<1)]
    simpa [busDelayDataSampleSpec,show ws≠[] by intro he; simp [he] at hn] using hp
  rw [busDelayEnabled_sem ws L m r hL]
  cases m <;> exact hc

theorem busDelay_complex_sync_optional_allwidth (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0<ws.length) (hw : ∀ w∈ws,0<w) (fuel T t : ℕ)
    (ins : Array BdeStream) (ht : t≤T) :
    ((Netlist.sem fuel (busDelay (busDelayComplexParams ws L m r)) ins T)[0]?.bind
      (·[t]?)).getD none = busDelayDataSampleSpec (busDelayComplexWidths ws) L false ins t := by
  rw [busDelayComplex_eq_real]
  apply busDelay_sync_optional_allwidth _ L m r (by simpa [busDelayComplexWidths] using hn)
    _ fuel T t ins ht
  intro w hm
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  have := hw v hv
  omega

theorem busDelay_complex_enabled_optional_allwidth (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hL : 0<L) (hn : 0<ws.length) (hw : ∀ w∈ws,0<w) (fuel T t : ℕ)
    (ins : Array BdeStream) (ht : t≤T) :
    ((Netlist.sem fuel (busDelay (busDelayEnabledComplexParams ws L m r)) ins T)[0]?.bind
      (·[t]?)).getD none = busDelayDataSampleSpec (busDelayComplexWidths ws) L true ins t := by
  rw [busDelayEnabledComplex_eq_real]
  apply busDelay_enabled_optional_allwidth _ L m r hL (by simpa [busDelayComplexWidths] using hn)
    _ fuel T t ins ht
  intro w hm
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  have := hw v hv
  omega

/-- Wider data/control witnesses distinguish actual MSB selection from the old
exact-sum low-bit corollary; short buses can retain one field and lose the next. -/
theorem busDelay_actual_msb_witness :
    busDelaySourceField [1] 0 (some ⟨{w:=2},2⟩) = some ⟨{w:=1},1⟩ ∧
    busDelaySourceEnable 0 (some ⟨{w:=2},2⟩) = some ⟨{w:=1,bool:=true},1⟩ ∧
    busDelaySourceField [1,1] 0 (some ⟨{w:=1},1⟩) = some ⟨{w:=1},1⟩ ∧
    busDelaySourceField [1,1] 1 (some ⟨{w:=1},1⟩) = none := by decide

theorem busDelaySourceField_fits (ws : List ℕ) (q : ℕ) (input : Option TV) :
    busOptionalFits (busDelaySourceField ws q input) := by
  cases input with
  | none => trivial
  | some v =>
    simp only [busDelaySourceField,Option.bind_eq_bind,Option.bind_some]
    split_ifs
    · exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    · trivial

theorem busDelayClockSample_fits (L : ℕ) (data : ℕ → Option TV) (t : ℕ)
    (hd : ∀ s≤t,busOptionalFits (data s)) : busOptionalFits (busDelayClockSample L data t) := by
  cases hc : data t with
  | none => simp [busDelayClockSample,hc,busOptionalFits]
  | some v =>
    unfold busDelayClockSample
    simp only [hc,Option.bind_eq_bind,Option.bind_some]
    split_ifs
    · apply hd; omega
    · exact Nat.pow_pos (by decide)

theorem busDelayLaneSampleSpec_fits (ws : List ℕ) (L : ℕ) (enabled : Bool)
    (ins : Array BdeStream) (q t : ℕ) : busOptionalFits (busDelayLaneSampleSpec ws L enabled ins q t) := by
  unfold busDelayLaneSampleSpec
  cases enabled
  · apply busDelayClockSample_fits
    intro s _
    exact busDelaySourceField_fits ws q _
  · apply servicedOutput_preserves
    · exact Nat.pow_pos (by decide)
    · intro s _
      exact busDelaySourceField_fits ws q _

theorem busDelayDataSampleSpec_fits (ws : List ℕ) (L : ℕ) (enabled : Bool)
    (ins : Array BdeStream) (t : ℕ) : busOptionalFits (busDelayDataSampleSpec ws L enabled ins t) := by
  unfold busDelayDataSampleSpec
  split_ifs
  · trivial
  · apply busPackOptional_fits
    intro x hx
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
    exact busDelayLaneSampleSpec_fits ws L enabled ins q t

theorem busDelayDataSampleSpec_canonical (ws : List ℕ) (L : ℕ) (enabled : Bool)
    (ins : Array BdeStream) (t : ℕ) :
    match busDelayDataSampleSpec ws L enabled ins t with
    | none => True
    | some v => v.ty.arith=.unsigned ∧ v.ty.bp=0 ∧ v.ty.bool=false := by
  unfold busDelayDataSampleSpec
  split_ifs
  · trivial
  · exact busPackOptional_canonical _

/-- All optional misc values and per-cycle types, independent of data/control
validity, for every ordinary latency including zero and the empty vector. -/
theorem busDelay_sync_misc_optional_allwidth (ws : List ℕ) (L : ℕ) (r : Bool)
    (fuel T t : ℕ) (ins : Array BdeStream) (ht : t≤T) :
    ((Netlist.sem fuel (busDelay (busDelaySyncParams ws L true r)) ins T)[1]?.bind
      (·[t]?)).getD none =
      busDelayClockSample L (fun s => (ins[1]?.bind (·[s]?)).getD none) t := by
  rw [busDelaySync_sem]
  change ((runBlockStreams ins T (.delay L true) [bdeRunInput ins T 2])[0]?.getD
    (Array.replicate (T+1) none))[t]?.getD none = _
  simp [runBlockStreams,bdeRunInput,show t<T+1 by omega,show t-L<T+1 by omega,
    busDelayClockSample]

/-- Empty enabled latency0 remains covered. Misc never waits for enable data. -/
theorem busDelay_enabled_misc_optional_allwidth (ws : List ℕ) (L : ℕ) (r : Bool)
    (hvalid : 0<L ∨ ws=[]) (fuel T t : ℕ) (ins : Array BdeStream) (ht : t≤T) :
    ((Netlist.sem fuel (busDelay (busDelayEnabledParams ws L true r)) ins T)[1]?.bind
      (·[t]?)).getD none =
      busDelayClockSample L (fun s => (ins[2]?.bind (·[s]?)).getD none) t := by
  have hg : busDelay (busDelayEnabledParams ws L true r)=.ok (busDelayEnabledDrawing ws L true r) := by
    rcases hvalid with hL | rfl
    · exact busDelayEnabled_generate ws L true r hL
    · exact busDelay_empty_enabled_generate L true r
  rw [hg]
  change (((busDelayEnabledDrawing ws L true r).run ins T)[1]?.bind (·[t]?)).getD none = _
  rw [busDelayEnabledDrawing_run]
  change (bdeRunPort T (bdeRunMisc ws L r ins T) 1)[t]?.getD none = _
  simp [bdeRunPort,bdeRunMisc,bdeRunPrim,bdeRunNone,runBlockStreams,bdeRunInput,
    show t<T+1 by omega,show t-L<T+1 by omega,busDelayClockSample]

theorem busDelay_complex_sync_misc_optional_allwidth (ws : List ℕ) (L : ℕ) (r : Bool)
    (fuel T t : ℕ) (ins : Array BdeStream) (ht : t≤T) :
    ((Netlist.sem fuel (busDelay (busDelayComplexParams ws L true r)) ins T)[1]?.bind
      (·[t]?)).getD none =
      busDelayClockSample L (fun s => (ins[1]?.bind (·[s]?)).getD none) t := by
  rw [busDelayComplex_eq_real]
  exact busDelay_sync_misc_optional_allwidth _ L r fuel T t ins ht

theorem busDelay_complex_enabled_misc_optional_allwidth (ws : List ℕ) (L : ℕ) (r : Bool)
    (hvalid : 0<L ∨ ws=[]) (fuel T t : ℕ) (ins : Array BdeStream) (ht : t≤T) :
    ((Netlist.sem fuel (busDelay (busDelayEnabledComplexParams ws L true r)) ins T)[1]?.bind
      (·[t]?)).getD none =
      busDelayClockSample L (fun s => (ins[2]?.bind (·[s]?)).getD none) t := by
  rw [busDelayEnabledComplex_eq_real]
  apply busDelay_enabled_misc_optional_allwidth _ L r _ fuel T t ins ht
  rcases hvalid with hL | rfl
  · exact Or.inl hL
  · exact Or.inr rfl

theorem busDelay_sync_output_count (ws : List ℕ) (L : ℕ) (m r : Bool)
    (fuel T : ℕ) (ins : Array BdeStream) :
    (Netlist.sem fuel (busDelay (busDelaySyncParams ws L m r)) ins T).size = if m then 2 else 1 := by
  rw [busDelaySync_sem]
  cases m <;> rfl

theorem busDelay_enabled_output_count (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hL : 0<L) (fuel T : ℕ) (ins : Array BdeStream) :
    (Netlist.sem fuel (busDelay (busDelayEnabledParams ws L m r)) ins T).size = if m then 2 else 1 := by
  rw [busDelayEnabled_sem ws L m r hL]
  cases m <;> rfl

theorem busDelay_enabled_output_count_all (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hvalid : 0<L ∨ ws=[]) (fuel T : ℕ) (ins : Array BdeStream) :
    (Netlist.sem fuel (busDelay (busDelayEnabledParams ws L m r)) ins T).size = if m then 2 else 1 := by
  have hg : busDelay (busDelayEnabledParams ws L m r)=.ok (busDelayEnabledDrawing ws L m r) := by
    rcases hvalid with hL | rfl
    · exact busDelayEnabled_generate ws L m r hL
    · exact busDelay_empty_enabled_generate L m r
  rw [hg]
  change ((busDelayEnabledDrawing ws L m r).run ins T).size = _
  rw [busDelayEnabledDrawing_run]
  cases m <;> rfl

end Casper.Blocks
