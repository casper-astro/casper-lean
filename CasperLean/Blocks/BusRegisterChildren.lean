import CasperLean.Blocks.BusRegister

namespace Casper.Blocks.BusRegister
open Casper.HW Casper.HW.Netlist

/-- Public arithmetic definition of the original MSB-first field. Missing or
too-short words are absent; wider words use their actual declared MSB. -/
def dataSample (ws : List ℕ) (q : ℕ) (input : Option TV) : Option TV := do
  let v ← input
  let w := ws.getD q 0
  let offset := (ws.take q).sum
  if offset+w ≤ v.ty.w then
    some ⟨{w := w},v.bits / 2^(v.ty.w-offset-w) % 2^w⟩
  else none

/-- Controls are Boolean MSB-first single-bit fields. N fixes the number of
exposed ports; source width is read from each actual input word. -/
def controlSample (_N q : ℕ) (input : Option TV) : Option TV := do
  let v ← input
  if q+1 ≤ v.ty.w then
    some ⟨{w := 1, bool := true},v.bits / 2^(v.ty.w-q-1) % 2⟩
  else none

def packValues (values : List TV) : TV :=
  ⟨{w := (values.map (·.ty.w)).sum},
    Casper.concat (values.map fun v => (v.bits,v.ty.w))⟩

/-- Packing is total on lists of optional words. All fields must be present;
their metadata is erased and their raw values are concatenated MSB first. -/
def packSample (inputs : List (Option TV)) : Option TV :=
  (inputs.mapM id).map packValues

def dataStreams (ws : List ℕ) (source : Array (Option TV)) (T : ℕ) :
    Array (Array (Option TV)) :=
  (List.range ws.length).toArray.map fun q =>
    (List.range (T+1)).toArray.map fun t => dataSample ws q (source[t]?.getD none)

def controlStreams (N : ℕ) (source : Array (Option TV)) (T : ℕ) :
    Array (Array (Option TV)) :=
  (List.range N).toArray.map fun q =>
    (List.range (T+1)).toArray.map fun t => controlSample N q (source[t]?.getD none)

def packStreams (sources : List (Array (Option TV))) (T : ℕ) :
    Array (Array (Option TV)) :=
  #[(List.range (T+1)).toArray.map fun t =>
    packSample (sources.map fun source => source[t]?.getD none)]

theorem dataLanes_valid (ws : List ℕ) (hw : ∀ w∈ws, 0<w) :
    ∀ lane∈dataLanes ws, lane.Valid := by
  intro lane hl
  obtain ⟨w,hwmem,rfl⟩ := List.mem_map.mp hl
  exact ⟨hw w hwmem,by simp⟩

theorem data_generate (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w) :
    busExpand (busExpandParams (dataLanes ws))=.ok (busExpandDrawing (dataLanes ws)) :=
  busExpand_generate _ (by simpa [dataLanes] using hn) (dataLanes_valid ws hw)

theorem control_generate (N : ℕ) (hN : 0<N) :
    busExpand ⟨true,N,[1],[0],[2]⟩=.ok (busExpandEqualBoolDrawing N) :=
  busExpandEqualBool_eq N hN

theorem pack_generate (N : ℕ) (hN : 0<N) :
    busCreate N=.ok (bcBase N) := by rw [busCreate_eq,bc_clean N hN]

theorem data_cycle_independent (ws : List ℕ) (q : ℕ) (input : Option TV) :
    busExpandLaneCycle (dataLanes ws) q input=dataSample ws q input := by
  have hg : (dataLanes ws).getD q ⟨0,0,false⟩=⟨ws.getD q 0,0,false⟩ :=
    List.getD_map ws 0 (fun w => (⟨w,0,false⟩ : BusExpandLane))
  have ho : busExpandOffset (dataLanes ws) q=(ws.take q).sum := by
    simp [busExpandOffset,busExpandWidths,dataLanes,List.map_map,Function.comp_def]
  cases input with
  | none => rfl
  | some v =>
    by_cases hw : (ws.take q).sum+ws.getD q 0≤v.ty.w
    · have hz : 0≤(v.ty.w:ℤ)-((ws.take q).sum:ℤ)-(ws.getD q 0:ℤ) := by omega
      have hn : ((v.ty.w:ℤ)-((ws.take q).sum:ℤ)-(ws.getD q 0:ℤ)).toNat=
          v.ty.w-(ws.take q).sum-ws.getD q 0 := by omega
      have hneg : -((ws.take q).sum:ℤ)≤0 := by omega
      have hc : (ws.getD q 0:ℤ)+((ws.take q).sum:ℤ)≤v.ty.w := by omega
      have hn' : ((v.ty.w:ℤ)+ -((ws.take q).sum:ℤ)).toNat=
          v.ty.w-(ws.take q).sum := by omega
      simp only [List.getD_eq_getElem?_getD] at hg hw hz hn hc
      simp [busExpandLaneCycle,hg,ho,dataSample,Prim.evalComb,Prim.sliceTy,hw,hneg,hc,hn',-Nat.cast_list_sum]
    · have hz : ¬0≤(v.ty.w:ℤ)-((ws.take q).sum:ℤ)-(ws.getD q 0:ℤ) := by omega
      have hc : ¬(ws.getD q 0:ℤ)+((ws.take q).sum:ℤ)≤v.ty.w := by omega
      simp only [List.getD_eq_getElem?_getD] at hg hw hz hc
      simp [busExpandLaneCycle,hg,ho,dataSample,Prim.evalComb,hw,hc,-Nat.cast_list_sum]

theorem control_cycle_independent (N q : ℕ) (input : Option TV) :
    busExpandEqualBoolCycle N q input=controlSample N q input := by
  cases input with
  | none => rfl
  | some v =>
    rw [busExpandEqualBoolCycle_some]
    by_cases hw : q+1≤v.ty.w
    · have hq : q<v.ty.w := by omega
      simp [controlSample,hq,Nat.sub_sub,Nat.add_comm]
    · have hq : ¬q<v.ty.w := by omega
      simp [controlSample,hq]

theorem data_sem (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (fuel T : ℕ) (source : Array (Option TV)) :
    Netlist.sem fuel (busExpand (busExpandParams (dataLanes ws))) #[source] T=
      dataStreams ws source T := by
  rw [busExpand_sem _ (by simpa [dataLanes] using hn) (dataLanes_valid ws hw)]
  simp [busExpandLaneStreams,dataLanes,dataStreams,←data_cycle_independent]

theorem control_sem (N : ℕ) (hN : 0<N) (fuel T : ℕ) (source : Array (Option TV)) :
    Netlist.sem fuel (busExpand ⟨true,N,[1],[0],[2]⟩) #[source] T=
      controlStreams N source T := by
  rw [busExpandEqualBool_sem N hN]
  simp [busExpandEqualBoolStreams,controlStreams,control_cycle_independent]

/-- Exact nested runBlockStreams law for the actual generated data child. -/
theorem dataPrim_run (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w)
    (ins : Array (Array (Option TV))) (T : ℕ) (source : Array (Option TV)) :
    runBlockStreams ins T (dataPrim ws) [source]=dataStreams ws source T := by
  change (List.range ws.length).toArray.map (fun q =>
    ((Netlist.sem 64 (busExpand (busExpandParams (dataLanes ws))) #[source] T)[q]?).getD
      (Array.replicate (T+1) none)) = _
  rw [data_sem ws hn hw]
  unfold dataStreams
  apply Array.map_congr_left
  intro q hq
  have hq' : q<ws.length := by simpa using hq
  simp [hq']

theorem controlPrim_run (N : ℕ) (hN : 0<N)
    (ins : Array (Array (Option TV))) (T : ℕ) (source : Array (Option TV)) :
    runBlockStreams ins T (controlPrim N) [source]=controlStreams N source T := by
  change (List.range N).toArray.map (fun q =>
    ((Netlist.sem 64 (busExpand ⟨true,N,[1],[0],[2]⟩) #[source] T)[q]?).getD
      (Array.replicate (T+1) none)) = _
  rw [control_sem N hN]
  unfold controlStreams
  apply Array.map_congr_left
  intro q hq
  have hq' : q<N := by simpa using hq
  simp [hq']

private theorem collect_canonical (xs : List (Option TV)) :
    xs.mapM (fun x => x.map bcUnsigned)=(xs.mapM id).map (List.map bcUnsigned) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => simp [List.mapM_cons]
    | some v =>
      cases h : xs.mapM id <;> simp [List.mapM_cons,ih,h]

private theorem collect_length (xs : List (Option TV)) (vs : List TV)
    (h : xs.mapM id=some vs) : vs.length=xs.length := by
  induction xs generalizing vs with
  | nil => simpa using congrArg (fun x => x.map List.length) h.symm
  | cons x xs ih =>
    cases x with
    | none => simp [List.mapM_cons] at h
    | some v =>
      cases ht : xs.mapM id with
      | none => simp [List.mapM_cons,ht] at h
      | some rest =>
        have he : v::rest=vs := by simpa [List.mapM_cons,ht] using h
        subst vs
        simpa using ih rest ht

private theorem concat_canonical (vs : List TV) (h : 2≤vs.length) :
    (Prim.concat vs.length).evalComb (vs.map bcUnsigned)=some (packValues vs) := by
  simp [Prim.evalComb,Prim.concatOk,bcUnsigned,List.map_map,Function.comp_def,h,packValues]
  simpa [List.foldl_map,bcUnsigned] using
    bc_foldl_concat (vs.map fun v => (v.bits,v.ty.w)) 0

private theorem pack_cycle (N : ℕ) (hN : 2≤N) (xs : List (Option TV))
    (hlen : xs.length=N) :
    ((xs.mapM (fun (x : Option TV) => x.map bcUnsigned)).bind ((Prim.concat N).evalComb))=packSample xs := by
  rw [collect_canonical]
  cases hc : xs.mapM id with
  | none => simp [packSample,hc]
  | some vs =>
    have hv : vs.length=N := (collect_length xs vs hc).trans hlen
    simp only [Option.map_some,Option.bind_some,packSample,hc]
    simpa only [hv] using concat_canonical vs (by omega)

private def inputSamples (ins : Array (Array (Option TV))) (T q : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[q]?.bind (·[t]?)).getD none

private def unsignedSamples (ins : Array (Array (Option TV))) (T q : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => do
    (Prim.reinterpret .unsigned 0).evalComb (← [(inputSamples ins T q)[t]?.getD none].mapM id)

private theorem unsignedSamples_cycle (ins : Array (Array (Option TV))) (T t q : ℕ)
    (ht : t≤T) :
    (unsignedSamples ins T q)[t]?.getD none=
      ((ins[q]?.bind (·[t]?)).getD none).map bcUnsigned := by
  simp only [unsignedSamples,inputSamples]
  cases h : (ins[q]?.bind (·[t]?)).getD none <;>
    simp [show t<T+1 by omega,h,Prim.evalComb,bcUnsigned]

private theorem packing_body (N T : ℕ) (ins : Array (Array (Option TV))) :
    busCreateRunStreams N ins T =
      if N=1 then #[unsignedSamples ins T 0]
      else #[(List.range (T+1)).toArray.map fun t => do
        (Prim.concat N).evalComb (← ((List.range N).map fun q =>
          (unsignedSamples ins T q)[t]?.getD none).mapM id)] := rfl

theorem pack_streams_independent (N : ℕ) (hN : 0<N)
    (sources : List (Array (Option TV))) (hs : sources.length=N) (T : ℕ) :
    busCreateRunStreams N sources.toArray T=packStreams sources T := by
  rw [packing_body]
  by_cases hone : N=1
  · rw [ite_eq_left hone]
    have hs1 : sources.length=1 := hs.trans hone
    obtain ⟨source,rfl⟩ := List.length_eq_one_iff.mp hs1
    unfold packStreams
    apply Array.singleton_inj.mpr
    apply Array.ext_getElem?
    intro t
    by_cases ht : t≤T
    · have hbound : t<T+1 := by omega
      have hval := unsignedSamples_cycle [source].toArray T t 0 ht
      have hsize : (unsignedSamples [source].toArray T 0).size=T+1 := by simp [unsignedSamples]
      rw [Array.getElem?_eq_some_getElem! _ t (by omega)]
      have hget : (unsignedSamples [source].toArray T 0)[t]! =
          (source[t]?.getD none).map bcUnsigned := by
        rw [Array.getElem?_eq_some_getElem! (unsignedSamples [source].toArray T 0) t
          (by omega)] at hval
        simpa using hval
      rw [hget]
      cases hx : source[t]?.getD none <;>
        simp [packSample,packValues,Casper.concat,bcUnsigned,hbound,hx]
    · have hsize : (unsignedSamples [source].toArray T 0).size=T+1 := by simp [unsignedSamples]
      simp [Array.getElem?_eq_none (by omega : (unsignedSamples [source].toArray T 0).size≤t),
        show ¬t<T+1 by omega]
  · simp only [hone,↓reduceIte,packStreams]
    apply Array.singleton_inj.mpr
    apply Array.map_congr_left
    intro t ht
    have hbound : t<T+1 := by simpa using ht
    have ht' : t≤T := by omega
    have hm : ((List.range N).map fun q =>
        (unsignedSamples sources.toArray T q)[t]?.getD none).mapM id=
        (sources.map fun s => s[t]?.getD none).mapM (fun x => x.map bcUnsigned) := by
      have hmap : (List.range N).map (fun q =>
          (sources.toArray[q]?.bind (·[t]?)).getD none)=
          sources.map (fun s => s[t]?.getD none) := by
        rw [←hs]
        apply List.ext_getElem
        · simp
        · intro i hi hj
          simp at hi
          simp [hi]
      have hcycles : (List.range N).map (fun q =>
          (unsignedSamples sources.toArray T q)[t]?.getD none)=
          ((List.range N).map (fun q =>
            (sources.toArray[q]?.bind (·[t]?)).getD none)).map (fun x => x.map bcUnsigned) := by
        simp only [List.map_map,Function.comp_def]
        apply List.map_congr_left
        intro q hq
        exact unsignedSamples_cycle _ T t q ht'
      rw [hcycles,hmap,List.mapM_map]
      rfl
    change (((List.range N).map fun q =>
      (unsignedSamples sources.toArray T q)[t]?.getD none).mapM id).bind _=_
    rw [hm]
    exact pack_cycle N (by omega) _ (by simp [hs])

/-- The generated compressor's optimized child runner agrees with independent
optional concatenation on every sample, including missing lanes. -/
theorem packPrim_run (ws : List ℕ) (hn : 0<ws.length) (r e : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ)
    (sources : List (Array (Option TV))) (hs : sources.length=ws.length) :
    runBlockStreams ins T (prim ws r e .doutCompress) sources=packStreams sources T := by
  dsimp only [runBlockStreams,prim]
  rw [busCreate_sem ws.length hn,pack_streams_independent ws.length hn sources hs T]
  simp [packStreams,List.range_succ]

theorem dataStreams_shape (ws : List ℕ) (source : Array (Option TV)) (T : ℕ) :
    (dataStreams ws source T).size=ws.length ∧
    ∀ s∈dataStreams ws source T, s.size=T+1 := by
  constructor
  · simp [dataStreams]
  · intro s hs
    obtain ⟨q,hq,rfl⟩ := Array.mem_map.mp hs
    simp

theorem controlStreams_shape (N : ℕ) (source : Array (Option TV)) (T : ℕ) :
    (controlStreams N source T).size=N ∧
    ∀ s∈controlStreams N source T, s.size=T+1 := by
  constructor
  · simp [controlStreams]
  · intro s hs
    obtain ⟨q,hq,rfl⟩ := Array.mem_map.mp hs
    simp

theorem packStreams_shape (sources : List (Array (Option TV))) (T : ℕ) :
    (packStreams sources T).size=1 ∧
    ∀ s∈packStreams sources T, s.size=T+1 := by
  simp [packStreams]

theorem dataStreams_cycle (ws : List ℕ) (source : Array (Option TV)) (T q t : ℕ)
    (hq : q<ws.length) (ht : t≤T) :
    ((dataStreams ws source T)[q]?.bind (·[t]?)).getD none=
      dataSample ws q (source[t]?.getD none) := by
  simp [dataStreams,hq,show t<T+1 by omega]

theorem controlStreams_cycle (N : ℕ) (source : Array (Option TV)) (T q t : ℕ)
    (hq : q<N) (ht : t≤T) :
    ((controlStreams N source T)[q]?.bind (·[t]?)).getD none=
      controlSample N q (source[t]?.getD none) := by
  simp [controlStreams,hq,show t<T+1 by omega]

theorem packStreams_cycle (sources : List (Array (Option TV))) (T t : ℕ) (ht : t≤T) :
    ((packStreams sources T)[0]?.bind (·[t]?)).getD none=
      packSample (sources.map fun source => source[t]?.getD none) := by
  simp [packStreams,show t<T+1 by omega]

theorem dataSample_metadata (ws : List ℕ) (q : ℕ) (input : Option TV) (y : TV)
    (hy : dataSample ws q input=some y) :
    y.ty={w := ws.getD q 0} ∧ y.bits<2^(ws.getD q 0) := by
  cases input with
  | none => simp [dataSample] at hy
  | some v =>
    by_cases h : (ws.take q).sum+ws.getD q 0≤v.ty.w
    · simp only [List.getD_eq_getElem?_getD] at h
      have he : (⟨{w:=ws.getD q 0},v.bits / 2^(v.ty.w-(ws.take q).sum-ws.getD q 0) %
          2^(ws.getD q 0)⟩ : TV)=y := by simpa [dataSample,h] using hy
      subst y
      exact ⟨rfl,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    · simp only [List.getD_eq_getElem?_getD] at h
      simp [dataSample,h] at hy

theorem controlSample_metadata (N q : ℕ) (input : Option TV) (y : TV)
    (hy : controlSample N q input=some y) :
    y.ty={w := 1,bool := true} ∧ y.bits<2 := by
  cases input with
  | none => simp [controlSample] at hy
  | some v =>
    change (if q+1≤v.ty.w then
      some (⟨{w:=1,bool:=true},v.bits / 2^(v.ty.w-q-1) % 2⟩ : TV) else none)=some y at hy
    by_cases h : q+1≤v.ty.w
    · rw [ite_eq_left h] at hy
      have he : (⟨{w:=1,bool:=true},v.bits / 2^(v.ty.w-q-1) % 2⟩ : TV)=y :=
        Option.some.inj hy
      subst y
      exact ⟨rfl,Nat.mod_lt _ (by decide)⟩
    · rw [ite_eq_right h] at hy
      contradiction

theorem packSample_present (values : List TV) :
    packSample (values.map some)=some (packValues values) := by
  have h : (values.map some).mapM id=some values := by
    simpa using bc_mapM_some values some id (by intro x hx;rfl)
  simp [packSample,h]

theorem packSample_missing (inputs : List (Option TV)) (h : none∈inputs) :
    packSample inputs=none := by
  have hc : inputs.mapM id=none := by
    induction inputs with
    | nil => simp at h
    | cons x xs ih =>
      cases x with
      | none => simp [List.mapM_cons]
      | some v =>
        have htail : none∈xs := by simpa using h
        simp [List.mapM_cons,ih htail]
  simp [packSample,hc]

theorem packValues_metadata (values : List TV) :
    (packValues values).ty={w := (values.map (·.ty.w)).sum} := rfl

theorem packValues_fields (values : List TV)
    (hfit : ∀ v∈values, v.bits<2^v.ty.w) (q : ℕ) (hq : q<values.length) :
    Casper.field (values.map (·.ty.w)) (packValues values).bits q=(values[q]).bits := by
  have hf : Casper.Fits (values.map fun v => (v.bits,v.ty.w)) := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact hfit v hv
  have hget : ((values.map fun v => (v.bits,v.ty.w))[q]'(by simpa using hq)).1 =
      (values[q]).bits :=
    congrArg Prod.fst (List.getElem_map (fun v : TV => (v.bits,v.ty.w))
      (l:=values) (i:=q) (h:=by simpa using hq))
  have hfield := Casper.field_concat (values.map fun v => (v.bits,v.ty.w)) hf q
    (by simpa using hq)
  rw [hget] at hfield
  simpa only [packValues,List.map_map,Function.comp_def] using hfield

/-- A full-width packed input yields exactly its original field number, with
arbitrary raw bits. Fitted input bits are needed only for exact reassembly. -/
theorem dataSample_full (ws : List ℕ) (q x : ℕ) (hq : q<ws.length) :
    dataSample ws q (some ⟨{w:=ws.sum},x⟩)=
      some ⟨{w:=ws.getD q 0},Casper.field ws x q⟩ := by
  have hsum := congrArg List.sum (List.take_append_drop (q+1) ws)
  rw [List.sum_append,List.sum_take_succ ws q hq] at hsum
  have hg : ws.getD q 0=ws[q] := by simp [List.getElem?_eq_getElem hq]
  have hw : (ws.take q).sum+ws.getD q 0≤ws.sum := by rw [hg];omega
  simp only [List.getD_eq_getElem?_getD] at hw
  simpa [dataSample,hw,Casper.sliceMSB] using
    congrArg (fun k => some (⟨{w:=ws.getD q 0},k⟩ : TV))
      (Casper.sliceMSB_eq_field ws x q)

theorem controlSample_full (N q x : ℕ) (hq : q<N) :
    controlSample N q (some ⟨{w:=N},x⟩)=
      some ⟨{w:=1,bool:=true},Casper.field (List.replicate N 1) x q⟩ := by
  simp [controlSample,Casper.field,hq,Nat.sub_sub]

/-- Each control lane of a constant packed legal Boolean bus is the chosen bit;
the theorem is quantified over every positive lane count and lane position. -/
theorem controlSample_constant (N q b : ℕ) (hq : q<N) (hb : b<2) :
    controlSample N q (some ⟨{w:=N},Casper.concat (List.replicate N (b,1))⟩)=
      some ⟨{w:=1,bool:=true},b⟩ := by
  rw [controlSample_full N q _ hq]
  have hfit : Casper.Fits (List.replicate N (b,1)) := by
    intro p hp
    have he : p=(b,1) := (List.mem_replicate.mp hp).2
    subst p
    simpa using hb
  have hf := Casper.field_concat (List.replicate N (b,1)) hfit q (by simpa using hq)
  have hfield : Casper.field (List.replicate N 1)
      (Casper.concat (List.replicate N (b,1))) q=b := by
    simpa [hq] using hf
  rw [hfield]

/-- Splitting and rejoining all original fields loses no fitted data bits and
keeps original lane order. The general equation also describes oversized raw
model words precisely: only the low declared-width bits remain. -/
theorem packValues_dataFields (ws : List ℕ) (x : ℕ) :
    packValues ((List.range ws.length).map fun q =>
      (⟨{w:=ws.getD q 0},Casper.field ws x q⟩ : TV))=
      ⟨{w:=ws.sum},x % 2^ws.sum⟩ := by
  have hwidth : ((List.range ws.length).map fun q => ws.getD q 0)=ws := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp at hi
      simp [hi]
  have hpairs : ((List.range ws.length).map fun q =>
      (Casper.field ws x q,ws.getD q 0))=Casper.busFields ws x := by
    apply List.ext_getElem
    · simp [Casper.busFields]
    · intro i hi hj
      simp at hi
      simp [Casper.busFields,hi]
  simp only [packValues,List.map_map,Function.comp_def]
  rw [hwidth,hpairs,Casper.concat_busFields]

theorem packValues_dataFields_exact (ws : List ℕ) (x : ℕ) (hx : x<2^ws.sum) :
    packValues ((List.range ws.length).map fun q =>
      (⟨{w:=ws.getD q 0},Casper.field ws x q⟩ : TV))=
      ⟨{w:=ws.sum},x⟩ := by
  rw [packValues_dataFields,Nat.mod_eq_of_lt hx]

end Casper.Blocks.BusRegister
