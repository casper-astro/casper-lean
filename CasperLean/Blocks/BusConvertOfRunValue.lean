/- Finite-prefix data and stock-flag values through the actual bus_convert runner. -/
import CasperLean.Blocks.BusConvertOfRunProofs
import CasperLean.Blocks.ConvertOfRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.Convert

/-- The actual one-bit stock flag for each lane, including the configured latency. -/
def busConvertOfLaneFlag (lanes : List BusConvertLane) (L : ℕ)
    (x : ℕ → ℕ) (t i : ℕ) : TV :=
  let p := (busConvertOfAt lanes i).convertOfParams L
  convertOfBool (delayed L false (fun s => convertOfFlag p (field (busConvertInputWidths lanes) (x s) i)) t)

/-- Flags are packed in the same MSB-first lane order as the data. -/
def busConvertOfFlags (lanes : List BusConvertLane) (L : ℕ) (x : ℕ → ℕ) (t : ℕ) : TV :=
  let vs := (List.range lanes.length).map (fun i => busConvertOfLaneFlag lanes L x t i)
  ⟨{w := (vs.map (·.ty.w)).sum}, Casper.concat (vs.map fun v => (v.bits,v.ty.w))⟩

private theorem bvo_input_value (ins : Array BusConvertOfStream) (T k t : ℕ) (ht : t ≤ T) :
    (busConvertOfRunInput ins T k)[t]?.getD none = (ins[k]?.bind (·[t]?)).getD none := by
  simp [busConvertOfRunInput,show t < T+1 by omega]

private theorem bvo_inputs_valid (lanes : List BusConvertLane) (hv : ∀ l ∈ lanes, l.Valid) :
    ∀ a ∈ busConvertInputs lanes, a.Valid := by
  intro a ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
  exact (hv l hl).1

private theorem bvo_split_value (lanes : List BusConvertLane) (hn : 0 < lanes.length)
    (hv : ∀ l ∈ lanes, l.Valid) (ins : Array BusConvertOfStream) (T t i : ℕ)
    (hi : i < lanes.length) (ht : t ≤ T) (ty : Ty) (x : ℕ)
    (hw : ty.w = (busConvertInputWidths lanes).sum)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some ⟨ty,x⟩) :
    ((busConvertOfRunSplit lanes ins T)[i]?.bind (·[t]?)).getD none =
      some ⟨(busConvertOfAt lanes i).input.ty,field (busConvertInputWidths lanes) x i⟩ := by
  have hin : (#[busConvertOfRunInput ins T 0][0]?.bind (·[t]?)).getD none = some (⟨ty,x⟩ : TV) := by
    simpa [bvo_input_value ins T 0 t ht] using hx
  simp only [busConvertOfRunSplit,busConvertOfExpand]
  rw [run_lib_sample ins T _ _ 1 lanes.length _ _ i t hi]
  have h := busExpand_sem_value (busConvertInputs lanes) (by simpa [busConvertInputs] using hn)
    (bvo_inputs_valid lanes hv) i 64 T t (by simpa [busConvertInputs] using hi) ht
    _ ⟨ty,x⟩ (by simpa [busConvertInputWidths] using hw) hin
  simpa [busExpandParams,busConvertInputs,busConvertInputWidths,busExpandWidths,
    busConvertOfAt,List.map_map,Function.comp_def,List.getElem?_eq_getElem hi] using h

private theorem bvo_lane_data (lanes : List BusConvertLane) (L : ℕ)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (hsigned : ∀ l ∈ lanes, l.input.signed = true)
    (ins : Array BusConvertOfStream) (T t i : ℕ) (hi : i < lanes.length) (ht : t ≤ T)
    (ty : Ty) (x : ℕ → ℕ) (hw : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((busConvertOfRunConvert lanes L ins T i)[0]?.bind (·[t]?)).getD none =
      some (busConvertLaneValue lanes L x t i) := by
  let l := busConvertOfAt lanes i
  let p := l.convertOfParams L
  let xs := #[(busConvertOfRunSplit lanes ins T)[i]?.getD (busConvertOfRunNone T)]
  let z := fun s => field (busConvertInputWidths lanes) (x s) i
  have hsLane := hsigned lanes[i] (List.getElem_mem hi)
  have hv' : l.Valid := by
    simpa [l,busConvertOfAt,List.getElem?_eq_getElem hi] using hv lanes[i] (List.getElem_mem hi)
  have hs' : l.input.signed = true := by
    simpa [l,busConvertOfAt,List.getElem?_eq_getElem hi] using hsLane
  have hp : ConvertOfInputPrefix p xs T z := by
    intro s hs
    have h := bvo_split_value lanes hn hv ins T s i hi hs ty (x s) hw (hx s hs)
    simpa [xs,z,p,l,BusConvertLane.convertOfParams,convertOfInputTy,BusExpandLane.ty,hs',
      busConvertOfRunNone,run_sample_default] using h
  have hwi : p.bitWidthI ≠ 0 := by simp [p,BusConvertLane.convertOfParams]; exact Nat.ne_of_gt hv'.1.1
  have hwo : p.bitWidthO ≠ 0 := by simp [p,BusConvertLane.convertOfParams]; exact Nat.ne_of_gt hv'.2.1
  have hd := convertOfRunData_value p xs T z hp t ht
  simp only [busConvertOfRunConvert,BusConvertLane.convertOfPrim]
  rw [run_lib_sample ins T _ _ 1 2 _ _ 0 t (by omega)]
  change ((Netlist.sem 64 (convertOfNl p) xs T)[0]?.bind (·[t]?)).getD none = _
  rw [convertOf_sem p hwi hwo]
  simpa [convertOfRunStreams,convertOfRunAt,run_sample_default,p,l,z,
    convertOfOutputTy,convertOfWord,BusConvertLane.convertOfParams,BusConvertLane.outputTy,
    busConvertLaneValue,busConvertLaneWord,busConvertOfAt,busConvertOfDefault,
    List.getElem?_eq_getElem hi,hsLane] using hd

private theorem bvo_lane_value (lanes : List BusConvertLane) (L : ℕ)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (hsigned : ∀ l ∈ lanes, l.input.signed = true)
    (hcount : ∀ l ∈ lanes, convertOfCount (l.convertOfParams L) ≤ l.input.width)
    (ins : Array BusConvertOfStream) (T t i : ℕ) (hi : i < lanes.length) (ht : t ≤ T)
    (ty : Ty) (x : ℕ → ℕ) (hw : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((busConvertOfRunConvert lanes L ins T i)[0]?.bind (·[t]?)).getD none =
      some (busConvertLaneValue lanes L x t i) ∧
    ((busConvertOfRunConvert lanes L ins T i)[1]?.bind (·[t]?)).getD none =
      some (busConvertOfLaneFlag lanes L x t i) := by
  let l := busConvertOfAt lanes i
  let p := l.convertOfParams L
  let xs := #[(busConvertOfRunSplit lanes ins T)[i]?.getD (busConvertOfRunNone T)]
  let z := fun s => field (busConvertInputWidths lanes) (x s) i
  have hsLane := hsigned lanes[i] (List.getElem_mem hi)
  have hv' : l.Valid := by
    simpa [l,busConvertOfAt,List.getElem?_eq_getElem hi] using hv lanes[i] (List.getElem_mem hi)
  have hs' : l.input.signed = true := by
    simpa [l,busConvertOfAt,List.getElem?_eq_getElem hi] using hsigned lanes[i] (List.getElem_mem hi)
  have hc' : convertOfCount p ≤ p.bitWidthI.toNat := by
    simpa [p,BusConvertLane.convertOfParams] using
      (show convertOfCount (l.convertOfParams L) ≤ l.input.width from by
        simpa [l,busConvertOfAt,List.getElem?_eq_getElem hi] using hcount lanes[i] (List.getElem_mem hi))
  have hp : ConvertOfInputPrefix p xs T z := by
    intro s hs
    have h := bvo_split_value lanes hn hv ins T s i hi hs ty (x s) hw (hx s hs)
    simpa [xs,z,p,l,BusConvertLane.convertOfParams,convertOfInputTy,BusExpandLane.ty,hs',
      busConvertOfRunNone,run_sample_default] using h
  have hwi : p.bitWidthI ≠ 0 := by simp [p,BusConvertLane.convertOfParams]; exact Nat.ne_of_gt hv'.1.1
  have hwo : p.bitWidthO ≠ 0 := by simp [p,BusConvertLane.convertOfParams]; exact Nat.ne_of_gt hv'.2.1
  have hd := convertOfRunData_value p xs T z hp t ht
  have hf := convertOfRunFlag_value p xs T z hp hc' t ht
  constructor
  · simp only [busConvertOfRunConvert,BusConvertLane.convertOfPrim]
    rw [run_lib_sample ins T _ _ 1 2 _ _ 0 t (by omega)]
    change ((Netlist.sem 64 (convertOfNl p) xs T)[0]?.bind (·[t]?)).getD none = _
    rw [convertOf_sem p hwi hwo]
    simpa [convertOfRunStreams,convertOfRunAt,run_sample_default,p,l,z,
      convertOfOutputTy,convertOfWord,BusConvertLane.convertOfParams,BusConvertLane.outputTy,
      busConvertLaneValue,busConvertLaneWord,busConvertOfAt,busConvertOfDefault,
      List.getElem?_eq_getElem hi,hsLane] using hd
  · simp only [busConvertOfRunConvert,BusConvertLane.convertOfPrim]
    rw [run_lib_sample ins T _ _ 1 2 _ _ 1 t (by omega)]
    change ((Netlist.sem 64 (convertOfNl p) xs T)[1]?.bind (·[t]?)).getD none = _
    rw [convertOf_sem p hwi hwo]
    simpa [convertOfRunStreams,convertOfRunAt,run_sample_default,busConvertOfLaneFlag,p,l,z,
      BusConvertLane.convertOfParams] using hf

private theorem bvo_pack_value (lanes : List BusConvertLane) (L : ℕ)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (hsigned : ∀ l ∈ lanes, l.input.signed = true)
    (hcount : ∀ l ∈ lanes, convertOfCount (l.convertOfParams L) ≤ l.input.width)
    (ins : Array BusConvertOfStream) (T t : ℕ) (ht : t ≤ T) (ty : Ty) (x : ℕ → ℕ)
    (hw : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (port : ℕ) (hport : port < 2) :
    ((busConvertOfRunPack lanes L ins T port)[0]?.bind (·[t]?)).getD none =
      some (if port = 0 then busConvertOutput lanes L x t else busConvertOfFlags lanes L x t) := by
  let vs := if port = 0 then busConvertLaneValue lanes L x t else busConvertOfLaneFlag lanes L x t
  let xs := ((List.range lanes.length).map fun i =>
    (busConvertOfRunConvert lanes L ins T i)[port]?.getD (busConvertOfRunNone T)).toArray
  have hin : ∀ i < lanes.length, (xs[i]?.bind (·[t]?)).getD none = some (vs i) := by
    intro i hi
    have h := bvo_lane_value lanes L hn hv hsigned hcount ins T t i hi ht ty x hw hx
    have hp : port = 0 ∨ port = 1 := by omega
    rcases hp with rfl | rfl
    · simpa [xs,vs,hi,busConvertOfRunNone,run_sample_default] using h.1
    · simpa [xs,vs,hi,busConvertOfRunNone,run_sample_default] using h.2
  simp only [busConvertOfRunPack,busConvertOfCreate]
  rw [run_lib_sample ins T _ _ lanes.length 1 _ _ 0 t (by omega)]
  have h := busCreate_sem_value lanes.length hn 64 T t xs vs ht hin
  by_cases hp : port = 0 <;>
    simpa [xs,vs,hp,busConvertOutput,busConvertOfFlags,List.map_map,Function.comp_def] using h

private theorem bvo_pack_data (lanes : List BusConvertLane) (L : ℕ)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (hsigned : ∀ l ∈ lanes, l.input.signed = true)
    (ins : Array BusConvertOfStream) (T t : ℕ) (ht : t ≤ T) (ty : Ty) (x : ℕ → ℕ)
    (hw : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((busConvertOfRunPack lanes L ins T 0)[0]?.bind (·[t]?)).getD none =
      some (busConvertOutput lanes L x t) := by
  let xs := ((List.range lanes.length).map fun i =>
    (busConvertOfRunConvert lanes L ins T i)[0]?.getD (busConvertOfRunNone T)).toArray
  have hin : ∀ i < lanes.length, (xs[i]?.bind (·[t]?)).getD none =
      some (busConvertLaneValue lanes L x t i) := by
    intro i hi
    simpa [xs,hi,busConvertOfRunNone,run_sample_default] using
      bvo_lane_data lanes L hn hv hsigned ins T t i hi ht ty x hw hx
  simp only [busConvertOfRunPack,busConvertOfCreate]
  rw [run_lib_sample ins T _ _ lanes.length 1 _ _ 0 t (by omega)]
  have h := busCreate_sem_value lanes.length hn 64 T t xs (busConvertLaneValue lanes L x t) ht hin
  simpa [xs,busConvertOutput,List.map_map,Function.comp_def] using h

/-- The data path needs no restriction on the flag circuit's slice count. -/
theorem busConvertOf_sem_data_value (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (hsigned : ∀ l ∈ lanes, l.input.signed = true)
    (fuel T t : ℕ) (ins : Array BusConvertOfStream) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hw : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busConvert (busConvertOfParams lanes L m)) ins T)[0]?.bind (·[t]?)).getD none =
      some (busConvertOutput lanes L x t) := by
  rw [busConvertOf_sem lanes L m hn fuel ins T]
  cases m <;> simpa [busConvertOfRunStreams,busConvertOfRunNone,run_sample_default] using
    bvo_pack_data lanes L hn hv hsigned ins T t ht ty x hw hx

private theorem bvo_misc_value (L : ℕ) (ins : Array BusConvertOfStream)
    (T t : ℕ) (ty : Ty) (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((busConvertOfRunMisc L ins T)[0]?.bind (·[t]?)).getD none = some ⟨ty,delayed L 0 x t⟩ := by
  have hn := bvo_input_value ins T 1 t ht
  by_cases hle : L ≤ t
  · have ht' : t-L ≤ T := by omega
    have hp := bvo_input_value ins T 1 (t-L) ht'
    simp [busConvertOfRunMisc,runBlockStreams,show t < T+1 by omega,
      hn,hp,hx t ht,hx (t-L) ht',delayed,hle]
  · simp [busConvertOfRunMisc,runBlockStreams,show t < T+1 by omega,
      hn,hx t ht,delayed,hle]

/-- The generated converter's data and flag buses, evaluated by the original
hierarchical runner. The flags are the source's actual mixed-top-bits circuit;
they do not claim ideal overflow detection after rounding. Raw input bits need
not fit their declared bus width. -/
theorem busConvertOf_sem_values (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (hsigned : ∀ l ∈ lanes, l.input.signed = true)
    (hcount : ∀ l ∈ lanes, convertOfCount (l.convertOfParams L) ≤ l.input.width)
    (fuel T t : ℕ) (ins : Array BusConvertOfStream) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hw : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busConvert (busConvertOfParams lanes L m)) ins T)[0]?.bind (·[t]?)).getD none =
      some (busConvertOutput lanes L x t) ∧
    ((Netlist.sem fuel (busConvert (busConvertOfParams lanes L m)) ins T)[1]?.bind (·[t]?)).getD none =
      some (busConvertOfFlags lanes L x t) := by
  rw [busConvertOf_sem lanes L m hn fuel ins T]
  constructor
  · cases m <;> simpa [busConvertOfRunStreams,busConvertOfRunNone,run_sample_default] using
      bvo_pack_value lanes L hn hv hsigned hcount ins T t ht ty x hw hx 0 (by omega)
  · cases m <;> simpa [busConvertOfRunStreams,busConvertOfRunNone,run_sample_default] using
      bvo_pack_value lanes L hn hv hsigned hcount ins T t ht ty x hw hx 1 (by omega)

/-- The separately supplied misc stream follows the actual current-gated delay. -/
theorem busConvertOf_sem_misc_value (lanes : List BusConvertLane) (L : ℕ)
    (hn : 0 < lanes.length) (fuel T t : ℕ) (ins : Array BusConvertOfStream) (ty : Ty)
    (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busConvert (busConvertOfParams lanes L true)) ins T)[2]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L 0 x t⟩ := by
  rw [busConvertOf_sem lanes L true hn fuel ins T]
  simpa [busConvertOfRunStreams,busConvertOfRunNone,run_sample_default] using
    bvo_misc_value L ins T t ty x ht hx

/-- The packed flag bus contains one bit per input lane. -/
def busConvertOfFlagWidths (lanes : List BusConvertLane) : List ℕ :=
  List.replicate lanes.length 1

private theorem bvo_flag_fits (lanes : List BusConvertLane) (L : ℕ) (x : ℕ → ℕ) (t i : ℕ) :
    (busConvertOfLaneFlag lanes L x t i).bits < 2^(busConvertOfLaneFlag lanes L x t i).ty.w := by
  simp [busConvertOfLaneFlag,convertOfBool]
  split_ifs <;> simp

/-- Reading a physical flag field recovers the source predicate for that lane. -/
theorem busConvertOfFlags_field (lanes : List BusConvertLane) (L : ℕ) (x : ℕ → ℕ)
    (t i : ℕ) (hi : i < lanes.length) :
    field (busConvertOfFlagWidths lanes) (busConvertOfFlags lanes L x t).bits i =
      (busConvertOfLaneFlag lanes L x t i).bits := by
  let vs := (List.range lanes.length).map (fun j => busConvertOfLaneFlag lanes L x t j)
  have hf : Casper.Fits (vs.map fun v => (v.bits,v.ty.w)) := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    exact bvo_flag_fits lanes L x t j
  have hw : busConvertOfFlagWidths lanes = (vs.map (fun v => (v.bits,v.ty.w))).map Prod.snd := by
    simp [busConvertOfFlagWidths,vs,busConvertOfLaneFlag,convertOfBool,List.map_map,Function.comp_def]
  change field (busConvertOfFlagWidths lanes) (Casper.concat (vs.map fun v => (v.bits,v.ty.w))) i = _
  rw [hw,Casper.field_concat _ hf i (by simp [vs,hi])]
  simp [vs]

/-- Every output data field gives the delayed encoded requantized result. -/
theorem busConvertOf_sem_data_field (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (hsigned : ∀ l ∈ lanes, l.input.signed = true)
    (fuel T t i : ℕ) (ins : Array BusConvertOfStream) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hi : i < lanes.length) (hw : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (((Netlist.sem fuel (busConvert (busConvertOfParams lanes L m)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => field (busConvertOutputWidths lanes) v.bits i) =
      some (delayed L 0 (fun s => busConvertLaneWord lanes i (x s)) t) := by
  rw [busConvertOf_sem_data_value lanes L m hn hv hsigned fuel T t ins ty x ht hw hx]
  simp [busConvertOutput_field lanes L x t i hi]

/-- Each physical flag bit equals the delayed source stock predicate. -/
theorem busConvertOf_sem_flag_field (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (hsigned : ∀ l ∈ lanes, l.input.signed = true)
    (hcount : ∀ l ∈ lanes, convertOfCount (l.convertOfParams L) ≤ l.input.width)
    (fuel T t i : ℕ) (ins : Array BusConvertOfStream) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hi : i < lanes.length) (hw : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (((Netlist.sem fuel (busConvert (busConvertOfParams lanes L m)) ins T)[1]?.bind (·[t]?)).getD none).map
      (fun v => field (busConvertOfFlagWidths lanes) v.bits i) =
      some (if delayed L false (fun s => convertOfFlag ((busConvertOfAt lanes i).convertOfParams L)
        (field (busConvertInputWidths lanes) (x s) i)) t then 1 else 0) := by
  rw [(busConvertOf_sem_values lanes L m hn hv hsigned hcount fuel T t ins ty x ht hw hx).2]
  simp [busConvertOfFlags_field lanes L x t i hi,busConvertOfLaneFlag,convertOfBool]

/-- At and after latency, decoding any data field gives the lane's signed fitted result. -/
theorem busConvertOf_sem_data_decoded_after (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (hsigned : ∀ l ∈ lanes, l.input.signed = true)
    (fuel T t i : ℕ) (ins : Array BusConvertOfStream) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hi : i < lanes.length) (hfill : L ≤ t)
    (hw : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (((Netlist.sem fuel (busConvert (busConvertOfParams lanes L m)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => ofBits true (lanes[i]'hi).outputWidth (field (busConvertOutputWidths lanes) v.bits i)) =
      some (fit (lanes[i]'hi).overflow true (lanes[i]'hi).outputWidth
        (requant (lanes[i]'hi).quant.mode
          (ofBits (lanes[i]'hi).input.signed (lanes[i]'hi).input.width
            (field (busConvertInputWidths lanes) (x (t-L)) i))
          (lanes[i]'hi).input.bp (lanes[i]'hi).outputBp)) := by
  have hw' : 0 < (lanes[i]'hi).outputWidth := (hv lanes[i] (List.getElem_mem hi)).2.1
  rw [busConvertOf_sem_data_value lanes L m hn hv hsigned fuel T t ins ty x ht hw hx]
  simp only [Option.map_some,busConvertOutput_field lanes L x t i hi,delayed_of_le 0 _ hfill,
    busConvertLaneWord,List.getD_eq_getElem _ _ hi]
  rw [ofBits_toBits_fit_signed _ _ _ hw']

/-- Before the converter latency elapses, all data fields are zero. -/
theorem busConvertOf_sem_data_startup (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (hsigned : ∀ l ∈ lanes, l.input.signed = true)
    (fuel T t : ℕ) (ins : Array BusConvertOfStream) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hstart : t < L) (hw : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busConvert (busConvertOfParams lanes L m)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := (busConvertOutputWidths lanes).sum},0⟩ := by
  rw [busConvertOf_sem_data_value lanes L m hn hv hsigned fuel T t ins ty x ht hw hx,
    busConvertOutput_startup lanes L x t hstart]

/-- Each stock flag is zero before the converter latency has elapsed. -/
theorem busConvertOf_sem_flag_startup (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (hsigned : ∀ l ∈ lanes, l.input.signed = true)
    (hcount : ∀ l ∈ lanes, convertOfCount (l.convertOfParams L) ≤ l.input.width)
    (fuel T t i : ℕ) (ins : Array BusConvertOfStream) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hi : i < lanes.length) (hstart : t < L)
    (hw : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (((Netlist.sem fuel (busConvert (busConvertOfParams lanes L m)) ins T)[1]?.bind (·[t]?)).getD none).map
      (fun v => field (busConvertOfFlagWidths lanes) v.bits i) = some 0 := by
  rw [busConvertOf_sem_flag_field lanes L m hn hv hsigned hcount fuel T t i ins ty x ht hi hw hx]
  simp [delayed_of_lt false _ hstart]

end Casper.Blocks
