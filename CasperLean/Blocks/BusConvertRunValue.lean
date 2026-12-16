/- Finite-prefix values through the actual no-flag bus_convert runner. -/
import CasperLean.Blocks.BusConvertRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem bvr_input_value (ins : Array BusConvertRunStream) (T k t : ℕ) (ht : t ≤ T) :
    (busConvertRunInput ins T k)[t]?.getD none = (ins[k]?.bind (·[t]?)).getD none := by
  simp [busConvertRunInput,show t < T+1 by omega]

private theorem bvr_inputs_valid (lanes : List BusConvertLane) (hv : ∀ l ∈ lanes, l.Valid) :
    ∀ a ∈ busConvertInputs lanes, a.Valid := by
  intro a ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
  exact (hv l hl).1

private theorem bvr_split_value (lanes : List BusConvertLane) (hn : 0 < lanes.length)
    (hv : ∀ l ∈ lanes, l.Valid) (ins : Array BusConvertRunStream) (T t i : ℕ)
    (hi : i < lanes.length) (ht : t ≤ T) (ty : Ty) (x : ℕ)
    (hw : ty.w = (busConvertInputWidths lanes).sum)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some ⟨ty,x⟩) :
    (busConvertRunPart lanes ins T i)[t]?.getD none =
      some ⟨(lanes[i]'hi).input.ty,field (busConvertInputWidths lanes) x i⟩ := by
  have hin : (#[busConvertRunInput ins T 0][0]?.bind (·[t]?)).getD none = some (⟨ty,x⟩ : TV) := by
    simpa [bvr_input_value ins T 0 t ht] using hx
  simp only [busConvertRunPart,busConvertRunNone,run_sample_default,busConvertRunSplit,bvrsExpand]
  rw [run_lib_sample ins T _ _ 1 lanes.length _ _ i t hi]
  have h := busExpand_sem_value (busConvertInputs lanes) (by simpa [busConvertInputs] using hn)
    (bvr_inputs_valid lanes hv) i 64 T t (by simpa [busConvertInputs] using hi) ht
    _ ⟨ty,x⟩ (by simpa [busConvertInputWidths] using hw) hin
  simpa [busExpandParams,busConvertInputs,busConvertInputWidths,busExpandWidths,
    List.map_map,Function.comp_def,List.getElem?_eq_getElem hi] using h

private theorem bvr_lane_value (lanes : List BusConvertLane) (L : ℕ)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (ins : Array BusConvertRunStream) (T t i : ℕ) (hi : i < lanes.length) (ht : t ≤ T)
    (ty : Ty) (x : ℕ → ℕ) (hw : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (busConvertRunLane lanes L ins T i)[t]?.getD none = some (busConvertLaneValue lanes L x t i) := by
  let p := bvrsConvert (lanes[i]'hi) L
  let a := busConvertRunPart lanes ins T i
  let z := fun s => field (busConvertInputWidths lanes) (x s) i
  have ha (s : ℕ) (hs : s ≤ T) : a[s]?.getD none = some ⟨(lanes[i]'hi).input.ty,z s⟩ := by
    exact bvr_split_value lanes hn hv ins T s i hi hs ty (x s) hw (hx s hs)
  have hc (s : ℕ) (_hs : s ≤ T) : p.evalComb [⟨(lanes[i]'hi).input.ty,z s⟩] =
      some ⟨(lanes[i]'hi).outputTy,busConvertLaneWord lanes i (x s)⟩ := by
    cases hs : (lanes[i]'hi).input.signed <;>
      simp [p,bvrsConvert,z,Prim.evalComb,TV.val,BusExpandLane.ty,BusConvertLane.outputTy,
        busConvertLaneWord,List.getElem?_eq_getElem hi,hs]
  have h := run_unary_delayed ins T p a rfl rfl (by intro n h; simp [p,bvrsConvert] at h)
    (fun s => ⟨(lanes[i]'hi).input.ty,z s⟩) (lanes[i]'hi).outputTy
    (fun s => busConvertLaneWord lanes i (x s)) ha hc t ht
  simpa [busConvertRunLane,busConvertRunConvert,busConvertRunNone,run_sample_default,
    bvrsAt,p,a,Prim.latency,bvrsConvert,busConvertLaneValue,List.getElem?_eq_getElem hi] using h

private theorem bvr_join_value (lanes : List BusConvertLane) (L : ℕ)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (ins : Array BusConvertRunStream) (T t : ℕ) (ht : t ≤ T) (ty : Ty) (x : ℕ → ℕ)
    (hw : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (busConvertRunPacked lanes L ins T)[t]?.getD none = some (busConvertOutput lanes L x t) := by
  let xs := ((List.range lanes.length).map (busConvertRunLane lanes L ins T)).toArray
  have hin : ∀ i < lanes.length, (xs[i]?.bind (·[t]?)).getD none =
      some (busConvertLaneValue lanes L x t i) := by
    intro i hi
    simpa [xs,hi] using bvr_lane_value lanes L hn hv ins T t i hi ht ty x hw hx
  simp only [busConvertRunPacked,busConvertRunNone,run_sample_default,busConvertRunJoin,bvrsCreate]
  rw [run_lib_sample ins T _ _ lanes.length 1 _ _ 0 t (by omega)]
  have h := busCreate_sem_value lanes.length hn 64 T t xs (busConvertLaneValue lanes L x t) ht hin
  simpa [xs,busConvertOutput,List.map_map,Function.comp_def] using h

private theorem bvr_misc_value (L : ℕ) (ins : Array BusConvertRunStream)
    (T t : ℕ) (ty : Ty) (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (busConvertRunMiscStream L ins T)[t]?.getD none = some ⟨ty,delayed L 0 x t⟩ := by
  have hn := bvr_input_value ins T 1 t ht
  by_cases hle : L ≤ t
  · have ht' : t-L ≤ T := by omega
    have hp := bvr_input_value ins T 1 (t-L) ht'
    simp [busConvertRunMiscStream,busConvertRunMisc,runBlockStreams,show t < T+1 by omega,
      hn,hp,hx t ht,hx (t-L) ht',delayed,hle]
  · simp [busConvertRunMiscStream,busConvertRunMisc,runBlockStreams,show t < T+1 by omega,
      hn,hx t ht,delayed,hle]

/-- Exact data from the generated runner with mixed signed/unsigned legal input
lanes and an arbitrary raw input word. Output fields are signed, as drawn. -/
theorem busConvert_sem_value (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t : ℕ) (ins : Array BusConvertRunStream) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hw : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busConvert (busConvertParams lanes L m)) ins T)[0]?.bind (·[t]?)).getD none =
      some (busConvertOutput lanes L x t) := by
  rw [busConvert_sem lanes L m hn fuel ins T]
  cases m <;> simpa [busConvertRunStreams] using bvr_join_value lanes L hn hv ins T t ht ty x hw hx

/-- The independent miscellaneous path has the same configured delay. -/
theorem busConvert_sem_misc_value (lanes : List BusConvertLane) (L : ℕ)
    (hn : 0 < lanes.length) (fuel T t : ℕ) (ins : Array BusConvertRunStream) (ty : Ty)
    (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busConvert (busConvertParams lanes L true)) ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L 0 x t⟩ := by
  rw [busConvert_sem lanes L true hn fuel ins T]
  simpa [busConvertRunStreams] using bvr_misc_value L ins T t ty x ht hx

/-- Every physical data field is the delayed encoded result of its own converter. -/
theorem busConvert_sem_field (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t i : ℕ) (ins : Array BusConvertRunStream) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hi : i < lanes.length) (hw : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (((Netlist.sem fuel (busConvert (busConvertParams lanes L m)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => field (busConvertOutputWidths lanes) v.bits i) =
      some (delayed L 0 (fun s => busConvertLaneWord lanes i (x s)) t) := by
  rw [busConvert_sem_value lanes L m hn hv fuel T t ins ty x ht hw hx]
  simp [busConvertOutput_field lanes L x t i hi]

/-- At and after latency, decoding each signed output gives the lane's fitted result. -/
theorem busConvert_sem_decoded_after (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t i : ℕ) (ins : Array BusConvertRunStream) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hi : i < lanes.length) (hfill : L ≤ t)
    (hw : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (((Netlist.sem fuel (busConvert (busConvertParams lanes L m)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => ofBits true (lanes[i]'hi).outputWidth (field (busConvertOutputWidths lanes) v.bits i)) =
      some (fit (lanes[i]'hi).overflow true (lanes[i]'hi).outputWidth
        (requant (lanes[i]'hi).quant.mode
          (ofBits (lanes[i]'hi).input.signed (lanes[i]'hi).input.width
            (field (busConvertInputWidths lanes) (x (t-L)) i))
          (lanes[i]'hi).input.bp (lanes[i]'hi).outputBp)) := by
  have hw' : 0 < (lanes[i]'hi).outputWidth := (hv lanes[i] (List.getElem_mem hi)).2.1
  rw [busConvert_sem_value lanes L m hn hv fuel T t ins ty x ht hw hx]
  simp only [Option.map_some,busConvertOutput_field lanes L x t i hi,delayed_of_le 0 _ hfill,
    busConvertLaneWord,List.getD_eq_getElem _ _ hi]
  rw [ofBits_toBits_fit_signed _ _ _ hw']

/-- The packed output has zero bits before the converter latency elapses. -/
theorem busConvert_sem_startup (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t : ℕ) (ins : Array BusConvertRunStream) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hstart : t < L) (hw : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busConvert (busConvertParams lanes L m)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := (busConvertOutputWidths lanes).sum},0⟩ := by
  rw [busConvert_sem_value lanes L m hn hv fuel T t ins ty x ht hw hx,
    busConvertOutput_startup lanes L x t hstart]

/-- Arrays supplied by the original drawing's physical output interface. -/
def busConvertOutInputs (m : Bool) (inp : ℕ → ℕ → Option TV) (T : ℕ) : Array BusConvertRunStream :=
  if m then #[(List.range (T+1)).toArray.map (inp 1),(List.range (T+1)).toArray.map (inp 2)]
  else #[(List.range (T+1)).toArray.map (inp 1)]

/-- Exact physical `out` call, preserving optional and changing-typed samples. -/
theorem busConvertDrawing_out (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (inp : ℕ → ℕ → Option TV) (fuel n t : ℕ) :
    (busConvertDrawing lanes L m).out inp fuel n t =
      ((busConvertRunStreams lanes L m (busConvertOutInputs m inp t) t)[n-1]?.bind (·[t]?)).getD none := by
  rw [busConvertDrawing_eq_runDrawing]
  have h : (busConvertRunDrawing lanes L m).out inp fuel n t =
      (((busConvertRunDrawing lanes L m).run (busConvertOutInputs m inp t) t)[n-1]?.bind (·[t]?)).getD none := by
    cases m <;> simp [Netlist.out,busConvertRunDrawing,bvrsExpand,bvrsCreate,bvrsConvert,
      busConvertOutInputs,show List.range 1 = [0] from rfl,show List.range 2 = [0,1] from rfl]
  rw [h,busConvertRunDrawing_run]

/-- The public data port returns the packed result on a finite present prefix. -/
theorem busConvert_out_value (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hw : ty.w = (busConvertInputWidths lanes).sum) (hx : ∀ s ≤ t, inp 1 s = some ⟨ty,x s⟩)
    (nl : Netlist BV) (hg : busConvert (busConvertParams lanes L m) = .ok nl) :
    nl.out inp fuel 1 t = some (busConvertOutput lanes L x t) := by
  rw [busConvert_generate lanes L m hn] at hg
  cases Except.ok.inj hg
  rw [busConvertDrawing_out]
  have ha : ∀ s ≤ t, ((busConvertOutInputs m inp t)[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩ := by
    intro s hs
    cases m <;> simpa [busConvertOutInputs,show s < t+1 by omega] using hx s hs
  have h := bvr_join_value lanes L hn hv (busConvertOutInputs m inp t) t t (Nat.le_refl t) ty x hw ha
  cases m <;> simpa [busConvertRunStreams] using h

end Casper.Blocks
