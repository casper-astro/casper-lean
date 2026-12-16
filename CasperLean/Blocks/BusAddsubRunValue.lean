/- Finite-prefix arithmetic through the actual generated bus_addsub runner. -/
import CasperLean.Blocks.BusAddsubRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem bar_input_value (ins : Array (Array (Option TV))) (T k t : ℕ) (ht : t ≤ T) :
    (busAddsubRunInput ins T k)[t]?.getD none = (ins[k]?.bind (·[t]?)).getD none := by
  simp [busAddsubRunInput,show t < T+1 by omega]

private theorem bar_inputs_valid_a (lanes : List BusAddsubLane) (hv : ∀ l ∈ lanes, l.Valid) :
    ∀ a ∈ busAddsubInputsA lanes, a.Valid := by
  intro a ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
  exact (hv l hl).1
private theorem bar_inputs_valid_b (lanes : List BusAddsubLane) (hv : ∀ l ∈ lanes, l.Valid) :
    ∀ b ∈ busAddsubInputsB lanes, b.Valid := by
  intro b hb
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hb
  exact (hv l hl).2.1

private theorem bar_splitA_value (lanes : List BusAddsubLane) (hn : 0 < lanes.length)
    (hv : ∀ l ∈ lanes, l.Valid) (ins : Array (Array (Option TV))) (T t i : ℕ)
    (hi : i < lanes.length) (ht : t ≤ T) (ty : Ty) (x : ℕ)
    (hw : ty.w = (busAddsubWidthsA lanes).sum)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some ⟨ty,x⟩) :
    ((busAddsubRunSplitA lanes ins T)[i]?.bind (·[t]?)).getD none =
      some (busAddsubFieldA lanes x i) := by
  have hin : (#[busAddsubRunInput ins T 0][0]?.bind (·[t]?)).getD none = some ⟨ty,x⟩ := by
    simpa [bar_input_value ins T 0 t ht] using hx
  simp only [busAddsubRunSplitA,busAddsubSplit,debusPrim,List.length_map]
  rw [run_lib_sample ins T _ _ 1 (busAddsubInputsA lanes).length _ _ i t
    (by simpa [busAddsubInputsA] using hi)]
  have h := busExpand_sem_value (busAddsubInputsA lanes) (by simpa [busAddsubInputsA] using hn)
    (bar_inputs_valid_a lanes hv) i 64 T t (by simpa [busAddsubInputsA] using hi) ht
    _ ⟨ty,x⟩ (by simpa [busAddsubWidthsA] using hw) hin
  simpa [busExpandParams,busAddsubInputsA,busAddsubWidthsA,busExpandWidths,BusExpandLane.ty,
    busAddsubFieldA,busAddsubAt,List.map_map,Function.comp_def,List.getElem?_eq_getElem hi] using h

private theorem bar_splitB_value (lanes : List BusAddsubLane) (hn : 0 < lanes.length)
    (hv : ∀ l ∈ lanes, l.Valid) (ins : Array (Array (Option TV))) (T t i : ℕ)
    (hi : i < lanes.length) (ht : t ≤ T) (ty : Ty) (x : ℕ)
    (hw : ty.w = (busAddsubWidthsB lanes).sum)
    (hx : (ins[1]?.bind (·[t]?)).getD none = some ⟨ty,x⟩) :
    ((busAddsubRunSplitB lanes ins T)[i]?.bind (·[t]?)).getD none =
      some (busAddsubFieldB lanes x i) := by
  have hin : (#[busAddsubRunInput ins T 1][0]?.bind (·[t]?)).getD none = some ⟨ty,x⟩ := by
    simpa [bar_input_value ins T 1 t ht] using hx
  simp only [busAddsubRunSplitB,busAddsubSplit,debusPrim,List.length_map]
  rw [run_lib_sample ins T _ _ 1 (busAddsubInputsB lanes).length _ _ i t
    (by simpa [busAddsubInputsB] using hi)]
  have h := busExpand_sem_value (busAddsubInputsB lanes) (by simpa [busAddsubInputsB] using hn)
    (bar_inputs_valid_b lanes hv) i 64 T t (by simpa [busAddsubInputsB] using hi) ht
    _ ⟨ty,x⟩ (by simpa [busAddsubWidthsB] using hw) hin
  simpa [busExpandParams,busAddsubInputsB,busAddsubWidthsB,busExpandWidths,BusExpandLane.ty,
    busAddsubFieldB,busAddsubAt,List.map_map,Function.comp_def,List.getElem?_eq_getElem hi] using h
private theorem bar_lane_value (lanes : List BusAddsubLane) (L : ℕ)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (ins : Array (Array (Option TV))) (T t i : ℕ) (hi : i < lanes.length) (ht : t ≤ T)
    (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busAddsubWidthsA lanes).sum) (hwB : tyB.w = (busAddsubWidthsB lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((busAddsubRunLane lanes L ins T i)[0]?.bind (·[t]?)).getD none =
      some (busAddsubLaneValue lanes L x y t i) := by
  let p := (lanes[i]'hi).primitive L
  let ty : Ty := {w := (lanes[i]'hi).outputWidth, arith := (lanes[i]'hi).arith, bp := (lanes[i]'hi).outputBp}
  let a := (busAddsubRunSplitA lanes ins T)[i]?.getD (busAddsubRunNone T)
  let b := (busAddsubRunSplitB lanes ins T)[i]?.getD (busAddsubRunNone T)
  have ha (s : ℕ) (hs : s ≤ T) : a[s]?.getD none = some (busAddsubFieldA lanes (x s) i) := by
    dsimp [a,busAddsubRunNone]
    rw [run_sample_default]
    exact bar_splitA_value lanes hn hv ins T s i hi hs tyA (x s) hwA (hx s hs)
  have hb (s : ℕ) (hs : s ≤ T) : b[s]?.getD none = some (busAddsubFieldB lanes (y s) i) := by
    dsimp [b,busAddsubRunNone]
    rw [run_sample_default]
    exact bar_splitB_value lanes hn hv ins T s i hi hs tyB (y s) hwB (hy s hs)
  have hc (s : ℕ) (_hs : s ≤ T) :
      p.evalComb [busAddsubFieldA lanes (x s) i,busAddsubFieldB lanes (y s) i] =
        some ⟨ty,busAddsubLaneWord lanes i (x s) (y s)⟩ := by
    simp [p,ty,BusAddsubLane.primitive,Prim.evalComb_addSub,addSubValue,
      busAddsubLaneWord,busAddsubAt,List.getElem?_eq_getElem hi]
  have h := run_binary_delayed ins T p a b rfl rfl (by intro n h; simp [p,BusAddsubLane.primitive] at h)
    (fun s => busAddsubFieldA lanes (x s) i)
    (fun s => busAddsubFieldB lanes (y s) i)
    ty
    (fun s => busAddsubLaneWord lanes i (x s) (y s)) ha hb hc t ht
  simpa [busAddsubRunLane,p,a,b,ty,busAddsubAt,List.getElem?_eq_getElem hi,
    BusAddsubLane.primitive,Prim.latency,busAddsubLaneValue] using h

private theorem bar_join_value (lanes : List BusAddsubLane) (L : ℕ)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busAddsubWidthsA lanes).sum) (hwB : tyB.w = (busAddsubWidthsB lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((busAddsubRunJoin lanes L ins T)[0]?.bind (·[t]?)).getD none =
      some (busAddsubOutput lanes L x y t) := by
  let xs := ((List.range lanes.length).map fun i =>
    (busAddsubRunLane lanes L ins T i)[0]?.getD (busAddsubRunNone T)).toArray
  have hin : ∀ i < lanes.length, (xs[i]?.bind (·[t]?)).getD none =
      some (busAddsubLaneValue lanes L x y t i) := by
    intro i hi
    simpa [xs,hi,busAddsubRunNone,run_sample_default] using
      bar_lane_value lanes L hn hv ins T t i hi ht tyA tyB x y hwA hwB hx hy
  simp only [busAddsubRunJoin,bussifyPrim]
  rw [run_lib_sample ins T _ _ lanes.length 1 _ _ 0 t (by omega)]
  have h := busCreate_sem_value lanes.length hn 64 T t xs (busAddsubLaneValue lanes L x y t) ht hin
  simpa [xs,busAddsubOutput,List.map_map,Function.comp_def] using h

private theorem bar_misc_value (L : ℕ) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ty : Ty) (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((busAddsubRunMisc L ins T)[0]?.bind (·[t]?)).getD none = some ⟨ty,delayed L 0 x t⟩ := by
  have hn := bar_input_value ins T 2 t ht
  by_cases hle : L ≤ t
  · have ht' : t-L ≤ T := by omega
    have hp := bar_input_value ins T 2 (t-L) ht'
    simp [busAddsubRunMisc,runBlockStreams,show t < T+1 by omega,
      hn,hp,hx t ht,hx (t-L) ht',delayed,hle]
  · simp [busAddsubRunMisc,runBlockStreams,show t < T+1 by omega,
      hn,hx t ht,delayed,hle]

/-- Finite-prefix value of the generated bus_addsub's actual runner. -/
theorem busAddsub_sem_value (lanes : List BusAddsubLane) (L : ℕ)
    (m : Bool) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (ht : t ≤ T) (hwA : tyA.w = (busAddsubWidthsA lanes).sum)
    (hwB : tyB.w = (busAddsubWidthsB lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((Netlist.sem fuel (busAddsub (busAddsubParams lanes L m)) ins T)[0]?.bind (·[t]?)).getD none =
      some (busAddsubOutput lanes L x y t) := by
  rw [busAddsub_sem lanes L m hn hv fuel ins T]
  cases m <;> simpa [busAddsubRunStreams,busAddsubRunNone,run_sample_default] using
    bar_join_value lanes L hn hv ins T t ht tyA tyB x y hwA hwB hx hy

/-- The physical miscellaneous stream uses its own zero-initialized delay. -/
theorem busAddsub_sem_misc_value (lanes : List BusAddsubLane) (L : ℕ)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busAddsub (busAddsubParams lanes L true)) ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L 0 x t⟩ := by
  rw [busAddsub_sem lanes L true hn hv fuel ins T]
  simpa [busAddsubRunStreams,busAddsubRunNone,run_sample_default] using
    bar_misc_value L ins T t ty x ht hx

/-- Every output field of the actual runner is its delayed encoded lane result. -/
theorem busAddsub_sem_field (lanes : List BusAddsubLane) (L : ℕ)
    (m : Bool) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t i : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (ht : t ≤ T) (hi : i < lanes.length) (hwA : tyA.w = (busAddsubWidthsA lanes).sum)
    (hwB : tyB.w = (busAddsubWidthsB lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    (((Netlist.sem fuel (busAddsub (busAddsubParams lanes L m)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => Casper.field (busAddsubOutputWidths lanes) v.bits i) =
      some (delayed L 0 (fun s => busAddsubLaneWord lanes i (x s) (y s)) t) := by
  rw [busAddsub_sem_value lanes L m hn hv fuel T t ins tyA tyB x y ht hwA hwB hx hy]
  simp only [Option.map_some,busAddsubOutput_field lanes L x y t i hi]

/-- Before the configured latency, every packed output bit is zero. -/
theorem busAddsub_sem_startup (lanes : List BusAddsubLane) (L : ℕ)
    (m : Bool) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (ht : t ≤ T) (hstart : t < L) (hwA : tyA.w = (busAddsubWidthsA lanes).sum)
    (hwB : tyB.w = (busAddsubWidthsB lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((Netlist.sem fuel (busAddsub (busAddsubParams lanes L m)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := (busAddsubOutputWidths lanes).sum},0⟩ := by
  rw [busAddsub_sem_value lanes L m hn hv fuel T t ins tyA tyB x y ht hwA hwB hx hy,
    busAddsubOutput_startup lanes L x y t hstart]

/-- Signed or unsigned decoded lane value after pipeline fill, with exact
alignment, requantization and configured overflow. -/
theorem busAddsub_sem_decoded_after (lanes : List BusAddsubLane) (L : ℕ)
    (m : Bool) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t i : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (ht : t ≤ T) (hi : i < lanes.length) (hfill : L ≤ t)
    (hwA : tyA.w = (busAddsubWidthsA lanes).sum) (hwB : tyB.w = (busAddsubWidthsB lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    (((Netlist.sem fuel (busAddsub (busAddsubParams lanes L m)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => ofBits (lanes[i]'hi).outputSigned (lanes[i]'hi).outputWidth
        (field (busAddsubOutputWidths lanes) v.bits i)) =
      some (fit (lanes[i]'hi).overflow (lanes[i]'hi).outputSigned (lanes[i]'hi).outputWidth
        (requant (lanes[i]'hi).quant.mode
          (addSubExact (lanes[i]'hi).subtract (busAddsubFieldA lanes (x (t-L)) i)
            (busAddsubFieldB lanes (y (t-L)) i))
          (max (busAddsubFieldA lanes (x (t-L)) i).ty.bp
               (busAddsubFieldB lanes (y (t-L)) i).ty.bp) (lanes[i]'hi).outputBp)) := by
  rw [busAddsub_sem_value lanes L m hn hv fuel T t ins tyA tyB x y ht hwA hwB hx hy]
  simp only [Option.map_some]
  rw [busAddsubOutput_field_decoded_after lanes L x y t i hi hfill
    (hv lanes[i] (List.getElem_mem hi)).2.2.1]

/-- The actual public output port agrees with the finite-prefix runner value. -/
theorem busAddsub_out_value (lanes : List BusAddsubLane) (L : ℕ)
    (m : Bool) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busAddsubWidthsA lanes).sum) (hwB : tyB.w = (busAddsubWidthsB lanes).sum)
    (hx : ∀ s ≤ t, inp 1 s = some ⟨tyA,x s⟩) (hy : ∀ s ≤ t, inp 2 s = some ⟨tyB,y s⟩)
    (nl : Netlist BA) (hg : busAddsub (busAddsubParams lanes L m) = .ok nl) :
    nl.out inp fuel 1 t = some (busAddsubOutput lanes L x y t) := by
  rw [busAddsub_generate lanes L m hn hv] at hg
  cases Except.ok.inj hg
  rw [busAddsubDrawing_out]
  have ha : ∀ s ≤ t, ((busAddsubOutInputs m inp t)[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩ := by
    intro s hs
    cases m <;> simpa [busAddsubOutInputs,show s < t+1 by omega] using hx s hs
  have hb : ∀ s ≤ t, ((busAddsubOutInputs m inp t)[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩ := by
    intro s hs
    cases m <;> simpa [busAddsubOutInputs,show s < t+1 by omega] using hy s hs
  have h := bar_join_value lanes L hn hv (busAddsubOutInputs m inp t) t t (Nat.le_refl t)
    tyA tyB x y hwA hwB ha hb
  cases m <;> simpa [busAddsubRunStreams,busAddsubRunNone,run_sample_default] using h


end Casper.Blocks
