/- Physical finite-prefix correctness of the actual real bus_mult runner. -/
import CasperLean.Blocks.BusMultRunProofs
import CasperLean.Blocks.BusMultRunValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Fixed-width physical input types and present samples through a finite
horizon. Raw aggregate words are unrestricted; the source splitters mask
each field to its declared width. -/
structure BusMultInputPrefix (lanes : List BusMultLane) (ins : Array BusMultStream)
    (T : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ) : Prop where
  widthA : tyA.w = (busMultWidthsA lanes).sum
  widthB : tyB.w = (busMultWidthsB lanes).sum
  inputA : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩
  inputB : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩

/-- Actual generated real bus_mult output: the original lane results are
packed in source order after the configured multiplier latency. -/
theorem busMult_sem_value (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t : ℕ) (ins : Array BusMultStream) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (h : BusMultInputPrefix lanes ins T tyA tyB x y) (ht : t ≤ T) :
    ((Netlist.sem fuel (busMult (busMultParams lanes L m I)) ins T)[0]?.bind (·[t]?)).getD none =
      some (busMultOutput lanes L x y t) := by
  rw [busMult_sem lanes L m I hn hv fuel ins T]
  cases m <;> simpa [busMultRunStreams,busMultRunNone,run_sample_default] using
    busMultRunJoin_value lanes L I hn hv ins T t ht tyA tyB x y h.widthA h.widthB h.inputA h.inputB

/-- Each field of the real generated output is its own delayed encoded
product, with the lane's configured quantization and overflow. -/
theorem busMult_sem_field (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t i : ℕ) (ins : Array BusMultStream) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (h : BusMultInputPrefix lanes ins T tyA tyB x y) (ht : t ≤ T) (hi : i < lanes.length) :
    (((Netlist.sem fuel (busMult (busMultParams lanes L m I)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => field (busMultOutputWidths lanes) v.bits i) =
      some (delayed L 0 (fun s => busMultLaneWord lanes i (x s) (y s)) t) := by
  rw [busMult_sem_value lanes L m I hn hv fuel T t ins tyA tyB x y h ht]
  simp [busMultOutput_field lanes L x y t i hi]

/-- After fill, a field decodes to the independently signed or unsigned
source product, requantized and fitted under its lane's overflow policy. -/
theorem busMult_sem_decoded_after (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t i : ℕ) (ins : Array BusMultStream) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (h : BusMultInputPrefix lanes ins T tyA tyB x y) (ht : t ≤ T)
    (hi : i < lanes.length) (hfill : L ≤ t) :
    (((Netlist.sem fuel (busMult (busMultParams lanes L m I)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => ofBits (lanes[i]'hi).outputSigned (lanes[i]'hi).outputWidth
        (field (busMultOutputWidths lanes) v.bits i)) =
      some (fit (lanes[i]'hi).overflow (lanes[i]'hi).outputSigned (lanes[i]'hi).outputWidth
        (requant (lanes[i]'hi).quant.mode
          ((busMultFieldA lanes (x (t-L)) i).val * (busMultFieldB lanes (y (t-L)) i).val)
          ((busMultFieldA lanes (x (t-L)) i).ty.bp + (busMultFieldB lanes (y (t-L)) i).ty.bp)
          (lanes[i]'hi).outputBp)) := by
  rw [busMult_sem_value lanes L m I hn hv fuel T t ins tyA tyB x y h ht]
  simp only [Option.map_some]
  exact congrArg some (busMultOutput_field_decoded_after lanes L x y t i hi hfill
    (hv lanes[i] (List.getElem_mem hi)).2.2.1)

/-- Before fill, the packed data output is present with every bit zero. -/
theorem busMult_sem_startup (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t : ℕ) (ins : Array BusMultStream) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (h : BusMultInputPrefix lanes ins T tyA tyB x y) (ht : t ≤ T) (hstart : t < L) :
    ((Netlist.sem fuel (busMult (busMultParams lanes L m I)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=(busMultOutputWidths lanes).sum},0⟩ := by
  rw [busMult_sem_value lanes L m I hn hv fuel T t ins tyA tyB x y h ht,
    busMultOutput_startup lanes L x y t hstart]

/-- Misc uses its own source delay and does not depend on either data input. -/
theorem busMult_sem_misc_value (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t : ℕ) (ins : Array BusMultStream) (ty : Ty) (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busMult (busMultParams lanes L true I)) ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L 0 x t⟩ := by
  rw [busMult_sem lanes L true I hn hv fuel ins T]
  simpa [busMultRunStreams,busMultRunNone,run_sample_default] using
    busMultRunMisc_value L ins T t ty x ht hx

/-- The actual physical input array reads the first two input ports at the
same cycles for either misc setting. -/
theorem busMultOutInputs_data (lanes : List BusMultLane) (m : Bool)
    (inp : ℕ → ℕ → Option TV) (T : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultWidthsA lanes).sum) (hwB : tyB.w = (busMultWidthsB lanes).sum)
    (hx : ∀ s ≤ T, inp 1 s = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, inp 2 s = some ⟨tyB,y s⟩) :
    BusMultInputPrefix lanes (busMultOutInputs m inp T) T tyA tyB x y := by
  refine ⟨hwA,hwB,?_,?_⟩
  · intro s hs
    cases m <;> simpa [busMultOutInputs,show s < T+1 by omega] using hx s hs
  · intro s hs
    cases m <;> simpa [busMultOutInputs,show s < T+1 by omega] using hy s hs

/-- Physical data output of any netlist returned by the actual generator. -/
theorem busMult_out_value (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultWidthsA lanes).sum) (hwB : tyB.w = (busMultWidthsB lanes).sum)
    (hx : ∀ s ≤ t, inp 1 s = some ⟨tyA,x s⟩) (hy : ∀ s ≤ t, inp 2 s = some ⟨tyB,y s⟩)
    (nl : Netlist BMu) (hg : busMult (busMultParams lanes L m I) = .ok nl) :
    nl.out inp fuel 1 t = some (busMultOutput lanes L x y t) := by
  rw [busMult_generate lanes L m I hn hv] at hg
  cases Except.ok.inj hg
  rw [busMultDrawing_out]
  have h := busMultOutInputs_data lanes m inp t tyA tyB x y hwA hwB hx hy
  have he := busMultRunJoin_value lanes L I hn hv (busMultOutInputs m inp t) t t (Nat.le_refl t)
    tyA tyB x y h.widthA h.widthB h.inputA h.inputB
  cases m <;> simpa [busMultRunStreams,busMultRunNone,run_sample_default] using he

/-- A physical output field is the corresponding registered product word. -/
theorem busMult_out_field (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (fuel t i : ℕ) (hi : i < lanes.length)
    (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultWidthsA lanes).sum) (hwB : tyB.w = (busMultWidthsB lanes).sum)
    (hx : ∀ s ≤ t, inp 1 s = some ⟨tyA,x s⟩) (hy : ∀ s ≤ t, inp 2 s = some ⟨tyB,y s⟩)
    (nl : Netlist BMu) (hg : busMult (busMultParams lanes L m I) = .ok nl) :
    (nl.out inp fuel 1 t).map (fun v => field (busMultOutputWidths lanes) v.bits i) =
      some (delayed L 0 (fun s => busMultLaneWord lanes i (x s) (y s)) t) := by
  rw [busMult_out_value lanes L m I hn hv inp fuel t tyA tyB x y hwA hwB hx hy nl hg]
  simp [busMultOutput_field lanes L x y t i hi]

/-- A physical output field decodes after fill to the exact per-lane
requantized, overflow-fitted product. -/
theorem busMult_out_decoded_after (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (fuel t i : ℕ) (hi : i < lanes.length) (hfill : L ≤ t)
    (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultWidthsA lanes).sum) (hwB : tyB.w = (busMultWidthsB lanes).sum)
    (hx : ∀ s ≤ t, inp 1 s = some ⟨tyA,x s⟩) (hy : ∀ s ≤ t, inp 2 s = some ⟨tyB,y s⟩)
    (nl : Netlist BMu) (hg : busMult (busMultParams lanes L m I) = .ok nl) :
    (nl.out inp fuel 1 t).map (fun v => ofBits (lanes[i]'hi).outputSigned (lanes[i]'hi).outputWidth
      (field (busMultOutputWidths lanes) v.bits i)) =
      some (fit (lanes[i]'hi).overflow (lanes[i]'hi).outputSigned (lanes[i]'hi).outputWidth
        (requant (lanes[i]'hi).quant.mode
          ((busMultFieldA lanes (x (t-L)) i).val * (busMultFieldB lanes (y (t-L)) i).val)
          ((busMultFieldA lanes (x (t-L)) i).ty.bp + (busMultFieldB lanes (y (t-L)) i).ty.bp)
          (lanes[i]'hi).outputBp)) := by
  rw [busMult_out_value lanes L m I hn hv inp fuel t tyA tyB x y hwA hwB hx hy nl hg]
  simp only [Option.map_some]
  exact congrArg some (busMultOutput_field_decoded_after lanes L x y t i hi hfill
    (hv lanes[i] (List.getElem_mem hi)).2.2.1)

/-- Physical packed data is zero during the actual multiplier fill. -/
theorem busMult_out_startup (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (hstart : t < L)
    (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultWidthsA lanes).sum) (hwB : tyB.w = (busMultWidthsB lanes).sum)
    (hx : ∀ s ≤ t, inp 1 s = some ⟨tyA,x s⟩) (hy : ∀ s ≤ t, inp 2 s = some ⟨tyB,y s⟩)
    (nl : Netlist BMu) (hg : busMult (busMultParams lanes L m I) = .ok nl) :
    nl.out inp fuel 1 t = some ⟨{w:=(busMultOutputWidths lanes).sum},0⟩ := by
  rw [busMult_out_value lanes L m I hn hv inp fuel t tyA tyB x y hwA hwB hx hy nl hg,
    busMultOutput_startup lanes L x y t hstart]

/-- Physical misc output uses the independent source delay, even if the data
inputs are missing or change type. -/
theorem busMult_out_misc_value (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ t, inp 3 s = some ⟨ty,x s⟩)
    (nl : Netlist BMu) (hg : busMult (busMultParams lanes L true I) = .ok nl) :
    nl.out inp fuel 2 t = some ⟨ty,delayed L 0 x t⟩ := by
  rw [busMult_generate lanes L true I hn hv] at hg
  cases Except.ok.inj hg
  rw [busMultDrawing_out]
  have hm : ∀ s ≤ t, ((busMultOutInputs true inp t)[2]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩ := by
    intro s hs
    simpa [busMultOutInputs,show s < t+1 by omega] using hx s hs
  have he := busMultRunMisc_value L (busMultOutInputs true inp t) t t ty x (Nat.le_refl t) hm
  simpa [busMultRunStreams,busMultRunNone,run_sample_default] using he

end Casper.Blocks
