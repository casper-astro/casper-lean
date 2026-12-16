/- Scalar-broadcast complex converter masks used by twiddle and butterfly. -/
import CasperLean.Blocks.BusConvertRunValue

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- One uniform converter component; the source always emits signed output. -/
def busConvertUniformLane (wi wo : ℕ) (bpi bpo : ℤ) (si so : Bool)
    (q : BusConvertQuant) (o : Ovf) : BusConvertLane :=
  ⟨⟨wi,bpi,si⟩,wo,bpo,so,q,o⟩

/-- Source mask with replicated widths, scalar output controls and signedness.
`vectorBp` selects the butterfly (replicated) versus twiddle (singleton) input BP. -/
def busConvertUniformComplexParams (n wi wo : ℕ) (bpi bpo : ℤ) (si so : Bool)
    (q : BusConvertQuant) (o : Ovf) (L : ℕ) (misc vectorBp : Bool) : BusConvertP :=
  let l := busConvertUniformLane wi wo bpi bpo si so q o
  ⟨List.replicate n (wi : ℤ),if vectorBp then List.replicate n bpi else [bpi],
    [if si then 1 else 0],true,[wo],[bpo],[l.outputTypeCode],[l.overflowCode],
    [q.code],L,misc,false⟩

private theorem bvr_count_n_n_one (n : ℕ) (hn : 0 < n) (what : String) :
    compCount [n,n,1] what = .ok n := by
  by_cases h : n = 1
  · subst n; simp [compCount,List.eraseDups_cons]; rfl
  · have hgt : ¬ n ≤ 1 := by omega
    have hne : 1 ≠ n := Ne.symm h
    simp [compCount,List.eraseDups_cons,hne,hgt]
    rfl

private theorem bvr_count_n_one_one (n : ℕ) (hn : 0 < n) (what : String) :
    compCount [n,1,1] what = .ok n := by
  by_cases h : n = 1
  · subst n; simp [compCount,List.eraseDups_cons]; rfl
  · have hgt : ¬ n ≤ 1 := by omega
    have hne : 1 ≠ n := Ne.symm h
    simp [compCount,List.eraseDups_cons,hne,hgt]
    rfl

private theorem bvr_convert_congr (p q : BusConvertP) (he : p.expand = q.expand)
    (hl : p.latency = q.latency) (hm : p.misc = q.misc) (ho : p.of = q.of) :
    busConvert p = busConvert q := by
  unfold busConvert
  rw [he,hl,hm,ho]

/-- Actual source broadcasting and real/imag expansion agree with full vectors. -/
theorem busConvertUniformComplex_eq (n wi wo : ℕ) (hn : 0 < n) (bpi bpo : ℤ)
    (si so : Bool) (q : BusConvertQuant) (o : Ovf) (L : ℕ) (misc vectorBp : Bool) :
    busConvert (busConvertUniformComplexParams n wi wo bpi bpo si so q o L misc vectorBp) =
      busConvert (busConvertComplexParams
        (List.replicate n (busConvertUniformLane wi wo bpi bpo si so q o)) L misc) := by
  have hr (v : ℤ) : repTo (List.replicate n v) n = .ok (List.replicate n v) :=
    repTo_of_length _ _ hn (by simp)
  apply bvr_convert_congr
  · cases vectorBp <;> simp [BusConvertP.expand,busConvertUniformComplexParams,busConvertComplexParams,
      busConvertParams,busConvertUniformLane,BusConvertLane.outputTypeCode,Nat.ne_of_gt hn,
      bvr_count_n_n_one _ hn,bvr_count_n_one_one _ hn,compCount_three,compCount_five,
      repTo_singleton,hr,Bind.bind,Except.bind,pure,Except.pure] <;> rfl
  · rfl
  · rfl
  · rfl

/-- The physical real and imaginary component lanes after complex duplication. -/
def busConvertUniformRealLanes (n wi wo : ℕ) (bpi bpo : ℤ) (si so : Bool)
    (q : BusConvertQuant) (o : Ovf) : List BusConvertLane :=
  List.replicate (2*n) (busConvertUniformLane wi wo bpi bpo si so q o)

private theorem bvr_dup_replicate (n : ℕ) (l : BusConvertLane) :
    busConvertComplexLanes (List.replicate n l) = List.replicate (2*n) l := by
  unfold busConvertComplexLanes
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih,show 2*(n+1) = 2+2*n by omega,List.replicate_add]

/-- The actual scalar source mask reaches the existing explicit cleaned drawing. -/
theorem busConvertUniformComplex_eq_explicit (n wi wo : ℕ) (hn : 0 < n) (bpi bpo : ℤ)
    (si so : Bool) (q : BusConvertQuant) (o : Ovf) (L : ℕ) (misc vectorBp : Bool) :
    busConvert (busConvertUniformComplexParams n wi wo bpi bpo si so q o L misc vectorBp) =
      busConvert (busConvertParams (busConvertUniformRealLanes n wi wo bpi bpo si so q o) L misc) := by
  rw [busConvertUniformComplex_eq n wi wo hn bpi bpo si so q o L misc vectorBp,
    busConvertComplex_eq_explicit _ L misc (by simp; omega)]
  simp [busConvertUniformRealLanes,bvr_dup_replicate]

/-- Exact actual runner for either scalar source mask, including optional samples. -/
theorem busConvertUniformComplex_sem (n wi wo : ℕ) (hn : 0 < n) (bpi bpo : ℤ)
    (si so : Bool) (q : BusConvertQuant) (o : Ovf) (L : ℕ) (misc vectorBp : Bool)
    (fuel T : ℕ) (ins : Array BusConvertRunStream) :
    Netlist.sem fuel (busConvert (busConvertUniformComplexParams n wi wo bpi bpo si so q o L misc vectorBp)) ins T =
      busConvertRunStreams (busConvertUniformRealLanes n wi wo bpi bpo si so q o) L misc ins T := by
  rw [busConvertUniformComplex_eq_explicit n wi wo hn bpi bpo si so q o L misc vectorBp]
  apply busConvert_sem
  simp [busConvertUniformRealLanes]; omega

theorem busConvertUniform_input_widths (n wi wo : ℕ) (bpi bpo : ℤ) (si so : Bool)
    (q : BusConvertQuant) (o : Ovf) :
    busConvertInputWidths (busConvertUniformRealLanes n wi wo bpi bpo si so q o) =
      List.replicate (2*n) wi := by
  simp [busConvertInputWidths,busConvertInputs,busExpandWidths,busConvertUniformRealLanes,
    busConvertUniformLane]

theorem busConvertUniform_output_widths (n wi wo : ℕ) (bpi bpo : ℤ) (si so : Bool)
    (q : BusConvertQuant) (o : Ovf) :
    busConvertOutputWidths (busConvertUniformRealLanes n wi wo bpi bpo si so q o) =
      List.replicate (2*n) wo := by
  simp [busConvertOutputWidths,busConvertUniformRealLanes,busConvertUniformLane]

/-- The scalar-broadcast complex source converter's packed data, on any
fixed-width present finite prefix, with unrestricted raw input words. -/
theorem busConvertUniformComplex_sem_value (n wi wo : ℕ) (hn : 0 < n)
    (hwi : 0 < wi) (hwo : 0 < wo) (bpi bpo : ℤ) (hbi : bpi ≤ wi) (hbo : bpo ≤ wo)
    (si so : Bool) (q : BusConvertQuant) (o : Ovf) (L : ℕ) (misc vectorBp : Bool)
    (fuel T t : ℕ) (ins : Array BusConvertRunStream) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hw : ty.w = 2*n*wi)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busConvert (busConvertUniformComplexParams n wi wo bpi bpo si so q o L misc vectorBp)) ins T)[0]?.bind (·[t]?)).getD none =
      some (busConvertOutput (busConvertUniformRealLanes n wi wo bpi bpo si so q o) L x t) := by
  let ls := busConvertUniformRealLanes n wi wo bpi bpo si so q o
  have hl : 0 < ls.length := by simp [ls,busConvertUniformRealLanes]; omega
  have hv : ∀ l ∈ ls, l.Valid := by
    intro l hm
    have he : l = busConvertUniformLane wi wo bpi bpo si so q o := by
      simpa [ls,busConvertUniformRealLanes,Nat.ne_of_gt hn] using hm
    subst l
    exact ⟨⟨hwi,hbi⟩,hwo,hbo⟩
  have hw' : ty.w = (busConvertInputWidths ls).sum := by
    simpa [ls,busConvertUniform_input_widths] using hw
  rw [busConvertUniformComplex_eq_explicit n wi wo hn bpi bpo si so q o L misc vectorBp]
  exact busConvert_sem_value ls L misc hl hv fuel T t ins ty x ht hw' hx

/-- The misc stream of the source mask follows its independent delay. -/
theorem busConvertUniformComplex_sem_misc_value (n wi wo : ℕ) (hn : 0 < n)
    (bpi bpo : ℤ) (si so : Bool) (q : BusConvertQuant) (o : Ovf) (L : ℕ) (vectorBp : Bool)
    (fuel T t : ℕ) (ins : Array BusConvertRunStream) (ty : Ty) (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busConvert (busConvertUniformComplexParams n wi wo bpi bpo si so q o L true vectorBp)) ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L 0 x t⟩ := by
  rw [busConvertUniformComplex_eq_explicit n wi wo hn bpi bpo si so q o L true vectorBp]
  apply busConvert_sem_misc_value _ L (by simp [busConvertUniformRealLanes]; omega) fuel T t ins ty x ht hx

/-- Each of the 2*n physical component fields is interpreted according to
its configured input signedness, then requantized and encoded as signed. -/
theorem busConvertUniformComplex_sem_field (n wi wo : ℕ) (hn : 0 < n)
    (hwi : 0 < wi) (hwo : 0 < wo) (bpi bpo : ℤ) (hbi : bpi ≤ wi) (hbo : bpo ≤ wo)
    (si so : Bool) (q : BusConvertQuant) (o : Ovf) (L : ℕ) (misc vectorBp : Bool)
    (fuel T t i : ℕ) (ins : Array BusConvertRunStream) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hi : i < 2*n) (hw : ty.w = 2*n*wi)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (((Netlist.sem fuel (busConvert (busConvertUniformComplexParams n wi wo bpi bpo si so q o L misc vectorBp)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => field (List.replicate (2*n) wo) v.bits i) =
    some (delayed L 0 (fun s => toBits wo (fit o true wo
      (requant q.mode (ofBits si wi (field (List.replicate (2*n) wi) (x s) i)) bpi bpo))) t) := by
  rw [busConvertUniformComplex_sem_value n wi wo hn hwi hwo bpi bpo hbi hbo si so q o L misc vectorBp fuel T t ins ty x ht hw hx]
  have hf := busConvertOutput_field (busConvertUniformRealLanes n wi wo bpi bpo si so q o) L x t i
    (by simpa [busConvertUniformRealLanes] using hi)
  simp only [Option.map_some]
  rw [← busConvertUniform_output_widths n wi wo bpi bpo si so q o,hf]
  have hil : i < (busConvertUniformRealLanes n wi wo bpi bpo si so q o).length := by
    simpa [busConvertUniformRealLanes] using hi
  have hat (d : BusConvertLane) : ((busConvertUniformRealLanes n wi wo bpi bpo si so q o)[i]?).getD d =
      busConvertUniformLane wi wo bpi bpo si so q o := by
    change (busConvertUniformRealLanes n wi wo bpi bpo si so q o).getD i d = _
    rw [List.getD_eq_getElem _ _ hil]
    simp [busConvertUniformRealLanes]
  simp [busConvertLaneWord,hat,busConvertUniform_input_widths,busConvertUniformLane]

end Casper.Blocks
