/- Actual scalar-broadcast complex bus_convert hierarchy used by butterfly. -/
import CasperLean.Blocks.BusConvertOfRunValue

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.Convert

/-- The four real component lanes per butterfly parameter lane. -/
def busConvertOfButterflyLanes (n wi wo : ℕ) (bpi bpo : ℤ)
    (q : BusConvertQuant) (o : Ovf) : List BusConvertLane :=
  List.replicate (4*n) (busConvertOfButterflyLane wi wo bpi bpo q o)

private theorem bvo_dup_replicate (k : ℕ) (l : BusConvertLane) :
    busConvertComplexLanes (List.replicate k l) = List.replicate (2*k) l := by
  unfold busConvertComplexLanes
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ,ih,show 2*(k+1) = 2+2*k by omega,List.replicate_add]

theorem busConvertOfButterfly_eq_explicit (n wi wo : ℕ) (hn : 0 < n) (bpi bpo : ℤ)
    (q : BusConvertQuant) (o : Ovf) (L : ℕ) :
    busConvert (busConvertOfButterflyParams n wi wo bpi bpo q o L) =
      busConvert (busConvertOfParams (busConvertOfButterflyLanes n wi wo bpi bpo q o) L false) := by
  rw [busConvertOfButterfly_eq n wi wo hn bpi bpo q o L,
    busConvertOfComplex_eq _ L false (by simp; omega)]
  simp [busConvertOfButterflyLanes,bvo_dup_replicate,show 2*(2*n) = 4*n by omega]

/-- The actual scalar source mask invokes the same original paired-component runner. -/
theorem busConvertOfButterfly_sem (n wi wo : ℕ) (hn : 0 < n) (bpi bpo : ℤ)
    (q : BusConvertQuant) (o : Ovf) (L fuel T : ℕ) (ins : Array BusConvertOfStream) :
    Netlist.sem fuel (busConvert (busConvertOfButterflyParams n wi wo bpi bpo q o L)) ins T =
      busConvertOfRunStreams (busConvertOfButterflyLanes n wi wo bpi bpo q o) L false ins T := by
  rw [busConvertOfButterfly_eq_explicit n wi wo hn bpi bpo q o L]
  apply busConvertOf_sem
  simp [busConvertOfButterflyLanes]; omega

/-- The aggregate input width of the actual scalar-broadcast complex branch. -/
theorem busConvertOfButterfly_input_widths (n wi wo : ℕ) (bpi bpo : ℤ)
    (q : BusConvertQuant) (o : Ovf) :
    busConvertInputWidths (busConvertOfButterflyLanes n wi wo bpi bpo q o) =
      List.replicate (4*n) wi := by
  simp [busConvertInputWidths,busConvertInputs,busExpandWidths,busConvertOfButterflyLanes,
    busConvertOfButterflyLane]

theorem busConvertOfButterfly_output_widths (n wi wo : ℕ) (bpi bpo : ℤ)
    (q : BusConvertQuant) (o : Ovf) :
    busConvertOutputWidths (busConvertOfButterflyLanes n wi wo bpi bpo q o) =
      List.replicate (4*n) wo := by
  simp [busConvertOutputWidths,busConvertOfButterflyLanes,busConvertOfButterflyLane]

/-- The actual butterfly conversion's packed data and source stock flags. The
count bound applies only to the flag circuit; all lanes are signed by the
source mask. The input bus may contain arbitrary raw natural-number bits. -/
theorem busConvertOfButterfly_sem_values (n wi wo : ℕ) (hn : 0 < n)
    (hwi : 0 < wi) (hwo : 0 < wo) (bpi bpo : ℤ) (hbi : bpi ≤ wi) (hbo : bpo ≤ wo)
    (q : BusConvertQuant) (o : Ovf) (L : ℕ)
    (hcount : convertOfCount ((busConvertOfButterflyLane wi wo bpi bpo q o).convertOfParams L) ≤ wi)
    (fuel T t : ℕ) (ins : Array BusConvertOfStream) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hw : ty.w = 4*n*wi)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busConvert (busConvertOfButterflyParams n wi wo bpi bpo q o L)) ins T)[0]?.bind (·[t]?)).getD none =
      some (busConvertOutput (busConvertOfButterflyLanes n wi wo bpi bpo q o) L x t) ∧
    ((Netlist.sem fuel (busConvert (busConvertOfButterflyParams n wi wo bpi bpo q o L)) ins T)[1]?.bind (·[t]?)).getD none =
      some (busConvertOfFlags (busConvertOfButterflyLanes n wi wo bpi bpo q o) L x t) := by
  let ls := busConvertOfButterflyLanes n wi wo bpi bpo q o
  have hl : 0 < ls.length := by simp [ls,busConvertOfButterflyLanes]; omega
  have hv : ∀ l ∈ ls, l.Valid := by
    intro l hm
    have he : l = busConvertOfButterflyLane wi wo bpi bpo q o := by
      simpa [ls,busConvertOfButterflyLanes,Nat.ne_of_gt hn] using hm
    subst l
    exact ⟨⟨hwi,hbi⟩,hwo,hbo⟩
  have hs : ∀ l ∈ ls, l.input.signed = true := by
    intro l hm
    have he : l = busConvertOfButterflyLane wi wo bpi bpo q o := by
      simpa [ls,busConvertOfButterflyLanes,Nat.ne_of_gt hn] using hm
    subst l
    rfl
  have hc : ∀ l ∈ ls, convertOfCount (l.convertOfParams L) ≤ l.input.width := by
    intro l hm
    have he : l = busConvertOfButterflyLane wi wo bpi bpo q o := by
      simpa [ls,busConvertOfButterflyLanes,Nat.ne_of_gt hn] using hm
    subst l
    exact hcount
  have hw' : ty.w = (busConvertInputWidths ls).sum := by
    simpa [ls,busConvertOfButterfly_input_widths] using hw
  rw [busConvertOfButterfly_eq_explicit n wi wo hn bpi bpo q o L]
  exact busConvertOf_sem_values ls L false hl hv hs hc fuel T t ins ty x ht hw' hx

/-- Butterfly data remain exact even if an overflow-flag slice would be out of range. -/
theorem busConvertOfButterfly_sem_data_value (n wi wo : ℕ) (hn : 0 < n)
    (hwi : 0 < wi) (hwo : 0 < wo) (bpi bpo : ℤ) (hbi : bpi ≤ wi) (hbo : bpo ≤ wo)
    (q : BusConvertQuant) (o : Ovf) (L : ℕ)
    (fuel T t : ℕ) (ins : Array BusConvertOfStream) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hw : ty.w = 4*n*wi)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busConvert (busConvertOfButterflyParams n wi wo bpi bpo q o L)) ins T)[0]?.bind (·[t]?)).getD none =
      some (busConvertOutput (busConvertOfButterflyLanes n wi wo bpi bpo q o) L x t) := by
  let ls := busConvertOfButterflyLanes n wi wo bpi bpo q o
  have hl : 0 < ls.length := by simp [ls,busConvertOfButterflyLanes]; omega
  have hv : ∀ l ∈ ls, l.Valid := by
    intro l hm
    have he : l = busConvertOfButterflyLane wi wo bpi bpo q o := by
      simpa [ls,busConvertOfButterflyLanes,Nat.ne_of_gt hn] using hm
    subst l
    exact ⟨⟨hwi,hbi⟩,hwo,hbo⟩
  have hs : ∀ l ∈ ls, l.input.signed = true := by
    intro l hm
    have he : l = busConvertOfButterflyLane wi wo bpi bpo q o := by
      simpa [ls,busConvertOfButterflyLanes,Nat.ne_of_gt hn] using hm
    subst l
    rfl
  have hw' : ty.w = (busConvertInputWidths ls).sum := by
    simpa [ls,busConvertOfButterfly_input_widths] using hw
  rw [busConvertOfButterfly_eq_explicit n wi wo hn bpi bpo q o L]
  exact busConvertOf_sem_data_value ls L false hl hv hs fuel T t ins ty x ht hw' hx

/-- Any physical butterfly data field is the configured signed requantization,
including the zero startup of the original child converter. -/
theorem busConvertOfButterfly_sem_data_field (n wi wo : ℕ) (hn : 0 < n)
    (hwi : 0 < wi) (hwo : 0 < wo) (bpi bpo : ℤ) (hbi : bpi ≤ wi) (hbo : bpo ≤ wo)
    (q : BusConvertQuant) (o : Ovf) (L : ℕ)
    (fuel T t i : ℕ) (ins : Array BusConvertOfStream) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hi : i < 4*n) (hw : ty.w = 4*n*wi)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (((Netlist.sem fuel (busConvert (busConvertOfButterflyParams n wi wo bpi bpo q o L)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => field (List.replicate (4*n) wo) v.bits i) =
    some (delayed L 0 (fun s => toBits wo (fit o true wo
      (requant q.mode (ofBits true wi (field (List.replicate (4*n) wi) (x s) i)) bpi bpo))) t) := by
  rw [busConvertOfButterfly_sem_data_value n wi wo hn hwi hwo bpi bpo hbi hbo q o L fuel T t ins ty x ht hw hx]
  have hf := busConvertOutput_field (busConvertOfButterflyLanes n wi wo bpi bpo q o) L x t i
    (by simpa [busConvertOfButterflyLanes] using hi)
  simp only [Option.map_some]
  rw [← busConvertOfButterfly_output_widths n wi wo bpi bpo q o,hf]
  have hil : i < (busConvertOfButterflyLanes n wi wo bpi bpo q o).length := by
    simpa [busConvertOfButterflyLanes] using hi
  have hat (d : BusConvertLane) : ((busConvertOfButterflyLanes n wi wo bpi bpo q o)[i]?).getD d =
      busConvertOfButterflyLane wi wo bpi bpo q o := by
    change (busConvertOfButterflyLanes n wi wo bpi bpo q o).getD i d = _
    rw [List.getD_eq_getElem _ _ hil]
    simp [busConvertOfButterflyLanes]
  simp [busConvertLaneWord,hat,busConvertOfButterfly_input_widths,busConvertOfButterflyLane]

/-- Any physical butterfly flag field is the actual delayed top-bit test. -/
theorem busConvertOfButterfly_sem_flag_field (n wi wo : ℕ) (hn : 0 < n)
    (hwi : 0 < wi) (hwo : 0 < wo) (bpi bpo : ℤ) (hbi : bpi ≤ wi) (hbo : bpo ≤ wo)
    (q : BusConvertQuant) (o : Ovf) (L : ℕ)
    (hcount : convertOfCount ((busConvertOfButterflyLane wi wo bpi bpo q o).convertOfParams L) ≤ wi)
    (fuel T t i : ℕ) (ins : Array BusConvertOfStream) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hi : i < 4*n) (hw : ty.w = 4*n*wi)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (((Netlist.sem fuel (busConvert (busConvertOfButterflyParams n wi wo bpi bpo q o L)) ins T)[1]?.bind (·[t]?)).getD none).map
      (fun v => field (List.replicate (4*n) 1) v.bits i) =
    some (if delayed L false (fun s => convertOfFlag
      ((busConvertOfButterflyLane wi wo bpi bpo q o).convertOfParams L)
      (field (List.replicate (4*n) wi) (x s) i)) t then 1 else 0) := by
  rw [(busConvertOfButterfly_sem_values n wi wo hn hwi hwo bpi bpo hbi hbo q o L hcount fuel T t ins ty x ht hw hx).2]
  have hf := busConvertOfFlags_field (busConvertOfButterflyLanes n wi wo bpi bpo q o) L x t i
    (by simpa [busConvertOfButterflyLanes] using hi)
  have hw' : busConvertOfFlagWidths (busConvertOfButterflyLanes n wi wo bpi bpo q o) = List.replicate (4*n) 1 := by
    simp [busConvertOfFlagWidths,busConvertOfButterflyLanes]
  simp only [Option.map_some]
  rw [← hw',hf]
  have hil : i < (busConvertOfButterflyLanes n wi wo bpi bpo q o).length := by
    simpa [busConvertOfButterflyLanes] using hi
  have hat (d : BusConvertLane) : ((busConvertOfButterflyLanes n wi wo bpi bpo q o)[i]?).getD d =
      busConvertOfButterflyLane wi wo bpi bpo q o := by
    change (busConvertOfButterflyLanes n wi wo bpi bpo q o).getD i d = _
    rw [List.getD_eq_getElem _ _ hil]
    simp [busConvertOfButterflyLanes]
  simp [busConvertOfLaneFlag,convertOfBool,busConvertOfAt,hat,busConvertOfButterfly_input_widths]

end Casper.Blocks
