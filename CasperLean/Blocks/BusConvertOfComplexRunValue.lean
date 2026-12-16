/- Actual complex bus_convert runner through its paired real-component graph. -/
import CasperLean.Blocks.BusConvertOfRunValue

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.Convert

private theorem bvo_complex_nonempty_run (lanes : List BusConvertLane) (hn : 0 < lanes.length) :
    0 < (busConvertComplexLanes lanes).length := by
  simp [busConvertComplexLanes,List.length_flatMap]
  omega

private theorem bvo_complex_members_run (lanes : List BusConvertLane) (l : BusConvertLane) :
    l ∈ busConvertComplexLanes lanes ↔ l ∈ lanes := by
  simp [busConvertComplexLanes]

/-- Exact complex-mode runner, retaining the original hierarchy and every optional sample. -/
theorem busConvertOfComplex_sem (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (fuel T : ℕ) (ins : Array BusConvertOfStream) :
    Netlist.sem fuel (busConvert (busConvertOfComplexParams lanes L m)) ins T =
      busConvertOfRunStreams (busConvertComplexLanes lanes) L m ins T := by
  rw [busConvertOfComplex_eq lanes L m hn]
  exact busConvertOf_sem _ L m (bvo_complex_nonempty_run lanes hn) fuel ins T

/-- Complex-mode data are componentwise signed conversions, without imposing
any restriction on the separate stock flag circuit's slice count. -/
theorem busConvertOfComplex_sem_data_value (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (hsigned : ∀ l ∈ lanes, l.input.signed = true)
    (fuel T t : ℕ) (ins : Array BusConvertOfStream) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hw : ty.w = (busConvertInputWidths (busConvertComplexLanes lanes)).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busConvert (busConvertOfComplexParams lanes L m)) ins T)[0]?.bind (·[t]?)).getD none =
      some (busConvertOutput (busConvertComplexLanes lanes) L x t) := by
  rw [busConvertOfComplex_eq lanes L m hn]
  apply busConvertOf_sem_data_value _ L m (bvo_complex_nonempty_run lanes hn)
  · intro l hl; exact hv l ((bvo_complex_members_run lanes l).mp hl)
  · intro l hl; exact hsigned l ((bvo_complex_members_run lanes l).mp hl)
  · exact ht
  · exact hw
  · exact hx

/-- Both complex-mode buses follow the actual paired data and stock flag runners. -/
theorem busConvertOfComplex_sem_values (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (hsigned : ∀ l ∈ lanes, l.input.signed = true)
    (hcount : ∀ l ∈ lanes, convertOfCount (l.convertOfParams L) ≤ l.input.width)
    (fuel T t : ℕ) (ins : Array BusConvertOfStream) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hw : ty.w = (busConvertInputWidths (busConvertComplexLanes lanes)).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busConvert (busConvertOfComplexParams lanes L m)) ins T)[0]?.bind (·[t]?)).getD none =
      some (busConvertOutput (busConvertComplexLanes lanes) L x t) ∧
    ((Netlist.sem fuel (busConvert (busConvertOfComplexParams lanes L m)) ins T)[1]?.bind (·[t]?)).getD none =
      some (busConvertOfFlags (busConvertComplexLanes lanes) L x t) := by
  rw [busConvertOfComplex_eq lanes L m hn]
  apply busConvertOf_sem_values _ L m (bvo_complex_nonempty_run lanes hn)
  · intro l hl; exact hv l ((bvo_complex_members_run lanes l).mp hl)
  · intro l hl; exact hsigned l ((bvo_complex_members_run lanes l).mp hl)
  · intro l hl; exact hcount l ((bvo_complex_members_run lanes l).mp hl)
  · exact ht
  · exact hw
  · exact hx

/-- Miscellaneous data are delayed independently in complex mode. -/
theorem busConvertOfComplex_sem_misc_value (lanes : List BusConvertLane) (L : ℕ)
    (hn : 0 < lanes.length) (fuel T t : ℕ) (ins : Array BusConvertOfStream) (ty : Ty)
    (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busConvert (busConvertOfComplexParams lanes L true)) ins T)[2]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L 0 x t⟩ := by
  rw [busConvertOfComplex_eq lanes L true hn]
  exact busConvertOf_sem_misc_value _ L (bvo_complex_nonempty_run lanes hn) fuel T t ins ty x ht hx

end Casper.Blocks
