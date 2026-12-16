/- Actual generated complex bus_convert semantics through paired arithmetic lanes. -/
import CasperLean.Blocks.BusConvertRunValue

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem bvr_complex_nonempty (lanes : List BusConvertLane) (hn : 0 < lanes.length) :
    0 < (busConvertComplexLanes lanes).length := by
  simp [busConvertComplexLanes,List.length_flatMap]
  omega
private theorem bvr_complex_valid (lanes : List BusConvertLane) (hv : ∀ l ∈ lanes, l.Valid) :
    ∀ l ∈ busConvertComplexLanes lanes, l.Valid := by
  intro l hl
  simp [busConvertComplexLanes] at hl
  exact hv l hl

/-- The complex branch's actual runner, for arbitrary optional input streams. -/
theorem busConvertComplex_sem (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (fuel T : ℕ) (ins : Array BusConvertRunStream) :
    Netlist.sem fuel (busConvert (busConvertComplexParams lanes L m)) ins T =
      busConvertRunStreams (busConvertComplexLanes lanes) L m ins T := by
  rw [busConvertComplex_eq_explicit lanes L m hn]
  exact busConvert_sem _ L m (bvr_complex_nonempty lanes hn) fuel ins T

/-- Actual paired real/imaginary converter values with mixed signed input lanes. -/
theorem busConvertComplex_sem_value (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t : ℕ) (ins : Array BusConvertRunStream) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hw : ty.w = (busConvertInputWidths (busConvertComplexLanes lanes)).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busConvert (busConvertComplexParams lanes L m)) ins T)[0]?.bind (·[t]?)).getD none =
      some (busConvertOutput (busConvertComplexLanes lanes) L x t) := by
  rw [busConvertComplex_eq_explicit lanes L m hn]
  exact busConvert_sem_value _ L m (bvr_complex_nonempty lanes hn) (bvr_complex_valid lanes hv)
    fuel T t ins ty x ht hw hx

/-- Each physical real/imaginary field is the actual delayed encoded conversion. -/
theorem busConvertComplex_sem_field (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t i : ℕ) (ins : Array BusConvertRunStream) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hi : i < (busConvertComplexLanes lanes).length)
    (hw : ty.w = (busConvertInputWidths (busConvertComplexLanes lanes)).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (((Netlist.sem fuel (busConvert (busConvertComplexParams lanes L m)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => field (busConvertOutputWidths (busConvertComplexLanes lanes)) v.bits i) =
      some (delayed L 0 (fun s => busConvertLaneWord (busConvertComplexLanes lanes) i (x s)) t) := by
  rw [busConvertComplex_eq_explicit lanes L m hn]
  exact busConvert_sem_field _ L m (bvr_complex_nonempty lanes hn) (bvr_complex_valid lanes hv)
    fuel T t i ins ty x ht hi hw hx

/-- The complex data bus is zero during the configured startup. -/
theorem busConvertComplex_sem_startup (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t : ℕ) (ins : Array BusConvertRunStream) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hstart : t < L) (hw : ty.w = (busConvertInputWidths (busConvertComplexLanes lanes)).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busConvert (busConvertComplexParams lanes L m)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := (busConvertOutputWidths (busConvertComplexLanes lanes)).sum},0⟩ := by
  rw [busConvertComplex_eq_explicit lanes L m hn]
  exact busConvert_sem_startup _ L m (bvr_complex_nonempty lanes hn) (bvr_complex_valid lanes hv)
    fuel T t ins ty x ht hstart hw hx

/-- Misc is independently delayed in the complex branch. -/
theorem busConvertComplex_sem_misc_value (lanes : List BusConvertLane) (L : ℕ)
    (hn : 0 < lanes.length) (fuel T t : ℕ) (ins : Array BusConvertRunStream) (ty : Ty)
    (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busConvert (busConvertComplexParams lanes L true)) ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L 0 x t⟩ := by
  rw [busConvertComplex_eq_explicit lanes L true hn]
  exact busConvert_sem_misc_value _ L (bvr_complex_nonempty lanes hn) fuel T t ins ty x ht hx

end Casper.Blocks
