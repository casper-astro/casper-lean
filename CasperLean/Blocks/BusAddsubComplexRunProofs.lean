/- Actual runner and finite-prefix contracts for paired complex bus_addsub lanes. -/
import CasperLean.Blocks.BusAddsubRunValue

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem bacr_nonempty (lanes : List BusAddsubLane) (hn : 0 < lanes.length) :
    0 < (busAddsubComplexLanes lanes).length := by
  simp [busAddsubComplexLanes,List.length_flatMap]
  omega

private theorem bacr_valid (lanes : List BusAddsubLane) (hv : ∀ l ∈ lanes, l.Valid) :
    ∀ l ∈ busAddsubComplexLanes lanes, l.Valid := by
  intro l hl
  simp [busAddsubComplexLanes] at hl
  exact hv l hl

/-- Actual complex generator semantics on arbitrary optional input streams. -/
theorem busAddsubComplex_sem (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.sem fuel (busAddsub (busAddsubComplexParams lanes L m)) ins T =
      busAddsubRunStreams (busAddsubComplexLanes lanes) L m ins T := by
  rw [busAddsubComplex_eq_explicit lanes L m hn hv]
  exact busAddsub_sem _ L m (bacr_nonempty lanes hn) (bacr_valid lanes hv) fuel ins T

/-- Actual complex data value on a present fixed-type finite input prefix. -/
theorem busAddsubComplex_sem_value (lanes : List BusAddsubLane) (L : ℕ)
    (m : Bool) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (ht : t ≤ T) (hwA : tyA.w = (busAddsubWidthsA (busAddsubComplexLanes lanes)).sum)
    (hwB : tyB.w = (busAddsubWidthsB (busAddsubComplexLanes lanes)).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((Netlist.sem fuel (busAddsub (busAddsubComplexParams lanes L m)) ins T)[0]?.bind (·[t]?)).getD none =
      some (busAddsubOutput (busAddsubComplexLanes lanes) L x y t) := by
  rw [busAddsubComplex_eq_explicit lanes L m hn hv]
  exact busAddsub_sem_value _ L m (bacr_nonempty lanes hn) (bacr_valid lanes hv)
    fuel T t ins tyA tyB x y ht hwA hwB hx hy

/-- The optional complex miscellaneous channel is delayed independently. -/
theorem busAddsubComplex_sem_misc_value (lanes : List BusAddsubLane) (L : ℕ)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busAddsub (busAddsubComplexParams lanes L true)) ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L 0 x t⟩ := by
  rw [busAddsubComplex_eq_explicit lanes L true hn hv]
  exact busAddsub_sem_misc_value _ L (bacr_nonempty lanes hn) (bacr_valid lanes hv)
    fuel T t ins ty x ht hx
/-- Every paired real/imaginary field has the exact delayed encoded lane word. -/
theorem busAddsubComplex_sem_field (lanes : List BusAddsubLane) (L : ℕ)
    (m : Bool) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t i : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (ht : t ≤ T) (hi : i < (busAddsubComplexLanes lanes).length)
    (hwA : tyA.w = (busAddsubWidthsA (busAddsubComplexLanes lanes)).sum)
    (hwB : tyB.w = (busAddsubWidthsB (busAddsubComplexLanes lanes)).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    (((Netlist.sem fuel (busAddsub (busAddsubComplexParams lanes L m)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => Casper.field (busAddsubOutputWidths (busAddsubComplexLanes lanes)) v.bits i) =
      some (delayed L 0 (fun s => busAddsubLaneWord (busAddsubComplexLanes lanes) i (x s) (y s)) t) := by
  rw [busAddsubComplex_eq_explicit lanes L m hn hv]
  exact busAddsub_sem_field _ L m (bacr_nonempty lanes hn) (bacr_valid lanes hv)
    fuel T t i ins tyA tyB x y ht hi hwA hwB hx hy

/-- The packed complex-mode output has zero bits until its latency elapses. -/
theorem busAddsubComplex_sem_startup (lanes : List BusAddsubLane) (L : ℕ)
    (m : Bool) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (ht : t ≤ T) (hstart : t < L)
    (hwA : tyA.w = (busAddsubWidthsA (busAddsubComplexLanes lanes)).sum)
    (hwB : tyB.w = (busAddsubWidthsB (busAddsubComplexLanes lanes)).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((Netlist.sem fuel (busAddsub (busAddsubComplexParams lanes L m)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := (busAddsubOutputWidths (busAddsubComplexLanes lanes)).sum},0⟩ := by
  rw [busAddsubComplex_eq_explicit lanes L m hn hv]
  exact busAddsub_sem_startup _ L m (bacr_nonempty lanes hn) (bacr_valid lanes hv)
    fuel T t ins tyA tyB x y ht hstart hwA hwB hx hy

/-- Every paired field decodes to its aligned, quantized and fitted sum or difference. -/
theorem busAddsubComplex_sem_decoded_after (lanes : List BusAddsubLane) (L : ℕ)
    (m : Bool) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t i : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (ht : t ≤ T) (hi : i < (busAddsubComplexLanes lanes).length) (hfill : L ≤ t)
    (hwA : tyA.w = (busAddsubWidthsA (busAddsubComplexLanes lanes)).sum)
    (hwB : tyB.w = (busAddsubWidthsB (busAddsubComplexLanes lanes)).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    let ls := busAddsubComplexLanes lanes
    (((Netlist.sem fuel (busAddsub (busAddsubComplexParams lanes L m)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => ofBits (ls[i]'hi).outputSigned (ls[i]'hi).outputWidth
        (field (busAddsubOutputWidths ls) v.bits i)) =
      some (fit (ls[i]'hi).overflow (ls[i]'hi).outputSigned (ls[i]'hi).outputWidth
        (requant (ls[i]'hi).quant.mode
          (addSubExact (ls[i]'hi).subtract (busAddsubFieldA ls (x (t-L)) i)
            (busAddsubFieldB ls (y (t-L)) i))
          (max (busAddsubFieldA ls (x (t-L)) i).ty.bp
               (busAddsubFieldB ls (y (t-L)) i).ty.bp) (ls[i]'hi).outputBp)) := by
  dsimp only
  rw [busAddsubComplex_eq_explicit lanes L m hn hv]
  exact busAddsub_sem_decoded_after _ L m (bacr_nonempty lanes hn) (bacr_valid lanes hv)
    fuel T t i ins tyA tyB x y ht hi hfill hwA hwB hx hy

/-- The public complex-mode output port agrees with the finite-prefix runner value. -/
theorem busAddsubComplex_out_value (lanes : List BusAddsubLane) (L : ℕ)
    (m : Bool) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busAddsubWidthsA (busAddsubComplexLanes lanes)).sum)
    (hwB : tyB.w = (busAddsubWidthsB (busAddsubComplexLanes lanes)).sum)
    (hx : ∀ s ≤ t, inp 1 s = some ⟨tyA,x s⟩) (hy : ∀ s ≤ t, inp 2 s = some ⟨tyB,y s⟩)
    (nl : Netlist BA) (hg : busAddsub (busAddsubComplexParams lanes L m) = .ok nl) :
    nl.out inp fuel 1 t = some (busAddsubOutput (busAddsubComplexLanes lanes) L x y t) := by
  apply busAddsub_out_value _ L m (bacr_nonempty lanes hn) (bacr_valid lanes hv)
    inp fuel t tyA tyB x y hwA hwB hx hy nl
  rw [← busAddsubComplex_eq_explicit lanes L m hn hv]
  exact hg


end Casper.Blocks
