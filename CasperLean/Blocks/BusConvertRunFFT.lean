/- Exact no-flag converter masks used by general twiddle and butterfly normalizers. -/
import CasperLean.Blocks.BusConvertRunBroadcast

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- General twiddle's input width/BP and output width/BP, as in its child mask. -/
def busConvertTwiddleParams (n iw cw : ℕ) (bp : ℤ) (q : BusConvertQuant) (o : Ovf) (L : ℕ) : BusConvertP :=
  ⟨List.replicate n ((iw : ℤ)+(cw : ℤ)+1),[bp+(cw : ℤ)-1],[1],true,
    [(iw : ℤ)+1],[bp],[1],[(busConvertUniformLane 0 0 0 0 true true q o).overflowCode],
    [q.code],L,true,false⟩

/-- Twiddle's singleton binary point is the scalar-broadcast source form. -/
theorem busConvertTwiddleParams_eq (n iw cw : ℕ) (bp : ℤ) (q : BusConvertQuant) (o : Ovf) (L : ℕ) :
    busConvertTwiddleParams n iw cw bp q o L =
      busConvertUniformComplexParams n (iw+cw+1) (iw+1) (bp+cw-1) bp true true q o L true false := by
  simp [busConvertTwiddleParams,busConvertUniformComplexParams,busConvertUniformLane,
    BusConvertLane.outputTypeCode,BusConvertLane.overflowCode]

/-- Exact actual child runner for twiddle's source converter mask. -/
theorem busConvertTwiddle_sem (n iw cw : ℕ) (hn : 0 < n) (bp : ℤ)
    (q : BusConvertQuant) (o : Ovf) (L fuel T : ℕ) (ins : Array BusConvertRunStream) :
    Netlist.sem fuel (busConvert (busConvertTwiddleParams n iw cw bp q o L)) ins T =
      busConvertRunStreams (busConvertUniformRealLanes n (iw+cw+1) (iw+1) (bp+cw-1) bp true true q o) L true ins T := by
  rw [busConvertTwiddleParams_eq]
  exact busConvertUniformComplex_sem n _ _ hn _ _ true true q o L true false fuel T ins

/-- Twiddle's data child converts each complex component with configured latency. -/
theorem busConvertTwiddle_sem_value (n iw cw : ℕ) (hn : 0 < n) (bp : ℤ)
    (hbi : bp+cw-1 ≤ ((iw+cw+1 : ℕ) : ℤ)) (hbo : bp ≤ ((iw+1 : ℕ) : ℤ))
    (q : BusConvertQuant) (o : Ovf) (L fuel T t : ℕ) (ins : Array BusConvertRunStream)
    (ty : Ty) (x : ℕ → ℕ) (ht : t ≤ T) (hw : ty.w = 2*n*(iw+cw+1))
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busConvert (busConvertTwiddleParams n iw cw bp q o L)) ins T)[0]?.bind (·[t]?)).getD none =
      some (busConvertOutput (busConvertUniformRealLanes n (iw+cw+1) (iw+1) (bp+cw-1) bp true true q o) L x t) := by
  rw [busConvertTwiddleParams_eq]
  exact busConvertUniformComplex_sem_value n _ _ hn (by omega) (by omega) _ _ hbi hbo
    true true q o L true false fuel T t ins ty x ht hw hx

/-- Twiddle's misc child is delayed by the conversion latency independently. -/
theorem busConvertTwiddle_sem_misc_value (n iw cw : ℕ) (hn : 0 < n) (bp : ℤ)
    (q : BusConvertQuant) (o : Ovf) (L fuel T t : ℕ) (ins : Array BusConvertRunStream)
    (ty : Ty) (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busConvert (busConvertTwiddleParams n iw cw bp q o L)) ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L 0 x t⟩ := by
  rw [busConvertTwiddleParams_eq]
  exact busConvertUniformComplex_sem_misc_value n _ _ hn _ _ true true q o L false fuel T t ins ty x ht hx

/-- Butterfly's shift normalizers use repeated input BPs, no misc and zero latency. -/
def busConvertButterflyNormParams (n wi wo : ℕ) (bpi bpo : ℤ) : BusConvertP :=
  ⟨List.replicate (2*n) (wi : ℤ),List.replicate (2*n) bpi,[1],true,
    [wo],[bpo],[1],[0],[0],0,false,false⟩

theorem busConvertButterflyNormParams_eq (n wi wo : ℕ) (bpi bpo : ℤ) :
    busConvertButterflyNormParams n wi wo bpi bpo =
      busConvertUniformComplexParams (2*n) wi wo bpi bpo true true .truncate .wrap 0 false true := by
  rfl

/-- Exact source normalizer runner, with four physical components per original input. -/
theorem busConvertButterflyNorm_sem (n wi wo : ℕ) (hn : 0 < n) (bpi bpo : ℤ)
    (fuel T : ℕ) (ins : Array BusConvertRunStream) :
    Netlist.sem fuel (busConvert (busConvertButterflyNormParams n wi wo bpi bpo)) ins T =
      busConvertRunStreams (busConvertUniformRealLanes (2*n) wi wo bpi bpo true true .truncate .wrap) 0 false ins T := by
  rw [busConvertButterflyNormParams_eq]
  exact busConvertUniformComplex_sem (2*n) wi wo (by omega) bpi bpo true true .truncate .wrap 0 false true fuel T ins

/-- The actual normalizer's per-component truncate-and-wrap result. -/
theorem busConvertButterflyNorm_sem_field (n wi wo : ℕ) (hn : 0 < n)
    (hwi : 0 < wi) (hwo : 0 < wo) (bpi bpo : ℤ) (hbi : bpi ≤ wi) (hbo : bpo ≤ wo)
    (fuel T t i : ℕ) (ins : Array BusConvertRunStream) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hi : i < 4*n) (hw : ty.w = 4*n*wi)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (((Netlist.sem fuel (busConvert (busConvertButterflyNormParams n wi wo bpi bpo)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => field (List.replicate (4*n) wo) v.bits i) =
    some (toBits wo (fit .wrap true wo
      (requant .truncate (ofBits true wi (field (List.replicate (4*n) wi) (x t) i)) bpi bpo))) := by
  rw [busConvertButterflyNormParams_eq]
  have h := busConvertUniformComplex_sem_field (2*n) wi wo (by omega) hwi hwo bpi bpo hbi hbo
    true true .truncate .wrap 0 false true fuel T t i ins ty x ht (by omega) (by simpa only [show 2*(2*n) = 4*n by omega] using hw) hx
  simpa [show 2*(2*n) = 4*n by omega,delayed,BusConvertQuant.mode] using h

end Casper.Blocks
