/- Complex duplication and scalar broadcast used by butterfly bus_convert. -/
import CasperLean.Blocks.BusConvertOfGenerator

namespace Casper.Blocks
open Casper.HW Casper.Fixed Casper.Convert

/-- Full-length parameter vectors before the source's complex real/imag duplication. -/
def busConvertOfComplexParams (lanes : List BusConvertLane) (L : ℕ) (m : Bool) : BusConvertP :=
  {busConvertOfParams lanes L m with cmplx := true}

private theorem bvo_congr (p q : BusConvertP) (he : p.expand = q.expand)
    (hl : p.latency = q.latency) (hm : p.misc = q.misc) (ho : p.of = q.of) :
    busConvert p = busConvert q := by
  unfold busConvert
  rw [he,hl,hm,ho]

/-- The actual complex branch equals the explicit real/imag repeated lane list. -/
theorem busConvertOfComplex_eq (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) :
    busConvert (busConvertOfComplexParams lanes L m) =
      busConvert (busConvertOfParams (busConvertComplexLanes lanes) L m) := by
  apply bvo_congr
  · have h := busConvertComplexParams_expand lanes L m hn
    change (busConvertOfComplexParams lanes L m).expand =
      (busConvertOfParams (busConvertComplexLanes lanes) L m).expand at h
    exact h
  · rfl
  · rfl
  · rfl

private theorem bvo_complex_nonempty (lanes : List BusConvertLane) (hn : 0 < lanes.length) :
    0 < (busConvertComplexLanes lanes).length := by
  cases lanes with
  | nil => simp at hn
  | cons a as => simp [busConvertComplexLanes]

/-- The actual source complex generator reaches the cleaned paired-lane drawing. -/
theorem busConvertOfComplex_generate (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) :
    busConvert (busConvertOfComplexParams lanes L m) =
      .ok (busConvertOfDrawing (busConvertComplexLanes lanes) L m) := by
  rw [busConvertOfComplex_eq lanes L m hn]
  exact busConvertOf_generate _ L m (bvo_complex_nonempty lanes hn)

private theorem bvo_count_vector_vector_scalar (n : ℕ) (hn : 0 < n) (what : String) :
    compCount [n,n,1] what = .ok n := by
  by_cases h : n = 1
  · subst n
    simp [compCount,List.eraseDups_cons]
    rfl
  · have hgt : ¬ n ≤ 1 := by omega
    have hne : 1 ≠ n := Ne.symm h
    simp [compCount,List.eraseDups_cons,hne,hgt]
    rfl

/-- Uniform signed lane corresponding to one butterfly converter component. -/
def busConvertOfButterflyLane (wi wo : ℕ) (bpi bpo : ℤ) (q : BusConvertQuant) (o : Ovf) : BusConvertLane :=
  ⟨⟨wi,bpi,true⟩,wo,bpo,true,q,o⟩

/-- Exactly the scalar-broadcast, complex mask parameters emitted by butterfly. -/
def busConvertOfButterflyParams (n wi wo : ℕ) (bpi bpo : ℤ)
    (q : BusConvertQuant) (o : Ovf) (L : ℕ) : BusConvertP :=
  let l := busConvertOfButterflyLane wi wo bpi bpo q o
  ⟨List.replicate (2*n) (wi : ℤ),List.replicate (2*n) bpi,[1],true,
    [wo],[bpo],[1],[l.overflowCode],[q.code],L,false,true⟩

/-- Scalar mask broadcasting and complex expansion are exactly the source's
full-vector complex instance; all generated child errors remain unchanged. -/
theorem busConvertOfButterfly_eq (n wi wo : ℕ) (hn : 0 < n) (bpi bpo : ℤ)
    (q : BusConvertQuant) (o : Ovf) (L : ℕ) :
    busConvert (busConvertOfButterflyParams n wi wo bpi bpo q o L) =
      busConvert (busConvertOfComplexParams
        (List.replicate (2*n) (busConvertOfButterflyLane wi wo bpi bpo q o)) L false) := by
  let k := 2*n
  have hk : 0 < k := by dsimp [k]; omega
  have hr (v : ℤ) : repTo (List.replicate k v) k = .ok (List.replicate k v) :=
    repTo_of_length _ _ hk (by simp)
  apply bvo_congr
  · simp [BusConvertP.expand,busConvertOfButterflyParams,busConvertOfComplexParams,busConvertOfParams,
      busConvertParams,busConvertOfButterflyLane,BusConvertLane.outputTypeCode,k,Nat.ne_of_gt hn,
      bvo_count_vector_vector_scalar _ (by omega),compCount_three,compCount_five,
      repTo_singleton,hr,Bind.bind,Except.bind,pure,Except.pure]
  · rfl
  · rfl
  · rfl

/-- The butterfly mask reaches the actual cleaned drawing with four physical
component lanes per complex input. -/
theorem busConvertOfButterfly_generate (n wi wo : ℕ) (hn : 0 < n) (bpi bpo : ℤ)
    (q : BusConvertQuant) (o : Ovf) (L : ℕ) :
    busConvert (busConvertOfButterflyParams n wi wo bpi bpo q o L) =
      .ok (busConvertOfDrawing
        (busConvertComplexLanes (List.replicate (2*n) (busConvertOfButterflyLane wi wo bpi bpo q o))) L false) := by
  rw [busConvertOfButterfly_eq n wi wo hn bpi bpo q o L]
  exact busConvertOfComplex_generate _ L false (by simp; omega)

end Casper.Blocks
