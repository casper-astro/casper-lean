/- Parameter and field-order algebra for the generated complex conjugator. -/
import CasperLean.Blocks.ComplexConjProofs
import CasperLean.Blocks.MungeProofs
import CasperLean.Blocks.BusNegateBroadcastProofs
import CasperLean.Blocks.BusNegateOutputProofs

namespace Casper.Blocks
open Casper.HW Casper.Fixed

def complexConjFixedParams (n w : ℕ) (bp : ℤ) (L : ℕ) (o : Ovf) : ComplexConjP :=
  {nInputs := n,nBits := w,binPt := bp,latency := L,
   overflow := match o with | .wrap => "Wrap" | .saturate => "Saturate"}

def complexConjInputOrder (n : ℕ) : List ℕ :=
  (List.range n).map (2*·) ++ (List.range n).map (fun i => 2*i+1)

def complexConjOutputOrder (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun i => [i,n+i]

@[simp] theorem complexConjInputOrder_length (n : ℕ) :
    (complexConjInputOrder n).length = 2*n := by
  simp [complexConjInputOrder]
  omega

@[simp] theorem complexConjOutputOrder_length (n : ℕ) :
    (complexConjOutputOrder n).length = 2*n := by
  simp [complexConjOutputOrder,List.length_flatMap,List.map_const']
  omega

theorem complexConjInputOrder_valid (n q : ℕ) (hq : q ∈ complexConjInputOrder n) : q < 2*n := by
  simp only [complexConjInputOrder,List.mem_append,List.mem_map,List.mem_range] at hq
  rcases hq with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;> omega

theorem complexConjOutputOrder_valid (n q : ℕ) (hq : q ∈ complexConjOutputOrder n) : q < 2*n := by
  simp only [complexConjOutputOrder,List.mem_flatMap,List.mem_range,List.mem_cons,
    List.not_mem_nil,or_false] at hq
  rcases hq with ⟨i,hi,rfl|rfl⟩ <;> omega

theorem complexConjInputOrder_cast (n : ℕ) :
    (complexConjInputOrder n).map (fun q => (q : ℤ)) = complexConjOrderIn n := by
  simp [complexConjInputOrder,complexConjOrderIn,← List.map_eq_flatMap,List.map_map,Function.comp_def]

theorem complexConjOutputOrder_cast (n : ℕ) :
    (complexConjOutputOrder n).map (fun q => (q : ℤ)) = complexConjOrderOut n := by
  simp [complexConjOutputOrder,complexConjOrderOut,← List.map_eq_flatMap,
    List.map_flatMap]

theorem munge_uniform_widths (n w : ℕ) (order : List ℕ)
    (ho : ∀ q ∈ order, q < n) :
    Casper.Munge.outWidths (List.replicate n w) order = List.replicate order.length w := by
  apply List.map_eq_replicate_iff.mpr
  intro q hq
  simp [ho q hq]

@[simp] theorem complexConjInput_selected_width (n w : ℕ) :
    mungeSelectedWidth (List.replicate (2*n) w) (complexConjInputOrder n) = 2*n*w := by
  simp [mungeSelectedWidth,munge_uniform_widths _ _ _ (complexConjInputOrder_valid n)]

@[simp] theorem complexConjOutput_selected_width (n w : ℕ) :
    mungeSelectedWidth (List.replicate (2*n) w) (complexConjOutputOrder n) = 2*n*w := by
  simp [mungeSelectedWidth,munge_uniform_widths _ _ _ (complexConjOutputOrder_valid n)]

/-- The finite-width, nonempty generator equation for both supported overflow modes. -/
theorem complexConj_fixed_generate (n w : ℕ) (hn : 0 < n) (bp : ℤ) (L : ℕ) (o : Ovf) :
    complexConj (complexConjFixedParams n w bp L o) =
      .ok (complexConjRaw (complexConjFixedParams n w bp L o)
        (BusNegateLane.overflowCode ⟨w,bp,o⟩)) := by
  cases o
  · exact complexConj_generate_wrap _ hn rfl
  · exact complexConj_generate_saturate _ hn rfl

theorem complexConj_fixed_munge_params (n w : ℕ) (bp : ℤ) (L : ℕ) (o : Ovf)
    (order : List ℕ) :
    (⟨2*n,complexConjWidths (complexConjFixedParams n w bp L o),
      order.map (fun q => (q : ℤ)),.unsigned,0⟩ : MungeP) =
      mungeParams (List.replicate (2*n) w) order .unsigned 0 := by
  simp [complexConjWidths,complexConjFixedParams,complexConjWidth,mungeParams,
    ← List.map_eq_flatMap]

theorem complexConj_fixed_negate_generate (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (L : ℕ) (o : Ovf) :
    busNegate
      {nBitsIn := List.replicate n (complexConjWidth (complexConjFixedParams n w bp L o)),
       binPtIn := [complexConjBp (complexConjFixedParams n w bp L o)],
       cmplx := false, overflow := [BusNegateLane.overflowCode ⟨w,bp,o⟩],
       misc := false, latency := L} =
      .ok (busNegateDrawing (List.replicate n ⟨w,bp,o⟩) L false) := by
  exact busNegate_uniform_generate n w hn hw bp hbp o L false

end Casper.Blocks
