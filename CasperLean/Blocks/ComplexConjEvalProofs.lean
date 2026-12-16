/- Arithmetic composition through every actual child runner in complex_conj. -/
import CasperLean.Blocks.ComplexConjValues
import CasperLean.Blocks.MungeRunProofs
import CasperLean.Blocks.BusNegateRunProofs
import CasperLean.Blocks.BusExpandEqualRunProofs
import CasperLean.Blocks.FFTPlumbingRunProofs
import CasperLean.Core.LibraryStreamLemmas

namespace Casper.Blocks
open Casper.HW Casper.Fixed

private abbrev cc (n w : ℕ) (bp : ℤ) (L : ℕ) (o : Ovf) : Netlist ComplexConjV :=
  complexConjRaw (complexConjFixedParams n w bp L o) (BusNegateLane.overflowCode ⟨w,bp,o⟩)

private theorem cc_widths_pos (n w : ℕ) (hw : 0 < w) :
    ∀ v ∈ List.replicate (2*n) w, 0 < v := by
  intro v hv
  have he := (List.mem_replicate.mp hv).2
  simpa [he] using hw

private theorem cc_eval_input (n w : ℕ) (bp : ℤ) (L : ℕ) (o : Ovf)
    (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (cc n w bp L o).eval inp (f+1) t .z 1 = inp 1 t := by
  apply Netlist.eval_inport
  simp [cc,complexConjRaw,Netlist.prim]

private theorem cc_eval_group (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (L : ℕ) (o : Ovf) (inp : ℕ → ℕ → Option TV)
    (ty : Ty) (x : ℕ) (hwidth : ty.w = 2*n*w) (f t : ℕ)
    (hx : inp 1 t = some ⟨ty,x⟩) :
    (cc n w bp L o).eval inp (f+2) t .mungeIn 1 = some (complexConjGrouped n w x) := by
  have hp : (cc n w bp L o).prim .mungeIn =
      some (complexConjMunge (complexConjFixedParams n w bp L o) (complexConjOrderIn n)) := by
    simp [cc,complexConjRaw,complexConjFixedParams,Netlist.prim]
  apply Netlist.eval_lib_unary_value _ inp hp (s := .z) (q := 1)
    (by simp [cc,complexConjRaw,Netlist.driver]) (f+1) t 1 ⟨ty,x⟩ _
  · rw [cc_eval_input,hx]
  · intro ins hins
    change ((Netlist.sem 64 (munge
      ⟨2*n,complexConjWidths (complexConjFixedParams n w bp L o),complexConjOrderIn n,.unsigned,0⟩)
      ins t)[0]?.bind (·[t]?)).getD none = _
    rw [← complexConjInputOrder_cast,complexConj_fixed_munge_params]
    exact munge_positive_sem_value _ _ .unsigned 0 (by simp; omega) (cc_widths_pos n w hw)
      (by simpa using complexConjInputOrder_valid n)
      (by simp only [complexConjInput_selected_width]; positivity) (by simp; omega)
      64 t t ins ⟨ty,x⟩ (by simpa using hwidth) hins (Nat.le_refl t)

private theorem cc_eval_half (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (L : ℕ) (o : Ovf) (inp : ℕ → ℕ → Option TV)
    (ty : Ty) (x : ℕ) (hwidth : ty.w = 2*n*w) (f t q : ℕ) (hq : q < 2)
    (hx : inp 1 t = some ⟨ty,x⟩) :
    (cc n w bp L o).eval inp (f+3) t .split (q+1) =
      some ⟨{w := n*w},complexConjHalf n w x q⟩ := by
  have hp : (cc n w bp L o).prim .split =
      some (complexConjSplit (complexConjFixedParams n w bp L o)) := by
    simp [cc,complexConjRaw,Netlist.prim]
  apply Netlist.eval_lib_unary_value _ inp hp (s := .mungeIn) (q := 1)
    (by simp [cc,complexConjRaw,Netlist.driver]) (f+2) t (q+1) _ _
  · exact cc_eval_group n w hn hw bp L o inp ty x hwidth f t hx
  · intro ins hins
    have h := busExpandEqual_sem_value 2 (n*w) 0 false (by omega)
      (by positivity) (by positivity) q 64 t t hq (Nat.le_refl t) ins
      (complexConjGrouped n w x) (by simp [Nat.mul_assoc]) hins
    simpa [complexConjSplit,complexConjFixedParams,complexConjWidth,
      Nat.mul_comm,Int.mul_comm,complexConjHalf] using h

private theorem cc_eval_real (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (L : ℕ) (o : Ovf) (inp : ℕ → ℕ → Option TV)
    (ty : Ty) (x : ℕ → ℕ) (hwidth : ty.w = 2*n*w) (f t : ℕ)
    (hx : ∀ s, inp 1 s = some ⟨ty,x s⟩) :
    (cc n w bp L o).eval inp (f+4) t .realDelay 1 = some (complexConjRealOutput n w L x t) := by
  apply Netlist.eval_delay_delayed _ inp (s := .split) (q := 1) (r := true)
    (by simp [cc,complexConjRaw,complexConjFixedParams,Netlist.prim])
    (by simp [cc,complexConjRaw,Netlist.driver]) (f+3)
  intro s
  exact cc_eval_half n w hn hw bp L o inp ty (x s) hwidth f s 0 (by omega) (hx s)

private theorem cc_eval_imag (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (L : ℕ) (o : Ovf) (inp : ℕ → ℕ → Option TV)
    (ty : Ty) (x : ℕ → ℕ) (hwidth : ty.w = 2*n*w) (f t : ℕ)
    (hx : ∀ s, inp 1 s = some ⟨ty,x s⟩) :
    (cc n w bp L o).eval inp (f+4) t .imagNegate 1 =
      some (complexConjImagOutput n w bp L o x t) := by
  have hp : (cc n w bp L o).prim .imagNegate =
      some (complexConjNegate (complexConjFixedParams n w bp L o)
        (BusNegateLane.overflowCode ⟨w,bp,o⟩)) := by
    simp [cc,complexConjRaw,Netlist.prim]
  apply Netlist.eval_lib_prefix_values _ inp hp (f+3) t 1
    (fun _ s => ⟨{w := n*w},complexConjHalf n w (x s) 1⟩)
  · intro j hj s hs
    have hj0 : j = 0 := by simpa [complexConjNegate] using hj
    subst j
    simp only [show (cc n w bp L o).driver .imagNegate 1 = some (.split,2) by
      simp [cc,complexConjRaw,Netlist.driver]]
    exact cc_eval_half n w hn hw bp L o inp ty (x s) hwidth f s 1 (by omega) (hx s)
  · intro ins hins
    change ((Netlist.sem 64 (busNegate
      {nBitsIn := List.replicate n (w : ℤ), binPtIn := [bp],cmplx := false,
       overflow := [BusNegateLane.overflowCode ⟨w,bp,o⟩], misc := false,latency := L})
      ins t)[0]?.bind (·[t]?)).getD none = _
    rw [busNegate_uniform_eq n w hn bp o L false]
    have hv : ∀ l ∈ List.replicate n (⟨w,bp,o⟩ : BusNegateLane), l.Valid := by
      intro l hl
      have he : l = ⟨w,bp,o⟩ := (List.mem_replicate.mp hl).2
      subst l
      exact ⟨hw,hbp⟩
    exact busNegate_sem_value _ L false (by simpa using hn) hv 64 t t ins {w := n*w}
      (fun s => complexConjHalf n w (x s) 1) (Nat.le_refl t)
      (by simp [busNegateWidths]) (hins 0 (by simp))

private theorem cc_eval_join (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (L : ℕ) (o : Ovf) (inp : ℕ → ℕ → Option TV)
    (ty : Ty) (x : ℕ → ℕ) (hwidth : ty.w = 2*n*w) (f t : ℕ)
    (hx : ∀ s, inp 1 s = some ⟨ty,x s⟩) :
    (cc n w bp L o).eval inp (f+5) t .join 1 = some (complexConjJoined n w bp L o x t) := by
  have hp : (cc n w bp L o).prim .join = some complexConjJoin := by
    simp [cc,complexConjRaw,Netlist.prim]
  apply Netlist.eval_lib_binary_value _ inp hp (s₁ := .realDelay) (s₂ := .imagNegate)
    (q₁ := 1) (q₂ := 1)
    (by simp [cc,complexConjRaw,Netlist.driver])
    (by simp [cc,complexConjRaw,Netlist.driver]) (f+4) t 1 _ _ _
  · exact cc_eval_real n w hn hw bp L o inp ty x hwidth f t hx
  · exact cc_eval_imag n w hn hw bp hbp L o inp ty x hwidth f t hx
  · intro ins ha hb
    have h := busCreate_two_sem_value 64 t t ins
      (complexConjRealOutput n w L x t) (complexConjImagOutput n w bp L o x t)
      (Nat.le_refl t) ha hb
    simpa [complexConjJoin,complexConjJoined,complexConjRealOutput,show n*w+n*w = 2*n*w by ring]
      using h

private theorem cc_eval_output_munge (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (L : ℕ) (o : Ovf) (inp : ℕ → ℕ → Option TV)
    (ty : Ty) (x : ℕ → ℕ) (hwidth : ty.w = 2*n*w) (f t : ℕ)
    (hx : ∀ s, inp 1 s = some ⟨ty,x s⟩) :
    (cc n w bp L o).eval inp (f+6) t .mungeOut 1 = some (complexConjOutput n w bp L o x t) := by
  have hp : (cc n w bp L o).prim .mungeOut =
      some (complexConjMunge (complexConjFixedParams n w bp L o) (complexConjOrderOut n)) := by
    simp [cc,complexConjRaw,complexConjFixedParams,Netlist.prim]
  apply Netlist.eval_lib_unary_value _ inp hp (s := .join) (q := 1)
    (by simp [cc,complexConjRaw,Netlist.driver]) (f+5) t 1 _ _
  · exact cc_eval_join n w hn hw bp hbp L o inp ty x hwidth f t hx
  · intro ins hins
    change ((Netlist.sem 64 (munge
      ⟨2*n,complexConjWidths (complexConjFixedParams n w bp L o),complexConjOrderOut n,.unsigned,0⟩)
      ins t)[0]?.bind (·[t]?)).getD none = _
    rw [← complexConjOutputOrder_cast,complexConj_fixed_munge_params]
    exact munge_positive_sem_value _ _ .unsigned 0 (by simp; omega) (cc_widths_pos n w hw)
      (by simpa using complexConjOutputOrder_valid n)
      (by simp only [complexConjOutput_selected_width]; positivity) (by simp; omega)
      64 t t ins (complexConjJoined n w bp L o x t) (by simp [complexConjJoined]) hins (Nat.le_refl t)

/-- The actual generated fixed-point conjugator, including both actual munge
runners, the splitter, the signed-negation runner and final packer. -/
theorem complexConj_eval (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (L : ℕ) (o : Ovf) (inp : ℕ → ℕ → Option TV)
    (ty : Ty) (x : ℕ → ℕ) (hwidth : ty.w = 2*n*w)
    (hx : ∀ s, inp 1 s = some ⟨ty,x s⟩) (f t : ℕ) (hf : 7 ≤ f)
    (nl : Netlist ComplexConjV)
    (hg : complexConj (complexConjFixedParams n w bp L o) = .ok nl) :
    nl.eval inp f t .out 1 = some (complexConjOutput n w bp L o x t) := by
  rw [complexConj_fixed_generate n w hn bp L o] at hg
  cases Except.ok.inj hg
  obtain ⟨g,rfl⟩ : ∃ g, f = g+7 := ⟨f-7,by omega⟩
  rw [Netlist.eval_outport _ inp
    (show (cc n w bp L o).prim .out = some (.outport 1) by simp [cc,complexConjRaw,Netlist.prim])
    (show (cc n w bp L o).driver .out 1 = some (.mungeOut,1) by simp [cc,complexConjRaw,Netlist.driver])]
  exact cc_eval_output_munge n w hn hw bp hbp L o inp ty x hwidth g t hx

theorem complexConj_correct (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (L : ℕ) (o : Ovf) (inp : ℕ → ℕ → Option TV)
    (ty : Ty) (x : ℕ → ℕ) (hwidth : ty.w = 2*n*w)
    (hx : ∀ s, inp 1 s = some ⟨ty,x s⟩) (f : ℕ) (hf : 7 ≤ f) :
    ∃ nl, complexConj (complexConjFixedParams n w bp L o) = .ok nl ∧
      ∀ t, nl.eval inp f t .out 1 = some (complexConjOutput n w bp L o x t) := by
  refine ⟨cc n w bp L o,complexConj_fixed_generate n w hn bp L o,?_⟩
  intro t
  exact complexConj_eval n w hn hw bp hbp L o inp ty x hwidth hx f t hf _
    (complexConj_fixed_generate n w hn bp L o)

end Casper.Blocks
