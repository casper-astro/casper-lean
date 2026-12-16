/- Finite-prefix arithmetic corollaries for the actual conjugator runner. -/
import CasperLean.Blocks.ComplexConjRunCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem ccrSample_default (raw : Array (Array (Option TV))) (T q t : ℕ) :
    ((raw[q]?).getD (complexConjRunNone T))[t]?.getD none = (raw[q]?.bind (·[t]?)).getD none := by
  cases raw[q]? with
  | none => by_cases ht : t < T+1 <;> simp [complexConjRunNone,ht]
  | some _ => rfl

private theorem ccrInput_value (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    (complexConjRunInput ins T)[t]?.getD none = (ins[0]?.bind (·[t]?)).getD none := by
  simp [complexConjRunInput,show t < T+1 by omega]

private theorem ccrWidths_pos (n w : ℕ) (hw : 0 < w) :
    ∀ v ∈ List.replicate (2*n) w, 0 < v := by
  intro v hv
  have he := (List.mem_replicate.mp hv).2
  simpa [he] using hw

private theorem ccrGroup_value (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (L : ℕ) (o : Ovf) (ins : Array (Array (Option TV))) (T t : ℕ)
    (ty : Ty) (x : ℕ) (hwidth : ty.w = 2*n*w) (ht : t ≤ T)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some ⟨ty,x⟩) :
    (complexConjRunGroup (complexConjFixedParams n w bp L o) ins T)[t]?.getD none =
      some (complexConjGrouped n w x) := by
  rw [complexConjRunGroup,ccrSample_default]
  change ((Netlist.sem 64 (munge
      ⟨2*n,complexConjWidths (complexConjFixedParams n w bp L o),
        complexConjOrderIn n,.unsigned,0⟩)
      #[complexConjRunInput ins T] T)[0]?.bind (·[t]?)).getD none = _
  rw [← complexConjInputOrder_cast,complexConj_fixed_munge_params]
  apply munge_positive_sem_value _ _ .unsigned 0 (by simp; omega) (ccrWidths_pos n w hw)
    (by simpa using complexConjInputOrder_valid n)
    (by simp only [complexConjInput_selected_width]; positivity) (by simp; omega)
    64 T t #[complexConjRunInput ins T] ⟨ty,x⟩ (by simpa using hwidth) _ ht
  simpa [ccrInput_value ins T t ht] using hx

private theorem ccrHalf_value (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (L : ℕ) (o : Ovf) (ins : Array (Array (Option TV))) (T t q : ℕ)
    (ty : Ty) (x : ℕ) (hwidth : ty.w = 2*n*w) (ht : t ≤ T) (hq : q < 2)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some ⟨ty,x⟩) :
    (complexConjRunHalf (complexConjFixedParams n w bp L o) ins T q)[t]?.getD none =
      some ⟨{w := n*w},complexConjHalf n w x q⟩ := by
  rw [complexConjRunHalf,ccrSample_default]
  have h := busExpandEqual_sem_value 2 (n*w) 0 false (by omega)
    (by positivity) (by positivity) q 64 T t hq ht #[complexConjRunGroup (complexConjFixedParams n w bp L o) ins T]
    (complexConjGrouped n w x) (by simp [Nat.mul_assoc])
    (by simpa using ccrGroup_value n w hn hw bp L o ins T t ty x hwidth ht hx)
  simpa [complexConjFixedParams,complexConjWidth,Nat.mul_comm,Int.mul_comm,complexConjHalf] using h

private theorem ccrReal_value (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (L : ℕ) (o : Ovf) (ins : Array (Array (Option TV))) (T t : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (hwidth : ty.w = 2*n*w) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (complexConjRunReal (complexConjFixedParams n w bp L o) ins T)[t]?.getD none =
      some (complexConjRealOutput n w L x t) := by
  have hh : ∀ s ≤ T,
      (complexConjRunHalf (complexConjFixedParams n w bp L o) ins T 0)[s]?.getD none =
        some ⟨{w := n*w},complexConjHalf n w (x s) 0⟩ := by
    intro s hs
    exact ccrHalf_value n w hn hw bp L o ins T s 0 ty (x s) hwidth hs (by omega) (hx s hs)
  simp only [complexConjFixedParams] at hh
  by_cases hle : L ≤ t
  · have hs : t-L ≤ T := by omega
    simp [complexConjRunReal,complexConjFixedParams,show t < T+1 by omega,
      hh t ht,hh (t-L) hs,hle,complexConjRealOutput,delayed]
  · simp [complexConjRunReal,complexConjFixedParams,show t < T+1 by omega,
      hh t ht,hle,complexConjRealOutput,delayed]

private theorem ccrImag_value (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (L : ℕ) (o : Ovf) (ins : Array (Array (Option TV))) (T t : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (hwidth : ty.w = 2*n*w) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (complexConjRunImag (complexConjFixedParams n w bp L o) (BusNegateLane.overflowCode ⟨w,bp,o⟩) ins T)[t]?.getD none =
      some (complexConjImagOutput n w bp L o x t) := by
  rw [complexConjRunImag,ccrSample_default]
  change ((Netlist.sem 64 (busNegate
      {nBitsIn := List.replicate n (w : ℤ),binPtIn := [bp],cmplx := false,
       overflow := [BusNegateLane.overflowCode ⟨w,bp,o⟩],misc := false,latency := L})
      #[complexConjRunHalf (complexConjFixedParams n w bp L o) ins T 1] T)[0]?.bind (·[t]?)).getD none = _
  rw [busNegate_uniform_eq n w hn bp o L false]
  have hv : ∀ l ∈ List.replicate n (⟨w,bp,o⟩ : BusNegateLane), l.Valid := by
    intro l hl
    have he : l = ⟨w,bp,o⟩ := (List.mem_replicate.mp hl).2
    subst l
    exact ⟨hw,hbp⟩
  apply busNegate_sem_value _ L false (by simpa using hn) hv 64 T t _ {w := n*w}
    (fun s => complexConjHalf n w (x s) 1) ht (by simp [busNegateWidths])
  intro s hs
  simpa using ccrHalf_value n w hn hw bp L o ins T s 1 ty (x s) hwidth hs (by omega) (hx s hs)

private theorem ccrJoin_value (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (L : ℕ) (o : Ovf) (ins : Array (Array (Option TV))) (T t : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (hwidth : ty.w = 2*n*w) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (complexConjRunJoin (complexConjFixedParams n w bp L o) (BusNegateLane.overflowCode ⟨w,bp,o⟩) ins T)[t]?.getD none =
      some (complexConjJoined n w bp L o x t) := by
  rw [complexConjRunJoin,ccrSample_default]
  have h := busCreate_two_sem_value 64 T t
    #[complexConjRunReal (complexConjFixedParams n w bp L o) ins T,
      complexConjRunImag (complexConjFixedParams n w bp L o) (BusNegateLane.overflowCode ⟨w,bp,o⟩) ins T]
    (complexConjRealOutput n w L x t) (complexConjImagOutput n w bp L o x t) ht
    (by simpa using ccrReal_value n w hn hw bp L o ins T t ty x hwidth ht hx)
    (by simpa using ccrImag_value n w hn hw bp hbp L o ins T t ty x hwidth ht hx)
  simpa [complexConjJoined,complexConjRealOutput,show n*w+n*w = 2*n*w by ring] using h

private theorem ccrOutput_value (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (L : ℕ) (o : Ovf) (ins : Array (Array (Option TV))) (T t : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (hwidth : ty.w = 2*n*w) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (complexConjRunStream (complexConjFixedParams n w bp L o) (BusNegateLane.overflowCode ⟨w,bp,o⟩) ins T)[t]?.getD none =
      some (complexConjOutput n w bp L o x t) := by
  rw [complexConjRunStream,ccrSample_default]
  change ((Netlist.sem 64 (munge
      ⟨2*n,complexConjWidths (complexConjFixedParams n w bp L o),
        complexConjOrderOut n,.unsigned,0⟩)
      #[complexConjRunJoin (complexConjFixedParams n w bp L o)
        (BusNegateLane.overflowCode ⟨w,bp,o⟩) ins T] T)[0]?.bind (·[t]?)).getD none = _
  rw [← complexConjOutputOrder_cast,complexConj_fixed_munge_params]
  apply munge_positive_sem_value _ _ .unsigned 0 (by simp; omega) (ccrWidths_pos n w hw)
    (by simpa using complexConjOutputOrder_valid n)
    (by simp only [complexConjOutput_selected_width]; positivity) (by simp; omega)
    64 T t _ (complexConjJoined n w bp L o x t) (by simp [complexConjJoined]) _ ht
  simpa using ccrJoin_value n w hn hw bp hbp L o ins T t ty x hwidth ht hx

/-- The actual generated and cleaned fixed-point drawing runs its hierarchical
children on the complete optional input streams. No input values or types are
assumed, and each child call is its original runner semantics. -/
theorem complexConj_run (n w : ℕ) (hn : 0 < n) (bp : ℤ) (L : ℕ) (o : Ovf)
    (ins : Array (Array (Option TV))) (T : ℕ) (nl : Netlist ComplexConjV)
    (hg : complexConj (complexConjFixedParams n w bp L o) = .ok nl) :
    nl.run ins T = #[complexConjRunStream (complexConjFixedParams n w bp L o)
      (BusNegateLane.overflowCode ⟨w,bp,o⟩) ins T] := by
  rw [complexConj_fixed_generate n w hn bp L o] at hg
  cases Except.ok.inj hg
  exact complexConjRaw_run _ _ ins T

/-- The generated library semantics returns the actual enclosing run stream. -/
theorem complexConj_sem (n w : ℕ) (hn : 0 < n) (bp : ℤ) (L : ℕ) (o : Ovf)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (complexConj (complexConjFixedParams n w bp L o)) ins T =
      #[complexConjRunStream (complexConjFixedParams n w bp L o)
        (BusNegateLane.overflowCode ⟨w,bp,o⟩) ins T] := by
  rw [complexConj_fixed_generate n w hn bp L o]
  exact complexConjRaw_run _ _ ins T

/-- On a present, fixed-width finite prefix, the actual generated runner gives
the packed conjugate, including zero startup. Raw input bits need not fit. -/
theorem complexConj_sem_value (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (L : ℕ) (o : Ovf) (fuel T t : ℕ)
    (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (hwidth : ty.w = 2*n*w) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (complexConj (complexConjFixedParams n w bp L o)) ins T)[0]?.bind
      (·[t]?)).getD none = some (complexConjOutput n w bp L o x t) := by
  rw [complexConj_sem n w hn bp L o fuel T ins]
  simpa using ccrOutput_value n w hn hw bp hbp L o ins T t ty x hwidth ht hx

/-- Input array built by `Netlist.out` for the conjugator's single inport. -/
def complexConjOutInputs (inp : ℕ → ℕ → Option TV) (T : ℕ) : Array (Array (Option TV)) :=
  #[(List.range (T+1)).toArray.map (inp 1)]

/-- The optimized out interface of the raw actual drawing uses its actual runner. -/
theorem complexConjRaw_out (p : ComplexConjP) (code : ℤ)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) :
    (complexConjRaw p code).out inp fuel 1 t =
      (complexConjRunStream p code (complexConjOutInputs inp t) t)[t]?.getD none := by
  have h : (complexConjRaw p code).out inp fuel 1 t =
      (((complexConjRaw p code).run (complexConjOutInputs inp t) t)[0]?.bind (·[t]?)).getD none := by
    simp [Netlist.out,complexConjRaw,complexConjMunge,complexConjSplit,
      complexConjNegate,complexConjJoin,complexConjOutInputs]
  rw [h,complexConjRaw_run]
  simp

/-- Arbitrary optional, type-varying inputs through the generated public port. -/
theorem complexConj_out (n w : ℕ) (hn : 0 < n) (bp : ℤ) (L : ℕ) (o : Ovf)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (nl : Netlist ComplexConjV)
    (hg : complexConj (complexConjFixedParams n w bp L o) = .ok nl) :
    nl.out inp fuel 1 t =
      (complexConjRunStream (complexConjFixedParams n w bp L o)
        (BusNegateLane.overflowCode ⟨w,bp,o⟩) (complexConjOutInputs inp t) t)[t]?.getD none := by
  rw [complexConj_fixed_generate n w hn bp L o] at hg
  cases Except.ok.inj hg
  exact complexConjRaw_out _ _ inp fuel t

/-- The public output port returns the packed conjugate on a finite prefix. -/
theorem complexConj_out_value (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (L : ℕ) (o : Ovf) (inp : ℕ → ℕ → Option TV)
    (ty : Ty) (x : ℕ → ℕ) (hwidth : ty.w = 2*n*w) (fuel t : ℕ)
    (hx : ∀ s ≤ t, inp 1 s = some ⟨ty,x s⟩) (nl : Netlist ComplexConjV)
    (hg : complexConj (complexConjFixedParams n w bp L o) = .ok nl) :
    nl.out inp fuel 1 t = some (complexConjOutput n w bp L o x t) := by
  rw [complexConj_fixed_generate n w hn bp L o] at hg
  cases Except.ok.inj hg
  rw [complexConjRaw_out]
  apply ccrOutput_value n w hn hw bp hbp L o _ t t ty x hwidth (Nat.le_refl t)
  intro s hs
  simpa [complexConjOutInputs,show s < t+1 by omega] using hx s hs

/-- Each real component of the actual runner survives its matching delay. -/
theorem complexConj_sem_real_field (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (L : ℕ) (o : Ovf) (fuel T t q : ℕ)
    (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (hwidth : ty.w = 2*n*w) (ht : t ≤ T) (hq : q < n)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (((Netlist.sem fuel (complexConj (complexConjFixedParams n w bp L o)) ins T)[0]?.bind
      (·[t]?)).getD none).map (fun v => Casper.field (List.replicate (2*n) w) v.bits (2*q)) =
      some (delayed L 0 (fun s => Casper.field (List.replicate (2*n) w) (x s) (2*q)) t) := by
  rw [complexConj_sem_value n w hn hw bp hbp L o fuel T t ins ty x hwidth ht hx]
  simp only [Option.map_some,complexConjOutput_real_field n w bp L o x t q hq]

/-- Each imaginary component of the actual runner is signed-negated, fitted
with the selected wrap or saturation rule, and delayed. -/
theorem complexConj_sem_imag_field (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (L : ℕ) (o : Ovf) (fuel T t q : ℕ)
    (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (hwidth : ty.w = 2*n*w) (ht : t ≤ T) (hq : q < n)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (((Netlist.sem fuel (complexConj (complexConjFixedParams n w bp L o)) ins T)[0]?.bind
      (·[t]?)).getD none).map (fun v => Casper.field (List.replicate (2*n) w) v.bits (2*q+1)) =
      some (delayed L 0 (fun s => toBits w (fit o true w
        (-ofBits true w (Casper.field (List.replicate (2*n) w) (x s) (2*q+1))))) t) := by
  rw [complexConj_sem_value n w hn hw bp hbp L o fuel T t ins ty x hwidth ht hx]
  simp only [Option.map_some,complexConjOutput_imag_field n w bp L o x t q hq]

/-- After pipeline fill, signed decoding yields the fitted mathematical negation. -/
theorem complexConj_sem_imag_decoded_after (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (L : ℕ) (o : Ovf) (fuel T t q : ℕ)
    (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (hwidth : ty.w = 2*n*w) (ht : t ≤ T) (hq : q < n) (hl : L ≤ t)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (((Netlist.sem fuel (complexConj (complexConjFixedParams n w bp L o)) ins T)[0]?.bind
      (·[t]?)).getD none).map
        (fun v => ofBits true w (Casper.field (List.replicate (2*n) w) v.bits (2*q+1))) =
      some (fit o true w (-ofBits true w
        (Casper.field (List.replicate (2*n) w) (x (t-L)) (2*q+1)))) := by
  rw [complexConj_sem_value n w hn hw bp hbp L o fuel T t ins ty x hwidth ht hx]
  simp only [Option.map_some,complexConjOutput_imag_decoded_after n w hw bp L o x t q hq hl]

/-- The packed actual-runner output is zero during pipeline startup. -/
theorem complexConj_sem_startup (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (L : ℕ) (o : Ovf) (fuel T t : ℕ)
    (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (hwidth : ty.w = 2*n*w) (ht : t ≤ T) (hl : t < L)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (complexConj (complexConjFixedParams n w bp L o)) ins T)[0]?.bind
      (·[t]?)).getD none = some ⟨{w := 2*n*w},0⟩ := by
  rw [complexConj_sem_value n w hn hw bp hbp L o fuel T t ins ty x hwidth ht hx,
    complexConjOutput_startup n w bp L o x t hl]

end Casper.Blocks
