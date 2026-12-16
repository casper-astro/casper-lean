/- Exact real/imaginary fields of the original stage-two rotation. -/
import CasperLean.FFT.BiplexComplexTableBound

namespace Casper.FFT
open Casper Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem bctwo_field_uniform (n w x q : ℕ) (hq : q < n) :
    field (List.replicate n w) x q = x / 2^((n-(q+1))*w) % 2^w := by
  unfold field
  rw [List.getD_replicate w hq,List.drop_replicate]
  simp [Nat.mul_comm]

private theorem bctwo_mod_mul_div (x a b : ℕ) (ha : 0 < a) :
    (x % (a*b))/a = (x/a)%b := by
  rw [Nat.mod_mul,Nat.add_comm,Nat.mul_add_div ha,Nat.div_eq_of_lt (Nat.mod_lt _ ha)]
  simp

private theorem bctwo_slice_mod (x e k w : ℕ) (h : e+w ≤ k) :
    (x % 2^k) / 2^e % 2^w = x / 2^e % 2^w := by
  have hk : 2^k = (2:ℕ)^e * 2^(k-e) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hk,bctwo_mod_mul_div _ _ _ (by positivity)]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))

private theorem bctwo_chunk_left (n w x q : ℕ) (hq : q < n) :
    field (List.replicate n w) (x / 2^(n*w) % 2^(n*w)) q =
      field (List.replicate (2*n) w) x q := by
  have hq2 : q < 2*n := by omega
  rw [bctwo_field_uniform n w _ q hq,bctwo_field_uniform (2*n) w x q hq2]
  have hbound : (n-(q+1))*w+w ≤ n*w := by
    have h := Nat.mul_le_mul_right w (show n-(q+1)+1 ≤ n by omega)
    simpa [Nat.add_mul] using h
  rw [bctwo_slice_mod _ _ _ _ hbound, Nat.div_div_eq_div_mul, ← pow_add]
  have hidx : 2*n-(q+1) = n+(n-(q+1)) := by omega
  rw [hidx,Nat.add_mul]

private theorem bctwo_chunk_right (n w x q : ℕ) (hq : q < n) :
    field (List.replicate n w) (x % 2^(n*w)) q =
      field (List.replicate (2*n) w) x (n+q) := by
  have hq2 : n+q < 2*n := by omega
  rw [bctwo_field_uniform n w _ q hq,bctwo_field_uniform (2*n) w x (n+q) hq2]
  have hbound : (n-(q+1))*w+w ≤ n*w := by
    have h := Nat.mul_le_mul_right w (show n-(q+1)+1 ≤ n by omega)
    simpa [Nat.add_mul] using h
  rw [bctwo_slice_mod _ _ _ _ hbound]
  have hidx : 2*n-(n+q+1) = n-(q+1) := by omega
  rw [hidx]

private theorem bctwo_join_left (n w a b q : ℕ) (hq : q<n) (hb : b < 2^(n*w)) :
    field (List.replicate (2*n) w) (a*2^(n*w)+b) q =
      field (List.replicate n w) a q := by
  rw [← bctwo_chunk_left n w _ q hq]
  rw [Nat.mul_comm a (2^(n*w)),Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hb,add_zero]
  rw [bctwo_field_uniform n w _ q hq,bctwo_field_uniform n w a q hq]
  apply bctwo_slice_mod
  have h := Nat.mul_le_mul_right w (show n-(q+1)+1 ≤ n by omega)
  simpa [Nat.add_mul] using h

private theorem bctwo_join_right (n w a b q : ℕ) (hq : q<n) (hb : b < 2^(n*w)) :
    field (List.replicate (2*n) w) (a*2^(n*w)+b) (n+q) =
      field (List.replicate n w) b q := by
  rw [← bctwo_chunk_right n w _ q hq]
  simp [Nat.add_mod,Nat.mod_eq_of_lt hb]

private theorem bctwo_in_even (n q : ℕ) (hq : q<n) :
    (complexConjInputOrder n)[q]? = some (2*q) := by
  unfold complexConjInputOrder
  rw [List.getElem?_append_left (by simpa using hq)]
  simp [hq]

private theorem bctwo_in_odd (n q : ℕ) (hq : q<n) :
    (complexConjInputOrder n)[n+q]? = some (2*q+1) := by
  unfold complexConjInputOrder
  rw [List.getElem?_append_right (by simp)]
  simp [hq]

private theorem bctwo_flat_get (n offset q j : ℕ) (hq : q < n) (hj : j < 2) :
    ((List.range n).flatMap (fun i => [i,offset+i]))[2*q+j]? =
      some (if j = 0 then q else offset+q) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    have hlen : ((List.range n).flatMap (fun i => [i,offset+i])).length = 2*n := by
      simp [List.length_flatMap,List.map_const']
      omega
    by_cases hqn : q < n
    · rw [List.getElem?_append_left (by rw [hlen]; omega)]
      exact ih hqn
    · have heq : q = n := by omega
      subst q
      rw [List.getElem?_append_right (by rw [hlen]; omega),hlen]
      interval_cases j <;> simp

private theorem bctwo_out_even (n q : ℕ) (hq : q<n) :
    (complexConjOutputOrder n)[2*q]? = some q := by
  simpa [complexConjOutputOrder] using bctwo_flat_get n n q 0 hq (by omega)
private theorem bctwo_out_odd (n q : ℕ) (hq : q<n) :
    (complexConjOutputOrder n)[2*q+1]? = some (n+q) := by
  simpa [complexConjOutputOrder] using bctwo_flat_get n n q 1 hq (by omega)

private theorem bctwo_grouped_even (n w x q : ℕ) (hq : q<n) :
    field (List.replicate (2*n) w) (complexConjGrouped n w x).bits q =
      field (List.replicate (2*n) w) x (2*q) := by
  have hi : q < (complexConjInputOrder n).length := by simp; omega
  have h := mungeOutput_field (List.replicate (2*n) w) (complexConjInputOrder n)
    .unsigned 0 x q hi
  have ho := (List.getElem?_eq_some_iff.mp (bctwo_in_even n q hq)).choose_spec
  simpa [complexConjGrouped,munge_uniform_widths _ _ _ (complexConjInputOrder_valid n),ho] using h

private theorem bctwo_grouped_odd (n w x q : ℕ) (hq : q<n) :
    field (List.replicate (2*n) w) (complexConjGrouped n w x).bits (n+q) =
      field (List.replicate (2*n) w) x (2*q+1) := by
  have hi : n+q < (complexConjInputOrder n).length := by simp; omega
  have h := mungeOutput_field (List.replicate (2*n) w) (complexConjInputOrder n)
    .unsigned 0 x (n+q) hi
  have ho := (List.getElem?_eq_some_iff.mp (bctwo_in_odd n q hq)).choose_spec
  simpa [complexConjGrouped,munge_uniform_widths _ _ _ (complexConjInputOrder_valid n),ho] using h

private theorem bctwo_half_real (n w x q : ℕ) (hq : q<n) :
    field (List.replicate n w) (complexConjHalf n w x 0) q =
      field (List.replicate (2*n) w) x (2*q) := by
  have hh : complexConjHalf n w x 0 =
      (complexConjGrouped n w x).bits / 2^(n*w) % 2^(n*w) := by
    simp [complexConjHalf,field]
  rw [hh,bctwo_chunk_left n w _ q hq,bctwo_grouped_even n w x q hq]

private theorem bctwo_half_imag (n w x q : ℕ) (hq : q<n) :
    field (List.replicate n w) (complexConjHalf n w x 1) q =
      field (List.replicate (2*n) w) x (2*q+1) := by
  have hh : complexConjHalf n w x 1 = (complexConjGrouped n w x).bits % 2^(n*w) := by
    simp [complexConjHalf,field]
  rw [hh,bctwo_chunk_right n w _ q hq,bctwo_grouped_odd n w x q hq]

private theorem bctwo_neg_output_fitted (lanes : List BusNegateLane) (L : ℕ) (x : ℕ → ℕ) (t : ℕ) :
    (busNegateOutput lanes L x t).bits < 2^(busNegateOutput lanes L x t).ty.w := by
  let vs := (List.range lanes.length).map (fun i => busNegateLaneValue lanes L x t i)
  have hf : Fits (vs.map fun v => (v.bits,v.ty.w)) := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact busNegateLaneValue_fitted lanes L x t i
  have hc := concat_lt (vs.map fun v => (v.bits,v.ty.w)) hf
  simpa [busNegateOutput,vs,List.map_map,Function.comp_def] using hc


private theorem joined_field (n w a b lane c : ℕ) (hl : lane<n) (hc : c<2) (hb : b<2^(n*w)) :
    field (List.replicate (2*n) w)
      (mungeOutput (List.replicate (2*n) w) (complexConjOutputOrder n) .unsigned 0 (a*2^(n*w)+b)).bits (2*lane+c)=
      field (List.replicate n w) (if c=0 then a else b) lane := by
  have hi : 2*lane+c<(complexConjOutputOrder n).length := by simp; omega
  have h := mungeOutput_field (List.replicate (2*n) w) (complexConjOutputOrder n)
    .unsigned 0 (a*2^(n*w)+b) (2*lane+c) hi
  interval_cases c
  · have ho := (List.getElem?_eq_some_iff.mp (bctwo_out_even n lane hl)).choose_spec
    have hh : field (List.replicate (2*n) w)
        (mungeOutput (List.replicate (2*n) w) (complexConjOutputOrder n) .unsigned 0 (a*2^(n*w)+b)).bits (2*lane)=
        field (List.replicate (2*n) w) (a*2^(n*w)+b) lane := by
      simpa [munge_uniform_widths _ _ _ (complexConjOutputOrder_valid n),ho] using h
    simpa using hh.trans (bctwo_join_left n w a b lane hl hb)
  · have ho := (List.getElem?_eq_some_iff.mp (bctwo_out_odd n lane hl)).choose_spec
    have hh : field (List.replicate (2*n) w)
        (mungeOutput (List.replicate (2*n) w) (complexConjOutputOrder n) .unsigned 0 (a*2^(n*w)+b)).bits (2*lane+1)=
        field (List.replicate (2*n) w) (a*2^(n*w)+b) (n+lane) := by
      simpa [munge_uniform_widths _ _ _ (complexConjOutputOrder_valid n),ho] using h
    simpa using hh.trans (bctwo_join_right n w a b lane hl hb)

private theorem half_fit (n w x : ℕ) : complexConjHalf n w x 1<2^(n*w) := by
  have h := field_lt [n*w,n*w] (complexConjGrouped n w x).bits 1
  simpa [complexConjHalf] using h

private theorem neg_fit (p : TwiddleP) (x : ℕ) : twiddleStageTwoNegNow p (fun _=>x) 0<2^(p.nInputs*p.inputBitWidth) := by
  have h := bctwo_neg_output_fitted (List.replicate p.nInputs ⟨p.inputBitWidth,p.binPtIn,.saturate⟩)
    0 (fun _=>complexConjHalf p.nInputs p.inputBitWidth x 0) 0
  rw [busNegateOutput_width] at h
  simpa [twiddleStageTwoNegNow,busNegateWidths] using h

/-- Source real field is real on the pass phase and imaginary on the rotate phase. -/
theorem biplexStageTwoNow_real_field (p : TwiddleP) (select word lane : ℕ) (hl : lane<p.nInputs) :
    field (List.replicate (2*p.nInputs) p.inputBitWidth) (biplexStageTwoNow p select word).bits (2*lane)=
      field (List.replicate (2*p.nInputs) p.inputBitWidth) word (2*lane+if select=0 then 0 else 1) := by
  unfold biplexStageTwoNow
  by_cases hs : select=0
  · rw [ite_eq_left hs]
    have h := joined_field p.nInputs p.inputBitWidth (complexConjHalf p.nInputs p.inputBitWidth word 0) _ lane 0 hl (by omega) (half_fit p.nInputs p.inputBitWidth word)
    simpa [hs,bctwo_half_real _ _ _ _ hl] using h
  · rw [ite_eq_right hs]
    have h := joined_field p.nInputs p.inputBitWidth (complexConjHalf p.nInputs p.inputBitWidth word 1) _ lane 0 hl (by omega) (neg_fit p word)
    simpa [hs,bctwo_half_imag _ _ _ _ hl] using h

/-- Source imaginary field retains its real saturating-negation rule. -/
theorem biplexStageTwoNow_imag_field (p : TwiddleP) (select word lane : ℕ) (hl : lane<p.nInputs) :
    field (List.replicate (2*p.nInputs) p.inputBitWidth) (biplexStageTwoNow p select word).bits (2*lane+1)=
      if select=0 then field (List.replicate (2*p.nInputs) p.inputBitWidth) word (2*lane+1)
      else toBits p.inputBitWidth (fit .saturate true p.inputBitWidth
        (-ofBits true p.inputBitWidth (field (List.replicate (2*p.nInputs) p.inputBitWidth) word (2*lane)))) := by
  unfold biplexStageTwoNow
  by_cases hs : select=0
  · rw [ite_eq_left hs,ite_eq_left hs]
    have h := joined_field p.nInputs p.inputBitWidth (complexConjHalf p.nInputs p.inputBitWidth word 0) _ lane 1 hl (by omega) (half_fit p.nInputs p.inputBitWidth word)
    simpa [bctwo_half_imag _ _ _ _ hl] using h
  · rw [ite_eq_right hs,ite_eq_right hs]
    have h := joined_field p.nInputs p.inputBitWidth (complexConjHalf p.nInputs p.inputBitWidth word 1) _ lane 1 hl (by omega) (neg_fit p word)
    simp only [Nat.one_ne_zero,↓reduceIte] at h
    rw [h]
    have hn := busNegateOutput_field (List.replicate p.nInputs ⟨p.inputBitWidth,p.binPtIn,.saturate⟩)
      0 (fun _=>complexConjHalf p.nInputs p.inputBitWidth word 0) 0 lane (by simpa using hl)
    simpa [twiddleStageTwoNegNow,busNegateWidths,busNegateLaneBits,hl,delayed,bctwo_half_real _ _ _ _ hl] using hn

end Casper.FFT
