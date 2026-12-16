/- Per-field and startup algebra for the complex_conj output specification. -/
import CasperLean.Blocks.ComplexConjValues
namespace Casper.Blocks
open Casper Casper.HW Casper.Fixed

private theorem cc_field_uniform (n w x q : ℕ) (hq : q < n) :
    field (List.replicate n w) x q = x / 2^((n-(q+1))*w) % 2^w := by
  unfold field
  rw [List.getD_replicate w hq,List.drop_replicate]
  simp [Nat.mul_comm]

private theorem cc_mod_mul_div (x a b : ℕ) (ha : 0 < a) :
    (x % (a*b))/a = (x/a)%b := by
  rw [Nat.mod_mul,Nat.add_comm,Nat.mul_add_div ha,Nat.div_eq_of_lt (Nat.mod_lt _ ha)]
  simp

private theorem cc_slice_mod (x e k w : ℕ) (h : e+w ≤ k) :
    (x % 2^k) / 2^e % 2^w = x / 2^e % 2^w := by
  have hk : 2^k = (2:ℕ)^e * 2^(k-e) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hk,cc_mod_mul_div _ _ _ (by positivity)]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))

private theorem cc_chunk_left (n w x q : ℕ) (hq : q < n) :
    field (List.replicate n w) (x / 2^(n*w) % 2^(n*w)) q =
      field (List.replicate (2*n) w) x q := by
  have hq2 : q < 2*n := by omega
  rw [cc_field_uniform n w _ q hq,cc_field_uniform (2*n) w x q hq2]
  have hbound : (n-(q+1))*w+w ≤ n*w := by
    have h := Nat.mul_le_mul_right w (show n-(q+1)+1 ≤ n by omega)
    simpa [Nat.add_mul] using h
  rw [cc_slice_mod _ _ _ _ hbound, Nat.div_div_eq_div_mul, ← pow_add]
  have hidx : 2*n-(q+1) = n+(n-(q+1)) := by omega
  rw [hidx,Nat.add_mul]

private theorem cc_chunk_right (n w x q : ℕ) (hq : q < n) :
    field (List.replicate n w) (x % 2^(n*w)) q =
      field (List.replicate (2*n) w) x (n+q) := by
  have hq2 : n+q < 2*n := by omega
  rw [cc_field_uniform n w _ q hq,cc_field_uniform (2*n) w x (n+q) hq2]
  have hbound : (n-(q+1))*w+w ≤ n*w := by
    have h := Nat.mul_le_mul_right w (show n-(q+1)+1 ≤ n by omega)
    simpa [Nat.add_mul] using h
  rw [cc_slice_mod _ _ _ _ hbound]
  have hidx : 2*n-(n+q+1) = n-(q+1) := by omega
  rw [hidx]

private theorem cc_join_left (n w a b q : ℕ) (hq : q<n) (hb : b < 2^(n*w)) :
    field (List.replicate (2*n) w) (a*2^(n*w)+b) q =
      field (List.replicate n w) a q := by
  rw [← cc_chunk_left n w _ q hq]
  rw [Nat.mul_comm a (2^(n*w)),Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hb,add_zero]
  rw [cc_field_uniform n w _ q hq,cc_field_uniform n w a q hq]
  apply cc_slice_mod
  have h := Nat.mul_le_mul_right w (show n-(q+1)+1 ≤ n by omega)
  simpa [Nat.add_mul] using h

private theorem cc_join_right (n w a b q : ℕ) (hq : q<n) (hb : b < 2^(n*w)) :
    field (List.replicate (2*n) w) (a*2^(n*w)+b) (n+q) =
      field (List.replicate n w) b q := by
  rw [← cc_chunk_right n w _ q hq]
  simp [Nat.add_mod,Nat.mod_eq_of_lt hb]

private theorem cc_in_even (n q : ℕ) (hq : q<n) :
    (complexConjInputOrder n)[q]? = some (2*q) := by
  unfold complexConjInputOrder
  rw [List.getElem?_append_left (by simpa using hq)]
  simp [hq]

private theorem cc_in_odd (n q : ℕ) (hq : q<n) :
    (complexConjInputOrder n)[n+q]? = some (2*q+1) := by
  unfold complexConjInputOrder
  rw [List.getElem?_append_right (by simp)]
  simp [hq]

private theorem cc_flat_get (n offset q j : ℕ) (hq : q < n) (hj : j < 2) :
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

private theorem cc_out_even (n q : ℕ) (hq : q<n) :
    (complexConjOutputOrder n)[2*q]? = some q := by
  simpa [complexConjOutputOrder] using cc_flat_get n n q 0 hq (by omega)
private theorem cc_out_odd (n q : ℕ) (hq : q<n) :
    (complexConjOutputOrder n)[2*q+1]? = some (n+q) := by
  simpa [complexConjOutputOrder] using cc_flat_get n n q 1 hq (by omega)

private theorem cc_grouped_even (n w x q : ℕ) (hq : q<n) :
    field (List.replicate (2*n) w) (complexConjGrouped n w x).bits q =
      field (List.replicate (2*n) w) x (2*q) := by
  have hi : q < (complexConjInputOrder n).length := by simp; omega
  have h := mungeOutput_field (List.replicate (2*n) w) (complexConjInputOrder n)
    .unsigned 0 x q hi
  have ho := (List.getElem?_eq_some_iff.mp (cc_in_even n q hq)).choose_spec
  simpa [complexConjGrouped,munge_uniform_widths _ _ _ (complexConjInputOrder_valid n),ho] using h

private theorem cc_grouped_odd (n w x q : ℕ) (hq : q<n) :
    field (List.replicate (2*n) w) (complexConjGrouped n w x).bits (n+q) =
      field (List.replicate (2*n) w) x (2*q+1) := by
  have hi : n+q < (complexConjInputOrder n).length := by simp; omega
  have h := mungeOutput_field (List.replicate (2*n) w) (complexConjInputOrder n)
    .unsigned 0 x (n+q) hi
  have ho := (List.getElem?_eq_some_iff.mp (cc_in_odd n q hq)).choose_spec
  simpa [complexConjGrouped,munge_uniform_widths _ _ _ (complexConjInputOrder_valid n),ho] using h

private theorem cc_half_real (n w x q : ℕ) (hq : q<n) :
    field (List.replicate n w) (complexConjHalf n w x 0) q =
      field (List.replicate (2*n) w) x (2*q) := by
  have hh : complexConjHalf n w x 0 =
      (complexConjGrouped n w x).bits / 2^(n*w) % 2^(n*w) := by
    simp [complexConjHalf,field]
  rw [hh,cc_chunk_left n w _ q hq,cc_grouped_even n w x q hq]

private theorem cc_half_imag (n w x q : ℕ) (hq : q<n) :
    field (List.replicate n w) (complexConjHalf n w x 1) q =
      field (List.replicate (2*n) w) x (2*q+1) := by
  have hh : complexConjHalf n w x 1 = (complexConjGrouped n w x).bits % 2^(n*w) := by
    simp [complexConjHalf,field]
  rw [hh,cc_chunk_right n w _ q hq,cc_grouped_odd n w x q hq]

private theorem cc_neg_output_fitted (lanes : List BusNegateLane) (L : ℕ) (x : ℕ → ℕ) (t : ℕ) :
    (busNegateOutput lanes L x t).bits < 2^(busNegateOutput lanes L x t).ty.w := by
  let vs := (List.range lanes.length).map (fun i => busNegateLaneValue lanes L x t i)
  have hf : Fits (vs.map fun v => (v.bits,v.ty.w)) := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact busNegateLaneValue_fitted lanes L x t i
  have hc := concat_lt (vs.map fun v => (v.bits,v.ty.w)) hf
  simpa [busNegateOutput,vs,List.map_map,Function.comp_def] using hc

private theorem cc_imag_fitted (n w : ℕ) (bp : ℤ) (L : ℕ) (o : Ovf)
    (x : ℕ → ℕ) (t : ℕ) : (complexConjImagOutput n w bp L o x t).bits < 2^(n*w) := by
  have h := cc_neg_output_fitted (List.replicate n ⟨w,bp,o⟩) L
    (fun s => complexConjHalf n w (x s) 1) t
  change (complexConjImagOutput n w bp L o x t).bits <
    2^(complexConjImagOutput n w bp L o x t).ty.w at h
  simpa only [complexConjImagOutput_ty] using h

private theorem cc_output_even (n w : ℕ) (bp : ℤ) (L : ℕ) (o : Ovf)
    (x : ℕ → ℕ) (t q : ℕ) (hq : q<n) :
    field (List.replicate (2*n) w) (complexConjOutput n w bp L o x t).bits (2*q) =
      field (List.replicate n w) (complexConjRealOutput n w L x t).bits q := by
  have hi : 2*q < (complexConjOutputOrder n).length := by simp; omega
  have h := mungeOutput_field (List.replicate (2*n) w) (complexConjOutputOrder n)
    .unsigned 0 (complexConjJoined n w bp L o x t).bits (2*q) hi
  have ho := (List.getElem?_eq_some_iff.mp (cc_out_even n q hq)).choose_spec
  have hh : field (List.replicate (2*n) w) (complexConjOutput n w bp L o x t).bits (2*q) =
      field (List.replicate (2*n) w) (complexConjJoined n w bp L o x t).bits q := by
    simpa [complexConjOutput,munge_uniform_widths _ _ _ (complexConjOutputOrder_valid n),ho] using h
  rw [hh]
  exact cc_join_left n w _ _ q hq (cc_imag_fitted n w bp L o x t)

private theorem cc_output_odd (n w : ℕ) (bp : ℤ) (L : ℕ) (o : Ovf)
    (x : ℕ → ℕ) (t q : ℕ) (hq : q<n) :
    field (List.replicate (2*n) w) (complexConjOutput n w bp L o x t).bits (2*q+1) =
      field (List.replicate n w) (complexConjImagOutput n w bp L o x t).bits q := by
  have hi : 2*q+1 < (complexConjOutputOrder n).length := by simp; omega
  have h := mungeOutput_field (List.replicate (2*n) w) (complexConjOutputOrder n)
    .unsigned 0 (complexConjJoined n w bp L o x t).bits (2*q+1) hi
  have ho := (List.getElem?_eq_some_iff.mp (cc_out_odd n q hq)).choose_spec
  have hh : field (List.replicate (2*n) w) (complexConjOutput n w bp L o x t).bits (2*q+1) =
      field (List.replicate (2*n) w) (complexConjJoined n w bp L o x t).bits (n+q) := by
    simpa [complexConjOutput,munge_uniform_widths _ _ _ (complexConjOutputOrder_valid n),ho] using h
  rw [hh]
  exact cc_join_right n w _ _ q hq (cc_imag_fitted n w bp L o x t)

/-- Each real component survives its matching delay, including startup. -/
theorem complexConjOutput_real_field (n w : ℕ) (bp : ℤ) (L : ℕ) (o : Ovf)
    (x : ℕ → ℕ) (t q : ℕ) (hq : q<n) :
    field (List.replicate (2*n) w) (complexConjOutput n w bp L o x t).bits (2*q) =
      delayed L 0 (fun s => field (List.replicate (2*n) w) (x s) (2*q)) t := by
  rw [cc_output_even n w bp L o x t q hq]
  by_cases ht : L ≤ t
  · simp [complexConjRealOutput,delayed,ht,cc_half_real n w (x (t-L)) q hq]
  · simp [complexConjRealOutput,delayed,ht,field]

/-- Every imaginary component is signed-negated and fitted using the actual
wrap or saturation rule, then delayed with zero startup. -/
theorem complexConjOutput_imag_field (n w : ℕ) (bp : ℤ) (L : ℕ) (o : Ovf)
    (x : ℕ → ℕ) (t q : ℕ) (hq : q<n) :
    field (List.replicate (2*n) w) (complexConjOutput n w bp L o x t).bits (2*q+1) =
      delayed L 0 (fun s => toBits w (fit o true w
        (-ofBits true w (field (List.replicate (2*n) w) (x s) (2*q+1))))) t := by
  rw [cc_output_odd n w bp L o x t q hq]
  have hi : q < (List.replicate n (⟨w,bp,o⟩ : BusNegateLane)).length := by simpa using hq
  have h := busNegateOutput_field (List.replicate n ⟨w,bp,o⟩) L
    (fun s => complexConjHalf n w (x s) 1) t q hi
  simpa [complexConjImagOutput,busNegateWidths,busNegateLaneBits,hq,
    cc_half_imag n w _ q hq] using h

/-- After the latency, signed decoding gives the fitted mathematical negation. -/
theorem complexConjOutput_imag_decoded_after (n w : ℕ) (hw : 0 < w)
    (bp : ℤ) (L : ℕ) (o : Ovf) (x : ℕ → ℕ) (t q : ℕ) (hq : q<n) (ht : L ≤ t) :
    ofBits true w (field (List.replicate (2*n) w)
      (complexConjOutput n w bp L o x t).bits (2*q+1)) =
        fit o true w (-ofBits true w (field (List.replicate (2*n) w) (x (t-L)) (2*q+1))) := by
  rw [complexConjOutput_imag_field n w bp L o x t q hq,delayed_of_le 0 _ ht]
  exact ofBits_toBits_fit_signed o w _ hw

private theorem cc_munge_zero (ws ord : List ℕ) (a : Arith) (bp : ℤ) :
    (mungeOutput ws ord a bp 0).bits = 0 := by
  change concat (ord.map fun j => (field ws 0 j,ws.getD j 0)) = 0
  induction ord with
  | nil => rfl
  | cons q qs ih =>
    simp only [field,Nat.zero_div,Nat.zero_mod,List.getD] at ih
    simp [concat,field,ih]

/-- The whole packed output is zero during the latency startup prefix. -/
theorem complexConjOutput_startup (n w : ℕ) (bp : ℤ) (L : ℕ) (o : Ovf)
    (x : ℕ → ℕ) (t : ℕ) (ht : t < L) :
    complexConjOutput n w bp L o x t = ⟨{w := 2*n*w},0⟩ := by
  have hre : (complexConjRealOutput n w L x t).bits = 0 := by
    simp [complexConjRealOutput,delayed_of_lt 0 _ ht]
  have him : (complexConjImagOutput n w bp L o x t).bits = 0 := by
    simp [complexConjImagOutput,busNegateOutput_startup _ _ _ _ ht]
  have hj : (complexConjJoined n w bp L o x t).bits = 0 := by
    simp [complexConjJoined,hre,him]
  have hz : (complexConjOutput n w bp L o x t).bits = 0 := by
    simp [complexConjOutput,hj,cc_munge_zero]
  have hty := complexConjOutput_ty n w bp L o x t
  cases he : complexConjOutput n w bp L o x t with
  | mk ty bits =>
    simp [he] at hty hz
    subst ty
    subst bits
    rfl

end Casper.Blocks
