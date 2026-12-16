/- Integer arithmetic, timing and constructive progress for the migrated family. -/
import CasperLean.Contracts.ConvertFamilyProofs
namespace Casper.Convert.Family
open Casper.Fixed Casper.HW

theorem parity_correct (w x d : ℕ) (hw : 0 < w) (hx : x < 2^w) (hd : d ≤ w) :
    (parityBit w x d : ℤ) = ofBits true w x / 2^d % 2 := by
  rcases lt_or_eq_of_le hd with h|he
  · simpa [parityBit,h.ne] using ofBits_kept_bit w x d hw hx h
  subst d
  have hs := ofBits_sign_bit w x hw hx
  have hm : x / 2^(w-1) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hp : (0:ℤ) < 2^w := by positivity
  have hlt : (x:ℤ) < 2^w := by exact_mod_cast hx
  have hl : -(2:ℤ)^w ≤ ofBits true w x ∧ ofBits true w x < 2^w := by
    unfold ofBits
    split <;> omega
  simp only [parityBit,↓reduceIte]
  by_cases hn : ofBits true w x < 0
  · have he : ofBits true w x / 2^w = -1 := by
      have hz := Int.ediv_eq_zero_of_lt (a := ofBits true w x + 2^w) (b := 2^w)
        (by omega) (by omega)
      rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hp.ne'] at hz
      omega
    rw [hs.mpr hn,he]
    decide
  · rw [Int.ediv_eq_zero_of_lt (by omega) hl.2]
    omega

private theorem inf_double (z : ℤ) (d : ℕ) :
    Fixed.round .roundInf (2*z) (d+1) = Fixed.round .roundInf z d := by
  simp only [Fixed.round,pow_succ',Int.mul_ediv_mul_of_pos _ _ (by decide : (0:ℤ) < 2),
    Int.mul_emod_mul_of_pos _ _ (by decide : (0:ℤ) < 2),reduceCtorEq,↓reduceIte]
  split_ifs <;> omega

private theorem corrected (p : ConvertP) (old : Paths) (w x : ℕ) (hx : x < 2^w)
    (hv : SliceValid p w old) (hn : quantizer p ≠ .roundInf) :
    (correction (quantizer p) w x (chop p) : ℤ) =
      tweak (quantizer p) (ofBits true w x) (chop p) := by
  have hw := hv.1
  have hp (h : parityMode (quantizer p) = true) : chop p ≤ w :=
    (hv.2 h).elim Nat.le_of_lt (fun t => t.1.le)
  have hs := ofBits_sign_bit w x hw hx
  have hm : x / 2^(w-1) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases he : quantizer p
  case roundInf => contradiction
  case roundZero =>
    simp only [correction,tweak]
    split <;> omega
  case roundEven => exact parity_correct w x _ hw hx (hp (by rw [he]; rfl))
  case roundOdd =>
    have hk := parity_correct w x _ hw hx (hp (by rw [he]; rfl))
    have := Int.emod_lt_of_pos (ofBits true w x / 2^chop p) (by decide : (0:ℤ) < 2)
    simp only [correction,tweak]
    omega
  all_goals rfl

theorem ideal_unfitted (p : ConvertP) (old : Paths) (w x : ℕ) (hx : x < 2^w)
    (hv : SliceValid p w old) :
    unfitted p w x = Fixed.round p.q (ofBits true w x) (chop p) := by
  have he : Fixed.round p.q (ofBits true w x) (chop p) =
      Fixed.round (quantizer p) (ofBits true w x) (chop p) := by
    by_cases h : p.binPtOut = p.binPtIn
    · simp [h,quantizer,chop,Fixed.round]
    · simp [quantizer,h]
  have hb : correction (quantizer p) w x (chop p) < 2 := by
    cases quantizer p <;> simp [correction,parityBit] <;> (try split_ifs) <;> omega
  rw [he]
  simp only [unfitted,ofBits_append_bit _ _ _ hv.1 hx hb]
  split
  · rename_i h
    rw [h]
    simpa [correction] using inf_double (ofBits true w x) (chop p)
  · rw [corrected p old w x hx hv ‹_›,← convert_round]
    unfold circuit almostHalf
    ring_nf

theorem decoded_word (p : ConvertP) (hn : 0 < p.nBitsOut) (w x : ℕ) :
    (TV.mk (outputType p) (word p w x)).val =
      fit p.o true p.nBitsOut (unfitted p w x) := by
  simpa [TV.val, outputType, word] using
    ofBits_toBits_fit_signed p.o p.nBitsOut (unfitted p w x) hn

theorem sem_sample (c : Configuration) (old : Paths) (ins : Streams) (T t : ℕ)
    (h : Admitted c.model) (ht : t ≤ T) :
    inputAt (run c old ins T) t = sample c.model (inputAt ins) t old := by
  rw [contract]
  simp [specification,h,inputAt,show t < T+1 by omega]

theorem output_shape (c : Configuration) (old : Paths) (ins : Streams) (T : ℕ) :
    (run c old ins T).map Array.size = if Admitted c.model then #[T+1] else #[] := by
  rw [contract]
  by_cases h : Admitted c.model <;> simp [specification,h]

theorem prefix_consistency (c : Configuration) (old : Paths) (a b : Streams) (A B t : ℕ)
    (ha : t ≤ A) (hb : t ≤ B) (hp : ∀ s ≤ t, inputAt a s = inputAt b s) :
    inputAt (run c old a A) t = inputAt (run c old b B) t := by
  by_cases h : Admitted c.model
  · rw [sem_sample c old a A t h ha,sem_sample c old b B t h hb]
    simp only [sample,hp t le_rfl,hp (t-c.model.latency) (by omega)]
  · simp [contract,specification,h]

theorem startup (p : ConvertP) (old : Paths) (x : ℕ → Option TV) (t : ℕ) (v : TV)
    (hx : x t = some v) (hv : SliceValid p v.ty.w old) (ht : t < p.latency) :
    sample p x t old = some ⟨outputType p, 0⟩ := by simp [sample,valueAt,hx,hv,ht]

theorem missing_current (p : ConvertP) (old : Paths) (x : ℕ → Option TV) (t : ℕ) (hx : x t = none) :
    sample p x t old = none := by simp [sample,valueAt,hx]

theorem sem_delivery (c : Configuration) (old : Paths) (h : Admitted c.model)
    (ins : Streams) (T s : ℕ) (ht : s+c.latency ≤ T) (v now : TV)
    (hs : inputAt ins s = some v) (hv : SliceValid c.model v.ty.w old)
    (hc : inputAt ins (s+c.latency) = some now) (hn : SliceValid c.model now.ty.w old) :
    inputAt (run c old ins T) (s+c.latency) =
      some ⟨outputType c.model,word c.model v.ty.w v.bits⟩ := by
  rw [sem_sample c old ins T _ h ht]
  have hl : c.model.latency = c.latency := rfl
  simp [sample,valueAt,hl,hc,hn,hs,hv]

theorem ideal_sem (c : Configuration) (old : Paths) (h : Admitted c.model)
    (ins : Streams) (T s : ℕ) (ht : s+c.latency ≤ T) (v now : TV)
    (hs : inputAt ins s = some v) (hv : SliceValid c.model v.ty.w old)
    (hc : inputAt ins (s+c.latency) = some now) (hn : SliceValid c.model now.ty.w old)
    (hx : v.bits < 2^v.ty.w) :
    inputAt (run c old ins T) (s+c.latency) = some ⟨outputType c.model,
      toBits c.nBitsOut (fit c.overflow.hardware true c.nBitsOut
        (Fixed.round c.q (ofBits true v.ty.w v.bits) (chop c.model)))⟩ := by
  rw [sem_delivery c old h ins T s ht v now hs hv hc hn,word,ideal_unfitted _ old _ _ hx hv]
  rfl

theorem every_input_delivered (c : Configuration) (old : Paths) (h : Admitted c.model)
    (ins : Streams) (T : ℕ) (v : ℕ → TV) (hp : ∀ t ≤ T, inputAt ins t = some (v t))
    (hv : ∀ t ≤ T, SliceValid c.model (v t).ty.w old) (s : ℕ) (ht : s+c.latency ≤ T) :
    inputAt (run c old ins T) (s+c.latency) =
      some ⟨outputType c.model,word c.model (v s).ty.w (v s).bits⟩ :=
  sem_delivery c old h ins T s ht _ _ (hp s (by omega)) (hv s (by omega))
    (hp _ ht) (hv _ ht)

theorem event_at_delivery (latency s : ℕ) : sourceEvent latency (s+latency) = some s := by
  simp [sourceEvent]

theorem startup_has_no_event (latency t : ℕ) (h : t < latency) :
    sourceEvent latency t = none := by simp [sourceEvent, show ¬latency ≤ t by omega]

/-- Equality of contributing event identities after startup forces equality
of output cycle indices, independently of possibly equal payload words. -/
theorem no_duplicate_events (latency a b : ℕ) (ha : latency ≤ a) (hb : latency ≤ b)
    (h : sourceEvent latency a = sourceEvent latency b) : a = b := by
  simp only [sourceEvent, ha, hb, ↓reduceIte, Option.some.injEq] at h
  omega

theorem event_order (latency a b : ℕ) (ha : latency ≤ a) (hab : a < b) :
    a - latency < b - latency := by omega

/-- The event map is a bijection between all input sample indices and output
indices after startup: no omitted index, duplication, or reordering. -/
theorem event_bijection (latency : ℕ) :
    (∀ s, sourceEvent latency (s+latency) = some s) ∧
    (∀ t, latency ≤ t → (t-latency)+latency = t) ∧
    (∀ a b, a < b → a+latency < b+latency) := by
  refine ⟨event_at_delivery latency, ?_, ?_⟩ <;> intros <;> omega

private theorem negative_unit_bits_fitted (c : ℕ) :
    3 * (2 : ℕ)^c < 2^(c+2) := by
  have hp : 0 < (2 : ℕ)^c := by positivity
  rw [show c+2 = (c+1)+1 by omega, pow_succ, pow_succ]
  omega

private theorem negative_unit_decode (c : ℕ) :
    ofBits true (c+2) (3 * 2^c) = -((2 : ℤ)^c) := by
  have hs : 2^((c+2)-1) ≤ 3 * (2 : ℕ)^c := by
    rw [show c+2-1 = c+1 by omega, pow_succ]
    omega
  simp only [ofBits, hs, show 0 < c+2 by omega, and_self, ↓reduceIte]
  push_cast
  norm_num [pow_add] ; ring

/-- A signed input equal to minus one output unit before rounding. Its raw
bits fit at width `chop + 2`, even for a one-bit output. -/
def negativeUnitInput (p : ConvertP) : TV :=
  ⟨{ w := chop p + 2, arith := .signed, bp := p.binPtIn }, 3 * 2 ^ chop p⟩

theorem negative_unit_input_fits (p : ConvertP) :
    (negativeUnitInput p).bits < 2 ^ (negativeUnitInput p).ty.w :=
  negative_unit_bits_fitted (chop p)

theorem negative_unit_input_value (p : ConvertP) :
    (negativeUnitInput p).val = -((2 : ℤ) ^ chop p) := by
  simpa [negativeUnitInput, TV.val] using negative_unit_decode (chop p)

private theorem negative_one_mod (n : ℕ) :
    (-1 : ℤ) % (2 : ℤ)^n = (2 : ℤ)^n - 1 := by
  have hp : (0 : ℤ) < 2^n := by positivity
  calc
    (-1 : ℤ) % (2 : ℤ)^n = (-1 + (2 : ℤ)^n) % (2 : ℤ)^n := by simp
    _ = -1 + (2 : ℤ)^n := Int.emod_eq_of_lt (by omega) (by omega)
    _ = (2 : ℤ)^n - 1 := by omega

private theorem fit_negative_one (o : Ovf) (n : ℕ) (hn : 0 < n) :
    fit o true n (-1) = -1 := by
  have hp : (0 : ℤ) < 2^(n-1) := by positivity
  have hwidth := pow_width n hn
  cases o with
  | wrap =>
      have hlarge : (2 : ℤ)^(n-1) ≤ (2 : ℤ)^n - 1 := by omega
      simp [fit, negative_one_mod, hlarge]
  | saturate =>
      simp only [fit, lo, hi, ↓reduceIte]
      omega

private theorem negative_one_encoding (n : ℕ) :
    toBits n (-1) = 2^n - 1 := by
  rw [toBits, negative_one_mod]
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
    (Int.toNat_sub (2 ^ n) 1)

theorem negative_unit_code_positive (p : ConvertP) (hout : 0 < p.nBitsOut) :
    0 < 2 ^ p.nBitsOut - 1 := by
  have hp : (2 : ℕ)^1 ≤ 2 ^ p.nBitsOut :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at hp
  omega
def zeroUnitInput (p : ConvertP) : TV := ⟨(negativeUnitInput p).ty, 0⟩
private theorem fit_zero (o : Ovf) (n : ℕ) : fit o true n 0 = 0 := by
  have hp : (0 : ℤ) < 2^(n-1) := by positivity
  cases o with
  | wrap => simp [fit, show ¬(2 : ℤ)^(n-1) ≤ 0 by omega]
  | saturate =>
      simp only [fit, lo, hi, ↓reduceIte]
      omega

/-- A finite history whose only designated event is the supplied payload at
`s`; every other cycle carries the same legal zero-valued input. -/
def unitEventStreams (p : ConvertP) (v : TV) (T s : ℕ) : Array (Array (Option TV)) :=
  #[(Array.range (T+1)).map fun t => some (if t = s then v else zeroUnitInput p)]

theorem unitEventStreams_present (p : ConvertP) (v : TV) (T s t : ℕ) (ht : t ≤ T) :
    inputAt (unitEventStreams p v T s) t =
      some (if t = s then v else zeroUnitInput p) := by
  simp [unitEventStreams, inputAt, show t < T+1 by omega]

/-- Changing the supplied event payload changes no other input sample. -/
theorem unit_event_streams_agree_away (p : ConvertP) (a b : TV) (T s t : ℕ)
    (ht : t ≤ T) (hne : t ≠ s) :
    inputAt (unitEventStreams p a T s) t = inputAt (unitEventStreams p b T s) t := by
  rw [unitEventStreams_present p a T s t ht, unitEventStreams_present p b T s t ht]
  simp [hne]

/-- With positive latency, every version of the isolated event history has
the same zero-valued current-input gate at the delivery cycle. -/
theorem unit_event_current_gate (p : ConvertP) (v : TV) (T s : ℕ)
    (hs : s + p.latency ≤ T) (hl : 0 < p.latency) :
    inputAt (unitEventStreams p v T s) (s+p.latency) = some (zeroUnitInput p) := by
  rw [unitEventStreams_present p v T s (s+p.latency) hs]
  simp [show p.latency ≠ 0 by omega]

private theorem unit_codes (p : ConvertP) (hn : 0 < p.nBitsOut) :
    word p (chop p+2) 0 = 0 ∧ word p (chop p+2) (3*2^chop p) = 2^p.nBitsOut-1 := by
  have hv : SliceValid p (chop p+2) {} := ⟨by omega,fun _ => .inl (by omega)⟩
  have hp : (0:ℤ) < 2^chop p := by positivity
  have hz : Fixed.round p.q 0 (chop p) = 0 := by simp [Fixed.round,hp]
  have hneg : Fixed.round p.q (-(2^chop p)) (chop p) = -1 := by
    have hd : -(2:ℤ)^chop p / 2^chop p = -1 := by
      simp
    have hm : -(2:ℤ)^chop p % 2^chop p = 0 := by simp
    simp only [Fixed.round,hd,hm]
    simp [hp]
  constructor
  · rw [word,ideal_unfitted p {} _ _ (by positivity) hv,show ofBits true (chop p+2) 0 = 0 by
      simp [ofBits],hz,fit_zero]
    simp [toBits]
  · rw [word,ideal_unfitted p {} _ _ (negative_unit_bits_fitted _) hv,
      negative_unit_decode,hneg,fit_negative_one _ _ hn,negative_one_encoding]

theorem isolated_event_discrimination (c : Configuration) (old : Paths) (h : Admitted c.model)
    (hn : 0 < c.nBitsOut) (T s : ℕ) (ht : s+c.latency ≤ T) :
    let p := c.model
    let a := unitEventStreams p (zeroUnitInput p) T s
    let b := unitEventStreams p (negativeUnitInput p) T s
    (∀ t ≤ T, t ≠ s → inputAt a t = inputAt b t) ∧
    inputAt (run c old a T) (s+c.latency) = some ⟨outputType p,0⟩ ∧
    inputAt (run c old b T) (s+c.latency) = some ⟨outputType p,2^c.nBitsOut-1⟩ ∧
    0 < 2^c.nBitsOut-1 := by
  let p := c.model
  have deliver (v : TV) (hw : v.ty.w = chop p+2) :
      inputAt (run c old (unitEventStreams p v T s) T) (s+c.latency) =
      some ⟨outputType p,word p (chop p+2) v.bits⟩ := by
    let now := if s+c.latency = s then v else zeroUnitInput p
    have hnow : now.ty.w = chop p+2 := by unfold now; split; exact hw; rfl
    have valid : SliceValid p (chop p+2) old := ⟨by omega,fun _ => .inl (by omega)⟩
    rw [sem_delivery c old h _ T s ht v now
      (by simpa using unitEventStreams_present p v T s s (by omega))
      (by rw [hw]; exact valid) (unitEventStreams_present p v T s _ ht)
      (by rw [hnow]; exact valid),hw]
  dsimp only
  refine ⟨fun t ht' hne => unit_event_streams_agree_away _ _ _ T s t ht' hne,
    ?_,?_,negative_unit_code_positive p hn⟩
  · exact (deliver (zeroUnitInput p) rfl).trans (by rw [zeroUnitInput,(unit_codes p hn).1])
  · exact (deliver (negativeUnitInput p) rfl).trans (by rw [negativeUnitInput,(unit_codes p hn).2]; rfl)

theorem truncate_all_widths (c : Configuration) (old : Paths) (h : Admitted c.model)
    (hq : c.q = .truncate) (w x : ℕ) (hw : 0 < w) (hx : x < 2^w) :
    (draw c old).eval (some ⟨{w := w},x⟩) =
      some ⟨outputType c.model,toBits c.nBitsOut (fit c.overflow.hardware true c.nBitsOut
        (ofBits true w x / 2^chop c.model))⟩ := by
  have hv := (truncate_slice c.model old w x hw hq).2
  rw [eval_exact c old _ h]
  simp [valueAt,hv,word,ideal_unfitted _ old _ _ hx hv,show c.model.q = .truncate from hq,
    Fixed.round]
  rfl

theorem tie54_redraw :
    let c : Configuration := ⟨54,8,0,.roundEven,.wrap,0,0⟩
    let g := draw c {}
    g.paths = ⟨true,true⟩ ∧ g.constant = ⟨true,54,-1⟩ ∧
    g.constant.read true 55 = 18014398509481983 ∧
    g.eval (some ⟨{w := 56},2^53⟩) = some ⟨outputType c.model,0⟩ ∧
    g.eval (some ⟨{w := 56},3*2^53⟩) = some ⟨outputType c.model,2⟩ ∧
    g.eval (some ⟨{w := 54},2^53⟩) = some ⟨outputType c.model,0⟩ ∧
    g.eval (some ⟨{w := 56},5*2^53⟩) = some ⟨outputType c.model,254⟩ := by
  exact ⟨rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

end Casper.Convert.Family
