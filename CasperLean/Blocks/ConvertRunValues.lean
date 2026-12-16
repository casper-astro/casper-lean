/- Finite-prefix values through the actual custom convert circuit streams. -/
import CasperLean.Blocks.ConvertRunArithmetic
import CasperLean.Blocks.ConvertRunStreams
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Convert
open Casper.Fixed Casper.HW Casper.HW.Netlist

/-- The declared input type and raw words are required only through the
finite horizon supplied to the original runner. -/
def ConvertRunInputPrefix (p : ConvertP) (w : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨cvInputTy p w,x s⟩

theorem cvRunPort_sample (T : ℕ) (a : Array (Array (Option TV))) (t : ℕ) :
    (cvRunPort T a)[t]?.getD none = (a[0]?.bind (·[t]?)).getD none :=
  run_sample_default a 0 T t

theorem cvRunInput_value (p : ConvertP) (w : ℕ) (ins : Array (Array (Option TV)))
    (T : ℕ) (x : ℕ → ℕ) (hx : ConvertRunInputPrefix p w ins T x) (t : ℕ) (ht : t ≤ T) :
    (cvRunInput ins T)[t]?.getD none = some ⟨cvInputTy p w,x t⟩ := by
  simpa [cvRunInput,cvRunPort,runBlockStreams,show t<T+1 by omega] using hx t ht

/-- Actual selected source bit; a legal input-width slice is essential. -/
theorem cvRunBit_value (p : ConvertP) (w : ℕ) (hw : 0<w)
    (hch : 0 ≤ p.binPtIn-p.binPtOut) (hc : cvChop p < w)
    (ins : Array (Array (Option TV))) (T : ℕ) (x : ℕ → ℕ)
    (hx : ConvertRunInputPrefix p w ins T x) (t : ℕ) (ht : t ≤ T) :
    (cvRunBit p ins T)[t]?.getD none =
      some ⟨{w:=1},cvSelected (cvQuant p) (cvChop p) w (x t)⟩ := by
  unfold cvRunBit
  rw [cvRunPort_sample]
  have h := run_unary_delayed ins T
    (.sliceL 1 (cvOffset (cvQuant p) (p.binPtIn-p.binPtOut)) false (cvMsb (cvQuant p)))
    (cvRunInput ins T) rfl rfl (by intro n hn; cases hn)
    (fun s => ⟨cvInputTy p w,x s⟩) {w:=1}
    (fun s => cvSelected (cvQuant p) (cvChop p) w (x s))
    (cvRunInput_value p w ins T x hx) (fun s _ => cvRun_bit_comb p w (x s) hw hch hc) t ht
  simpa [Prim.latency,delayed] using h

theorem cvRunOne_value (p : ConvertP) (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    (cvRunOne p ins T)[t]?.getD none = some ⟨{w:=1},1⟩ := by
  unfold cvRunOne
  rw [cvRunPort_sample]
  have h := run_comb_delayed ins T (.constant {w:=1} 1 "1") [] rfl rfl
    (by intro n hn; cases hn) (fun _ => []) {w:=1} (fun _ => 1)
    (by simp) (by intro s hs; exact cvRun_one_comb) t ht
  simpa [Prim.latency,delayed] using h

/-- This is the actual saturated source constant, even when its mask makes
it too narrow for the desired mathematical rounding constant. -/
theorem cvRunAlmostHalf_value (p : ConvertP) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ht : t ≤ T) :
    (cvRunAlmostHalf p ins T)[t]?.getD none =
      some ⟨{w:=(p.binPtIn+1).toNat},cvAHBits p⟩ := by
  unfold cvRunAlmostHalf
  rw [cvRunPort_sample]
  have h := run_comb_delayed ins T
    (.constant {w:=(p.binPtIn+1).toNat} (almostHalf (cvQuant p) (cvChop p))
      (toString (almostHalf (cvQuant p) (cvChop p)))) [] rfl rfl
    (by intro n hn; cases hn) (fun _ => []) {w:=(p.binPtIn+1).toNat}
    (fun _ => cvAHBits p) (by simp) (by intro s hs; exact cvRun_ah_comb p) t ht
  simpa [Prim.latency,delayed] using h

theorem cvRunTweak_value (p : ConvertP) (w : ℕ) (hw : 0<w)
    (hch : 0 ≤ p.binPtIn-p.binPtOut) (hc : cvChop p < w)
    (ins : Array (Array (Option TV))) (T : ℕ) (x : ℕ → ℕ)
    (hx : ConvertRunInputPrefix p w ins T x) (t : ℕ) (ht : t ≤ T) :
    (cvRunTweak p ins T)[t]?.getD none = some ⟨{w:=1},cvTweakBit p w (x t)⟩ := by
  unfold cvRunTweak
  rw [cvRunPort_sample]
  have h := run_binary_delayed ins T (.logical (cvFn (cvQuant p)) 2 0)
    (cvRunBit p ins T) (cvRunOne p ins T) rfl rfl (by intro n hn; cases hn)
    (fun s => ⟨{w:=1},cvSelected (cvQuant p) (cvChop p) w (x s)⟩)
    (fun _ => ⟨{w:=1},1⟩) {w:=1} (fun s => cvTweakBit p w (x s))
    (cvRunBit_value p w hw hch hc ins T x hx) (cvRunOne_value p ins T)
    (by intro s hs; exact cvRun_gate_comb _ _ (cvRun_selected_lt _ _ _ _)) t ht
  simpa [Prim.latency,delayed,cvTweakBit] using h

theorem cvRunReint_value (p : ConvertP) (w : ℕ) (ins : Array (Array (Option TV)))
    (T : ℕ) (x : ℕ → ℕ) (hx : ConvertRunInputPrefix p w ins T x) (t : ℕ) (ht : t ≤ T) :
    (cvRunReint p ins T)[t]?.getD none = some ⟨{w:=w},x t⟩ := by
  unfold cvRunReint
  rw [cvRunPort_sample]
  have h := run_unary_delayed ins T (.reinterpret .unsigned 0) (cvRunInput ins T)
    rfl rfl (by intro n hn; cases hn) (fun s => ⟨cvInputTy p w,x s⟩) {w:=w}
    x (cvRunInput_value p w ins T x hx) (by intro s hs; exact cvRun_reint_comb p w (x s)) t ht
  simpa [Prim.latency,delayed] using h

theorem cvRunConcat_value (p : ConvertP) (w : ℕ) (hw : 0<w)
    (hch : 0 ≤ p.binPtIn-p.binPtOut) (hc : cvChop p < w)
    (ins : Array (Array (Option TV))) (T : ℕ) (x : ℕ → ℕ)
    (hx : ConvertRunInputPrefix p w ins T x) (t : ℕ) (ht : t ≤ T) :
    (cvRunConcat p ins T)[t]?.getD none = some ⟨{w:=w+1},x t*2+cvTweakBit p w (x t)⟩ := by
  unfold cvRunConcat
  rw [cvRunPort_sample]
  have h := run_binary_delayed ins T (.concat 2) (cvRunReint p ins T) (cvRunTweak p ins T)
    rfl rfl (by intro n hn; cases hn) (fun s => ⟨{w:=w},x s⟩)
    (fun s => ⟨{w:=1},cvTweakBit p w (x s)⟩) {w:=w+1}
    (fun s => x s*2+cvTweakBit p w (x s))
    (cvRunReint_value p w ins T x hx) (cvRunTweak_value p w hw hch hc ins T x hx)
    (by intro s hs; exact cvRun_concat_comb p w (x s)) t ht
  simpa [Prim.latency,delayed] using h

theorem cvRunForce1_value (p : ConvertP) (w : ℕ) (hw : 0<w)
    (hch : 0 ≤ p.binPtIn-p.binPtOut) (hc : cvChop p < w)
    (ins : Array (Array (Option TV))) (T : ℕ) (x : ℕ → ℕ)
    (hx : ConvertRunInputPrefix p w ins T x) (t : ℕ) (ht : t ≤ T) :
    (cvRunForce1 p ins T)[t]?.getD none =
      some ⟨{w:=w+1,arith:=.signed,bp:=p.binPtIn+1},x t*2+cvTweakBit p w (x t)⟩ := by
  unfold cvRunForce1
  rw [cvRunPort_sample]
  have h := run_unary_delayed ins T (.reinterpret .signed (p.binPtIn+1)) (cvRunConcat p ins T)
    rfl rfl (by intro n hn; cases hn)
    (fun s => ⟨{w:=w+1},x s*2+cvTweakBit p w (x s)⟩)
    {w:=w+1,arith:=.signed,bp:=p.binPtIn+1}
    (fun s => x s*2+cvTweakBit p w (x s))
    (cvRunConcat_value p w hw hch hc ins T x hx)
    (by intro s hs; exact cvRun_force1_comb p w (x s)) t ht
  simpa [Prim.latency,delayed] using h

theorem cvRunForce2_value (p : ConvertP) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ht : t ≤ T) :
    (cvRunForce2 p ins T)[t]?.getD none =
      some ⟨{w:=(p.binPtIn+1).toNat,bp:=p.binPtIn+1},cvAHBits p⟩ := by
  unfold cvRunForce2
  rw [cvRunPort_sample]
  have h := run_unary_delayed ins T (.reinterpretBp (p.binPtIn+1)) (cvRunAlmostHalf p ins T)
    rfl rfl (by intro n hn; cases hn) (fun _ => ⟨{w:=(p.binPtIn+1).toNat},cvAHBits p⟩)
    {w:=(p.binPtIn+1).toNat,bp:=p.binPtIn+1} (fun _ => cvAHBits p)
    (cvRunAlmostHalf_value p ins T) (by intro s hs; exact cvRun_force2_comb p) t ht
  simpa [Prim.latency,delayed] using h

/-- Actual registered adder value, before applying any ideal rounding identity.
This preserves the real source constant's saturation and current-input gate. -/
theorem cvRunAdder_raw_value (p : ConvertP) (w : ℕ) (hw : 0<w)
    (hch : 0 ≤ p.binPtIn-p.binPtOut) (hc : cvChop p < w)
    (ins : Array (Array (Option TV))) (T : ℕ) (x : ℕ → ℕ)
    (hx : ConvertRunInputPrefix p w ins T x) (t : ℕ) (ht : t ≤ T) :
    (cvRunAdder p ins T)[t]?.getD none =
      some ⟨cvOutputTy p,delayed p.latency 0 (fun s => cvRawWord p w (x s)) t⟩ := by
  unfold cvRunAdder
  rw [cvRunPort_sample]
  have h := run_binary_delayed ins T
    (.addUser .signed p.nBitsOut p.binPtOut .truncate p.o p.latency)
    (cvRunForce1 p ins T) (cvRunForce2 p ins T) rfl rfl (by intro n hn; cases hn)
    (fun s => ⟨{w:=w+1,arith:=.signed,bp:=p.binPtIn+1},x s*2+cvTweakBit p w (x s)⟩)
    (fun _ => ⟨{w:=(p.binPtIn+1).toNat,bp:=p.binPtIn+1},cvAHBits p⟩)
    (cvOutputTy p) (fun s => cvRawWord p w (x s))
    (cvRunForce1_value p w hw hch hc ins T x hx) (cvRunForce2_value p ins T)
    (by intro s hs; exact cvRun_adder_comb p w (x s)) t ht
  simpa [Prim.latency] using h

/-- The actual custom circuit computes each rounding mode and overflow mode
on fitted signed inputs in the legal non-clipping source domain. -/
theorem cvRunAdder_round_value (p : ConvertP) (w : ℕ) (hw : 0<w)
    (ho : 0 ≤ p.binPtOut) (hio : p.binPtOut ≤ p.binPtIn) (hc : cvChop p < w)
    (ins : Array (Array (Option TV))) (T : ℕ) (x : ℕ → ℕ)
    (hx : ConvertRunInputPrefix p w ins T x) (hfit : ∀ s ≤ T, x s < 2^w)
    (t : ℕ) (ht : t ≤ T) :
    (cvRunAdder p ins T)[t]?.getD none =
      some ⟨cvOutputTy p,delayed p.latency 0 (fun s => cvWord p w (x s)) t⟩ := by
  have he : delayed p.latency 0 (fun s => cvRawWord p w (x s)) t =
      delayed p.latency 0 (fun s => cvWord p w (x s)) t := by
    apply delayed_congr
    intro s hs
    exact cvRawWord_correct p w (x s) hw ho hio hc (hfit s (by omega))
  simpa [he] using cvRunAdder_raw_value p w hw (by omega) hc ins T x hx t ht

/-- If the signed output width is positive, decoding yields the exact
overflow-fitted rounded integer, with the source zero during fill. -/
theorem cvRunAdder_decoded_value (p : ConvertP) (w : ℕ) (hw : 0<w) (hout : 0<p.nBitsOut)
    (ho : 0 ≤ p.binPtOut) (hio : p.binPtOut ≤ p.binPtIn) (hc : cvChop p < w)
    (ins : Array (Array (Option TV))) (T : ℕ) (x : ℕ → ℕ)
    (hx : ConvertRunInputPrefix p w ins T x) (hfit : ∀ s ≤ T, x s < 2^w)
    (t : ℕ) (ht : t ≤ T) :
    ((cvRunAdder p ins T)[t]?.getD none).map TV.val = some
      (delayed p.latency 0 (fun s => fit p.o true p.nBitsOut
        (Fixed.round p.q (ofBits true w (x s)) (cvChop p))) t) := by
  rw [cvRunAdder_round_value p w hw ho hio hc ins T x hx hfit t ht]
  simp only [Option.map_some,delayed]
  split_ifs
  · simp [TV.val,cvOutputTy,cvWord,ofBits_toBits_fit_signed _ _ _ hout]
  · simp [TV.val,cvOutputTy,ofBits]

end Casper.Convert
