/- Bit-exact values of the generated singleton coeff_gen hierarchy. -/
import CasperLean.Blocks.CoeffGenStaticRunProofs
import CasperLean.Blocks.Twiddle
import CasperLean.Core.FixedProofs
import CasperLean.Core.ComplexBits

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Real constant's exact encoded bits after the generated Constant's saturation.
The underlying machine-computed expression is kept intact. -/
def coeffGenStaticRealBits (p : CoeffGenP) (k : ℤ) : ℕ :=
  toBits p.coeffBitWidth (fit .saturate true p.coeffBitWidth
    (staticCoeffStr p.FFTSize p.coeffBitWidth k).1.2)

/-- Imaginary constant's exact encoded bits after the generated Constant's saturation. -/
def coeffGenStaticImagBits (p : CoeffGenP) (k : ℤ) : ℕ :=
  toBits p.coeffBitWidth (fit .saturate true p.coeffBitWidth
    (staticCoeffStr p.FFTSize p.coeffBitWidth k).2.2)

/-- Physical ri_to_c output; no ideal trigonometric identity is assumed. -/
def coeffGenStaticValue (p : CoeffGenP) (k : ℤ) : TV :=
  ⟨{w := 2*p.coeffBitWidth},
    coeffGenStaticRealBits p k * 2^p.coeffBitWidth + coeffGenStaticImagBits p k⟩

/-- The coefficient pair fits the declared physical bus width. -/
theorem coeffGenStaticValue_fits (p : CoeffGenP) (k : ℤ) :
    (coeffGenStaticValue p k).bits < 2^(2*p.coeffBitWidth) := by
  exact Casper.ComplexBits.packed_lt p.coeffBitWidth _ _
    (toBits_lt _ _) (toBits_lt _ _)

private theorem cgs_real_value (p : CoeffGenP) (k : ℤ)
    (ins : Array CoeffGenStaticStream) (T t : ℕ) (ht : t ≤ T) :
    ((coeffGenStaticConst p k false ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨coeffGenStaticTy p,coeffGenStaticRealBits p k⟩ := by
  simp [coeffGenStaticConst,runBlockStreams,coeffGenStaticReal,coeffGenStaticTy,
    coeffGenStaticRealBits,Prim.stateful,Prim.evalComb,Prim.latency,show t < T+1 by omega]

private theorem cgs_imag_value (p : CoeffGenP) (k : ℤ)
    (ins : Array CoeffGenStaticStream) (T t : ℕ) (ht : t ≤ T) :
    ((coeffGenStaticConst p k true ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨coeffGenStaticTy p,coeffGenStaticImagBits p k⟩ := by
  simp [coeffGenStaticConst,runBlockStreams,coeffGenStaticImag,coeffGenStaticTy,
    coeffGenStaticImagBits,Prim.stateful,Prim.evalComb,Prim.latency,show t < T+1 by omega]

private theorem cgs_pack_value (p : CoeffGenP) (k : ℤ)
    (ins : Array CoeffGenStaticStream) (T t : ℕ) (ht : t ≤ T) :
    ((coeffGenStaticPacked p k ins T)[0]?.bind (·[t]?)).getD none =
      some (coeffGenStaticValue p k) := by
  let srcs := [coeffGenStaticAt (coeffGenStaticConst p k false ins T) T 0,
    coeffGenStaticAt (coeffGenStaticConst p k true ins T) T 0]
  have hr : (srcs.toArray[0]?.bind (·[t]?)).getD none =
      some ⟨coeffGenStaticTy p,coeffGenStaticRealBits p k⟩ := by
    simpa [srcs,coeffGenStaticAt,coeffGenStaticNone,run_sample_default] using cgs_real_value p k ins T t ht
  have hi : (srcs.toArray[1]?.bind (·[t]?)).getD none =
      some ⟨coeffGenStaticTy p,coeffGenStaticImagBits p k⟩ := by
    simpa [srcs,coeffGenStaticAt,coeffGenStaticNone,run_sample_default] using cgs_imag_value p k ins T t ht
  have h := riToC_run_value T t srcs.toArray
    ⟨coeffGenStaticTy p,coeffGenStaticRealBits p k⟩
    ⟨coeffGenStaticTy p,coeffGenStaticImagBits p k⟩ ht hr hi
  change ((runBlockStreams ins T coeffGenStaticPack srcs)[0]?.bind (·[t]?)).getD none = _
  rw [show coeffGenStaticPack = .lib "casper_library_misc/ri_to_c" [] 2 1
      (Netlist.sem 64 (pure riToC : Except String _)) from rfl,
    run_lib_sample ins T _ _ _ _ _ _ 0 t (by omega)]
  simpa [Netlist.sem,pure,Except.pure,coeffGenStaticValue,coeffGenStaticTy,two_mul] using h

/-- Every cycle emits the exact encoded real/imaginary pair, even for absent inputs. -/
theorem coeffGenStaticDrawing_run_value (p : CoeffGenP) (k : ℤ)
    (ins : Array CoeffGenStaticStream) (T t : ℕ) (ht : t ≤ T) :
    (((coeffGenStaticDrawing p k).run ins T)[0]?.bind (·[t]?)).getD none =
      some (coeffGenStaticValue p k) := by
  rw [coeffGenStaticDrawing_run]
  cases ha : p.async <;> cases hm : p.misc <;>
    simpa [coeffGenStaticRunStreams,ha,hm,coeffGenStaticAt,coeffGenStaticNone,
      run_sample_default] using cgs_pack_value p k ins T t ht

/-- Value theorem for the actual generated singleton branch. -/
theorem coeffGenStatic_sem_value (p : CoeffGenP) (k : ℤ)
    (hfft : 0 < p.FFTSize) (hk : p.coeffs = [k])
    (override : Option (Array CoeffGenStaticStream → ℕ → Array CoeffGenStaticStream))
    (fuel T t : ℕ) (ins : Array CoeffGenStaticStream) (ht : t ≤ T) :
    ((Netlist.sem fuel (coeffGen p override) ins T)[0]?.bind (·[t]?)).getD none =
      some (coeffGenStaticValue p k) := by
  rw [coeffGenStatic_generate p k hfft hk override]
  exact coeffGenStaticDrawing_run_value p k ins T t ht

/-- Dynamic-valid port is the exact optional enable sample; it does not gate the constant. -/
theorem coeffGenStatic_sem_valid (p : CoeffGenP) (k : ℤ)
    (hfft : 0 < p.FFTSize) (hk : p.coeffs = [k]) (ha : p.async = true)
    (override : Option (Array CoeffGenStaticStream → ℕ → Array CoeffGenStaticStream))
    (fuel T t : ℕ) (ins : Array CoeffGenStaticStream) (ht : t ≤ T) :
    ((Netlist.sem fuel (coeffGen p override) ins T)[1]?.bind (·[t]?)).getD none =
      (ins[1]?.bind (·[t]?)).getD none := by
  rw [coeffGenStatic_sem p k hfft hk override]
  cases hm : p.misc <;> simp [coeffGenStaticRunStreams,coeffGenStaticInput,ha,hm,show t < T+1 by omega]

/-- Optional misc is the exact input sample, with its physical port following async. -/
theorem coeffGenStatic_sem_misc (p : CoeffGenP) (k : ℤ)
    (hfft : 0 < p.FFTSize) (hk : p.coeffs = [k]) (hm : p.misc = true)
    (override : Option (Array CoeffGenStaticStream → ℕ → Array CoeffGenStaticStream))
    (fuel T t : ℕ) (ins : Array CoeffGenStaticStream) (ht : t ≤ T) :
    ((Netlist.sem fuel (coeffGen p override) ins T)[if p.async then 2 else 1]?.bind (·[t]?)).getD none =
      (ins[if p.async then 2 else 1]?.bind (·[t]?)).getD none := by
  rw [coeffGenStatic_sem p k hfft hk override]
  cases ha : p.async <;> simp [coeffGenStaticRunStreams,coeffGenStaticInput,ha,hm,show t < T+1 by omega]

/-- `subSem` uses the proved actual runner, as needed by the parent twiddle. -/
theorem coeffGenStatic_subSem (p : CoeffGenP) (k : ℤ)
    (hfft : 0 < p.FFTSize) (hk : p.coeffs = [k])
    (override : Option (Array CoeffGenStaticStream → ℕ → Array CoeffGenStaticStream)) :
    subSem (coeffGen p override) = .ok (fun ins T => coeffGenStaticRunStreams p k ins T) := by
  rw [coeffGenStatic_generate p k hfft hk override]
  simp [subSem,coeffGenStaticDrawing_run,pure,Except.pure]

/-- The packed word contains the exact real constant in its high field. -/
theorem coeffGenStaticValue_real (p : CoeffGenP) (k : ℤ) :
    Casper.field [p.coeffBitWidth,p.coeffBitWidth] (coeffGenStaticValue p k).bits 0 =
      coeffGenStaticRealBits p k := by
  have hf : Casper.Fits [(coeffGenStaticRealBits p k,p.coeffBitWidth),
      (coeffGenStaticImagBits p k,p.coeffBitWidth)] := by
    simp [Casper.Fits,coeffGenStaticRealBits,coeffGenStaticImagBits,toBits_lt]
  have h := Casper.field_concat _ hf 0 (by simp)
  simpa [Casper.concat,coeffGenStaticValue] using h

/-- The packed word contains the exact imaginary constant in its low field. -/
theorem coeffGenStaticValue_imag (p : CoeffGenP) (k : ℤ) :
    Casper.field [p.coeffBitWidth,p.coeffBitWidth] (coeffGenStaticValue p k).bits 1 =
      coeffGenStaticImagBits p k := by
  have hf : Casper.Fits [(coeffGenStaticRealBits p k,p.coeffBitWidth),
      (coeffGenStaticImagBits p k,p.coeffBitWidth)] := by
    simp [Casper.Fits,coeffGenStaticRealBits,coeffGenStaticImagBits,toBits_lt]
  have h := Casper.field_concat _ hf 1 (by simp)
  simpa [Casper.concat,coeffGenStaticValue] using h

/-- Decoding each positive-width signed component yields the actual saturated integer. -/
theorem coeffGenStaticValue_decoded (p : CoeffGenP) (k : ℤ) (hw : 0 < p.coeffBitWidth) :
    ofBits true p.coeffBitWidth (Casper.field [p.coeffBitWidth,p.coeffBitWidth]
      (coeffGenStaticValue p k).bits 0) =
        fit .saturate true p.coeffBitWidth (staticCoeffStr p.FFTSize p.coeffBitWidth k).1.2 ∧
    ofBits true p.coeffBitWidth (Casper.field [p.coeffBitWidth,p.coeffBitWidth]
      (coeffGenStaticValue p k).bits 1) =
        fit .saturate true p.coeffBitWidth (staticCoeffStr p.FFTSize p.coeffBitWidth k).2.2 := by
  rw [coeffGenStaticValue_real,coeffGenStaticValue_imag]
  exact ⟨ofBits_toBits_fit_signed _ _ _ hw,ofBits_toBits_fit_signed _ _ _ hw⟩

/-- The public output interface has the same constant for every input function. -/
theorem coeffGenStatic_out_value (p : CoeffGenP) (k : ℤ)
    (hfft : 0 < p.FFTSize) (hk : p.coeffs = [k])
    (override : Option (Array CoeffGenStaticStream → ℕ → Array CoeffGenStaticStream))
    (nl : Netlist CG) (hg : coeffGen p override = .ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) :
    nl.out inp fuel 1 t = some (coeffGenStaticValue p k) := by
  rw [coeffGenStatic_generate p k hfft hk override] at hg
  cases Except.ok.inj hg
  unfold Netlist.out
  exact coeffGenStaticDrawing_run_value p k _ t t (Nat.le_refl t)

end Casper.Blocks
