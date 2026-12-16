/- Primitive equations of the actual custom convert gates and adder. -/
import CasperLean.Blocks.ConvertProofs
namespace Casper.Convert
open Casper.Fixed Casper.HW

theorem cvRun_bit_comb (p : ConvertP) (w x : ℕ)
    (hw : 0 < w) (hch : 0 ≤ p.binPtIn - p.binPtOut) (hc : cvChop p < w) :
    (Prim.sliceL 1 (cvOffset (cvQuant p) (p.binPtIn-p.binPtOut)) false
      (cvMsb (cvQuant p))).evalComb [⟨cvInputTy p w, x⟩] =
      some ⟨{w := 1}, cvSelected (cvQuant p) (cvChop p) w x⟩ := by
  have hc' : p.binPtIn - p.binPtOut < (w : ℤ) := by
    have := Int.toNat_of_nonneg hch
    have := hc
    unfold cvChop at this
    omega
  have hto : ((w : ℤ)-1).toNat = w-1 := by omega
  cases cvQuant p <;>
    simp [cvMsb, cvOffset, cvSelected, cvInputTy, Prim.evalComb, Prim.sliceTy,
      hc', hto, cvChop] <;> try omega

theorem cvRun_gate_comb (q : Quant) (b : ℕ) (hb : b < 2) :
    (Prim.logical (cvFn q) 2 0).evalComb [⟨{w := 1}, b⟩, ⟨{w := 1}, 1⟩] =
      some ⟨{w := 1}, cvGate q b⟩ := by
  interval_cases b <;> cases q <;>
    norm_num [Prim.evalComb, cvFn, cvGate, Bool.xor, List.range_succ]

theorem cvRun_selected_lt (q : Quant) (c w x : ℕ) : cvSelected q c w x < 2 := by
  exact Nat.mod_lt _ (by decide)

theorem cvRun_one_comb :
    (Prim.constant {w:=1} 1 "1").evalComb [] = some ⟨{w:=1},1⟩ := by
  norm_num [Prim.evalComb,Fixed.toBits,Fixed.fit,Fixed.lo,Fixed.hi]

theorem cvRun_ah_comb (p : ConvertP) :
    (Prim.constant {w:=(p.binPtIn+1).toNat} (almostHalf (cvQuant p) (cvChop p))
      (toString (almostHalf (cvQuant p) (cvChop p)))).evalComb [] =
      some ⟨{w:=(p.binPtIn+1).toNat},cvAHBits p⟩ := by rfl

theorem cvRun_reint_comb (p : ConvertP) (w x : ℕ) :
    (Prim.reinterpret .unsigned 0).evalComb [⟨cvInputTy p w,x⟩] = some ⟨{w:=w},x⟩ := by rfl

theorem cvRun_concat_comb (p : ConvertP) (w x : ℕ) :
    (Prim.concat 2).evalComb [⟨{w:=w},x⟩, ⟨{w:=1},cvTweakBit p w x⟩] =
      some ⟨{w:=w+1}, x*2+cvTweakBit p w x⟩ := by
  simp [Prim.evalComb,Prim.concatOk]

theorem cvRun_force1_comb (p : ConvertP) (w x : ℕ) :
    (Prim.reinterpret .signed (p.binPtIn+1)).evalComb
      [⟨{w:=w+1},x*2+cvTweakBit p w x⟩] =
      some ⟨{w:=w+1,arith:=.signed,bp:=p.binPtIn+1},x*2+cvTweakBit p w x⟩ := by rfl

theorem cvRun_force2_comb (p : ConvertP) :
    (Prim.reinterpretBp (p.binPtIn+1)).evalComb [⟨{w:=(p.binPtIn+1).toNat},cvAHBits p⟩] =
      some ⟨{w:=(p.binPtIn+1).toNat,bp:=p.binPtIn+1},cvAHBits p⟩ := by rfl

theorem cvRun_adder_comb (p : ConvertP) (w x : ℕ) :
    (Prim.addUser .signed p.nBitsOut p.binPtOut .truncate p.o p.latency).evalComb
      [⟨{w:=w+1,arith:=.signed,bp:=p.binPtIn+1},x*2+cvTweakBit p w x⟩,
       ⟨{w:=(p.binPtIn+1).toNat,bp:=p.binPtIn+1},cvAHBits p⟩] =
      some ⟨cvOutputTy p,cvRawWord p w x⟩ := by
  simp [Prim.evalComb,cvOutputTy,cvRawWord,cvRawSum,TV.val,Fixed.ofBits]
end Casper.Convert
