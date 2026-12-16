/- Source butterfly add/sub is full precision, even with the extra general B bit. -/
import CasperLean.FFT.BiplexNumericalDyadic

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Unequal signed inputs fit exactly in one extra bit beyond the wider input. -/
theorem biplexSignedAdd_range (wa wb : ℕ) (hw : 0<wa) (hab : wa≤wb)
    (a b : ℕ) (ha : a<2^wa) (hb : b<2^wb) (sub : Bool) :
    BiplexSignedRange (wb+1)
      (if sub then ofBits true wa a-ofBits true wb b else ofBits true wa a+ofBits true wb b) := by
  obtain ⟨ha0,ha1⟩ := ofBits_signed_bounds wa a hw ha
  obtain ⟨hb0,hb1⟩ := ofBits_signed_bounds wb b (by omega) hb
  have hp : (2:ℤ)^(wa-1)≤2^(wb-1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have he := pow_width wb (by omega)
  unfold BiplexSignedRange
  simp only [Nat.add_sub_cancel]
  cases sub <;> simp only [Bool.false_eq_true,↓reduceIte] <;> constructor <;> omega

/-- Both real and imaginary copies have the actual wider-B source format. -/
theorem biplexArithmetic_lanes (p : ButterflyP) (sub : Bool) :
    butterflyArithmeticLanes p sub=List.replicate (2*p.nInputs)
      (busAddsubButterflyLane p.inputBitWidth (butterflyArithmeticBWidth p) p.binPtIn p.binPtIn sub) := by
  unfold butterflyArithmeticLanes busAddsubComplexLanes busAddsubButterflyLanes
  rw [List.flatMap_replicate]
  change (List.replicate p.nInputs (List.replicate 2 _)).flatten=_
  rw [List.flatten_replicate_replicate,Nat.mul_comm]

/-- The actual source add/sub lane decodes to exact integer addition/subtraction.
Representability is proved from the emitted extra bit; callers need no
no-overflow premise and the incoming raw words may be unrestricted. -/
theorem biplexArithmetic_decoded (p : ButterflyP) (sub : Bool) (x y i : ℕ)
    (hw : 0<p.inputBitWidth) (hi : i<2*p.nInputs) :
    ofBits true (butterflyArithmeticBWidth p+1)
      (Casper.field (List.replicate (2*p.nInputs) (butterflyArithmeticBWidth p+1))
        (biplexAddNow (butterflyArithmeticLanes p sub) x y).bits i)=
      let a := ofBits true p.inputBitWidth (Casper.field (List.replicate (2*p.nInputs) p.inputBitWidth) x i)
      let b := ofBits true (butterflyArithmeticBWidth p)
        (Casper.field (List.replicate (2*p.nInputs) (butterflyArithmeticBWidth p)) y i)
      if sub then a-b else a+b := by
  let l := busAddsubButterflyLane p.inputBitWidth (butterflyArithmeticBWidth p) p.binPtIn p.binPtIn sub
  let ls := List.replicate (2*p.nInputs) l
  have hil : i<ls.length := by simpa [ls] using hi
  have hat : busAddsubAt ls i=l := by
    simp [busAddsubAt,ls,List.getElem?_eq_getElem (by simpa using hi : i<(List.replicate (2*p.nInputs) l).length)]
  have hwa : busAddsubWidthsA ls=List.replicate (2*p.nInputs) p.inputBitWidth := by
    simp [busAddsubWidthsA,busAddsubInputsA,busExpandWidths,ls,l,busAddsubButterflyLane]
  have hwb : busAddsubWidthsB ls=List.replicate (2*p.nInputs) (butterflyArithmeticBWidth p) := by
    simp [busAddsubWidthsB,busAddsubInputsB,busExpandWidths,ls,l,busAddsubButterflyLane]
  have hwo : busAddsubOutputWidths ls=List.replicate (2*p.nInputs) (butterflyArithmeticBWidth p+1) := by
    simp [busAddsubOutputWidths,ls,l,busAddsubButterflyLane]
  have h := biplexAddNow_field ls x y i hil
  simp only [hat,busAddsubFieldA,busAddsubFieldB,hwa,hwb,l,busAddsubButterflyLane,
    BusAddsubLane.arith,BusExpandLane.ty,↓reduceIte,addSubExact,TV.val,max_self,
    sub_self,Int.toNat_zero,pow_zero,mul_one,requant_same,BusAddsubQuant.mode] at h
  simp only [Bool.false_eq_true,not_false_eq_true,and_true,decide_true] at h
  rw [biplexArithmetic_lanes]
  change ofBits true (butterflyArithmeticBWidth p+1)
    (Casper.field (List.replicate (2*p.nInputs) (butterflyArithmeticBWidth p+1)) (biplexAddNow ls x y).bits i)=_
  rw [←hwo,h]
  have hf (w z : ℕ) : Casper.field (List.replicate (2*p.nInputs) w) z i<2^w := by
    have := Casper.field_lt (List.replicate (2*p.nInputs) w) z i
    simpa [List.getD,List.getElem?_eq_getElem (by simpa using hi : i<(List.replicate (2*p.nInputs) w).length)] using this
  rw [biplexDecode_fit .wrap _ _ (by omega)]
  exact biplexFit_exact .wrap _ _ (by omega)
    (biplexSignedAdd_range p.inputBitWidth (butterflyArithmeticBWidth p) hw
      (butterflyArithmeticBWidth_ge p) _ _ (hf _ x) (hf _ y) sub)

/-- The proved exact source lane is also addition/subtraction of rational
fixed-point values at its unchanged binary point. -/
theorem biplexArithmetic_dyadic (p : ButterflyP) (sub : Bool) (x y i : ℕ)
    (hw : 0<p.inputBitWidth) (hi : i<2*p.nInputs) :
    biplexDyadic p.binPtIn (ofBits true (butterflyArithmeticBWidth p+1)
      (Casper.field (List.replicate (2*p.nInputs) (butterflyArithmeticBWidth p+1))
        (biplexAddNow (butterflyArithmeticLanes p sub) x y).bits i))=
      let a := biplexDyadic p.binPtIn (ofBits true p.inputBitWidth
        (Casper.field (List.replicate (2*p.nInputs) p.inputBitWidth) x i))
      let b := biplexDyadic p.binPtIn (ofBits true (butterflyArithmeticBWidth p)
        (Casper.field (List.replicate (2*p.nInputs) (butterflyArithmeticBWidth p)) y i))
      if sub then a-b else a+b := by
  rw [biplexArithmetic_decoded p sub x y i hw hi]
  cases sub <;> simp [biplexDyadic_add,biplexDyadic_sub]

end Casper.FFT
