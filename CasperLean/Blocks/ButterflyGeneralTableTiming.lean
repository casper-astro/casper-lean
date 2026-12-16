/- Complete data startup of the actual table twiddle plus parent arithmetic and shifts. -/
import CasperLean.Blocks.ButterflyGeneralTableOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def butterflyGeneralTableFixedLatency (p : ButterflyP) : ℕ :=
  butterflyGeneralTableLatency p+butterflyPassAddL p+p.convLatency

def butterflyGeneralTableDynamicLatency (p : ButterflyP) : ℕ :=
  butterflyGeneralTableLatency p+butterflyPassAddL p+1+p.convLatency

theorem butterflyGeneralTableTotalLatency_fixed (p : ButterflyP)
    (h : p.bitgrowth=true ∨ p.hardcodeShifts=true) :
    butterflyGeneralTableTotalLatency p=butterflyGeneralTableFixedLatency p := by
  rcases h with h|h <;> simp [butterflyGeneralTableTotalLatency,butterflyGeneralTableFixedLatency,
    butterflySyncLatency,butterflyPassAddL,h,Nat.add_assoc]

theorem butterflyGeneralTableTotalLatency_dynamic (p : ButterflyP)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=false) :
    butterflyGeneralTableTotalLatency p=butterflyGeneralTableDynamicLatency p := by
  simp [butterflyGeneralTableTotalLatency,butterflyGeneralTableDynamicLatency,
    butterflySyncLatency,butterflyPassAddL,hg,hh,Nat.add_assoc]

private theorem bgtt_round_zero (q : Quant) (c : ℕ) : Fixed.round q 0 c = 0 := by
  cases q <;> simp [Fixed.round]
private theorem bgtt_requant_zero (q : Quant) (bi bo : ℤ) : requant q 0 bi bo = 0 := by
  simp [requant,bgtt_round_zero]
private theorem bgtt_fit_zero (o : Ovf) (sg : Bool) (w : ℕ) : fit o sg w 0 = 0 := by
  have hp : (1:ℤ) ≤ 2^(w-1) := by
    have h : (0:ℤ) < 2^(w-1) := pow_pos (by omega) _
    omega
  cases o <;> cases sg <;> simp [fit,lo,hi,hp]
private theorem bgtt_laneWord_zero (lanes : List BusAddsubLane) (i : ℕ)
     :
    busAddsubLaneWord lanes i 0 0 = 0 := by
  simp [busAddsubLaneWord,busAddsubFieldA,busAddsubFieldB,
    addSubValue,addSubExact,field,TV.val,ofBits,bgtt_requant_zero,
    bgtt_fit_zero,toBits]
private theorem bgtt_concat_zero_prim (vs : List TV) (h : ∀ v ∈ vs, v.bits=0) :
    Casper.concat (vs.map fun v => (v.bits,v.ty.w))=0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv : v.bits=0 := h v (by simp)
    have ht : ∀ u∈vs, u.bits=0 := by intro u hu; exact h u (by simp [hu])
    simp [Casper.concat,hv,ih ht]
private theorem bgtt_addOutput_zero (lanes : List BusAddsubLane) (L : ℕ) (x y : ℕ → ℕ)
    (t : ℕ) (hx : L≤t → x (t-L)=0) (hy : L≤t → y (t-L)=0) :
    (busAddsubOutput lanes L x y t).bits=0 := by
  by_cases h : L≤t
  · change Casper.concat (((List.range lanes.length).map
      (fun i => busAddsubLaneValue lanes L x y t i)).map
      fun v => (v.bits,v.ty.w))=0
    apply bgtt_concat_zero_prim
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    simp [busAddsubLaneValue,delayed_of_le 0 _ h,
      hx h,hy h,bgtt_laneWord_zero]
  · rw [busAddsubOutput_startup lanes L x y t (by omega)]
private theorem bgtt_arith_zero (p : ButterflyP) (sub : Bool) (x y : ℕ → ℕ)
    (D t : ℕ) (hx : ∀ s<D, x s=0) (hy : ∀ s<D, y s=0)
    (ht : t<D+butterflyPassAddL p) :
    (butterflyArithmeticValue p sub x y t).bits=0 := by
  exact bgtt_addOutput_zero (butterflyArithmeticLanes p sub) (butterflyPassAddL p)
    x y t (by intro h; exact hx _ (by omega)) (by intro h; exact hy _ (by omega))
private theorem bgtt_convertWord_zero (lanes : List BusConvertLane) (i : ℕ) :
    busConvertLaneWord lanes i 0=0 := by
  simp [busConvertLaneWord,field,ofBits,bgtt_requant_zero,bgtt_fit_zero,toBits]
private theorem bgtt_convertOutput_zero (lanes : List BusConvertLane) (L : ℕ)
    (x : ℕ → ℕ) (t : ℕ) (hx : L≤t → x (t-L)=0) :
    (busConvertOutput lanes L x t).bits=0 := by
  by_cases h : L≤t
  · change Casper.concat (((List.range lanes.length).map
      (fun i => busConvertLaneValue lanes L x t i)).map
      fun v => (v.bits,v.ty.w))=0
    apply bgtt_concat_zero_prim
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    simp [busConvertLaneValue,delayed_of_le 0 _ h,hx h,bgtt_convertWord_zero]
  · rw [busConvertOutput_startup lanes L x t (by omega)]



/-- Both true child operands are zero during table-twiddle startup. -/
theorem butterflyGeneralTable_operands_startup (p : ButterflyP) (stage : ℕ) (q : BusConvertQuant) (o : Ovf)
    (a b : ℕ → TV) (rst : ℕ → Bool) (t : ℕ) (ht : t<butterflyGeneralTableLatency p) :
    butterflyGeneralTableA p a t=0 ∧ butterflyGeneralTableB p stage q o b rst t=0 := by
  constructor
  · exact delayed_of_lt 0 _ ht
  · simpa [butterflyGeneralTableB] using congrArg TV.bits
      (tgTableOutput_startup (butterflyTwiddleParams p) stage q o b rst (fun _ => false) t ht)

private theorem bgtt_concat_zero (p : ButterflyP) (stage : ℕ) (q : BusConvertQuant) (o : Ovf)
    (a b : ℕ → TV) (rst : ℕ → Bool) (t : ℕ)
    (ht : t<butterflyGeneralTableLatency p+butterflyPassAddL p) :
    butterflyArithmeticConcat p (butterflyGeneralTableA p a) (butterflyGeneralTableB p stage q o b rst) t=0 := by
  have ha : ∀ s<butterflyGeneralTableLatency p, butterflyGeneralTableA p a s=0 :=
    fun s hs => (butterflyGeneralTable_operands_startup p stage q o a b rst s hs).1
  have hb : ∀ s<butterflyGeneralTableLatency p, butterflyGeneralTableB p stage q o b rst s=0 :=
    fun s hs => (butterflyGeneralTable_operands_startup p stage q o a b rst s hs).2
  have h0 := bgtt_arith_zero p false (butterflyGeneralTableA p a) (butterflyGeneralTableB p stage q o b rst)
    (butterflyGeneralTableLatency p) t ha hb ht
  have h1 := bgtt_arith_zero p true (butterflyGeneralTableA p a) (butterflyGeneralTableB p stage q o b rst)
    (butterflyGeneralTableLatency p) t ha hb ht
  simp [butterflyArithmeticConcat,h0,h1]

/-- Growth data is zero through the complete child, parent-adder and converter fill. -/
theorem butterflyGeneralTableGrowthData_startup (p : ButterflyP) (stage : ℕ) (q : BusConvertQuant) (o : Ovf)
    (a b : ℕ → TV) (rst : ℕ → Bool) (t : ℕ) (ht : t<butterflyGeneralTableFixedLatency p) :
    (butterflyGrowthData p q o (butterflyGeneralTableA p a) (butterflyGeneralTableB p stage q o b rst) t).bits=0 := by
  apply bgtt_convertOutput_zero
  intro hC
  exact bgtt_concat_zero p stage q o a b rst (t-p.convLatency)
    (by unfold butterflyGeneralTableFixedLatency at ht; omega)

/-- Both source hardcoded downshift choices preserve the full zero startup. -/
theorem butterflyGeneralTableStaticShiftData_startup (p : ButterflyP) (stage : ℕ) (q : BusConvertQuant) (o : Ovf)
    (a b : ℕ → TV) (rst : ℕ → Bool) (t : ℕ) (ht : t<butterflyGeneralTableFixedLatency p) :
    (butterflyStaticShiftData p q o (butterflyGeneralTableA p a) (butterflyGeneralTableB p stage q o b rst) t).bits=0 := by
  apply bgtt_convertOutput_zero
  intro hC
  have h := bgtt_concat_zero p stage q o a b rst (t-p.convLatency)
    (by unfold butterflyGeneralTableFixedLatency at ht; omega)
  simp [butterflyStaticShiftBits,h]

private theorem bgtt_norm_zero (p : ButterflyP) (stage : ℕ) (q : BusConvertQuant) (o : Ovf)
    (down : Bool) (a b : ℕ → TV) (rst : ℕ → Bool) (t : ℕ)
    (ht : t<butterflyGeneralTableLatency p+butterflyPassAddL p) :
    (butterflyDynamicNormValue p down (butterflyGeneralTableA p a)
      (butterflyGeneralTableB p stage q o b rst) t).bits=0 := by
  apply bgtt_convertOutput_zero
  intro _
  have h := bgtt_concat_zero p stage q o a b rst t ht
  simp [butterflyDynamicNormSource,h]

private theorem bgtt_mux_zero (p : ButterflyP) (stage : ℕ) (q : BusConvertQuant) (o : Ovf)
    (shift : ℕ → ℕ) (a b : ℕ → TV) (rst : ℕ → Bool) (t : ℕ)
    (ht : t<butterflyGeneralTableLatency p+butterflyPassAddL p+1) :
    (butterflyDynamicMuxValue p shift (butterflyGeneralTableA p a)
      (butterflyGeneralTableB p stage q o b rst) t).bits=0 := by
  by_cases h : 1 ≤ t
  · have hu : t-1<butterflyGeneralTableLatency p+butterflyPassAddL p := by omega
    change Casper.concat (((List.range (butterflyDynamicMuxWidths p).length).map
      (busMuxLaneValue 2 (butterflyDynamicMuxWidths p) 1
        (butterflyDynamicSelector p shift)
        (fun k s => butterflyDynamicNormValue p (k=1)
          (butterflyGeneralTableA p a) (butterflyGeneralTableB p stage q o b rst) s) t)).map
      fun v => (v.bits,v.ty.w))=0
    apply bgtt_concat_zero_prim
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    have hz (k : ℕ) : (butterflyDynamicNormValue p (k=1)
        (butterflyGeneralTableA p a) (butterflyGeneralTableB p stage q o b rst) (t-1)).bits=0 :=
      bgtt_norm_zero p stage q o (k=1) a b rst (t-1) hu
    simp [busMuxLaneValue,delayed_of_le 0 _ h,busMuxLaneBits,hz,field]
  · rw [show butterflyDynamicMuxValue p shift (butterflyGeneralTableA p a)
      (butterflyGeneralTableB p stage q o b rst) t =
      busMuxOutput 2 (butterflyDynamicMuxWidths p) 1 (butterflyDynamicSelector p shift)
        (fun k s => butterflyDynamicNormValue p (k=1)
          (butterflyGeneralTableA p a) (butterflyGeneralTableB p stage q o b rst) s) t from rfl,
      busMuxOutput_startup _ _ _ _ _ _ (by omega)]

/-- The source mux adds its own cycle, with both actual candidates initially zero. -/
theorem butterflyGeneralTableDynamicData_startup (p : ButterflyP) (stage : ℕ) (q : BusConvertQuant) (o : Ovf)
    (shift : ℕ → ℕ) (a b : ℕ → TV) (rst : ℕ → Bool) (t : ℕ)
    (ht : t<butterflyGeneralTableDynamicLatency p) :
    (butterflyDynamicData p q o shift (butterflyGeneralTableA p a)
      (butterflyGeneralTableB p stage q o b rst) t).bits=0 := by
  apply bgtt_convertOutput_zero
  intro hC
  exact bgtt_mux_zero p stage q o shift a b rst (t-p.convLatency)
    (by unfold butterflyGeneralTableDynamicLatency at ht; omega)

end Casper.Blocks
