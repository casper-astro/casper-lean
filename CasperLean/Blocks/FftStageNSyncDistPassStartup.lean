/- Guaranteed source parent startup for the pass-through first stage. -/
import CasperLean.Blocks.FftStageNSyncDistPassOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem fsp_round_zero (q : Quant) (c : ℕ) : Fixed.round q 0 c = 0 := by
  cases q <;> simp [Fixed.round]
private theorem fsp_requant_zero (q : Quant) (bi bo : ℤ) : requant q 0 bi bo = 0 := by
  simp [requant,fsp_round_zero]
private theorem fsp_fit_zero (o : Ovf) (sg : Bool) (w : ℕ) : fit o sg w 0 = 0 := by
  have hp : (1:ℤ) ≤ 2^(w-1) := by
    have h : (0:ℤ) < 2^(w-1) := pow_pos (by omega) _
    omega
  cases o <;> cases sg <;> simp [fit,lo,hi,hp]
private theorem fsp_laneWord_zero (lanes : List BusAddsubLane) (i : ℕ)
     :
    busAddsubLaneWord lanes i 0 0 = 0 := by
  simp [busAddsubLaneWord,busAddsubFieldA,busAddsubFieldB,
    addSubValue,addSubExact,field,TV.val,ofBits,fsp_requant_zero,
    fsp_fit_zero,toBits]
private theorem fsp_concat_zero_prim (vs : List TV) (h : ∀ v ∈ vs, v.bits=0) :
    Casper.concat (vs.map fun v => (v.bits,v.ty.w))=0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv : v.bits=0 := h v (by simp)
    have ht : ∀ u∈vs, u.bits=0 := by intro u hu; exact h u (by simp [hu])
    simp [Casper.concat,hv,ih ht]
private theorem fsp_addOutput_zero (lanes : List BusAddsubLane) (L : ℕ) (x y : ℕ → ℕ)
    (t : ℕ) (hx : L≤t → x (t-L)=0) (hy : L≤t → y (t-L)=0) :
    (busAddsubOutput lanes L x y t).bits=0 := by
  by_cases h : L≤t
  · change Casper.concat (((List.range lanes.length).map
      (fun i => busAddsubLaneValue lanes L x y t i)).map
      fun v => (v.bits,v.ty.w))=0
    apply fsp_concat_zero_prim
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    simp [busAddsubLaneValue,delayed_of_le 0 _ h,
      hx h,hy h,fsp_laneWord_zero]
  · rw [busAddsubOutput_startup lanes L x y t (by omega)]
private theorem fsp_arith_zero (p : ButterflyP) (sub : Bool) (x y : ℕ → ℕ)
    (D t : ℕ) (hx : ∀ s<D, x s=0) (hy : ∀ s<D, y s=0)
    (ht : t<D+butterflyPassAddL p) :
    (butterflyArithmeticValue p sub x y t).bits=0 := by
  exact fsp_addOutput_zero (butterflyArithmeticLanes p sub) (butterflyPassAddL p)
    x y t (by intro h; exact hx _ (by omega)) (by intro h; exact hy _ (by omega))
private theorem fsp_convertWord_zero (lanes : List BusConvertLane) (i : ℕ) :
    busConvertLaneWord lanes i 0=0 := by
  simp [busConvertLaneWord,field,ofBits,fsp_requant_zero,fsp_fit_zero,toBits]
private theorem fsp_convertOutput_zero (lanes : List BusConvertLane) (L : ℕ)
    (x : ℕ → ℕ) (t : ℕ) (hx : L≤t → x (t-L)=0) :
    (busConvertOutput lanes L x t).bits=0 := by
  by_cases h : L≤t
  · change Casper.concat (((List.range lanes.length).map
      (fun i => busConvertLaneValue lanes L x t i)).map
      fun v => (v.bits,v.ty.w))=0
    apply fsp_concat_zero_prim
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    simp [busConvertLaneValue,delayed_of_le 0 _ h,hx h,fsp_convertWord_zero]
  · rw [busConvertOutput_startup lanes L x t (by omega)]

private theorem fsp_concat_zero (p : ButterflyP) (x y : ℕ → ℕ) (t : ℕ)
    (ht : t<butterflyPassAddL p) : butterflyArithmeticConcat p x y t=0 := by
  have h0 := fsp_arith_zero p false x y 0 t (by simp) (by simp) (by simpa using ht)
  have h1 := fsp_arith_zero p true x y 0 t (by simp) (by simp) (by simpa using ht)
  simp [butterflyArithmeticConcat,h0,h1]

private theorem fsp_norm_zero (p : ButterflyP) (down : Bool) (x y : ℕ → ℕ) (t : ℕ)
    (ht : t<butterflyPassAddL p) : (butterflyDynamicNormValue p down x y t).bits=0 := by
  apply fsp_convertOutput_zero
  intro _
  have h := fsp_concat_zero p x y t ht
  simp [butterflyDynamicNormSource,h]

private theorem fsp_mux_zero (p : ButterflyP) (shift x y : ℕ → ℕ) (t : ℕ)
    (ht : t<butterflyPassAddL p+1) :
    (butterflyDynamicMuxValue p shift x
      y t).bits=0 := by
  by_cases h : 1 ≤ t
  · have hu : t-1<butterflyPassAddL p := by omega
    change Casper.concat (((List.range (butterflyDynamicMuxWidths p).length).map
      (busMuxLaneValue 2 (butterflyDynamicMuxWidths p) 1
        (butterflyDynamicSelector p shift)
        (fun k s => butterflyDynamicNormValue p (k=1)
          x y s) t)).map
      fun v => (v.bits,v.ty.w))=0
    apply fsp_concat_zero_prim
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    have hz (k : ℕ) : (butterflyDynamicNormValue p (k=1)
        x y (t-1)).bits=0 :=
      fsp_norm_zero p (k=1) x y (t-1) hu
    simp [busMuxLaneValue,delayed_of_le 0 _ h,busMuxLaneBits,hz,field]
  · rw [show butterflyDynamicMuxValue p shift x
      y t =
      busMuxOutput 2 (butterflyDynamicMuxWidths p) 1 (butterflyDynamicSelector p shift)
        (fun k s => butterflyDynamicNormValue p (k=1)
          x y s) t from rfl,
      busMuxOutput_startup _ _ _ _ _ _ (by omega)]

/-- All arithmetic modes fill with zero through their real parent latency. -/
theorem fsdPassData_startup (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ)
    (ht : t<butterflySyncLatency (fftStageNButterfly p)) :
    (fsdPassData p q o x y shift rst t).bits=0 := by
  cases hg : p.bitgrowth
  · cases hh : p.hardcodeShifts
    · have hL : butterflySyncLatency (fftStageNButterfly p)=
          butterflyPassAddL (fftStageNButterfly p)+1+p.convLatency := by
        simp [butterflySyncLatency,butterflyPassAddL,fftStageNButterfly,hg,hh,Nat.add_assoc]
      rw [hL] at ht
      simp only [fsdPassData,hg,hh,Bool.false_eq_true,↓reduceIte]
      apply fsp_convertOutput_zero
      intro hc
      change p.convLatency ≤ t at hc
      exact fsp_mux_zero (fftStageNButterfly p) (fsdShiftBit p shift) (fsdDataA p x y rst)
        (fsdDataB p x y rst) (t-p.convLatency) (by omega)
    · have hL : butterflySyncLatency (fftStageNButterfly p)=
          butterflyPassAddL (fftStageNButterfly p)+p.convLatency := by
        simp [butterflySyncLatency,butterflyPassAddL,fftStageNButterfly,hg,hh]
      rw [hL] at ht
      simp only [fsdPassData,hg,hh,Bool.false_eq_true,↓reduceIte]
      apply fsp_convertOutput_zero
      intro hc
      change p.convLatency ≤ t at hc
      have hz := fsp_concat_zero (fftStageNButterfly p) (fsdDataA p x y rst) (fsdDataB p x y rst)
        (t-p.convLatency) (by omega)
      change butterflyStaticShiftBits (fftStageNButterfly p) (fsdDataA p x y rst) (fsdDataB p x y rst)
        (t-p.convLatency)=0
      simp [butterflyStaticShiftBits,hz]
  · have hL : butterflySyncLatency (fftStageNButterfly p)=
        butterflyPassAddL (fftStageNButterfly p)+p.convLatency := by
      simp [butterflySyncLatency,butterflyPassAddL,fftStageNButterfly,hg]
    rw [hL] at ht
    simp only [fsdPassData,hg,↓reduceIte]
    apply fsp_convertOutput_zero
    intro hc
    change p.convLatency ≤ t at hc
    exact fsp_concat_zero (fftStageNButterfly p) (fsdDataA p x y rst) (fsdDataB p x y rst)
      (t-p.convLatency) (by omega)

theorem fsdPassOutput_startup (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ)
    (ht : t<butterflySyncLatency (fftStageNButterfly p)) :
    fsdPassOutput p q o x y shift rst t port=⟨{w:=fsdTableOutputWidth p},0⟩ := by
  simp [fsdPassOutput,fsdPassData_startup p q o x y shift rst t ht,field]

/-- Source-generated, finite-prefix startup of both physical data ports. This
claims the proven parent arithmetic fill interval, not an ideal commutator delay. -/
theorem fftStageN_sync_dist_pass_sem_data_startup (p : FftStageNP) (d : FftStageNSyncDistPassDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSDStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncDistPassPrefix p ins T x y rst)
    (tyShift : Ty) (hsw : 1 ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s ≤ T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false → (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t ≤ T) (hport : port<2) (hfill : t<butterflySyncLatency (fftStageNButterfly p)) :
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=some ⟨{w:=fsdTableOutputWidth p},0⟩ := by
  rw [fftStageN_sync_dist_pass_sem_data p d q o hq ho fuel T t port ins x y shift rst H
    tyShift hsw hshift hv ht hport,fsdPassOutput_startup p q o x y shift rst t port hfill]

end Casper.Blocks
