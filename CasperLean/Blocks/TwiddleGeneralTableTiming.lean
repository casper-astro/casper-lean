/- Startup and settled coefficient consequences of the actual table-twiddle pipeline. -/
import CasperLean.Blocks.TwiddleGeneralTableProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

theorem tgTableLatency_eq (p : TwiddleP) :
    tgTableLatency p=p.bramLatency+p.multLatency+2*p.addLatency+2*p.convLatency+2 := by
  simp only [tgTableLatency,tgTableCoeffLatency]
  omega

/-- Coefficient fill is shorter than sideband fill; it must not be replaced by
a zero-until-total-latency coefficient specification. -/
theorem tgTableCoefficient_startup (p : TwiddleP) (stage : ℕ) (rst en : ℕ → Bool) (t : ℕ)
    (ht : t<p.bramLatency+1) : tgTableCoefficient p stage rst en t=⟨{w:=2*p.coeffBitWidth},0⟩ :=
  coeffGenStageDefaultValue_startup (twiddleGeneralCoeffParams p) stage rst en t ht

/-- Settled coefficient words are the source's actual ROM/sign-pipeline values.
The quarter branch retains the clipped endpoint rather than an ideal trig value. -/
theorem tgTableCoefficient_after (p : TwiddleP) (stage : ℕ) (d : TwiddleGeneralTableDomain p stage)
    (rst en : ℕ → Bool) (t : ℕ) (ht : tgTableCoeffLatency p ≤ t) :
    tgTableCoefficient p stage rst en t=
      coeffGenStageDefaultLookup (twiddleGeneralCoeffParams p) stage
        (coeffGenStageAddress (twiddleGeneralCoeffParams p) stage rst en (t-tgTableCoeffLatency p)) := by
  have hl : coeffGenStageLatency (twiddleGeneralCoeffParams p) stage=tgTableCoeffLatency p := by
    simp [coeffGenStageLatency_eq,twiddleGeneralCoeffParams,tgTableCoeffLatency]
  simpa only [tgTableCoefficient,hl] using coeffGenStageDefaultValue_after
    (twiddleGeneralCoeffParams p) stage d.stage_lower d.stage_upper rst en t (by rw [hl]; exact ht)

private theorem tgt_cm_zero_right (c : CmultSyncCfg) (ar ai : ℕ) :
    cmOutput c ar ai 0 0=⟨{w:=c.wo+c.wo},0⟩ := by
  have hz (w : ℕ) : cmVal w 0=0 := by
    simp [cmVal,ofBits,show ¬(2:ℕ)^(w-1) ≤ 0 by
      have h : 0<(2:ℕ)^(w-1) := by positivity
      omega]
  simp [cmOutput,cmReal,cmImag,hz,cmWord_zero]

private theorem tgt_concat_zero (vs : List TV) (hz : ∀ v ∈ vs, v.bits=0) :
    Casper.concat (vs.map fun v => (v.bits,v.ty.w))=0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [Casper.concat,hz v (by simp),ih (by intro x hx; exact hz x (by simp [hx]))]

/-- Despite early nonzero ROM values, the original multiplier stays zero until
the delayed B frame and the multiplier pipeline have both filled. -/
theorem tgTableProduct_startup (p : TwiddleP) (stage : ℕ) (b : ℕ → TV) (rst en : ℕ → Bool)
    (t : ℕ) (ht : t<tgTableCoeffLatency p+p.multLatency+p.addLatency) :
    tgTableProduct p stage b rst en t=⟨{w:=2*p.nInputs*(p.inputBitWidth+p.coeffBitWidth+1)},0⟩ := by
  let lanes := (twiddleGeneralMultCfg p).lanes
  let L := twiddleGeneralMultLatency p
  let x := fun s => replicatedBits (twiddleGeneralMultCfg p).n (2*(twiddleGeneralMultCfg p).cw)
    (tgTableCoefficient p stage rst en s).bits
  let y := delayed (tgTableCoeffLatency p) 0 (fun s => (b s).bits)
  have hl : L.total=p.multLatency+p.addLatency := by simp [L,twiddleGeneralMultLatency,BusMultComplexLatency.total]
  have hbr (i : ℕ) : delayed L.total 0 (fun s => busMultComplexBR lanes (y s) i) t=0 := by
    by_cases he : L.total ≤ t
    · have hy : y (t-L.total)=0 := by apply delayed_of_lt; omega
      simp [delayed,he,hy,busMultComplexBR,busMultComplexPairB,Casper.field]
    · simp [delayed,he]
  have hbi (i : ℕ) : delayed L.total 0 (fun s => busMultComplexBI lanes (y s) i) t=0 := by
    by_cases he : L.total ≤ t
    · have hy : y (t-L.total)=0 := by apply delayed_of_lt; omega
      simp [delayed,he,hy,busMultComplexBI,busMultComplexPairB,Casper.field]
    · simp [delayed,he]
  have hz : (tgTableProduct p stage b rst en t).bits=0 := by
    change (busMultComplexOutput lanes L x y t).bits=0
    change Casper.concat (((List.range lanes.length).map (fun i => busMultComplexLaneValue lanes L x y t i)).map
      fun v => (v.bits,v.ty.w))=0
    apply tgt_concat_zero
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    simp [busMultComplexLaneValue,hbr,hbi,tgt_cm_zero_right]
  have hty := tgTableProduct_ty p stage b rst en t
  cases he : tgTableProduct p stage b rst en t with
  | mk ty bits =>
    simp only [he] at hty hz
    cases hty
    cases hz
    rfl

private theorem tgt_requant_zero (q : Quant) (bi bo : ℤ) : requant q 0 bi bo=0 := by
  unfold requant
  split_ifs
  · simp
  · simp [Casper.Fixed.round,show (0:ℤ)<2^((bi-bo).toNat) by positivity]

private theorem tgt_fit_zero (o : Ovf) (w : ℕ) : fit o true w 0=0 := by
  have hp : (0:ℤ)<2^(w-1) := by positivity
  cases o with
  | wrap => simp [fit,show ¬(2:ℤ)^(w-1) ≤ 0 by omega]
  | saturate => simp [fit,lo,hi,min_eq_right (show (0:ℤ) ≤ 2^(w-1)-1 by omega)]

private theorem tgt_convert_zero (ls : List BusConvertLane) (i : ℕ) : busConvertLaneWord ls i 0=0 := by
  have hp (w : ℕ) : ¬(2:ℕ)^(w-1) ≤ 0 := by
    have hz : 0<(2:ℕ)^(w-1) := by positivity
    omega
  simp [busConvertLaneWord,Casper.field,ofBits,hp,tgt_requant_zero,tgt_fit_zero,toBits]

/-- The complete data output starts at zero until its real total pipeline latency. -/
theorem tgTableOutput_startup (p : TwiddleP) (stage : ℕ) (q : BusConvertQuant) (o : Ovf)
    (b : ℕ → TV) (rst en : ℕ → Bool) (t : ℕ) (ht : t<tgTableLatency p) :
    tgTableOutput p stage q o b rst en t=⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},0⟩ := by
  let ls := busConvertUniformRealLanes p.nInputs (p.inputBitWidth+p.coeffBitWidth+1)
    (p.inputBitWidth+1) (p.binPtIn+p.coeffBitWidth-1) p.binPtIn true true q o
  let x := fun s => (tgTableProduct p stage b rst en s).bits
  have hw : (busConvertOutput ls p.convLatency x t).ty.w=2*p.nInputs*(p.inputBitWidth+1) := by
    have h := busConvertOutput_width ls p.convLatency x t
    simpa [ls,busConvertUniform_output_widths,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  have hz : (busConvertOutput ls p.convLatency x t).bits=0 := by
    by_cases hC : p.convLatency ≤ t
    · have hp : x (t-p.convLatency)=0 := by
        have hstart : t-p.convLatency<tgTableCoeffLatency p+p.multLatency+p.addLatency := by
          dsimp [tgTableLatency] at ht
          omega
        simpa [x] using congrArg TV.bits (tgTableProduct_startup p stage b rst en (t-p.convLatency) hstart)
      change Casper.concat (((List.range ls.length).map (fun i => busConvertLaneValue ls p.convLatency x t i)).map
        fun v => (v.bits,v.ty.w))=0
      apply tgt_concat_zero
      intro v hv
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
      simp [busConvertLaneValue,delayed,hC,hp,tgt_convert_zero]
    · simpa using congrArg TV.bits (busConvertOutput_startup ls p.convLatency x t (by omega))
  have hty : (busConvertOutput ls p.convLatency x t).ty={w:=(busConvertOutput ls p.convLatency x t).ty.w} := by rfl
  change busConvertOutput ls p.convLatency x t=_
  cases he : busConvertOutput ls p.convLatency x t with
  | mk ty bits =>
    simp only [he] at hw hz hty
    rw [hw] at hty
    cases hty
    cases hz
    rfl

/-- All physical data and control outputs are zero during the full startup interval. -/
theorem twiddleGeneralTableStage_sem_startup (p : TwiddleP) (stage : ℕ) (d : TwiddleGeneralTableDomain p stage)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array TGStream) (a b : ℕ → TV) (rst en : ℕ → Bool) (ht : t ≤ T)
    (H : TwiddleGeneralTablePrefix p ins T a b rst en) (hstart : t<tgTableLatency p) :
    ((Netlist.sem fuel (twiddleGeneral (twiddleGeneralTableStageP p stage) none) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=tgDataWidth p},0⟩ ∧
    ((Netlist.sem fuel (twiddleGeneral (twiddleGeneralTableStageP p stage) none) ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},0⟩ ∧
    ((Netlist.sem fuel (twiddleGeneral (twiddleGeneralTableStageP p stage) none) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},0⟩ ∧
    (p.async=true → ((Netlist.sem fuel (twiddleGeneral (twiddleGeneralTableStageP p stage) none) ins T)[3]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},0⟩) := by
  have hb := twiddleGeneralTableStage_sem_value p stage d q o hq ho fuel T t ins a b rst en ht H
  have hh := twiddleGeneralTableStage_sem_controls p stage d q o hq ho fuel T t ins a b rst en ht H
  rw [tgTableOutput_startup p stage q o b rst en t hstart] at hb
  simp only [delayed_of_lt 0 _ hstart] at hh
  exact ⟨hh.1,hb,hh.2.1,hh.2.2⟩

end Casper.Blocks
