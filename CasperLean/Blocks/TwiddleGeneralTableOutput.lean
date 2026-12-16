/- Packed output bounds and exact configured component requantization for stage table twiddles. -/
import CasperLean.Blocks.TwiddleGeneralTableTiming

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

theorem tgTableOutput_field (p : TwiddleP) (stage : ℕ) (q : BusConvertQuant) (o : Ovf)
    (b : ℕ → TV) (rst en : ℕ → Bool) (t i : ℕ) (hi : i < 2*p.nInputs) :
    Casper.field (List.replicate (2*p.nInputs) (p.inputBitWidth+1))
      (tgTableOutput p stage q o b rst en t).bits i =
      delayed p.convLatency 0 (fun u => toBits (p.inputBitWidth+1) (fit o true (p.inputBitWidth+1)
        (requant q.mode (ofBits true (p.inputBitWidth+p.coeffBitWidth+1)
          (Casper.field (List.replicate (2*p.nInputs) (p.inputBitWidth+p.coeffBitWidth+1))
            (tgTableProduct p stage b rst en u).bits i))
          (p.binPtIn+p.coeffBitWidth-1) p.binPtIn))) t := by
  let wi := p.inputBitWidth+p.coeffBitWidth+1
  let wo := p.inputBitWidth+1
  let bi : ℤ := p.binPtIn+p.coeffBitWidth-1
  let ls := busConvertUniformRealLanes p.nInputs wi wo bi p.binPtIn true true q o
  let x := fun u => (tgTableProduct p stage b rst en u).bits
  have hil : i < ls.length := by simpa [ls,busConvertUniformRealLanes] using hi
  have h := busConvertOutput_field ls p.convLatency x t i hil
  have hat (d : BusConvertLane) : (ls[i]?).getD d = busConvertUniformLane wi wo bi p.binPtIn true true q o := by
    change ls.getD i d = _
    rw [List.getD_eq_getElem _ _ hil]
    simp [ls,busConvertUniformRealLanes]
  rw [← busConvertUniform_output_widths p.nInputs wi wo bi p.binPtIn true true q o]
  change Casper.field (busConvertOutputWidths ls) (busConvertOutput ls p.convLatency x t).bits i = _
  rw [h]
  simp [busConvertLaneWord,hat,busConvertUniform_input_widths,busConvertUniformLane,ls,wi,wo,bi,x]


theorem tgTableOutput_fits (p : TwiddleP) (stage : ℕ) (q : BusConvertQuant) (o : Ovf)
    (b : ℕ → TV) (rst en : ℕ → Bool) (t : ℕ) :
    (tgTableOutput p stage q o b rst en t).bits < 2^(2*p.nInputs*(p.inputBitWidth+1)) := by
  let ls := busConvertUniformRealLanes p.nInputs (p.inputBitWidth+p.coeffBitWidth+1)
    (p.inputBitWidth+1) (p.binPtIn+p.coeffBitWidth-1) p.binPtIn true true q o
  let x := fun u => (tgTableProduct p stage b rst en u).bits
  have hw := busConvertOutput_width ls p.convLatency x t
  have hw' : (busConvertOutput ls p.convLatency x t).ty.w = 2*p.nInputs*(p.inputBitWidth+1) := by
    simpa [ls,busConvertUniform_output_widths,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hw
  have hf : Casper.Fits (((List.range ls.length).map (fun i => busConvertLaneValue ls p.convLatency x t i)).map
      fun v => (v.bits,v.ty.w)) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    simp only [busConvertLaneValue,BusConvertLane.outputTy]
    unfold delayed
    split_ifs
    · exact toBits_lt _ _
    · positivity
  have hb : (busConvertOutput ls p.convLatency x t).bits <
      2^(busConvertOutput ls p.convLatency x t).ty.w := by
    change Casper.concat (((List.range ls.length).map (fun i => busConvertLaneValue ls p.convLatency x t i)).map
      fun v => (v.bits,v.ty.w)) < 2^((((List.range ls.length).map
        (fun i => busConvertLaneValue ls p.convLatency x t i)).map (·.ty.w)).sum)
    simpa [List.map_map,Function.comp_def] using Casper.concat_lt _ hf
  rw [hw'] at hb
  exact hb


/-- Component-level contract of the original generated table twiddle. -/
theorem twiddleGeneralTableStage_sem_field (p : TwiddleP) (stage : ℕ) (d : TwiddleGeneralTableDomain p stage)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t i : ℕ) (ins : Array TGStream) (a b : ℕ → TV) (rst en : ℕ → Bool) (ht : t ≤ T)
    (hi : i<2*p.nInputs) (H : TwiddleGeneralTablePrefix p ins T a b rst en) :
    (((Netlist.sem fuel (twiddleGeneral (twiddleGeneralTableStageP p stage) none) ins T)[1]?.bind (·[t]?)).getD none).map
      (fun v => Casper.field (List.replicate (2*p.nInputs) (p.inputBitWidth+1)) v.bits i)=
      some (delayed p.convLatency 0 (fun u => toBits (p.inputBitWidth+1) (fit o true (p.inputBitWidth+1)
        (requant q.mode (ofBits true (p.inputBitWidth+p.coeffBitWidth+1)
          (Casper.field (List.replicate (2*p.nInputs) (p.inputBitWidth+p.coeffBitWidth+1))
            (tgTableProduct p stage b rst en u).bits i)) (p.binPtIn+p.coeffBitWidth-1) p.binPtIn))) t) := by
  rw [twiddleGeneralTableStage_sem_value p stage d q o hq ho fuel T t ins a b rst en ht H]
  simp only [Option.map_some,tgTableOutput_field p stage q o b rst en t i hi]

/-- The source output is fitted to its declared packed width on every cycle. -/
theorem twiddleGeneralTableStage_sem_fitted (p : TwiddleP) (stage : ℕ) (d : TwiddleGeneralTableDomain p stage)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array TGStream) (a b : ℕ → TV) (rst en : ℕ → Bool) (ht : t ≤ T)
    (H : TwiddleGeneralTablePrefix p ins T a b rst en) :
    ∃ v, ((Netlist.sem fuel (twiddleGeneral (twiddleGeneralTableStageP p stage) none) ins T)[1]?.bind (·[t]?)).getD none=some v ∧
      v.bits<2^(2*p.nInputs*(p.inputBitWidth+1)) :=
  ⟨tgTableOutput p stage q o b rst en t,
    twiddleGeneralTableStage_sem_value p stage d q o hq ho fuel T t ins a b rst en ht H,
    tgTableOutput_fits p stage q o b rst en t⟩

/-- Physical A/sync/valid ports use the same exact ordinary delay as `sem`. -/
theorem twiddleGeneralTableStage_out_controls (p : TwiddleP) (stage : ℕ) (d : TwiddleGeneralTableDomain p stage)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (a b : ℕ → TV) (rst en : ℕ → Bool)
    (H : TwiddleGeneralTablePrefix p (tgOutInputs p inp t) t a b rst en)
    (nl : Netlist TW) (hg : twiddleGeneral (twiddleGeneralTableStageP p stage) none=.ok nl) :
    nl.out inp fuel 1 t=some ⟨{w:=tgDataWidth p},delayed (tgTableLatency p) 0 (fun s => (a s).bits) t⟩ ∧
    nl.out inp fuel 3 t=some ⟨{w:=1,bool:=true},delayed (tgTableLatency p) 0 (fun s => (twiddleStageTwoControl (rst s)).bits) t⟩ ∧
    (p.async=true → nl.out inp fuel 4 t=
      some ⟨{w:=1,bool:=true},delayed (tgTableLatency p) 0 (fun s => (twiddleStageTwoControl (en s)).bits) t⟩) := by
  obtain ⟨plan,hp,storage⟩ := twiddleGeneralTableStage_plan p stage d
  rw [twiddleGeneralTableStage_generate p stage d plan hp q o hq ho] at hg
  cases Except.ok.inj hg
  simp only [twiddleGeneralRaw_out]
  have h := tgExpand1Table_controls p stage d plan hp storage q o (tgOutInputs p inp t) t t a b rst en (Nat.le_refl t) H
  cases ha : p.async <;> simpa [twiddleGeneralRunStreams,tgTableStageContext,twiddleGeneralTableContext,
    twiddleGeneralTableStageP,tgOutInputs,ha] using h

/-- The stage wrapper is exactly an original parameter record with its source
coefficient list and step period, rather than a replacement generator. -/
theorem twiddleGeneralTableStageP_eq (p : TwiddleP) (stage : ℕ)
    (hcoeff : p.coeffs=coeffGenStageCoeffs stage) (hstep : p.stepPeriod=p.FFTSize-stage) :
    twiddleGeneralTableStageP p stage=p := by
  unfold twiddleGeneralTableStageP
  rw [←hcoeff,←hstep]

/-- Direct original-parameter interface for a source-generated stage twiddle. -/
theorem twiddleGeneralTable_source_sem_value (p : TwiddleP) (stage : ℕ) (d : TwiddleGeneralTableDomain p stage)
    (hcoeff : p.coeffs=coeffGenStageCoeffs stage) (hstep : p.stepPeriod=p.FFTSize-stage)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array TGStream) (a b : ℕ → TV) (rst en : ℕ → Bool) (ht : t ≤ T)
    (H : TwiddleGeneralTablePrefix p ins T a b rst en) :
    ((Netlist.sem fuel (twiddleGeneral p none) ins T)[1]?.bind (·[t]?)).getD none=
      some (tgTableOutput p stage q o b rst en t) := by
  simpa only [twiddleGeneralTableStageP_eq p stage hcoeff hstep] using
    twiddleGeneralTableStage_sem_value p stage d q o hq ho fuel T t ins a b rst en ht H

end Casper.Blocks
