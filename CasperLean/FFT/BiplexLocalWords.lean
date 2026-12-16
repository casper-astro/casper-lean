/- Per-lane encoded operations of the actual local machine recurrence.
These are the refinement boundary for decoding/error estimates, not assertions
that finite ROM constants or quantized arithmetic equal ideal ring operations. -/
import CasperLean.FFT.BiplexLocalRecurrence

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Recover one output lane with its actual requantization and overflow policy. -/
theorem biplexConvertNow_field (ls : List BusConvertLane) (x i : ℕ) (hi : i<ls.length) :
    Casper.field (busConvertOutputWidths ls) (biplexConvertNow ls x).bits i=
      let l := ls.getD i ⟨⟨0,0,false⟩,0,0,false,.truncate,.wrap⟩
      toBits l.outputWidth (fit l.overflow true l.outputWidth
        (requant l.quant.mode (ofBits l.input.signed l.input.width
          (Casper.field (busConvertInputWidths ls) x i)) l.input.bp l.outputBp)) := by
  simpa [biplexConvertNow,delayed,busConvertLaneWord] using
    busConvertOutput_field ls 0 (fun _ => x) 0 i hi

/-- Recover one add/sub lane, including BP alignment and the source output fit. -/
theorem biplexAddNow_field (ls : List BusAddsubLane) (x y i : ℕ) (hi : i<ls.length) :
    Casper.field (busAddsubOutputWidths ls) (biplexAddNow ls x y).bits i=
      let l := busAddsubAt ls i
      let a := busAddsubFieldA ls x i
      let b := busAddsubFieldB ls y i
      toBits l.outputWidth (fit l.overflow (l.arith = .signed) l.outputWidth
        (requant l.quant.mode (addSubExact l.subtract a b) (max a.ty.bp b.ty.bp) l.outputBp)) := by
  simpa [biplexAddNow,delayed,busAddsubLaneWord,addSubValue] using
    busAddsubOutput_field ls 0 (fun _ => x) (fun _ => y) 0 i hi

/-- Recover a complex product's two encoded components. cmReal/cmImag expose
four signed integer products; cmWord retains the true width/BP/quantization. -/
theorem biplexMultNow_field (ls : List BusMultComplexLane) (x y i : ℕ) (hi : i<ls.length) :
    Casper.field (busMultComplexOutputWidths ls) (biplexMultNow ls x y).bits i=
      let c := (busMultComplexAt ls i).cmultCfg
      let ar := busMultComplexAR ls x i
      let ai := busMultComplexAI ls x i
      let br := busMultComplexBR ls y i
      let bi := busMultComplexBI ls y i
      cmWord c (cmReal c ar ai br bi)*2^c.wo+cmWord c (cmImag c ar ai br bi) := by
  rw [biplexMultNow,busMultComplexOutput_field ls _ _ _ _ i hi,biplexMultNow_lane]
  rfl

/-- Table output components have width iw+1, source BP, and the exact configured
requantization of the full iw+cw+1 product at BP inputBP+cw−1. -/
theorem biplexTableNow_field (p : TwiddleP) (q : BusConvertQuant) (o : Ovf)
    (coefficient b i : ℕ) (hi : i<2*p.nInputs) :
    Casper.field (List.replicate (2*p.nInputs) (p.inputBitWidth+1))
      (biplexTableNow p q o coefficient b).bits i=
      toBits (p.inputBitWidth+1) (fit o true (p.inputBitWidth+1)
        (requant q.mode (ofBits true (p.inputBitWidth+p.coeffBitWidth+1)
          (Casper.field (List.replicate (2*p.nInputs) (p.inputBitWidth+p.coeffBitWidth+1))
            (biplexMultNow (twiddleGeneralMultCfg p).lanes
              (replicatedBits p.nInputs (2*p.coeffBitWidth) coefficient) b).bits i))
          (p.binPtIn+p.coeffBitWidth-1) p.binPtIn)) := by
  let ls := busConvertUniformRealLanes p.nInputs (p.inputBitWidth+p.coeffBitWidth+1)
    (p.inputBitWidth+1) (p.binPtIn+p.coeffBitWidth-1) p.binPtIn true true q o
  have hil : i<ls.length := by simpa [ls,busConvertUniformRealLanes] using hi
  have hat : ls.getD i ⟨⟨0,0,false⟩,0,0,false,.truncate,.wrap⟩=
      busConvertUniformLane (p.inputBitWidth+p.coeffBitWidth+1) (p.inputBitWidth+1)
        (p.binPtIn+p.coeffBitWidth-1) p.binPtIn true true q o := by
    rw [List.getD_eq_getElem _ _ hil]
    simp [ls,busConvertUniformRealLanes]
  have h := biplexConvertNow_field ls
    (biplexMultNow (twiddleGeneralMultCfg p).lanes
      (replicatedBits p.nInputs (2*p.coeffBitWidth) coefficient) b).bits i hil
  rw [hat] at h
  simpa only [ls,busConvertUniform_output_widths,busConvertUniform_input_widths,
    busConvertUniformLane,biplexTableNow] using h

/-- Exact physical shift word index after fanout startup. This may be later
than the paired data index and is not silently replaced by a frame constant. -/
theorem biplexLocalShift_after (p : FftStageNP) (shift : ℕ → ℕ) (t : ℕ)
    (ht : butterflyDynamicFanLatency (fftStageNButterfly p)≤
      t+biplexLocalTwiddleLatency p+butterflyPassAddL (fftStageNButterfly p)) :
    biplexLocalShift p shift t=
      shift (t+biplexLocalTwiddleLatency p+butterflyPassAddL (fftStageNButterfly p)-
        butterflyDynamicFanLatency (fftStageNButterfly p))/2^(p.FFTStage-1)%2 := by
  rw [biplexLocalShift,delayed_of_le 0 _ ht]
  rfl

end Casper.FFT
