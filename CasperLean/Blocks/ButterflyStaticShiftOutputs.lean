/- Physical data and stock flag outputs for both source hardcoded-shift choices. -/
import CasperLean.Blocks.ButterflyStaticShiftStages
import CasperLean.Blocks.ButterflyControlValues
import CasperLean.Blocks.BusExpandEqualRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.Convert

theorem butterflyStaticShiftData_width (p : ButterflyP) (q : BusConvertQuant)
    (o : Ovf) (x y : ℕ → ℕ) (t : ℕ) :
    (butterflyStaticShiftData p q o x y t).ty.w =
      4*p.nInputs*p.inputBitWidth := by
  rw [butterflyStaticShiftData,busConvertOutput_width,
    busConvertOfButterfly_output_widths]
  simp

theorem butterflyStaticShiftFlags_width (p : ButterflyP) (q : BusConvertQuant)
    (o : Ovf) (x y : ℕ → ℕ) (t : ℕ) :
    (butterflyStaticShiftFlags p q o x y t).ty.w = 4*p.nInputs := by
  simp [butterflyStaticShiftFlags,busConvertOfFlags,butterflyStaticShiftLanes,
    busConvertOfButterflyLanes,busConvertOfLaneFlag,convertOfBool,
    List.map_map,Function.comp_def]

/-- One converter component follows the configured signed quantization and
overflow mode, using the source's shifted binary point. -/
theorem butterflyStaticShiftData_field (p : ButterflyP) (q : BusConvertQuant)
    (o : Ovf) (x y : ℕ → ℕ) (t i : ℕ) (hi : i<4*p.nInputs) :
    field (List.replicate (4*p.nInputs) p.inputBitWidth)
      (butterflyStaticShiftData p q o x y t).bits i =
    delayed p.convLatency 0 (fun s =>
      toBits p.inputBitWidth (fit o true p.inputBitWidth
        (requant q.mode (ofBits true (butterflyArithmeticBWidth p+1)
          (field (List.replicate (4*p.nInputs) (butterflyArithmeticBWidth p+1))
            (butterflyStaticShiftBits p x y s) i))
          (butterflyStaticShiftBp p) p.binPtIn))) t := by
  have hf := busConvertOutput_field (butterflyStaticShiftLanes p q o)
    p.convLatency (butterflyStaticShiftBits p x y) t i
    (by simpa [butterflyStaticShiftLanes,busConvertOfButterflyLanes] using hi)
  simp only [butterflyStaticShiftLanes] at hf
  rw [busConvertOfButterfly_output_widths] at hf
  have hat (d : BusConvertLane) :
      ((butterflyStaticShiftLanes p q o)[i]?).getD d =
        butterflyStaticShiftLane p q o := by
    change (butterflyStaticShiftLanes p q o).getD i d = _
    rw [List.getD_eq_getElem _ _
      (by simpa [butterflyStaticShiftLanes,busConvertOfButterflyLanes] using hi)]
    simp [butterflyStaticShiftLanes,butterflyStaticShiftLane,busConvertOfButterflyLanes]
  simpa [butterflyStaticShiftData,busConvertLaneWord,hat,
    busConvertOfButterfly_input_widths,butterflyStaticShiftLane,
    busConvertOfButterflyLane] using hf

/-- One stock flag component is the converter's actual delayed top-bit test. -/
theorem butterflyStaticShiftFlags_field (p : ButterflyP) (q : BusConvertQuant)
    (o : Ovf) (x y : ℕ → ℕ) (t i : ℕ) (hi : i<4*p.nInputs) :
    field (List.replicate (4*p.nInputs) 1)
      (butterflyStaticShiftFlags p q o x y t).bits i =
    if delayed p.convLatency false (fun s => convertOfFlag
        ((butterflyStaticShiftLane p q o).convertOfParams p.convLatency)
        (field (List.replicate (4*p.nInputs) (butterflyArithmeticBWidth p+1))
          (butterflyStaticShiftBits p x y s) i)) t then 1 else 0 := by
  have hf := busConvertOfFlags_field (butterflyStaticShiftLanes p q o)
    p.convLatency (butterflyStaticShiftBits p x y) t i
    (by simpa [butterflyStaticShiftLanes,busConvertOfButterflyLanes] using hi)
  have hw : busConvertOfFlagWidths (butterflyStaticShiftLanes p q o) =
      List.replicate (4*p.nInputs) 1 := by
    simp [busConvertOfFlagWidths,butterflyStaticShiftLanes,busConvertOfButterflyLanes]
  rw [hw] at hf
  have hat : busConvertOfAt (butterflyStaticShiftLanes p q o) i =
      butterflyStaticShiftLane p q o := by
    unfold busConvertOfAt
    rw [List.getD_eq_getElem _ _
      (by simpa [butterflyStaticShiftLanes,busConvertOfButterflyLanes] using hi)]
    simp [butterflyStaticShiftLanes,butterflyStaticShiftLane,busConvertOfButterflyLanes]
  simpa [butterflyStaticShiftFlags,busConvertOfLaneFlag,convertOfBool,hat,
    busConvertOfButterfly_input_widths] using hf

private theorem bss_expand_prim (p : ButterflyP) (hg : p.bitgrowth=false)
    (q o : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))) :
    butterflyRunPrims p q o twSem .busExpand =
      .lib "casper_library_flow_control/bus_expand"
        [("mode","divisions of equal size"),("outputNum","2"),
         ("outputWidth",mat2str [((2*p.nInputs*p.inputBitWidth : ℕ) : ℤ),
           ((2*p.nInputs*p.inputBitWidth : ℕ) : ℤ)]),
         ("outputBinaryPt","[0,0]"),("outputArithmeticType","[0,0]")]
        1 2 (Netlist.sem 64 (busExpand ⟨true,2,
          [((2*p.nInputs*p.inputBitWidth : ℕ) : ℤ),
           ((2*p.nInputs*p.inputBitWidth : ℕ) : ℤ)],[0,0],[0,0]⟩)) := by
  simp [butterflyRunPrims,hg]
  ring_nf
  simp

/-- The physical data ports split the flagged converter's packed word in
source order: sum high, difference low, each with unsigned BP0 port type. -/
theorem butterflyStaticShiftStreams_data_value (p : ButterflyP)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=true)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (hbp : p.binPtIn≤p.inputBitWidth)
    (q : BusConvertQuant) (o : Ovf)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (ins : Array (Array (Option TV))) (T t k : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (H : ButterflyTwiddlePrefix p q.code (butterflyStaticShiftLane p q o).overflowCode
      twSem ins T tyA tyB x y) (ht : t≤T) (hk : k<2) :
    ((butterflyRunStreams p q.code (butterflyStaticShiftLane p q o).overflowCode
      twSem ins T)[k]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.nInputs*p.inputBitWidth},
        field [2*p.nInputs*p.inputBitWidth,2*p.nInputs*p.inputBitWidth]
          (butterflyStaticShiftData p q o x y t).bits k⟩ := by
  let src := butterflyRunAt (butterflyRunConvert p q.code
    (butterflyStaticShiftLane p q o).overflowCode twSem ins T) T 0
  have hs : (#[src][0]?.bind (·[t]?)).getD none =
      some (butterflyStaticShiftData p q o x y t) := by
    simpa [src,butterflyRunAt,run_sample_default] using
      (butterflyStaticShiftConvert_values p hg hh hn hw hbp q o twSem ins T t
        tyA tyB x y H ht).1
  have hwidth : (butterflyStaticShiftData p q o x y t).ty.w =
      2*(2*p.nInputs*p.inputBitWidth) := by
    rw [butterflyStaticShiftData_width]; ring
  have heq : busExpand ⟨true,2,
      [((2*p.nInputs*p.inputBitWidth : ℕ) : ℤ),
       ((2*p.nInputs*p.inputBitWidth : ℕ) : ℤ)],[0,0],[0,0]⟩ =
      busExpand ⟨true,2,[((2*p.nInputs*p.inputBitWidth : ℕ) : ℤ)],[0],[0]⟩ := rfl
  have h := busExpandEqual_sem_value 2 (2*p.nInputs*p.inputBitWidth) 0 false
    (by omega) (by positivity) (by omega) k 64 T t hk ht #[src]
    (butterflyStaticShiftData p q o x y t) hwidth hs
  have he : ((butterflyRunExpand p q.code (butterflyStaticShiftLane p q o).overflowCode
      twSem ins T)[k]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.nInputs*p.inputBitWidth},
        field [2*p.nInputs*p.inputBitWidth,2*p.nInputs*p.inputBitWidth]
          (butterflyStaticShiftData p q o x y t).bits k⟩ := by
    unfold butterflyRunExpand
    rw [bss_expand_prim p hg,run_lib_sample ins T _ _ 1 2 _ [src] k t hk,heq]
    simpa [BusExpandLane.ty] using h
  interval_cases k <;> simpa [butterflyRunStreams,butterflyRunAt,run_sample_default] using he

/-- The parent comparison register observes the real source converter flags;
downshift and general twiddles can produce nonzero stock flags. -/
theorem butterflyStaticShiftStreams_flags_value (p : ButterflyP)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=true)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (hbp : p.binPtIn≤p.inputBitWidth)
    (q : BusConvertQuant) (o : Ovf)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (ins : Array (Array (Option TV))) (T t : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (H : ButterflyTwiddlePrefix p q.code (butterflyStaticShiftLane p q o).overflowCode
      twSem ins T tyA tyB x y) (ht : t≤T) :
    ((butterflyRunStreams p q.code (butterflyStaticShiftLane p q o).overflowCode
      twSem ins T)[2]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nInputs},Casper.concat ((List.range p.nInputs).map fun i =>
        (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs
          (butterflyStaticShiftFlags p q o x y s).bits i ≠ 0 then 1 else 0) t,1))⟩ := by
  apply butterflyRunStreams_flags_value p q.code
    (butterflyStaticShiftLane p q o).overflowCode twSem ins T hn t ht
    (butterflyStaticShiftFlags p q o x y)
  · intro s _
    exact butterflyStaticShiftFlags_width p q o x y s
  · intro s hs
    exact (butterflyStaticShiftConvert_values p hg hh hn hw hbp q o twSem ins T s
      tyA tyB x y H hs).2

section Generated

variable (p : ButterflyP) (ha : p.async=false) (hg : p.bitgrowth=false)
  (hh : p.hardcodeShifts=true) (hn : 0<p.nInputs)
  (hw : 0<p.inputBitWidth) (hbp : p.binPtIn≤p.inputBitWidth)
  (hf : 0<p.FFTSize) (htt : p.twiddleType≠"twiddle_coeff_1")
  (q : BusConvertQuant) (o : Ovf)
  (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
  (htw : subSem (twiddle p.twiddleType (butterflyTwiddleParams p))=.ok twSem)
  (hq : butterflyQuantCode p.quantization=.ok q.code)
  (ho : butterflyOverflowCode p.overflow=.ok (butterflyStaticShiftLane p q o).overflowCode)
  (fuel T t : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty) (x y : ℕ → ℕ)
  (H : ButterflyTwiddlePrefix p q.code (butterflyStaticShiftLane p q o).overflowCode
    twSem ins T tyA tyB x y) (ht : t≤T)

include ha hg hh hn hw hbp hf htt htw hq ho H ht

theorem butterflyStaticShift_sem_data_value (k : ℕ) (hk : k<2) :
    ((Netlist.sem fuel (butterfly p) ins T)[k]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.nInputs*p.inputBitWidth},
        field [2*p.nInputs*p.inputBitWidth,2*p.nInputs*p.inputBitWidth]
          (butterflyStaticShiftData p q o x y t).bits k⟩ := by
  rw [butterfly_sem_resolved p ha (by omega) (by omega) htt twSem htw q.code
    (butterflyStaticShiftLane p q o).overflowCode hq ho]
  exact butterflyStaticShiftStreams_data_value p hg hh hn hw hbp q o twSem ins T t k
    tyA tyB x y H ht hk

theorem butterflyStaticShift_sem_flags_value :
    ((Netlist.sem fuel (butterfly p) ins T)[2]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nInputs},Casper.concat ((List.range p.nInputs).map fun i =>
        (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs
          (butterflyStaticShiftFlags p q o x y s).bits i ≠ 0 then 1 else 0) t,1))⟩ := by
  rw [butterfly_sem_resolved p ha (by omega) (by omega) htt twSem htw q.code
    (butterflyStaticShiftLane p q o).overflowCode hq ho]
  exact butterflyStaticShiftStreams_flags_value p hg hh hn hw hbp q o twSem ins T t
    tyA tyB x y H ht

end Generated
end Casper.Blocks
