/- Physical outputs of the original dynamic-shift butterfly branch. -/
import CasperLean.Blocks.ButterflyDynamicShiftStages
import CasperLean.Blocks.ButterflyControlValues
import CasperLean.Blocks.BusExpandEqualRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.Convert

theorem butterflyDynamicData_width (p : ButterflyP) (q : BusConvertQuant)
    (o : Ovf) (shift x y : ℕ → ℕ) (t : ℕ) :
    (butterflyDynamicData p q o shift x y t).ty.w =
      4*p.nInputs*p.inputBitWidth := by
  rw [butterflyDynamicData,busConvertOutput_width,
    show butterflyDynamicLanes p q o =
      busConvertOfButterflyLanes p.nInputs (butterflyArithmeticBWidth p+2)
        p.inputBitWidth (p.binPtIn+1) p.binPtIn q o from rfl,
    busConvertOfButterfly_output_widths]
  simp

theorem butterflyDynamicFlags_width (p : ButterflyP) (q : BusConvertQuant)
    (o : Ovf) (shift x y : ℕ → ℕ) (t : ℕ) :
    (butterflyDynamicFlags p q o shift x y t).ty.w = 4*p.nInputs := by
  simp [butterflyDynamicFlags,busConvertOfFlags,butterflyDynamicLanes,
    busConvertOfButterflyLanes,busConvertOfLaneFlag,convertOfBool,
    List.map_map,Function.comp_def]

/-- A packed converter component applies the selected q/o mode after the
source's one-cycle mux and its configured final register latency. -/
theorem butterflyDynamicData_field (p : ButterflyP) (q : BusConvertQuant)
    (o : Ovf) (shift x y : ℕ → ℕ) (t i : ℕ) (hi : i<4*p.nInputs) :
    field (List.replicate (4*p.nInputs) p.inputBitWidth)
      (butterflyDynamicData p q o shift x y t).bits i =
    delayed p.convLatency 0 (fun s =>
      toBits p.inputBitWidth (fit o true p.inputBitWidth
        (requant q.mode (ofBits true (butterflyArithmeticBWidth p+2)
          (field (List.replicate (4*p.nInputs) (butterflyArithmeticBWidth p+2))
            (butterflyDynamicMuxValue p shift x y s).bits i))
          (p.binPtIn+1) p.binPtIn))) t := by
  have hf := busConvertOutput_field (butterflyDynamicLanes p q o)
    p.convLatency (fun s => (butterflyDynamicMuxValue p shift x y s).bits) t i
    (by simpa [butterflyDynamicLanes,busConvertOfButterflyLanes] using hi)
  simp only [butterflyDynamicLanes] at hf
  rw [busConvertOfButterfly_output_widths] at hf
  have hat (d : BusConvertLane) :
      ((butterflyDynamicLanes p q o)[i]?).getD d = butterflyDynamicLane p q o := by
    change (butterflyDynamicLanes p q o).getD i d = _
    rw [List.getD_eq_getElem _ _
      (by simpa [butterflyDynamicLanes,busConvertOfButterflyLanes] using hi)]
    simp [butterflyDynamicLanes,butterflyDynamicLane,busConvertOfButterflyLanes]
  simpa [butterflyDynamicData,busConvertLaneWord,hat,
    busConvertOfButterfly_input_widths,butterflyDynamicLane,
    busConvertOfButterflyLane] using hf

/-- Each stock flag bit is the actual delayed convert_of top-bit predicate. -/
theorem butterflyDynamicFlags_field (p : ButterflyP) (q : BusConvertQuant)
    (o : Ovf) (shift x y : ℕ → ℕ) (t i : ℕ) (hi : i<4*p.nInputs) :
    field (List.replicate (4*p.nInputs) 1)
      (butterflyDynamicFlags p q o shift x y t).bits i =
    if delayed p.convLatency false (fun s => convertOfFlag
        ((butterflyDynamicLane p q o).convertOfParams p.convLatency)
        (field (List.replicate (4*p.nInputs) (butterflyArithmeticBWidth p+2))
          (butterflyDynamicMuxValue p shift x y s).bits i)) t then 1 else 0 := by
  have hf := busConvertOfFlags_field (butterflyDynamicLanes p q o)
    p.convLatency (fun s => (butterflyDynamicMuxValue p shift x y s).bits) t i
    (by simpa [butterflyDynamicLanes,busConvertOfButterflyLanes] using hi)
  have hw : busConvertOfFlagWidths (butterflyDynamicLanes p q o) =
      List.replicate (4*p.nInputs) 1 := by
    simp [busConvertOfFlagWidths,butterflyDynamicLanes,busConvertOfButterflyLanes]
  rw [hw] at hf
  have hat : busConvertOfAt (butterflyDynamicLanes p q o) i =
      butterflyDynamicLane p q o := by
    unfold busConvertOfAt
    rw [List.getD_eq_getElem _ _
      (by simpa [butterflyDynamicLanes,busConvertOfButterflyLanes] using hi)]
    simp [butterflyDynamicLanes,butterflyDynamicLane,busConvertOfButterflyLanes]
  simpa [butterflyDynamicFlags,busConvertOfLaneFlag,convertOfBool,hat,
    busConvertOfButterfly_input_widths] using hf

private theorem bds_expand_prim (p : ButterflyP) (hg : p.bitgrowth=false)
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

theorem butterflyDynamicStreams_data_value (p : ButterflyP)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=false)
    (hv : (butterflyDynamicReplicate p).TreeValid)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (hbp : p.binPtIn≤p.inputBitWidth)
    (q : BusConvertQuant) (o : Ovf)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (ins : Array (Array (Option TV))) (T t k : ℕ)
    (tyA tyB tyShift : Ty) (x y shift : ℕ → ℕ)
    (H : ButterflyTwiddlePrefix p q.code (butterflyDynamicLane p q o).overflowCode
      twSem ins T tyA tyB x y)
    (hshiftW : tyShift.w=1)
    (hshift : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (ht : t≤T) (hk : k<2) :
    ((butterflyRunStreams p q.code (butterflyDynamicLane p q o).overflowCode
      twSem ins T)[k]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.nInputs*p.inputBitWidth},
        field [2*p.nInputs*p.inputBitWidth,2*p.nInputs*p.inputBitWidth]
          (butterflyDynamicData p q o shift x y t).bits k⟩ := by
  let src := butterflyRunAt (butterflyRunConvert p q.code
    (butterflyDynamicLane p q o).overflowCode twSem ins T) T 0
  have hs : (#[src][0]?.bind (·[t]?)).getD none =
      some (butterflyDynamicData p q o shift x y t) := by
    simpa [src,butterflyRunAt,run_sample_default] using
      (butterflyDynamicConvert_values p hg hh hv hn hw hbp q o twSem ins T t
        tyA tyB tyShift x y shift H hshiftW hshift ht).1
  have hwidth : (butterflyDynamicData p q o shift x y t).ty.w =
      2*(2*p.nInputs*p.inputBitWidth) := by
    rw [butterflyDynamicData_width]; ring
  have heq : busExpand ⟨true,2,
      [((2*p.nInputs*p.inputBitWidth : ℕ) : ℤ),
       ((2*p.nInputs*p.inputBitWidth : ℕ) : ℤ)],[0,0],[0,0]⟩ =
      busExpand ⟨true,2,[((2*p.nInputs*p.inputBitWidth : ℕ) : ℤ)],[0],[0]⟩ := rfl
  have h := busExpandEqual_sem_value 2 (2*p.nInputs*p.inputBitWidth) 0 false
    (by omega) (by positivity) (by omega) k 64 T t hk ht #[src]
    (butterflyDynamicData p q o shift x y t) hwidth hs
  have he : ((butterflyRunExpand p q.code (butterflyDynamicLane p q o).overflowCode
      twSem ins T)[k]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.nInputs*p.inputBitWidth},
        field [2*p.nInputs*p.inputBitWidth,2*p.nInputs*p.inputBitWidth]
          (butterflyDynamicData p q o shift x y t).bits k⟩ := by
    unfold butterflyRunExpand
    rw [bds_expand_prim p hg,run_lib_sample ins T _ _ 1 2 _ [src] k t hk,heq]
    simpa [BusExpandLane.ty] using h
  interval_cases k <;> simpa [butterflyRunStreams,butterflyRunAt,run_sample_default] using he

theorem butterflyDynamicStreams_flags_value (p : ButterflyP)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=false)
    (hv : (butterflyDynamicReplicate p).TreeValid)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (hbp : p.binPtIn≤p.inputBitWidth)
    (q : BusConvertQuant) (o : Ovf)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (ins : Array (Array (Option TV))) (T t : ℕ)
    (tyA tyB tyShift : Ty) (x y shift : ℕ → ℕ)
    (H : ButterflyTwiddlePrefix p q.code (butterflyDynamicLane p q o).overflowCode
      twSem ins T tyA tyB x y)
    (hshiftW : tyShift.w=1)
    (hshift : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (ht : t≤T) :
    ((butterflyRunStreams p q.code (butterflyDynamicLane p q o).overflowCode
      twSem ins T)[2]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nInputs},Casper.concat ((List.range p.nInputs).map fun i =>
        (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs
          (butterflyDynamicFlags p q o shift x y s).bits i ≠ 0 then 1 else 0) t,1))⟩ := by
  apply butterflyRunStreams_flags_value p q.code
    (butterflyDynamicLane p q o).overflowCode twSem ins T hn t ht
    (butterflyDynamicFlags p q o shift x y)
  · intro s _
    exact butterflyDynamicFlags_width p q o shift x y s
  · intro s hs
    exact (butterflyDynamicConvert_values p hg hh hv hn hw hbp q o twSem ins T s
      tyA tyB tyShift x y shift H hshiftW hshift hs).2

section Generated

variable (p : ButterflyP) (ha : p.async=false) (hg : p.bitgrowth=false)
  (hh : p.hardcodeShifts=false) (hv : (butterflyDynamicReplicate p).TreeValid)
  (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
  (hbp : p.binPtIn≤p.inputBitWidth)
  (hf : 0<p.FFTSize) (htt : p.twiddleType≠"twiddle_coeff_1")
  (q : BusConvertQuant) (o : Ovf)
  (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
  (htw : subSem (twiddle p.twiddleType (butterflyTwiddleParams p))=.ok twSem)
  (hq : butterflyQuantCode p.quantization=.ok q.code)
  (ho : butterflyOverflowCode p.overflow=.ok (butterflyDynamicLane p q o).overflowCode)
  (fuel T t : ℕ) (ins : Array (Array (Option TV)))
  (tyA tyB tyShift : Ty) (x y shift : ℕ → ℕ)
  (H : ButterflyTwiddlePrefix p q.code (butterflyDynamicLane p q o).overflowCode
    twSem ins T tyA tyB x y)
  (hshiftW : tyShift.w=1)
  (hshift : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
  (ht : t≤T)

include ha hg hh hv hn hw hbp hf htt htw hq ho H hshiftW hshift ht

theorem butterflyDynamic_sem_data_value (k : ℕ) (hk : k<2) :
    ((Netlist.sem fuel (butterfly p) ins T)[k]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.nInputs*p.inputBitWidth},
        field [2*p.nInputs*p.inputBitWidth,2*p.nInputs*p.inputBitWidth]
          (butterflyDynamicData p q o shift x y t).bits k⟩ := by
  rw [butterfly_sem_resolved p ha (by omega) (by omega) htt twSem htw q.code
    (butterflyDynamicLane p q o).overflowCode hq ho]
  exact butterflyDynamicStreams_data_value p hg hh hv hn hw hbp q o twSem ins T t k
    tyA tyB tyShift x y shift H hshiftW hshift ht hk

theorem butterflyDynamic_sem_flags_value :
    ((Netlist.sem fuel (butterfly p) ins T)[2]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nInputs},Casper.concat ((List.range p.nInputs).map fun i =>
        (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs
          (butterflyDynamicFlags p q o shift x y s).bits i ≠ 0 then 1 else 0) t,1))⟩ := by
  rw [butterfly_sem_resolved p ha (by omega) (by omega) htt twSem htw q.code
    (butterflyDynamicLane p q o).overflowCode hq ho]
  exact butterflyDynamicStreams_flags_value p hg hh hv hn hw hbp q o twSem ins T t
    tyA tyB tyShift x y shift H hshiftW hshift ht

end Generated

/-- Dynamic selection adds exactly one source mux cycle to the sync register. -/
theorem butterflyDynamic_sem_sync_value (p : ButterflyP) (ha : p.async=false)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=false)
    (hn : 0<p.nInputs) (hf : 0<p.FFTSize)
    (htt : p.twiddleType≠"twiddle_coeff_1")
    (q : BusConvertQuant) (o : Ovf)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (htw : subSem (twiddle p.twiddleType (butterflyTwiddleParams p))=.ok twSem)
    (hq : butterflyQuantCode p.quantization=.ok q.code)
    (ho : butterflyOverflowCode p.overflow=.ok (butterflyDynamicLane p q o).overflowCode)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ht : t≤T)
    (tySync : Ty) (sync : ℕ → ℕ)
    (hsync : ∀ s≤T,
      ((butterflyRunTwiddle p q.code (butterflyDynamicLane p q o).overflowCode
        twSem ins T)[2]?.bind (·[s]?)).getD none=some ⟨tySync,sync s⟩) :
    ((Netlist.sem fuel (butterfly p) ins T)[3]?.bind (·[t]?)).getD none =
      some ⟨tySync,delayed (butterflyPassAddL p+1+p.convLatency) 0 sync t⟩ := by
  have h := butterfly_sem_sync_value p ha hn (by omega) htt twSem htw q.code
    (butterflyDynamicLane p q o).overflowCode hq ho fuel T t ins ht tySync sync hsync
  simpa [butterflySyncLatency,hg,hh,butterflyPassAddL] using h

theorem butterflyDynamic_sem_sync_startup (p : ButterflyP) (ha : p.async=false)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=false)
    (hn : 0<p.nInputs) (hf : 0<p.FFTSize)
    (htt : p.twiddleType≠"twiddle_coeff_1")
    (q : BusConvertQuant) (o : Ovf)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (htw : subSem (twiddle p.twiddleType (butterflyTwiddleParams p))=.ok twSem)
    (hq : butterflyQuantCode p.quantization=.ok q.code)
    (ho : butterflyOverflowCode p.overflow=.ok (butterflyDynamicLane p q o).overflowCode)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ht : t≤T)
    (tySync : Ty) (sync : ℕ → ℕ)
    (hstart : t<butterflyPassAddL p+1+p.convLatency)
    (hsync : ∀ s≤T,
      ((butterflyRunTwiddle p q.code (butterflyDynamicLane p q o).overflowCode
        twSem ins T)[2]?.bind (·[s]?)).getD none=some ⟨tySync,sync s⟩) :
    ((Netlist.sem fuel (butterfly p) ins T)[3]?.bind (·[t]?)).getD none =
      some ⟨tySync,0⟩ := by
  rw [butterflyDynamic_sem_sync_value p ha hg hh hn hf htt q o twSem htw hq ho
    fuel T t ins ht tySync sync hsync]
  simp [delayed,show ¬ butterflyPassAddL p+1+p.convLatency≤t by omega]

end Casper.Blocks
