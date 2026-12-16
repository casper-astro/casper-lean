/- The actual dynamic butterfly selector, normalization and mux stages. -/
import CasperLean.Blocks.ButterflyStaticShiftStages
import CasperLean.Blocks.BusConvertRunBroadcast
import CasperLean.Blocks.BusReplicateTreeRunProofs
import CasperLean.Blocks.BusMuxMultiRunValue

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.Convert

def butterflyDynamicFanLatency (p : ButterflyP) : ℕ :=
  max 1 (clog2 ((4*p.nInputs+p.maxFanout-1)/p.maxFanout))

def butterflyDynamicReplicate (p : ButterflyP) : BusReplicateP :=
  ⟨4*p.nInputs,butterflyDynamicFanLatency p,false,false⟩

def butterflyDynamicNormLane (p : ButterflyP) (down : Bool) : BusConvertLane :=
  busConvertUniformLane (butterflyArithmeticBWidth p+1)
    (butterflyArithmeticBWidth p+2)
    (p.binPtIn + if down then 1 else 0) (p.binPtIn+1)
    true true .truncate .wrap

def butterflyDynamicNormLanes (p : ButterflyP) (down : Bool) : List BusConvertLane :=
  busConvertUniformRealLanes (2*p.nInputs) (butterflyArithmeticBWidth p+1)
    (butterflyArithmeticBWidth p+2)
    (p.binPtIn + if down then 1 else 0) (p.binPtIn+1)
    true true .truncate .wrap

def butterflyDynamicNormSource (p : ButterflyP) (down : Bool)
    (x y : ℕ → ℕ) (t : ℕ) : ℕ :=
  if down then butterflyArithmeticConcat p x y t %
    2^(4*p.nInputs*(butterflyArithmeticBWidth p+1))
  else butterflyArithmeticConcat p x y t

def butterflyDynamicNormValue (p : ButterflyP) (down : Bool)
    (x y : ℕ → ℕ) (t : ℕ) : TV :=
  busConvertOutput (butterflyDynamicNormLanes p down) 0
    (butterflyDynamicNormSource p down x y) t

def butterflyDynamicSelector (p : ButterflyP) (shift : ℕ → ℕ) (t : ℕ) : TV :=
  ⟨{w:=4*p.nInputs},
    replicatedBits (4*p.nInputs) 1
      (delayed (butterflyDynamicFanLatency p) 0 shift t)⟩

def butterflyDynamicMuxWidths (p : ButterflyP) : List ℕ :=
  List.replicate (4*p.nInputs) (butterflyArithmeticBWidth p+2)

def butterflyDynamicMuxValue (p : ButterflyP) (shift x y : ℕ → ℕ) (t : ℕ) : TV :=
  busMuxOutput 2 (butterflyDynamicMuxWidths p) 1
    (butterflyDynamicSelector p shift)
    (fun k s => butterflyDynamicNormValue p (k=1) x y s) t

abbrev butterflyDynamicLane (p : ButterflyP) (q : BusConvertQuant) (o : Ovf) :
    BusConvertLane :=
  busConvertOfButterflyLane (butterflyArithmeticBWidth p+2) p.inputBitWidth
    (p.binPtIn+1) p.binPtIn q o

abbrev butterflyDynamicLanes (p : ButterflyP) (q : BusConvertQuant) (o : Ovf) :
    List BusConvertLane :=
  busConvertOfButterflyLanes p.nInputs (butterflyArithmeticBWidth p+2)
    p.inputBitWidth (p.binPtIn+1) p.binPtIn q o

def butterflyDynamicData (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (shift x y : ℕ → ℕ) (t : ℕ) : TV :=
  busConvertOutput (butterflyDynamicLanes p q o) p.convLatency
    (fun s => (butterflyDynamicMuxValue p shift x y s).bits) t

def butterflyDynamicFlags (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (shift x y : ℕ → ℕ) (t : ℕ) : TV :=
  busConvertOfFlags (butterflyDynamicLanes p q o) p.convLatency
    (fun s => (butterflyDynamicMuxValue p shift x y s).bits) t

theorem butterflyDynamicRepPrim (p : ButterflyP) (hg : p.bitgrowth=false)
    (hh : p.hardcodeShifts=false) (q o : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))) :
    butterflyRunPrims p q o twSem .shiftReplicate =
      .lib "casper_library_bus/bus_replicate"
        [("replication",toString (4*p.nInputs)),
         ("csp_latency",toString (butterflyDynamicFanLatency p)),
         ("misc","off")] 1 1
        (Netlist.sem 64 (busReplicate (butterflyDynamicReplicate p))) := by
  simp [butterflyRunPrims,hg,hh,butterflyDynamicFanLatency,butterflyDynamicReplicate]

theorem butterflyDynamicNormPrim (p : ButterflyP)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=false)
    (q o : ℤ) (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (down : Bool) :
    butterflyRunPrims p q o twSem (if down then .busNorm1 else .busNorm0) =
      .lib "casper_library_bus/bus_convert"
        [("n_bits_in",mat2str (List.replicate (2*p.nInputs)
            (((butterflyArithmeticBWidth p+1 : ℕ) : ℤ)))),
         ("bin_pt_in",mat2str (List.replicate (2*p.nInputs)
            (p.binPtIn + if down then 1 else 0))),
         ("cmplx","on"),
         ("n_bits_out",toString (((butterflyArithmeticBWidth p+2 : ℕ) : ℤ))),
         ("bin_pt_out",toString (p.binPtIn+1)),
         ("quantization","0"),("overflow","0"),
         ("misc","off"),("of","off"),("csp_latency","0")]
        1 1 (Netlist.sem 64 (busConvert (busConvertUniformComplexParams
          (2*p.nInputs) (butterflyArithmeticBWidth p+1)
          (butterflyArithmeticBWidth p+2)
          (p.binPtIn + if down then 1 else 0) (p.binPtIn+1)
          true true .truncate .wrap 0 false true))) := by
  have hi : (p.inputBitWidth : ℤ)+3-2 = p.inputBitWidth+1 := by omega
  by_cases ht : p.twiddleType="twiddle_general"
  all_goals cases down <;>
    simp [butterflyRunPrims,hg,hh,ht,butterflyArithmeticBWidth,hi,
      Prim.onOff,busConvertUniformComplexParams,busConvertUniformLane,
      BusConvertLane.outputTypeCode,BusConvertLane.overflowCode,BusConvertQuant.code]
  all_goals decide

theorem butterflyDynamicMuxPrim (p : ButterflyP) (hg : p.bitgrowth=false)
    (hh : p.hardcodeShifts=false) (q o : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))) :
    butterflyRunPrims p q o twSem .mux =
      .lib "casper_library_bus/bus_mux"
        [("n_inputs","2"),("n_bits",mat2str (List.replicate (4*p.nInputs)
          (((butterflyArithmeticBWidth p+2 : ℕ) : ℤ)))),
         ("cmplx","off"),("misc","off"),("mux_latency","1")]
        3 1 (Netlist.sem 64 (busMux
          (busMuxParams 2 (butterflyDynamicMuxWidths p) 1 false))) := by
  have hi : (p.inputBitWidth : ℤ)+3-2 = p.inputBitWidth+1 := by omega
  have hgen : (p.inputBitWidth:ℤ)+2+1=(p.inputBitWidth:ℤ)+1+2 := by omega
  have hstd : (p.inputBitWidth:ℤ)+1+1=(p.inputBitWidth:ℤ)+2 := by omega
  by_cases ht : p.twiddleType="twiddle_general"
  all_goals simp [butterflyRunPrims,hg,hh,ht,butterflyArithmeticBWidth,
    butterflyDynamicMuxWidths,busMuxParams,hi,List.flatMap_replicate,
    List.map_replicate,hgen,hstd]
  all_goals decide

/-- Each normalization child is the actual no-flag converter, with its
configured binary-point change and zero conversion latency. -/
theorem butterflyDynamicNorm_value (p : ButterflyP)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=false)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (hbp : p.binPtIn≤p.inputBitWidth) (q o : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (ins : Array (Array (Option TV))) (T t : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (H : ButterflyTwiddlePrefix p q o twSem ins T tyA tyB x y)
    (ht : t≤T) (down : Bool) :
    ((butterflyRunNorm p q o twSem ins T down)[0]?.bind (·[t]?)).getD none =
      some (butterflyDynamicNormValue p down x y t) := by
  let src := butterflyRunAt (if down then butterflyRunScale p q o twSem ins T
    else butterflyRunConcat p q o twSem ins T) T 0
  have hs : ∀ s≤T, (#[src][0]?.bind (·[s]?)).getD none =
      some ⟨{w:=4*p.nInputs*(butterflyArithmeticBWidth p+1)},
        butterflyDynamicNormSource p down x y s⟩ := by
    intro s hst
    cases hd : down with
    | false =>
      have h := butterflyArithmeticConcat_value p hn hw hbp q o twSem ins T s
        tyA tyB x y H hst
      simpa [src,hd,butterflyRunAt,run_sample_default,
        butterflyDynamicNormSource] using h
    | true =>
      have h := butterflyStaticShiftScale_value p hn hw hbp q o twSem ins T s
        tyA tyB x y H hst
      simpa [src,hd,butterflyRunAt,run_sample_default,
        butterflyDynamicNormSource] using h
  have hbwide := butterflyArithmeticBWidth_ge p
  have hbi : p.binPtIn+(if down then 1 else 0) ≤ butterflyArithmeticBWidth p+1 := by
    cases down <;> simp <;> omega
  have hbo : p.binPtIn+1 ≤ butterflyArithmeticBWidth p+2 := by omega
  have h := busConvertUniformComplex_sem_value (2*p.nInputs)
    (butterflyArithmeticBWidth p+1) (butterflyArithmeticBWidth p+2)
    (by omega) (by omega) (by omega)
    (p.binPtIn + if down then 1 else 0) (p.binPtIn+1) hbi hbo
    true true .truncate .wrap 0 false true 64 T t #[src]
    {w:=4*p.nInputs*(butterflyArithmeticBWidth p+1)}
    (butterflyDynamicNormSource p down x y) ht (by ring) hs
  have hsrc : butterflyRunAt
      (if down then butterflyRunScale p q o twSem ins T
       else butterflyRunConcat p q o twSem ins T) T 0 = src := rfl
  unfold butterflyRunNorm
  rw [hsrc,butterflyDynamicNormPrim p hg hh q o twSem down,
    run_lib_sample ins T _ _ 1 1 _ [src] 0 t (by omega)]
  exact h

/-- The selector is the actual source bus_replicate tree. Its Float-derived
intermediate stage counts are required to stay positive. Raw natural-number
shift bits are kept exactly, including possible spill between packed fields. -/
theorem butterflyDynamicSelector_value (p : ButterflyP)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=false)
    (hv : (butterflyDynamicReplicate p).TreeValid) (q o : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (ins : Array (Array (Option TV))) (T t : ℕ)
    (tyShift : Ty) (shift : ℕ → ℕ) (hw : tyShift.w=1) (ht : t≤T)
    (hs : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩) :
    ((butterflyRunShift p q o twSem ins T)[0]?.bind (·[t]?)).getD none =
      some (butterflyDynamicSelector p shift t) := by
  let src := butterflyRunInput ins T 3
  have hs' : ∀ s≤T, (#[src][0]?.bind (·[s]?)).getD none =
      some ⟨tyShift,shift s⟩ := by
    intro s hst
    simp [src,butterflyRunInput,show s<T+1 by omega,hs s hst]
  have h := busReplicate_tree_sem_data_value (butterflyDynamicReplicate p)
    hv 64 T t #[src] tyShift shift hs' ht
  unfold butterflyRunShift
  rw [butterflyDynamicRepPrim p hg hh q o twSem,
    run_lib_sample ins T _ _ 1 1 _ [src] 0 t (by omega)]
  simpa [butterflyDynamicSelector,butterflyDynamicReplicate,hw] using h

theorem butterflyDynamicNormValue_width (p : ButterflyP) (down : Bool)
    (x y : ℕ → ℕ) (t : ℕ) :
    (butterflyDynamicNormValue p down x y t).ty.w =
      4*p.nInputs*(butterflyArithmeticBWidth p+2) := by
  rw [butterflyDynamicNormValue,busConvertOutput_width,
    show butterflyDynamicNormLanes p down =
      busConvertUniformRealLanes (2*p.nInputs) (butterflyArithmeticBWidth p+1)
        (butterflyArithmeticBWidth p+2)
        (p.binPtIn+if down then 1 else 0) (p.binPtIn+1)
        true true .truncate .wrap from rfl,
    busConvertUniform_output_widths]
  simp
  ring

theorem butterflyDynamicMuxWidths_sum (p : ButterflyP) :
    (butterflyDynamicMuxWidths p).sum =
      4*p.nInputs*(butterflyArithmeticBWidth p+2) := by
  simp [butterflyDynamicMuxWidths]

/-- Boolean physical shifts select the same source candidate in every lane
after the exact Float-derived fanout latency. -/
theorem butterflyDynamicSelector_boolean (p : ButterflyP)
    (shift : ℕ → ℕ) (T s i : ℕ) (hs : s≤T)
    (hb : ∀ u≤T, shift u < 2) (hi : i<4*p.nInputs) :
    busMuxSelection 2 (butterflyDynamicMuxWidths p)
      (butterflyDynamicSelector p shift s) i =
        delayed (butterflyDynamicFanLatency p) 0 shift s := by
  have hfit : delayed (butterflyDynamicFanLatency p) 0 shift s < 2 := by
    by_cases hle : butterflyDynamicFanLatency p ≤ s
    · simpa [delayed,hle] using hb (s-butterflyDynamicFanLatency p) (by omega)
    · simp [delayed,hle]
  have h := replicatedBits_field (4*p.nInputs) 1
    (delayed (butterflyDynamicFanLatency p) 0 shift s) i
    (by simpa using hfit) hi
  simpa [busMuxSelection,butterflyDynamicMuxWidths,
    butterflyDynamicSelector,clog2] using h

theorem butterflyDynamicSelector_width (p : ButterflyP) (shift : ℕ → ℕ) (t : ℕ) :
    (butterflyDynamicSelector p shift t).ty.w =
      (butterflyDynamicMuxWidths p).length * clog2 2 := by
  simp [butterflyDynamicSelector,butterflyDynamicMuxWidths,clog2]

/-- Actual source mux with its single register cycle. The replicated selector
is split into one low bit per component; all selector fields are in range. -/
theorem butterflyDynamicMux_value (p : ButterflyP)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=false)
    (hv : (butterflyDynamicReplicate p).TreeValid)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (hbp : p.binPtIn≤p.inputBitWidth) (q o : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (ins : Array (Array (Option TV))) (T t : ℕ)
    (tyA tyB tyShift : Ty) (x y shift : ℕ → ℕ)
    (H : ButterflyTwiddlePrefix p q o twSem ins T tyA tyB x y)
    (hshiftW : tyShift.w=1)
    (hshift : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (ht : t≤T) :
    ((butterflyRunMux p q o twSem ins T)[0]?.bind (·[t]?)).getD none =
      some (butterflyDynamicMuxValue p shift x y t) := by
  let ws := butterflyDynamicMuxWidths p
  let srcList := [butterflyRunAt (butterflyRunShift p q o twSem ins T) T 0,
    butterflyRunAt (butterflyRunNorm p q o twSem ins T false) T 0,
    butterflyRunAt (butterflyRunNorm p q o twSem ins T true) T 0]
  let srcs := srcList.toArray
  let sel := butterflyDynamicSelector p shift
  let xs := fun (k s : ℕ) => butterflyDynamicNormValue p (k=1) x y s
  have hN : 0<ws.length := by simp [ws,butterflyDynamicMuxWidths]; omega
  have hws : ∀ w∈ws, 0<w := by
    intro w hw'
    simp [ws,butterflyDynamicMuxWidths] at hw'
    omega
  have hsw : ∀ s≤T, (sel s).ty.w = ws.length*clog2 2 := by
    intro s _
    exact butterflyDynamicSelector_width p shift s
  have hs : ∀ s≤T, (srcs[0]?.bind (·[s]?)).getD none=some (sel s) := by
    intro s hst
    simpa [srcs,srcList,sel,butterflyRunAt,run_sample_default] using
      butterflyDynamicSelector_value p hg hh hv q o twSem ins T s tyShift shift
        hshiftW hst hshift
  have hxw : ∀ k<2, ∀ s≤T, (xs k s).ty.w=ws.sum := by
    intro k hk s _
    rw [butterflyDynamicMuxWidths_sum]
    exact butterflyDynamicNormValue_width p (k=1) x y s
  have hx : ∀ k<2, ∀ s≤T, (srcs[k+1]?.bind (·[s]?)).getD none=some (xs k s) := by
    intro k hk s hst
    interval_cases k
    · simpa [srcs,srcList,xs,butterflyRunAt,run_sample_default] using
        butterflyDynamicNorm_value p hg hh hn hw hbp q o twSem ins T s
          tyA tyB x y H hst false
    · simpa [srcs,srcList,xs,butterflyRunAt,run_sample_default] using
        butterflyDynamicNorm_value p hg hh hn hw hbp q o twSem ins T s
          tyA tyB x y H hst true
  have hselect : ∀ s≤T, ∀ j<ws.length, busMuxSelection 2 ws (sel s) j < 2 := by
    intro s _ j hj
    have hget : (List.replicate ws.length (clog2 2)).getD j 0 = 1 := by
      rw [List.getD_eq_getElem _ _
        (by simp [hj])]
      simp [clog2]
    unfold busMuxSelection Casper.field
    rw [hget]
    exact Nat.mod_lt _ (by norm_num)
  have h := busMux_multi_sem_value 2 ws 1 false (by omega) hN hws
    srcs 64 T sel xs hsw hs hxw hx hselect t ht
  unfold butterflyRunMux
  rw [butterflyDynamicMuxPrim p hg hh q o twSem,
    run_lib_sample ins T _ _ 3 1 _ srcList 0 t (by omega)]
  simpa [butterflyDynamicMuxValue,ws,sel,xs,srcs,srcList] using h

/-- With Boolean shift samples, each physical component chooses the direct
or scaled normalization candidate, then passes the source mux register. -/
theorem butterflyDynamicMux_field_boolean (p : ButterflyP)
    (shift x y : ℕ → ℕ) (T t i : ℕ) (ht : t≤T)
    (hb : ∀ s≤T, shift s<2) (hi : i<4*p.nInputs) :
    field (butterflyDynamicMuxWidths p)
      (butterflyDynamicMuxValue p shift x y t).bits i =
    delayed 1 0 (fun s =>
      field (butterflyDynamicMuxWidths p)
        (butterflyDynamicNormValue p
          (delayed (butterflyDynamicFanLatency p) 0 shift s = 1) x y s).bits i) t := by
  rw [butterflyDynamicMuxValue,busMuxOutput_field 2
    (butterflyDynamicMuxWidths p) 1 (butterflyDynamicSelector p shift)
    (fun k s => butterflyDynamicNormValue p (k=1) x y s) t i
    (by simpa [butterflyDynamicMuxWidths] using hi)]
  apply delayed_congr 0
  intro s hs
  unfold busMuxLaneBits
  rw [butterflyDynamicSelector_boolean p shift T s i (by omega) hb hi]

theorem butterflyDynamicConvertPrim (p : ButterflyP)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=false)
    (q : BusConvertQuant) (o : Ovf)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))) :
    butterflyRunPrims p q.code (butterflyDynamicLane p q o).overflowCode
      twSem .busConvert =
      .lib "casper_library_bus/bus_convert"
        [("n_bits_in",mat2str (List.replicate (2*p.nInputs)
            (((butterflyArithmeticBWidth p+2 : ℕ) : ℤ)))),
         ("bin_pt_in",mat2str (List.replicate (2*p.nInputs) (p.binPtIn+1))),
         ("cmplx","on"),("n_bits_out",toString (p.inputBitWidth : ℤ)),
         ("bin_pt_out",toString p.binPtIn),("quantization",toString q.code),
         ("overflow",toString (butterflyDynamicLane p q o).overflowCode),
         ("misc","off"),("of","on"),("csp_latency",toString p.convLatency)] 1 2
        (Netlist.sem 64 (busConvert (busConvertOfButterflyParams p.nInputs
          (butterflyArithmeticBWidth p+2) p.inputBitWidth
          (p.binPtIn+1) p.binPtIn q o p.convLatency))) := by
  have hi : (p.inputBitWidth : ℤ)+3-2 = p.inputBitWidth+1 := by omega
  have hgen : (p.inputBitWidth:ℤ)+2+1=(p.inputBitWidth:ℤ)+1+2 := by omega
  have hstd : (p.inputBitWidth:ℤ)+1+1=(p.inputBitWidth:ℤ)+2 := by omega
  by_cases ht : p.twiddleType="twiddle_general"
  all_goals simp [butterflyRunPrims,hg,hh,ht,butterflyArithmeticBWidth,
    butterflyDynamicLane,hi,Prim.onOff,busConvertOfButterflyParams,
    busConvertOfButterflyLane,hgen,hstd]

theorem butterflyDynamicCount (p : ButterflyP) (hw : 0<p.inputBitWidth)
    (q : BusConvertQuant) (o : Ovf) :
    convertOfCount ((butterflyDynamicLane p q o).convertOfParams p.convLatency) ≤
      butterflyArithmeticBWidth p+2 := by
  by_cases ht : p.twiddleType="twiddle_general"
  all_goals simp [convertOfCount,convertOfLost,BusConvertLane.convertOfParams,
    butterflyDynamicLane,busConvertOfButterflyLane,butterflyArithmeticBWidth,ht]
  all_goals omega

/-- Final source flagged converter after the actual one-cycle mux. -/
theorem butterflyDynamicConvert_values (p : ButterflyP)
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
    ((butterflyRunConvert p q.code (butterflyDynamicLane p q o).overflowCode
      twSem ins T)[0]?.bind (·[t]?)).getD none =
        some (butterflyDynamicData p q o shift x y t) ∧
    ((butterflyRunConvert p q.code (butterflyDynamicLane p q o).overflowCode
      twSem ins T)[1]?.bind (·[t]?)).getD none =
        some (butterflyDynamicFlags p q o shift x y t) := by
  let src := butterflyRunAt (butterflyRunMux p q.code
    (butterflyDynamicLane p q o).overflowCode twSem ins T) T 0
  have hs : ∀ s≤T, (#[src][0]?.bind (·[s]?)).getD none =
      some ⟨{w:=4*p.nInputs*(butterflyArithmeticBWidth p+2)},
        (butterflyDynamicMuxValue p shift x y s).bits⟩ := by
    intro s hst
    have h := butterflyDynamicMux_value p hg hh hv hn hw hbp q.code
      (butterflyDynamicLane p q o).overflowCode twSem ins T s
      tyA tyB tyShift x y shift H hshiftW hshift hst
    have hty : (butterflyDynamicMuxValue p shift x y s).ty =
        {w:=4*p.nInputs*(butterflyArithmeticBWidth p+2)} := by
      simp [butterflyDynamicMuxValue,busMuxOutput,butterflyDynamicMuxWidths_sum]
    have htv : butterflyDynamicMuxValue p shift x y s =
        ⟨{w:=4*p.nInputs*(butterflyArithmeticBWidth p+2)},
          (butterflyDynamicMuxValue p shift x y s).bits⟩ := by
      cases hv' : butterflyDynamicMuxValue p shift x y s with
      | mk ty bits =>
        simp only [hv'] at hty ⊢
        simpa using hty
    rw [htv] at h
    simpa [src,butterflyRunAt,run_sample_default] using h
  have hbwide := butterflyArithmeticBWidth_ge p
  have hbi : p.binPtIn+1 ≤ butterflyArithmeticBWidth p+2 := by omega
  have h := busConvertOfButterfly_sem_values p.nInputs
    (butterflyArithmeticBWidth p+2) p.inputBitWidth hn (by omega) hw
    (p.binPtIn+1) p.binPtIn hbi hbp q o p.convLatency
    (butterflyDynamicCount p hw q o) 64 T t #[src]
    {w:=4*p.nInputs*(butterflyArithmeticBWidth p+2)}
    (fun s => (butterflyDynamicMuxValue p shift x y s).bits) ht rfl hs
  have hsrc : butterflyRunAt
      (if ¬p.bitgrowth ∧ ¬p.hardcodeShifts then
        butterflyRunMux p q.code (butterflyDynamicLane p q o).overflowCode twSem ins T
       else if ¬p.bitgrowth ∧ p.downshift then
        butterflyRunScale p q.code (butterflyDynamicLane p q o).overflowCode twSem ins T
       else butterflyRunConcat p q.code (butterflyDynamicLane p q o).overflowCode twSem ins T)
      T 0 = src := by simp [src,hg,hh]
  unfold butterflyRunConvert
  rw [hsrc,butterflyDynamicConvertPrim p hg hh q o twSem]
  constructor
  · rw [run_lib_sample ins T _ _ 1 2 _ [src] 0 t (by omega)]
    exact h.1
  · rw [run_lib_sample ins T _ _ 1 2 _ [src] 1 t (by omega)]
    exact h.2

end Casper.Blocks
