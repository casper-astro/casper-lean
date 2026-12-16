/- The stage-two twiddle child composed with the original dynamic-shift selector. -/
import CasperLean.Blocks.ButterflyStageTwoOutput
import CasperLean.Blocks.ButterflyDynamicShiftOutputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def butterflyStageTwoDynamicLatency (p : ButterflyP) : ℕ :=
  butterflyStageTwoLatency p+butterflyPassAddL p+1+p.convLatency

theorem butterflyStageTwoDynamicLatency_sync (p : ButterflyP)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=false) :
    butterflyStageTwoLatency p+butterflySyncLatency p =
      butterflyStageTwoDynamicLatency p := by
  simp [butterflyStageTwoDynamicLatency,butterflySyncLatency,
    butterflyPassAddL,hg,hh]
  omega

/-- Finite physical input prefix, retaining the raw one-bit shift TV. -/
structure ButterflyStageTwoDynamicPhysicalPrefix (p : ButterflyP)
    (inp : ℕ → ℕ → Option TV) (T : ℕ)
    (tyA tyB tyShift : Ty) (a b shift : ℕ → ℕ) (rst : ℕ → Bool) : Prop where
  base : ButterflyStageTwoPhysicalPrefix p inp T tyA tyB a b rst
  shiftWidth : tyShift.w=1
  shiftPresent : ∀ s≤T, inp 4 s=some ⟨tyShift,shift s⟩

theorem butterflyStageTwoDynamic_physical_shift (p : ButterflyP)
    (inp : ℕ → ℕ → Option TV) (T : ℕ)
    (tyA tyB tyShift : Ty) (a b shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : ButterflyStageTwoDynamicPhysicalPrefix p inp T tyA tyB tyShift a b shift rst) :
    ∀ s≤T, ((butterflyRunOutInputs inp T)[3]?.bind (·[s]?)).getD none =
      some ⟨tyShift,shift s⟩ := by
  intro s hs
  simpa [butterflyRunOutInputs,show s<T+1 by omega] using H.shiftPresent s hs

private theorem bstd_round_zero (q : Quant) (c : ℕ) : Fixed.round q 0 c = 0 := by
  cases q <;> simp [Fixed.round]
private theorem bstd_requant_zero (q : Quant) (bi bo : ℤ) : requant q 0 bi bo = 0 := by
  simp [requant,bstd_round_zero]
private theorem bstd_fit_zero (o : Ovf) (sg : Bool) (w : ℕ) : fit o sg w 0 = 0 := by
  have hp : (1:ℤ) ≤ 2^(w-1) := by
    have h : (0:ℤ) < 2^(w-1) := pow_pos (by omega) _
    omega
  cases o <;> cases sg <;> simp [fit,lo,hi,hp]
private theorem bstd_laneWord_zero (lanes : List BusAddsubLane) (i : ℕ)
     :
    busAddsubLaneWord lanes i 0 0 = 0 := by
  simp [busAddsubLaneWord,busAddsubFieldA,busAddsubFieldB,
    addSubValue,addSubExact,field,TV.val,ofBits,bstd_requant_zero,
    bstd_fit_zero,toBits]
private theorem bstd_concat_zero (vs : List TV) (h : ∀ v ∈ vs, v.bits=0) :
    Casper.concat (vs.map fun v => (v.bits,v.ty.w))=0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv : v.bits=0 := h v (by simp)
    have ht : ∀ u∈vs, u.bits=0 := by intro u hu; exact h u (by simp [hu])
    simp [Casper.concat,hv,ih ht]
private theorem bstd_addOutput_zero (lanes : List BusAddsubLane) (L : ℕ) (x y : ℕ → ℕ)
    (t : ℕ) (hx : L≤t → x (t-L)=0) (hy : L≤t → y (t-L)=0) :
    (busAddsubOutput lanes L x y t).bits=0 := by
  by_cases h : L≤t
  · change Casper.concat (((List.range lanes.length).map
      (fun i => busAddsubLaneValue lanes L x y t i)).map
      fun v => (v.bits,v.ty.w))=0
    apply bstd_concat_zero
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    simp [busAddsubLaneValue,delayed_of_le 0 _ h,
      hx h,hy h,bstd_laneWord_zero]
  · rw [busAddsubOutput_startup lanes L x y t (by omega)]
private theorem bstd_arith_zero (p : ButterflyP) (sub : Bool) (x y : ℕ → ℕ)
    (D t : ℕ) (hx : ∀ s<D, x s=0) (hy : ∀ s<D, y s=0)
    (ht : t<D+butterflyPassAddL p) :
    (butterflyArithmeticValue p sub x y t).bits=0 := by
  exact bstd_addOutput_zero (butterflyArithmeticLanes p sub) (butterflyPassAddL p)
    x y t (by intro h; exact hx _ (by omega)) (by intro h; exact hy _ (by omega))
private theorem bstd_convertWord_zero (lanes : List BusConvertLane) (i : ℕ) :
    busConvertLaneWord lanes i 0=0 := by
  simp [busConvertLaneWord,field,ofBits,bstd_requant_zero,bstd_fit_zero,toBits]
private theorem bstd_convertOutput_zero (lanes : List BusConvertLane) (L : ℕ)
    (x : ℕ → ℕ) (t : ℕ) (hx : L≤t → x (t-L)=0) :
    (busConvertOutput lanes L x t).bits=0 := by
  by_cases h : L≤t
  · change Casper.concat (((List.range lanes.length).map
      (fun i => busConvertLaneValue lanes L x t i)).map
      fun v => (v.bits,v.ty.w))=0
    apply bstd_concat_zero
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    simp [busConvertLaneValue,delayed_of_le 0 _ h,hx h,bstd_convertWord_zero]
  · rw [busConvertOutput_startup lanes L x t (by omega)]


private theorem bstd_stage_concat_zero (p : ButterflyP)
    (hm : 0<twiddleStageTwoMca (butterflyTwiddleParams p))
    (hl : 2≤p.bramLatency+p.multLatency+butterflyPassAddL p)
    (a b : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ)
    (ht : t<butterflyStageTwoLatency p+butterflyPassAddL p) :
    butterflyArithmeticConcat p (butterflyStageTwoA p a)
      (butterflyStageTwoB p b rst) t=0 := by
  have ha : ∀ s<butterflyStageTwoLatency p, butterflyStageTwoA p a s=0 := by
    intro s hs
    simp [butterflyStageTwoA,delayed_of_lt 0 _ hs]
  have hb : ∀ s<butterflyStageTwoLatency p, butterflyStageTwoB p b rst s=0 := by
    intro s hs
    have h := twiddleStageTwoData_startup (butterflyTwiddleParams p) b rst
      (fun _ => false) hm (by simpa [butterflyTwiddleParams,butterflyPassAddL] using hl)
      s (by simpa [butterflyStageTwoLatency] using hs)
    simpa [butterflyStageTwoB] using congrArg TV.bits h
  have hp := bstd_arith_zero p false (butterflyStageTwoA p a)
    (butterflyStageTwoB p b rst) (butterflyStageTwoLatency p) t ha hb ht
  have hn := bstd_arith_zero p true (butterflyStageTwoA p a)
    (butterflyStageTwoB p b rst) (butterflyStageTwoLatency p) t ha hb ht
  simp [butterflyArithmeticConcat,hp,hn]

private theorem bstd_norm_zero (p : ButterflyP)
    (hm : 0<twiddleStageTwoMca (butterflyTwiddleParams p))
    (hl : 2≤p.bramLatency+p.multLatency+butterflyPassAddL p)
    (down : Bool) (a b : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ)
    (ht : t<butterflyStageTwoLatency p+butterflyPassAddL p) :
    (butterflyDynamicNormValue p down (butterflyStageTwoA p a)
      (butterflyStageTwoB p b rst) t).bits=0 := by
  apply bstd_convertOutput_zero
  intro _
  have h := bstd_stage_concat_zero p hm hl a b rst t ht
  simp [butterflyDynamicNormSource,h]

private theorem bstd_mux_zero (p : ButterflyP)
    (hm : 0<twiddleStageTwoMca (butterflyTwiddleParams p))
    (hl : 2≤p.bramLatency+p.multLatency+butterflyPassAddL p)
    (shift a b : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ)
    (ht : t<butterflyStageTwoLatency p+butterflyPassAddL p+1) :
    (butterflyDynamicMuxValue p shift (butterflyStageTwoA p a)
      (butterflyStageTwoB p b rst) t).bits=0 := by
  by_cases h : 1≤t
  · have hu : t-1<butterflyStageTwoLatency p+butterflyPassAddL p := by omega
    change Casper.concat (((List.range (butterflyDynamicMuxWidths p).length).map
      (busMuxLaneValue 2 (butterflyDynamicMuxWidths p) 1
        (butterflyDynamicSelector p shift)
        (fun k s => butterflyDynamicNormValue p (k=1)
          (butterflyStageTwoA p a) (butterflyStageTwoB p b rst) s) t)).map
      fun v => (v.bits,v.ty.w))=0
    apply bstd_concat_zero
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    have hz (k : ℕ) : (butterflyDynamicNormValue p (k=1)
        (butterflyStageTwoA p a) (butterflyStageTwoB p b rst) (t-1)).bits=0 :=
      bstd_norm_zero p hm hl (k=1) a b rst (t-1) hu
    simp [busMuxLaneValue,delayed_of_le 0 _ h,busMuxLaneBits,hz,field]
  · rw [show butterflyDynamicMuxValue p shift (butterflyStageTwoA p a)
      (butterflyStageTwoB p b rst) t =
      busMuxOutput 2 (butterflyDynamicMuxWidths p) 1
        (butterflyDynamicSelector p shift)
        (fun k s => butterflyDynamicNormValue p (k=1)
          (butterflyStageTwoA p a) (butterflyStageTwoB p b rst) s) t from rfl,
      busMuxOutput_startup _ _ _ _ _ _ (by omega)]

/-- Even with raw selector-bit spill, both data candidates start at zero, so
startup includes the child, adder, mux, and final converter. -/
theorem butterflyStageTwoDynamicData_startup (p : ButterflyP)
    (hm : 0<twiddleStageTwoMca (butterflyTwiddleParams p))
    (hl : 2≤p.bramLatency+p.multLatency+butterflyPassAddL p)
    (q : BusConvertQuant) (o : Ovf) (shift a b : ℕ → ℕ)
    (rst : ℕ → Bool) (t : ℕ)
    (hstart : t<butterflyStageTwoDynamicLatency p) :
    (butterflyDynamicData p q o shift (butterflyStageTwoA p a)
      (butterflyStageTwoB p b rst) t).bits=0 := by
  apply bstd_convertOutput_zero
  intro hconv
  have hu : t-p.convLatency <
      butterflyStageTwoLatency p+butterflyPassAddL p+1 := by
    unfold butterflyStageTwoDynamicLatency at hstart
    omega
  exact bstd_mux_zero p hm hl shift a b rst (t-p.convLatency) hu

section Generated
variable (p : ButterflyP) (ha : p.async=false)
  (hc : p.coeffs=[0,1]) (hstep : p.stepPeriod=p.FFTSize-2)
  (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=false)
  (hv : (butterflyDynamicReplicate p).TreeValid)
  (hn : 0<p.nInputs) (hf : 2≤p.FFTSize)
  (hw : 0<p.inputBitWidth) (hbp : 0≤p.binPtIn ∧ p.binPtIn≤p.inputBitWidth)
  (hm : 0<twiddleStageTwoMca (butterflyTwiddleParams p))
  (hl : 2≤p.bramLatency+p.multLatency+butterflyPassAddL p)
  (q : BusConvertQuant) (o : Ovf)
  (hq : butterflyQuantCode p.quantization=.ok q.code)
  (ho : butterflyOverflowCode p.overflow=.ok (butterflyDynamicLane p q o).overflowCode)
  (fuel T t : ℕ) (ins : Array (Array (Option TV)))
  (tyA tyB tyShift : Ty) (a b shift : ℕ → ℕ) (rst : ℕ → Bool)
  (H : ButterflyStageTwoInputPrefix p ins T tyA tyB a b rst)
  (hshiftW : tyShift.w=1)
  (hshift : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
  (ht : t≤T)
include ha hc hstep hg hh hv hn hf hw hbp hm hl hq ho H hshiftW hshift ht

omit hg hh hv hw hbp H hshiftW hshift ht in
/-- Original parent graph with the actual stage-two sublibrary. -/
theorem butterflyStageTwoDynamic_generate :
    butterfly p = .ok (butterflyRaw p q.code
      (butterflyDynamicLane p q o).overflowCode (butterflyStageTwoTwSem p)) := by
  exact butterfly_generate_clean p ha (by omega) (by omega)
    (by simp [butterflyStageTwo_type p hc hstep])
    (butterflyStageTwoTwSem p) (butterflyStageTwo_subSem p hc hstep hn hm hl)
    q.code (butterflyDynamicLane p q o).overflowCode hq ho

/-- The exact Float-valid replication, two norm candidates, one-cycle mux,
flagged converter and physical split of the generated source. -/
theorem butterflyStageTwoDynamic_sem_data (port : ℕ) (hport : port<2) :
    ((Netlist.sem fuel (butterfly p) ins T)[port]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.nInputs*p.inputBitWidth},
        field [2*p.nInputs*p.inputBitWidth,2*p.nInputs*p.inputBitWidth]
          (butterflyDynamicData p q o shift (butterflyStageTwoA p a)
            (butterflyStageTwoB p b rst) t).bits port⟩ := by
  exact butterflyDynamic_sem_data_value p ha hg hh hv hn hw hbp.2
    (by omega) (by simp [butterflyStageTwo_type p hc hstep])
    q o (butterflyStageTwoTwSem p) (butterflyStageTwo_subSem p hc hstep hn hm hl)
    hq ho fuel T t ins tyA {w:=2*p.nInputs*p.inputBitWidth} tyShift
    (butterflyStageTwoA p a) (butterflyStageTwoB p b rst) shift
    (butterflyStageTwo_prefix p ha hc hstep hn hw hbp.2 hf q.code
      (butterflyDynamicLane p q o).overflowCode ins T tyA tyB a b rst H)
    hshiftW hshift ht port hport

/-- Both source data halves are zero through complete dynamic startup. -/
theorem butterflyStageTwoDynamic_sem_data_startup (port : ℕ) (hport : port<2)
    (hstart : t<butterflyStageTwoDynamicLatency p) :
    ((Netlist.sem fuel (butterfly p) ins T)[port]?.bind (·[t]?)).getD none =
      some (⟨{w:=2*p.nInputs*p.inputBitWidth},0⟩ : TV) := by
  rw [butterflyStageTwoDynamic_sem_data p ha hc hstep hg hh hv hn hf hw hbp hm hl q o
    hq ho fuel T t ins tyA tyB tyShift a b shift rst H hshiftW hshift ht port hport,
    butterflyStageTwoDynamicData_startup p hm hl q o shift a b rst t hstart]
  simp [field]

/-- Source stock flags observe the selected converter output after one comparator cycle. -/
theorem butterflyStageTwoDynamic_sem_flags :
    ((Netlist.sem fuel (butterfly p) ins T)[2]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nInputs},Casper.concat ((List.range p.nInputs).map fun i =>
        (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs
          (butterflyDynamicFlags p q o shift (butterflyStageTwoA p a)
            (butterflyStageTwoB p b rst) s).bits i ≠ 0 then 1 else 0) t,1))⟩ := by
  exact butterflyDynamic_sem_flags_value p ha hg hh hv hn hw hbp.2
    (by omega) (by simp [butterflyStageTwo_type p hc hstep])
    q o (butterflyStageTwoTwSem p) (butterflyStageTwo_subSem p hc hstep hn hm hl)
    hq ho fuel T t ins tyA {w:=2*p.nInputs*p.inputBitWidth} tyShift
    (butterflyStageTwoA p a) (butterflyStageTwoB p b rst) shift
    (butterflyStageTwo_prefix p ha hc hstep hn hw hbp.2 hf q.code
      (butterflyDynamicLane p q o).overflowCode ins T tyA tyB a b rst H)
    hshiftW hshift ht

omit hv hw hbp hshiftW hshift in
/-- Reset sync includes the extra dynamic mux cycle. -/
theorem butterflyStageTwoDynamic_sem_sync :
    ((Netlist.sem fuel (butterfly p) ins T)[3]?.bind (·[t]?)).getD none =
      some ⟨{w:=1},delayed (butterflyStageTwoDynamicLatency p) 0
        (fun s => if rst s then 1 else 0) t⟩ := by
  have h := butterflyDynamic_sem_sync_value p ha hg hh hn (by omega)
    (by simp [butterflyStageTwo_type p hc hstep])
    q o (butterflyStageTwoTwSem p) (butterflyStageTwo_subSem p hc hstep hn hm hl)
    hq ho fuel T t ins ht {w:=1} (butterflyStageTwoSync p rst)
    (butterflyStageTwo_sync_prefix p ins T tyA tyB a b rst H q.code
      (butterflyDynamicLane p q o).overflowCode)
  rw [h]
  simp only [butterflyStageTwoSync,delayed_delayed]
  rw [show butterflyPassAddL p+1+p.convLatency+butterflyStageTwoLatency p =
    butterflyStageTwoDynamicLatency p by
      unfold butterflyStageTwoDynamicLatency
      omega]

omit hv hw hbp hshiftW hshift in
/-- The reset-aligned sync port is zero throughout complete dynamic startup. -/
theorem butterflyStageTwoDynamic_sem_sync_startup
    (hstart : t<butterflyStageTwoDynamicLatency p) :
    ((Netlist.sem fuel (butterfly p) ins T)[3]?.bind (·[t]?)).getD none =
      some (⟨{w:=1},0⟩ : TV) := by
  rw [butterflyStageTwoDynamic_sem_sync p ha hc hstep hg hh hn hf hm hl q o
    hq ho fuel T t ins tyA tyB a b rst H ht]
  simp [delayed,show ¬butterflyStageTwoDynamicLatency p≤t by omega]

omit hg hh hv hw hbp H hshiftW hshift ht in
/-- Physical output API of the exact generated source graph. -/
theorem butterflyStageTwoDynamic_out (nl : Netlist BF)
    (hgen : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV)
    (fuel port t : ℕ) :
    nl.out inp fuel port t =
      ((Netlist.sem fuel (butterfly p) (butterflyRunOutInputs inp t) t)[port-1]?.bind
        (·[t]?)).getD none := by
  have heq := butterflyStageTwoDynamic_generate p ha hc hstep hn hf hm hl q o hq ho
  rw [heq] at hgen
  cases Except.ok.inj hgen
  rw [butterflyRaw_out,heq]
  change _ = (((butterflyRaw p q.code
    (butterflyDynamicLane p q o).overflowCode (butterflyStageTwoTwSem p)).run
    (butterflyRunOutInputs inp t) t)[port-1]?.bind (·[t]?)).getD none
  rw [butterflyRaw_run]

omit H hshiftW hshift ht in
/-- The selected and quantized physical data halves, with raw shift bits retained. -/
theorem butterflyStageTwoDynamic_out_data (nl : Netlist BF)
    (hgen : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV)
    (fuel t port : ℕ) (hport : port<2)
    (Hphys : ButterflyStageTwoDynamicPhysicalPrefix p inp t
      tyA tyB tyShift a b shift rst) :
    nl.out inp fuel (port+1) t =
      some ⟨{w:=2*p.nInputs*p.inputBitWidth},
        field [2*p.nInputs*p.inputBitWidth,2*p.nInputs*p.inputBitWidth]
          (butterflyDynamicData p q o shift (butterflyStageTwoA p a)
            (butterflyStageTwoB p b rst) t).bits port⟩ := by
  rw [butterflyStageTwoDynamic_out p ha hc hstep hn hf hm hl q o hq ho
    nl hgen inp fuel (port+1) t]
  simp only [Nat.add_sub_cancel_right]
  exact butterflyStageTwoDynamic_sem_data p ha hc hstep hg hh hv hn hf hw hbp hm hl q o
    hq ho fuel t t (butterflyRunOutInputs inp t) tyA tyB tyShift a b shift rst
    (butterflyStageTwo_physical_prefix p inp t tyA tyB a b rst Hphys.base)
    Hphys.shiftWidth
    (butterflyStageTwoDynamic_physical_shift p inp t tyA tyB tyShift a b shift rst Hphys)
    (by omega) port hport

omit H hshiftW hshift ht in
/-- Physical data ports retain the child, adder, mux, and converter startup. -/
theorem butterflyStageTwoDynamic_out_data_startup (nl : Netlist BF)
    (hgen : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV)
    (fuel t port : ℕ) (hport : port<2)
    (hstart : t<butterflyStageTwoDynamicLatency p)
    (Hphys : ButterflyStageTwoDynamicPhysicalPrefix p inp t
      tyA tyB tyShift a b shift rst) :
    nl.out inp fuel (port+1) t =
      some (⟨{w:=2*p.nInputs*p.inputBitWidth},0⟩ : TV) := by
  rw [butterflyStageTwoDynamic_out_data p ha hc hstep hg hh hv hn hf hw hbp hm hl q o
    hq ho tyA tyB tyShift a b shift rst nl hgen inp fuel t port hport Hphys,
    butterflyStageTwoDynamicData_startup p hm hl q o shift a b rst t hstart]
  simp [field]

omit H hshiftW hshift ht in
/-- Physical stock flags after the real one-cycle comparator. -/
theorem butterflyStageTwoDynamic_out_flags (nl : Netlist BF)
    (hgen : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV)
    (fuel t : ℕ)
    (Hphys : ButterflyStageTwoDynamicPhysicalPrefix p inp t
      tyA tyB tyShift a b shift rst) :
    nl.out inp fuel 3 t =
      some ⟨{w:=p.nInputs},Casper.concat ((List.range p.nInputs).map fun i =>
        (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs
          (butterflyDynamicFlags p q o shift (butterflyStageTwoA p a)
            (butterflyStageTwoB p b rst) s).bits i ≠ 0 then 1 else 0) t,1))⟩ := by
  rw [butterflyStageTwoDynamic_out p ha hc hstep hn hf hm hl q o hq ho
    nl hgen inp fuel 3 t]
  exact butterflyStageTwoDynamic_sem_flags p ha hc hstep hg hh hv hn hf hw hbp hm hl q o
    hq ho fuel t t (butterflyRunOutInputs inp t) tyA tyB tyShift a b shift rst
    (butterflyStageTwo_physical_prefix p inp t tyA tyB a b rst Hphys.base)
    Hphys.shiftWidth
    (butterflyStageTwoDynamic_physical_shift p inp t tyA tyB tyShift a b shift rst Hphys)
    (by omega)

omit hv hw hbp H hshiftW hshift ht in
/-- Physical reset sync includes the dynamic selector cycle. -/
theorem butterflyStageTwoDynamic_out_sync (nl : Netlist BF)
    (hgen : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV)
    (fuel t : ℕ)
    (Hphys : ButterflyStageTwoPhysicalPrefix p inp t tyA tyB a b rst) :
    nl.out inp fuel 4 t =
      some ⟨{w:=1},delayed (butterflyStageTwoDynamicLatency p) 0
        (fun s => if rst s then 1 else 0) t⟩ := by
  rw [butterflyStageTwoDynamic_out p ha hc hstep hn hf hm hl q o hq ho
    nl hgen inp fuel 4 t]
  exact butterflyStageTwoDynamic_sem_sync p ha hc hstep hg hh hn hf hm hl q o
    hq ho fuel t t (butterflyRunOutInputs inp t) tyA tyB a b rst
    (butterflyStageTwo_physical_prefix p inp t tyA tyB a b rst Hphys) (by omega)

omit hv hw hbp H hshiftW hshift ht in
/-- The physical reset sync is zero through full dynamic startup. -/
theorem butterflyStageTwoDynamic_out_sync_startup (nl : Netlist BF)
    (hgen : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV)
    (fuel t : ℕ) (hstart : t<butterflyStageTwoDynamicLatency p)
    (Hphys : ButterflyStageTwoPhysicalPrefix p inp t tyA tyB a b rst) :
    nl.out inp fuel 4 t = some (⟨{w:=1},0⟩ : TV) := by
  rw [butterflyStageTwoDynamic_out_sync p ha hc hstep hg hh hn hf hm hl q o hq ho
    tyA tyB a b rst nl hgen inp fuel t Hphys]
  simp [delayed,show ¬butterflyStageTwoDynamicLatency p≤t by omega]

end Generated
end Casper.Blocks
