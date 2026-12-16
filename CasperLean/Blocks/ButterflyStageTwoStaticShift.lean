/- The stage-two twiddle child composed with both original hardcoded-shift branches. -/
import CasperLean.Blocks.ButterflyStageTwoOutput
import CasperLean.Blocks.ButterflyStaticShiftOutputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def butterflyStageTwoStaticLatency (p : ButterflyP) : ℕ :=
  butterflyStageTwoLatency p+butterflyPassAddL p+p.convLatency

theorem butterflyStageTwoStaticLatency_sync (p : ButterflyP)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=true) :
    butterflyStageTwoLatency p+butterflySyncLatency p =
      butterflyStageTwoStaticLatency p := by
  simp [butterflyStageTwoStaticLatency,butterflySyncLatency,
    butterflyPassAddL,hg,hh]
  omega

private theorem bsts_round_zero (q : Quant) (c : ℕ) : Fixed.round q 0 c = 0 := by
  cases q <;> simp [Fixed.round]
private theorem bsts_requant_zero (q : Quant) (bi bo : ℤ) : requant q 0 bi bo = 0 := by
  simp [requant,bsts_round_zero]
private theorem bsts_fit_zero (o : Ovf) (sg : Bool) (w : ℕ) : fit o sg w 0 = 0 := by
  have hp : (1:ℤ) ≤ 2^(w-1) := by
    have h : (0:ℤ) < 2^(w-1) := pow_pos (by omega) _
    omega
  cases o <;> cases sg <;> simp [fit,lo,hi,hp]
private theorem bsts_laneWord_zero (lanes : List BusAddsubLane) (i : ℕ)
     :
    busAddsubLaneWord lanes i 0 0 = 0 := by
  simp [busAddsubLaneWord,busAddsubFieldA,busAddsubFieldB,
    addSubValue,addSubExact,field,TV.val,ofBits,bsts_requant_zero,
    bsts_fit_zero,toBits]
private theorem bsts_concat_zero (vs : List TV) (h : ∀ v ∈ vs, v.bits=0) :
    Casper.concat (vs.map fun v => (v.bits,v.ty.w))=0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv : v.bits=0 := h v (by simp)
    have ht : ∀ u∈vs, u.bits=0 := by intro u hu; exact h u (by simp [hu])
    simp [Casper.concat,hv,ih ht]
private theorem bsts_addOutput_zero (lanes : List BusAddsubLane) (L : ℕ) (x y : ℕ → ℕ)
    (t : ℕ) (hx : L≤t → x (t-L)=0) (hy : L≤t → y (t-L)=0) :
    (busAddsubOutput lanes L x y t).bits=0 := by
  by_cases h : L≤t
  · change Casper.concat (((List.range lanes.length).map
      (fun i => busAddsubLaneValue lanes L x y t i)).map
      fun v => (v.bits,v.ty.w))=0
    apply bsts_concat_zero
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    simp [busAddsubLaneValue,delayed_of_le 0 _ h,
      hx h,hy h,bsts_laneWord_zero]
  · rw [busAddsubOutput_startup lanes L x y t (by omega)]
private theorem bsts_arith_zero (p : ButterflyP) (sub : Bool) (x y : ℕ → ℕ)
    (D t : ℕ) (hx : ∀ s<D, x s=0) (hy : ∀ s<D, y s=0)
    (ht : t<D+butterflyPassAddL p) :
    (butterflyArithmeticValue p sub x y t).bits=0 := by
  exact bsts_addOutput_zero (butterflyArithmeticLanes p sub) (butterflyPassAddL p)
    x y t (by intro h; exact hx _ (by omega)) (by intro h; exact hy _ (by omega))
private theorem bsts_convertWord_zero (lanes : List BusConvertLane) (i : ℕ) :
    busConvertLaneWord lanes i 0=0 := by
  simp [busConvertLaneWord,field,ofBits,bsts_requant_zero,bsts_fit_zero,toBits]
private theorem bsts_convertOutput_zero (lanes : List BusConvertLane) (L : ℕ)
    (x : ℕ → ℕ) (t : ℕ) (hx : L≤t → x (t-L)=0) :
    (busConvertOutput lanes L x t).bits=0 := by
  by_cases h : L≤t
  · change Casper.concat (((List.range lanes.length).map
      (fun i => busConvertLaneValue lanes L x t i)).map
      fun v => (v.bits,v.ty.w))=0
    apply bsts_concat_zero
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    simp [busConvertLaneValue,delayed_of_le 0 _ h,hx h,bsts_convertWord_zero]
  · rw [busConvertOutput_startup lanes L x t (by omega)]

/-- The source hardcoded-shift data bus is zero until the complete stage-two,
adder, and converter path fills. This includes either downshift choice. -/
theorem butterflyStageTwoStaticData_startup (p : ButterflyP)
    (hm : 0<twiddleStageTwoMca (butterflyTwiddleParams p))
    (hl : 2≤p.bramLatency+p.multLatency+butterflyPassAddL p)
    (q : BusConvertQuant) (o : Ovf) (a b : ℕ → ℕ)
    (rst : ℕ → Bool) (t : ℕ)
    (hstart : t<butterflyStageTwoStaticLatency p) :
    (butterflyStaticShiftData p q o (butterflyStageTwoA p a)
      (butterflyStageTwoB p b rst) t).bits=0 := by
  have ha : ∀ s<butterflyStageTwoLatency p, butterflyStageTwoA p a s=0 := by
    intro s hs
    simp [butterflyStageTwoA,delayed_of_lt 0 _ hs]
  have hb : ∀ s<butterflyStageTwoLatency p, butterflyStageTwoB p b rst s=0 := by
    intro s hs
    have h := twiddleStageTwoData_startup (butterflyTwiddleParams p) b rst
      (fun _ => false) hm (by simpa [butterflyTwiddleParams,butterflyPassAddL] using hl)
      s (by simpa [butterflyStageTwoLatency] using hs)
    simpa [butterflyStageTwoB] using congrArg TV.bits h
  apply bsts_convertOutput_zero
  intro hconv
  have hu : t-p.convLatency < butterflyStageTwoLatency p+butterflyPassAddL p := by
    unfold butterflyStageTwoStaticLatency at hstart
    omega
  have hp := bsts_arith_zero p false (butterflyStageTwoA p a)
    (butterflyStageTwoB p b rst) (butterflyStageTwoLatency p)
    (t-p.convLatency) ha hb hu
  have hn := bsts_arith_zero p true (butterflyStageTwoA p a)
    (butterflyStageTwoB p b rst) (butterflyStageTwoLatency p)
    (t-p.convLatency) ha hb hu
  simp [butterflyStaticShiftBits,butterflyArithmeticConcat,hp,hn]

section Generated
variable (p : ButterflyP) (ha : p.async=false)
  (hc : p.coeffs=[0,1]) (hstep : p.stepPeriod=p.FFTSize-2)
  (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=true)
  (hn : 0<p.nInputs) (hf : 2≤p.FFTSize)
  (hw : 0<p.inputBitWidth) (hbp : 0≤p.binPtIn ∧ p.binPtIn≤p.inputBitWidth)
  (hm : 0<twiddleStageTwoMca (butterflyTwiddleParams p))
  (hl : 2≤p.bramLatency+p.multLatency+butterflyPassAddL p)
  (q : BusConvertQuant) (o : Ovf)
  (hq : butterflyQuantCode p.quantization=.ok q.code)
  (ho : butterflyOverflowCode p.overflow=.ok (butterflyStaticShiftLane p q o).overflowCode)
  (fuel T t : ℕ) (ins : Array (Array (Option TV)))
  (tyA tyB : Ty) (a b : ℕ → ℕ) (rst : ℕ → Bool)
  (H : ButterflyStageTwoInputPrefix p ins T tyA tyB a b rst) (ht : t≤T)
include ha hc hstep hg hh hn hf hw hbp hm hl hq ho H ht

omit hg hh hw hbp H ht in
/-- The generated source resolves to the actual registered stage-two child. -/
theorem butterflyStageTwoStatic_generate :
    butterfly p = .ok (butterflyRaw p q.code
      (butterflyStaticShiftLane p q o).overflowCode (butterflyStageTwoTwSem p)) := by
  exact butterfly_generate_clean p ha (by omega) (by omega)
    (by simp [butterflyStageTwo_type p hc hstep])
    (butterflyStageTwoTwSem p) (butterflyStageTwo_subSem p hc hstep hn hm hl)
    q.code (butterflyStaticShiftLane p q o).overflowCode hq ho

/-- Both physical data halves include the real optional scale, flagged
converter, and final splitter. `downshift` may be either source choice. -/
theorem butterflyStageTwoStatic_sem_data (port : ℕ) (hport : port<2) :
    ((Netlist.sem fuel (butterfly p) ins T)[port]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.nInputs*p.inputBitWidth},
        field [2*p.nInputs*p.inputBitWidth,2*p.nInputs*p.inputBitWidth]
          (butterflyStaticShiftData p q o (butterflyStageTwoA p a)
            (butterflyStageTwoB p b rst) t).bits port⟩ := by
  exact butterflyStaticShift_sem_data_value p ha hg hh hn hw hbp.2
    (by omega) (by simp [butterflyStageTwo_type p hc hstep])
    q o (butterflyStageTwoTwSem p) (butterflyStageTwo_subSem p hc hstep hn hm hl)
    hq ho fuel T t ins tyA {w:=2*p.nInputs*p.inputBitWidth}
    (butterflyStageTwoA p a) (butterflyStageTwoB p b rst)
    (butterflyStageTwo_prefix p ha hc hstep hn hw hbp.2 hf q.code
      (butterflyStaticShiftLane p q o).overflowCode ins T tyA tyB a b rst H)
    ht port hport

/-- Both source data halves are zero through the full static-shift startup. -/
theorem butterflyStageTwoStatic_sem_data_startup (port : ℕ) (hport : port<2)
    (hstart : t<butterflyStageTwoStaticLatency p) :
    ((Netlist.sem fuel (butterfly p) ins T)[port]?.bind (·[t]?)).getD none =
      some (⟨{w:=2*p.nInputs*p.inputBitWidth},0⟩ : TV) := by
  rw [butterflyStageTwoStatic_sem_data p ha hc hstep hg hh hn hf hw hbp hm hl q o
    hq ho fuel T t ins tyA tyB a b rst H ht port hport,
    butterflyStageTwoStaticData_startup p hm hl q o a b rst t hstart]
  simp [field]

/-- The parent compares the converter's real stock flags; these can be
nonzero when downshifting or saturating. -/
theorem butterflyStageTwoStatic_sem_flags :
    ((Netlist.sem fuel (butterfly p) ins T)[2]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nInputs},Casper.concat ((List.range p.nInputs).map fun i =>
        (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs
          (butterflyStaticShiftFlags p q o (butterflyStageTwoA p a)
            (butterflyStageTwoB p b rst) s).bits i ≠ 0 then 1 else 0) t,1))⟩ := by
  exact butterflyStaticShift_sem_flags_value p ha hg hh hn hw hbp.2
    (by omega) (by simp [butterflyStageTwo_type p hc hstep])
    q o (butterflyStageTwoTwSem p) (butterflyStageTwo_subSem p hc hstep hn hm hl)
    hq ho fuel T t ins tyA {w:=2*p.nInputs*p.inputBitWidth}
    (butterflyStageTwoA p a) (butterflyStageTwoB p b rst)
    (butterflyStageTwo_prefix p ha hc hstep hn hw hbp.2 hf q.code
      (butterflyStaticShiftLane p q o).overflowCode ins T tyA tyB a b rst H) ht

omit hw hbp in
/-- The actual parent sync delay includes the child and hardcoded datapath. -/
theorem butterflyStageTwoStatic_sem_sync :
    ((Netlist.sem fuel (butterfly p) ins T)[3]?.bind (·[t]?)).getD none =
      some ⟨{w:=1},delayed (butterflyStageTwoStaticLatency p) 0
        (fun s => if rst s then 1 else 0) t⟩ := by
  have h := butterfly_sem_sync_value p ha hn (by omega)
    (by simp [butterflyStageTwo_type p hc hstep])
    (butterflyStageTwoTwSem p) (butterflyStageTwo_subSem p hc hstep hn hm hl)
    q.code (butterflyStaticShiftLane p q o).overflowCode hq ho fuel T t ins ht
    {w:=1} (butterflyStageTwoSync p rst)
    (butterflyStageTwo_sync_prefix p ins T tyA tyB a b rst H q.code
      (butterflyStaticShiftLane p q o).overflowCode)
  rw [h]
  simp [butterflyStageTwoSync,delayed_delayed,
    butterflyStageTwoStaticLatency_sync p hg hh,Nat.add_comm]

omit hw hbp in
/-- The parent sync port is zero during the full child and parent startup. -/
theorem butterflyStageTwoStatic_sem_sync_startup
    (hstart : t<butterflyStageTwoStaticLatency p) :
    ((Netlist.sem fuel (butterfly p) ins T)[3]?.bind (·[t]?)).getD none =
      some (⟨{w:=1},0⟩ : TV) := by
  rw [butterflyStageTwoStatic_sem_sync p ha hc hstep hg hh hn hf hm hl q o hq ho
    fuel T t ins tyA tyB a b rst H ht]
  simp [delayed,show ¬butterflyStageTwoStaticLatency p≤t by omega]

omit hg hh hw hbp H ht in
/-- The original generated physical output API for every source port. -/
theorem butterflyStageTwoStatic_out (nl : Netlist BF)
    (hgen : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV)
    (fuel port t : ℕ) :
    nl.out inp fuel port t =
      ((Netlist.sem fuel (butterfly p) (butterflyRunOutInputs inp t) t)[port-1]?.bind
        (·[t]?)).getD none := by
  have heq := butterflyStageTwoStatic_generate p ha hc hstep hn hf hm hl q o hq ho
  rw [heq] at hgen
  cases Except.ok.inj hgen
  rw [butterflyRaw_out,heq]
  change _ = (((butterflyRaw p q.code
    (butterflyStaticShiftLane p q o).overflowCode (butterflyStageTwoTwSem p)).run
    (butterflyRunOutInputs inp t) t)[port-1]?.bind (·[t]?)).getD none
  rw [butterflyRaw_run]

omit H ht in
/-- Both physical data ports of the source hardcoded-shift branch. -/
theorem butterflyStageTwoStatic_out_data (nl : Netlist BF)
    (hgen : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV)
    (fuel t port : ℕ) (hport : port<2)
    (Hphys : ButterflyStageTwoPhysicalPrefix p inp t tyA tyB a b rst) :
    nl.out inp fuel (port+1) t =
      some ⟨{w:=2*p.nInputs*p.inputBitWidth},
        field [2*p.nInputs*p.inputBitWidth,2*p.nInputs*p.inputBitWidth]
          (butterflyStaticShiftData p q o (butterflyStageTwoA p a)
            (butterflyStageTwoB p b rst) t).bits port⟩ := by
  rw [butterflyStageTwoStatic_out p ha hc hstep hn hf hm hl q o hq ho
    nl hgen inp fuel (port+1) t]
  simp only [Nat.add_sub_cancel_right]
  exact butterflyStageTwoStatic_sem_data p ha hc hstep hg hh hn hf hw hbp hm hl q o
    hq ho fuel t t (butterflyRunOutInputs inp t) tyA tyB a b rst
    (butterflyStageTwo_physical_prefix p inp t tyA tyB a b rst Hphys) (by omega)
    port hport

omit H ht in
/-- The physical data ports retain the full static-shift zero startup. -/
theorem butterflyStageTwoStatic_out_data_startup (nl : Netlist BF)
    (hgen : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV)
    (fuel t port : ℕ) (hport : port<2)
    (hstart : t<butterflyStageTwoStaticLatency p)
    (Hphys : ButterflyStageTwoPhysicalPrefix p inp t tyA tyB a b rst) :
    nl.out inp fuel (port+1) t =
      some (⟨{w:=2*p.nInputs*p.inputBitWidth},0⟩ : TV) := by
  rw [butterflyStageTwoStatic_out_data p ha hc hstep hg hh hn hf hw hbp hm hl q o
    hq ho tyA tyB a b rst nl hgen inp fuel t port hport Hphys,
    butterflyStageTwoStaticData_startup p hm hl q o a b rst t hstart]
  simp [field]

omit H ht in
/-- Source stock flags after the actual one-cycle comparator. -/
theorem butterflyStageTwoStatic_out_flags (nl : Netlist BF)
    (hgen : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV)
    (fuel t : ℕ)
    (Hphys : ButterflyStageTwoPhysicalPrefix p inp t tyA tyB a b rst) :
    nl.out inp fuel 3 t =
      some ⟨{w:=p.nInputs},Casper.concat ((List.range p.nInputs).map fun i =>
        (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs
          (butterflyStaticShiftFlags p q o (butterflyStageTwoA p a)
            (butterflyStageTwoB p b rst) s).bits i ≠ 0 then 1 else 0) t,1))⟩ := by
  rw [butterflyStageTwoStatic_out p ha hc hstep hn hf hm hl q o hq ho
    nl hgen inp fuel 3 t]
  exact butterflyStageTwoStatic_sem_flags p ha hc hstep hg hh hn hf hw hbp hm hl q o
    hq ho fuel t t (butterflyRunOutInputs inp t) tyA tyB a b rst
    (butterflyStageTwo_physical_prefix p inp t tyA tyB a b rst Hphys) (by omega)

omit hw hbp H ht in
/-- Physical reset sync after child, adder, and converter latency. -/
theorem butterflyStageTwoStatic_out_sync (nl : Netlist BF)
    (hgen : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV)
    (fuel t : ℕ)
    (Hphys : ButterflyStageTwoPhysicalPrefix p inp t tyA tyB a b rst) :
    nl.out inp fuel 4 t =
      some ⟨{w:=1},delayed (butterflyStageTwoStaticLatency p) 0
        (fun s => if rst s then 1 else 0) t⟩ := by
  rw [butterflyStageTwoStatic_out p ha hc hstep hn hf hm hl q o hq ho
    nl hgen inp fuel 4 t]
  exact butterflyStageTwoStatic_sem_sync p ha hc hstep hg hh hn hf hm hl q o hq ho
    fuel t t (butterflyRunOutInputs inp t) tyA tyB a b rst
    (butterflyStageTwo_physical_prefix p inp t tyA tyB a b rst Hphys) (by omega)

omit hw hbp H ht in
/-- Physical sync is zero until the complete static path fills. -/
theorem butterflyStageTwoStatic_out_sync_startup (nl : Netlist BF)
    (hgen : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV)
    (fuel t : ℕ) (hstart : t<butterflyStageTwoStaticLatency p)
    (Hphys : ButterflyStageTwoPhysicalPrefix p inp t tyA tyB a b rst) :
    nl.out inp fuel 4 t = some (⟨{w:=1},0⟩ : TV) := by
  rw [butterflyStageTwoStatic_out_sync p ha hc hstep hg hh hn hf hm hl q o hq ho
    tyA tyB a b rst nl hgen inp fuel t Hphys]
  simp [delayed,show ¬butterflyStageTwoStaticLatency p≤t by omega]

end Generated
end Casper.Blocks
