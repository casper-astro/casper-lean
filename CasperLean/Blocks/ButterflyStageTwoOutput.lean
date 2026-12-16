/- The generated bitgrowth butterfly with the actual stage-two twiddle child. -/
import CasperLean.Blocks.ButterflyStageTwoInputs
import CasperLean.Blocks.ButterflyControlValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def butterflyStageTwoGrowthLatency (p : ButterflyP) : ℕ :=
  butterflyStageTwoLatency p + butterflyPassAddL p + p.convLatency

theorem butterflyStageTwoGrowthLatency_sync (p : ButterflyP)
    (hg : p.bitgrowth=true) :
    butterflyStageTwoLatency p+butterflySyncLatency p =
      butterflyStageTwoGrowthLatency p := by
  simp [butterflyStageTwoGrowthLatency,butterflyStageTwoLatency,
    twiddleStageTwoLatency,twiddleStageTwoMca,butterflyTwiddleParams,
    butterflySyncLatency,butterflyPassAddL,hg]
  omega

theorem butterflyStageTwoGrowthFlags_zero (p : ButterflyP)
    (hc : p.coeffs=[0,1]) (hstep : p.stepPeriod=p.FFTSize-2)
    (q : BusConvertQuant) (o : Ovf) (x y : ℕ → ℕ) (t : ℕ) :
    butterflyGrowthFlags p q o x y t = ⟨{w:=4*p.nInputs},0⟩ := by
  have ht := butterflyStageTwo_type p hc hstep
  have hbw : butterflyArithmeticBWidth p=p.inputBitWidth := by
    simp [butterflyArithmeticBWidth,ht]
  simpa [butterflyGrowthFlags,butterflyGrowthLanes,hbw] using
    butterflyPassConvertFlags_zero p q o (butterflyArithmeticConcat p x y) t

private theorem bst_round_zero (q : Quant) (c : ℕ) : Fixed.round q 0 c = 0 := by
  cases q <;> simp [Fixed.round]
private theorem bst_requant_zero (q : Quant) (bi bo : ℤ) : requant q 0 bi bo = 0 := by
  simp [requant,bst_round_zero]
private theorem bst_fit_zero (o : Ovf) (sg : Bool) (w : ℕ) : fit o sg w 0 = 0 := by
  have hp : (1:ℤ) ≤ 2^(w-1) := by
    have h : (0:ℤ) < 2^(w-1) := pow_pos (by omega) _
    omega
  cases o <;> cases sg <;> simp [fit,lo,hi,hp]
private theorem bst_laneWord_zero (lanes : List BusAddsubLane) (i : ℕ)
     :
    busAddsubLaneWord lanes i 0 0 = 0 := by
  simp [busAddsubLaneWord,busAddsubFieldA,busAddsubFieldB,
    addSubValue,addSubExact,field,TV.val,ofBits,bst_requant_zero,
    bst_fit_zero,toBits]
private theorem bst_concat_zero (vs : List TV) (h : ∀ v ∈ vs, v.bits=0) :
    Casper.concat (vs.map fun v => (v.bits,v.ty.w))=0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv : v.bits=0 := h v (by simp)
    have ht : ∀ u∈vs, u.bits=0 := by intro u hu; exact h u (by simp [hu])
    simp [Casper.concat,hv,ih ht]
private theorem bst_addOutput_zero (lanes : List BusAddsubLane) (L : ℕ) (x y : ℕ → ℕ)
    (t : ℕ) (hx : L≤t → x (t-L)=0) (hy : L≤t → y (t-L)=0) :
    (busAddsubOutput lanes L x y t).bits=0 := by
  by_cases h : L≤t
  · change Casper.concat (((List.range lanes.length).map
      (fun i => busAddsubLaneValue lanes L x y t i)).map
      fun v => (v.bits,v.ty.w))=0
    apply bst_concat_zero
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    simp [busAddsubLaneValue,delayed_of_le 0 _ h,
      hx h,hy h,bst_laneWord_zero]
  · rw [busAddsubOutput_startup lanes L x y t (by omega)]
private theorem bst_arith_zero (p : ButterflyP) (sub : Bool) (x y : ℕ → ℕ)
    (D t : ℕ) (hx : ∀ s<D, x s=0) (hy : ∀ s<D, y s=0)
    (ht : t<D+butterflyPassAddL p) :
    (butterflyArithmeticValue p sub x y t).bits=0 := by
  exact bst_addOutput_zero (butterflyArithmeticLanes p sub) (butterflyPassAddL p)
    x y t (by intro h; exact hx _ (by omega)) (by intro h; exact hy _ (by omega))
private theorem bst_convertWord_zero (lanes : List BusConvertLane) (i : ℕ) :
    busConvertLaneWord lanes i 0=0 := by
  simp [busConvertLaneWord,field,ofBits,bst_requant_zero,bst_fit_zero,toBits]
private theorem bst_convertOutput_zero (lanes : List BusConvertLane) (L : ℕ)
    (x : ℕ → ℕ) (t : ℕ) (hx : L≤t → x (t-L)=0) :
    (busConvertOutput lanes L x t).bits=0 := by
  by_cases h : L≤t
  · change Casper.concat (((List.range lanes.length).map
      (fun i => busConvertLaneValue lanes L x t i)).map
      fun v => (v.bits,v.ty.w))=0
    apply bst_concat_zero
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    simp [busConvertLaneValue,delayed_of_le 0 _ h,hx h,bst_convertWord_zero]
  · rw [busConvertOutput_startup lanes L x t (by omega)]

/-- Every physical data bit is zero during the complete stage-two, adder,
and growth-converter startup interval. -/
theorem butterflyStageTwoGrowthData_startup (p : ButterflyP)
    (hm : 0<twiddleStageTwoMca (butterflyTwiddleParams p))
    (hl : 2≤p.bramLatency+p.multLatency+butterflyPassAddL p)
    (q : BusConvertQuant) (o : Ovf) (a b : ℕ → ℕ)
    (rst : ℕ → Bool) (t : ℕ)
    (hstart : t<butterflyStageTwoGrowthLatency p) :
    (butterflyGrowthData p q o (butterflyStageTwoA p a)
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
  apply bst_convertOutput_zero
  intro hconv
  have hu : t-p.convLatency < butterflyStageTwoLatency p+butterflyPassAddL p := by
    unfold butterflyStageTwoGrowthLatency at hstart
    omega
  have hp := bst_arith_zero p false (butterflyStageTwoA p a)
    (butterflyStageTwoB p b rst) (butterflyStageTwoLatency p)
    (t-p.convLatency) ha hb hu
  have hn := bst_arith_zero p true (butterflyStageTwoA p a)
    (butterflyStageTwoB p b rst) (butterflyStageTwoLatency p)
    (t-p.convLatency) ha hb hu
  simp [butterflyArithmeticConcat,hp,hn]

/-- Physical synchronous inputs, including the exact counter-reset encoding. -/
structure ButterflyStageTwoPhysicalPrefix (p : ButterflyP)
    (inp : ℕ → ℕ → Option TV) (T : ℕ)
    (tyA tyB : Ty) (a b : ℕ → ℕ) (rst : ℕ → Bool) : Prop where
  aWidth : tyA.w=2*p.nInputs*p.inputBitWidth
  bWidth : tyB.w=2*p.nInputs*p.inputBitWidth
  aPresent : ∀ s≤T, inp 1 s=some ⟨tyA,a s⟩
  bPresent : ∀ s≤T, inp 2 s=some ⟨tyB,b s⟩
  resetPresent : ∀ s≤T, inp 3 s=some (twiddleStageTwoControl (rst s))

theorem butterflyStageTwo_physical_prefix (p : ButterflyP)
    (inp : ℕ → ℕ → Option TV) (T : ℕ)
    (tyA tyB : Ty) (a b : ℕ → ℕ) (rst : ℕ → Bool)
    (H : ButterflyStageTwoPhysicalPrefix p inp T tyA tyB a b rst) :
    ButterflyStageTwoInputPrefix p (butterflyRunOutInputs inp T) T
      tyA tyB a b rst := by
  have hs : ∀ k<4, ∀ s≤T,
      ((butterflyRunOutInputs inp T)[k]?.bind (·[s]?)).getD none=inp (k+1) s := by
    intro k hk s hst
    simp [butterflyRunOutInputs,hk,show s<T+1 by omega]
  refine ⟨H.aWidth,H.bWidth,?_,?_,?_⟩
  · intro s hst
    rw [hs 0 (by omega) s hst]
    exact H.aPresent s hst
  · intro s hst
    rw [hs 1 (by omega) s hst]
    exact H.bPresent s hst
  · intro s hst
    rw [hs 2 (by omega) s hst]
    exact H.resetPresent s hst

section Generated

variable (p : ButterflyP) (ha : p.async=false)
  (hc : p.coeffs=[0,1]) (hstep : p.stepPeriod=p.FFTSize-2)
  (hg : p.bitgrowth=true) (hn : 0<p.nInputs) (hf : 2≤p.FFTSize)
  (hw : 0<p.inputBitWidth) (hbp : 0≤p.binPtIn ∧ p.binPtIn≤p.inputBitWidth)
  (hm : 0<twiddleStageTwoMca (butterflyTwiddleParams p))
  (hl : 2≤p.bramLatency+p.multLatency+butterflyPassAddL p)
  (q : BusConvertQuant) (o : Ovf)
  (hq : butterflyQuantCode p.quantization=.ok q.code)
  (ho : butterflyOverflowCode p.overflow=.ok (butterflyGrowthLane p q o).overflowCode)
  (fuel T t : ℕ) (ins : Array (Array (Option TV)))
  (tyA tyB : Ty) (a b : ℕ → ℕ) (rst : ℕ → Bool)
  (H : ButterflyStageTwoInputPrefix p ins T tyA tyB a b rst) (ht : t≤T)

include ha hc hstep hg hn hf hw hbp hm hl hq ho H ht

omit hg hw hbp H ht in
/-- Actual generated source graph and exact stage-two child dispatch. -/
theorem butterflyStageTwo_generate :
    butterfly p = .ok (butterflyRaw p q.code (butterflyGrowthLane p q o).overflowCode
      (butterflyStageTwoTwSem p)) := by
  exact butterfly_generate_clean p ha (by omega) (by omega)
    (by simp [butterflyStageTwo_type p hc hstep])
    (butterflyStageTwoTwSem p) (butterflyStageTwo_subSem p hc hstep hn hm hl)
    q.code (butterflyGrowthLane p q o).overflowCode hq ho

theorem butterflyStageTwoGrowth_sem_data (port : ℕ) (hport : port<2) :
    ((Netlist.sem fuel (butterfly p) ins T)[port]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},
        field [2*p.nInputs*(p.inputBitWidth+1),2*p.nInputs*(p.inputBitWidth+1)]
          (butterflyGrowthData p q o (butterflyStageTwoA p a)
            (butterflyStageTwoB p b rst) t).bits port⟩ := by
  exact butterflyGrowth_sem_data_value p ha hg hn hw hbp.2 (by omega)
    (by simp [butterflyStageTwo_type p hc hstep]) q o
    (butterflyStageTwoTwSem p) (butterflyStageTwo_subSem p hc hstep hn hm hl)
    hq ho fuel T t ins tyA {w:=2*p.nInputs*p.inputBitWidth}
    (butterflyStageTwoA p a) (butterflyStageTwoB p b rst)
    (butterflyStageTwo_prefix p ha hc hstep hn hw hbp.2 hf q.code
      (butterflyGrowthLane p q o).overflowCode ins T tyA tyB a b rst H)
    ht port hport

/-- The data ports retain the complete child, adder, and converter zero startup. -/
theorem butterflyStageTwoGrowth_sem_data_startup (port : ℕ) (hport : port<2)
    (hstart : t<butterflyStageTwoGrowthLatency p) :
    ((Netlist.sem fuel (butterfly p) ins T)[port]?.bind (·[t]?)).getD none =
      some (⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},0⟩ : TV) := by
  rw [butterflyStageTwoGrowth_sem_data p ha hc hstep hg hn hf hw hbp hm hl q o
    hq ho fuel T t ins tyA tyB a b rst H ht port hport,
    butterflyStageTwoGrowthData_startup p hm hl q o a b rst t hstart]
  simp [field]

/-- Matching input/output growth formats make every source stock flag zero,
including comparator startup. -/
theorem butterflyStageTwoGrowth_sem_flags_zero :
    ((Netlist.sem fuel (butterfly p) ins T)[2]?.bind (·[t]?)).getD none =
      some (⟨{w:=p.nInputs},0⟩ : TV) := by
  apply butterfly_sem_flags_zero p ha hn (by omega)
    (by simp [butterflyStageTwo_type p hc hstep])
    (butterflyStageTwoTwSem p) (butterflyStageTwo_subSem p hc hstep hn hm hl)
    q.code (butterflyGrowthLane p q o).overflowCode hq ho fuel T t ins ht
  intro s hs
  have Htw := butterflyStageTwo_prefix p ha hc hstep hn hw hbp.2 hf
    q.code (butterflyGrowthLane p q o).overflowCode ins T tyA tyB a b rst H
  have h := (butterflyGrowthConvert_values p hg hn hw hbp.2 q o
    (butterflyStageTwoTwSem p) ins T s tyA {w:=2*p.nInputs*p.inputBitWidth}
    (butterflyStageTwoA p a) (butterflyStageTwoB p b rst) Htw hs).2
  rw [h,butterflyStageTwoGrowthFlags_zero p hc hstep]

omit hw hbp in
/-- The parent sync register follows the actual stage-two child sync delay. -/
theorem butterflyStageTwoGrowth_sem_sync :
    ((Netlist.sem fuel (butterfly p) ins T)[3]?.bind (·[t]?)).getD none =
      some ⟨{w:=1},delayed (butterflyStageTwoGrowthLatency p) 0
        (fun s => if rst s then 1 else 0) t⟩ := by
  have h := butterfly_sem_sync_value p ha hn (by omega)
    (by simp [butterflyStageTwo_type p hc hstep])
    (butterflyStageTwoTwSem p) (butterflyStageTwo_subSem p hc hstep hn hm hl)
    q.code (butterflyGrowthLane p q o).overflowCode hq ho fuel T t ins ht
    {w:=1} (butterflyStageTwoSync p rst)
    (butterflyStageTwo_sync_prefix p ins T tyA tyB a b rst H q.code
      (butterflyGrowthLane p q o).overflowCode)
  rw [h]
  simp [butterflyStageTwoSync,delayed_delayed,
    butterflyStageTwoGrowthLatency_sync p hg,Nat.add_comm]

omit hw hbp in
/-- Reset-aligned sync is zero during the complete child and parent startup. -/
theorem butterflyStageTwoGrowth_sem_sync_startup
    (hstart : t<butterflyStageTwoGrowthLatency p) :
    ((Netlist.sem fuel (butterfly p) ins T)[3]?.bind (·[t]?)).getD none =
      some (⟨{w:=1},0⟩ : TV) := by
  rw [butterflyStageTwoGrowth_sem_sync p ha hc hstep hg hn hf hm hl q o hq ho
    fuel T t ins tyA tyB a b rst H ht]
  simp [delayed,show ¬butterflyStageTwoGrowthLatency p≤t by omega]

omit hg hw hbp H ht in
/-- The actual generated physical `out` API, for any source port number. -/
theorem butterflyStageTwo_out (nl : Netlist BF) (hgen : butterfly p=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel port t : ℕ) :
    nl.out inp fuel port t =
      ((Netlist.sem fuel (butterfly p) (butterflyRunOutInputs inp t) t)[port-1]?.bind
        (·[t]?)).getD none := by
  have heq := butterflyStageTwo_generate p ha hc hstep hn hf hm hl q o hq ho
  rw [heq] at hgen
  cases Except.ok.inj hgen
  rw [butterflyRaw_out,heq]
  change _ = (((butterflyRaw p q.code (butterflyGrowthLane p q o).overflowCode
    (butterflyStageTwoTwSem p)).run (butterflyRunOutInputs inp t) t)[port-1]?.bind
      (·[t]?)).getD none
  rw [butterflyRaw_run]

omit H ht in
/-- Physical data ports of the generated stage-two growth butterfly. -/
theorem butterflyStageTwoGrowth_out_data (nl : Netlist BF)
    (hgen : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV)
    (fuel t port : ℕ) (hport : port<2)
    (Hphys : ButterflyStageTwoPhysicalPrefix p inp t tyA tyB a b rst) :
    nl.out inp fuel (port+1) t =
      some ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},
        field [2*p.nInputs*(p.inputBitWidth+1),2*p.nInputs*(p.inputBitWidth+1)]
          (butterflyGrowthData p q o (butterflyStageTwoA p a)
            (butterflyStageTwoB p b rst) t).bits port⟩ := by
  rw [butterflyStageTwo_out p ha hc hstep hn hf hm hl q o hq ho
    nl hgen inp fuel (port+1) t]
  simp only [Nat.add_sub_cancel_right]
  exact butterflyStageTwoGrowth_sem_data p ha hc hstep hg hn hf hw hbp hm hl q o
    hq ho fuel t t (butterflyRunOutInputs inp t) tyA tyB a b rst
    (butterflyStageTwo_physical_prefix p inp t tyA tyB a b rst Hphys) (by omega)
    port hport

omit H ht in
/-- Physical data ports are zero during the complete source startup. -/
theorem butterflyStageTwoGrowth_out_data_startup (nl : Netlist BF)
    (hgen : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV)
    (fuel t port : ℕ) (hport : port<2)
    (hstart : t<butterflyStageTwoGrowthLatency p)
    (Hphys : ButterflyStageTwoPhysicalPrefix p inp t tyA tyB a b rst) :
    nl.out inp fuel (port+1) t =
      some (⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},0⟩ : TV) := by
  rw [butterflyStageTwoGrowth_out_data p ha hc hstep hg hn hf hw hbp hm hl q o
    hq ho tyA tyB a b rst nl hgen inp fuel t port hport Hphys,
    butterflyStageTwoGrowthData_startup p hm hl q o a b rst t hstart]
  simp [field]

omit H ht in
/-- The source stock flags stay zero on the physical output port. -/
theorem butterflyStageTwoGrowth_out_flags_zero (nl : Netlist BF)
    (hgen : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV)
    (fuel t : ℕ)
    (Hphys : ButterflyStageTwoPhysicalPrefix p inp t tyA tyB a b rst) :
    nl.out inp fuel 3 t = some (⟨{w:=p.nInputs},0⟩ : TV) := by
  rw [butterflyStageTwo_out p ha hc hstep hn hf hm hl q o hq ho
    nl hgen inp fuel 3 t]
  exact butterflyStageTwoGrowth_sem_flags_zero p ha hc hstep hg hn hf hw hbp hm hl q o
    hq ho fuel t t (butterflyRunOutInputs inp t) tyA tyB a b rst
    (butterflyStageTwo_physical_prefix p inp t tyA tyB a b rst Hphys) (by omega)

omit hw hbp H ht in
/-- Physical sync follows the reset control after the full source latency. -/
theorem butterflyStageTwoGrowth_out_sync (nl : Netlist BF)
    (hgen : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV)
    (fuel t : ℕ)
    (Hphys : ButterflyStageTwoPhysicalPrefix p inp t tyA tyB a b rst) :
    nl.out inp fuel 4 t =
      some ⟨{w:=1},delayed (butterflyStageTwoGrowthLatency p) 0
        (fun s => if rst s then 1 else 0) t⟩ := by
  rw [butterflyStageTwo_out p ha hc hstep hn hf hm hl q o hq ho
    nl hgen inp fuel 4 t]
  exact butterflyStageTwoGrowth_sem_sync p ha hc hstep hg hn hf hm hl q o
    hq ho fuel t t (butterflyRunOutInputs inp t) tyA tyB a b rst
    (butterflyStageTwo_physical_prefix p inp t tyA tyB a b rst Hphys) (by omega)

omit hw hbp H ht in
/-- The physical sync port is zero until the full source latency elapses. -/
theorem butterflyStageTwoGrowth_out_sync_startup (nl : Netlist BF)
    (hgen : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV)
    (fuel t : ℕ) (hstart : t<butterflyStageTwoGrowthLatency p)
    (Hphys : ButterflyStageTwoPhysicalPrefix p inp t tyA tyB a b rst) :
    nl.out inp fuel 4 t = some (⟨{w:=1},0⟩ : TV) := by
  rw [butterflyStageTwoGrowth_out_sync p ha hc hstep hg hn hf hm hl q o hq ho
    tyA tyB a b rst nl hgen inp fuel t Hphys]
  simp [delayed,show ¬butterflyStageTwoGrowthLatency p≤t by omega]

end Generated
end Casper.Blocks
