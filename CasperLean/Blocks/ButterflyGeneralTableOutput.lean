/- Physical data and stock-flag ports of every synchronous table-twiddle butterfly mode. -/
import CasperLean.Blocks.ButterflyGeneralTableGrowth
import CasperLean.Blocks.ButterflyGeneralTableStaticShift
import CasperLean.Blocks.ButterflyGeneralTableDynamic

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Physical data ports of the original Growth path. -/
theorem butterflyGeneralTableGrowth_out_data (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (hg : p.bitgrowth=true) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (nl : Netlist BF) (hgen : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (a b : ℕ → TV) (rst : ℕ → Bool) (H : ButterflyGeneralTablePhysicalPrefix p inp t a b rst)
    (port : ℕ) (hport : port<2) :
    nl.out inp fuel (port+1) t=some ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},field [2*p.nInputs*(p.inputBitWidth+1),2*p.nInputs*(p.inputBitWidth+1)]
      (butterflyGrowthData p q o (butterflyGeneralTableA p a)
          (butterflyGeneralTableB p stage q o b rst) t).bits port⟩ := by
  rw [butterflyGeneralTable_out p stage d q o hq ho nl hgen inp fuel (port+1) t]
  simp only [Nat.add_sub_cancel_right]
  exact butterflyGeneralTableGrowth_sem_data p stage d hg q o hq ho fuel t t
    (butterflyRunOutInputs inp t) a b rst (butterflyGeneralTable_physical_prefix p stage d inp t a b rst H)
    (Nat.le_refl t) port hport

/-- Physical flags port of the original Growth path. -/
theorem butterflyGeneralTableGrowth_out_flags (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (hg : p.bitgrowth=true) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (nl : Netlist BF) (hgen : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (a b : ℕ → TV) (rst : ℕ → Bool) (H : ButterflyGeneralTablePhysicalPrefix p inp t a b rst) :
    nl.out inp fuel 3 t=some ⟨{w:=p.nInputs},Casper.concat ((List.range p.nInputs).map fun i =>
      (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs
        (butterflyGrowthFlags p q o (butterflyGeneralTableA p a)
          (butterflyGeneralTableB p stage q o b rst) s).bits i ≠ 0 then 1 else 0) t,1))⟩ := by
  rw [butterflyGeneralTable_out p stage d q o hq ho nl hgen inp fuel 3 t]
  exact butterflyGeneralTableGrowth_sem_flags p stage d hg q o hq ho fuel t t
    (butterflyRunOutInputs inp t) a b rst (butterflyGeneralTable_physical_prefix p stage d inp t a b rst H)
    (Nat.le_refl t)

/-- Physical data ports of the original StaticShift path. -/
theorem butterflyGeneralTableStaticShift_out_data (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=true) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (nl : Netlist BF) (hgen : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (a b : ℕ → TV) (rst : ℕ → Bool) (H : ButterflyGeneralTablePhysicalPrefix p inp t a b rst)
    (port : ℕ) (hport : port<2) :
    nl.out inp fuel (port+1) t=some ⟨{w:=2*p.nInputs*p.inputBitWidth},field [2*p.nInputs*p.inputBitWidth,2*p.nInputs*p.inputBitWidth]
      (butterflyStaticShiftData p q o (butterflyGeneralTableA p a)
          (butterflyGeneralTableB p stage q o b rst) t).bits port⟩ := by
  rw [butterflyGeneralTable_out p stage d q o hq ho nl hgen inp fuel (port+1) t]
  simp only [Nat.add_sub_cancel_right]
  exact butterflyGeneralTableStaticShift_sem_data p stage d hg hh q o hq ho fuel t t
    (butterflyRunOutInputs inp t) a b rst (butterflyGeneralTable_physical_prefix p stage d inp t a b rst H)
    (Nat.le_refl t) port hport

/-- Physical flags port of the original StaticShift path. -/
theorem butterflyGeneralTableStaticShift_out_flags (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=true) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (nl : Netlist BF) (hgen : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (a b : ℕ → TV) (rst : ℕ → Bool) (H : ButterflyGeneralTablePhysicalPrefix p inp t a b rst) :
    nl.out inp fuel 3 t=some ⟨{w:=p.nInputs},Casper.concat ((List.range p.nInputs).map fun i =>
      (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs
        (butterflyStaticShiftFlags p q o (butterflyGeneralTableA p a)
          (butterflyGeneralTableB p stage q o b rst) s).bits i ≠ 0 then 1 else 0) t,1))⟩ := by
  rw [butterflyGeneralTable_out p stage d q o hq ho nl hgen inp fuel 3 t]
  exact butterflyGeneralTableStaticShift_sem_flags p stage d hg hh q o hq ho fuel t t
    (butterflyRunOutInputs inp t) a b rst (butterflyGeneralTable_physical_prefix p stage d inp t a b rst H)
    (Nat.le_refl t)

/-- Physical data ports of the original Dynamic path. -/
theorem butterflyGeneralTableDynamic_out_data (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=false) (hv : (butterflyDynamicReplicate p).TreeValid) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (nl : Netlist BF) (hgen : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (a b : ℕ → TV) (rst : ℕ → Bool) (H : ButterflyGeneralTablePhysicalPrefix p inp t a b rst)
    (tyShift : Ty) (shift : ℕ → ℕ) (hshiftW : tyShift.w=1)
    (hshift : ∀ s ≤ t, inp 4 s=some ⟨tyShift,shift s⟩)
    (port : ℕ) (hport : port<2) :
    nl.out inp fuel (port+1) t=some ⟨{w:=2*p.nInputs*p.inputBitWidth},field [2*p.nInputs*p.inputBitWidth,2*p.nInputs*p.inputBitWidth]
      (butterflyDynamicData p q o shift (butterflyGeneralTableA p a)
          (butterflyGeneralTableB p stage q o b rst) t).bits port⟩ := by
  rw [butterflyGeneralTable_out p stage d q o hq ho nl hgen inp fuel (port+1) t]
  simp only [Nat.add_sub_cancel_right]
  have hshift' : ∀ s ≤ t, ((butterflyRunOutInputs inp t)[3]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩ := by
    intro s hs
    simpa [butterflyRunOutInputs,show s<t+1 by omega] using hshift s hs
  exact butterflyGeneralTableDynamic_sem_data p stage d hg hh hv q o hq ho fuel t t
    (butterflyRunOutInputs inp t) a b rst (butterflyGeneralTable_physical_prefix p stage d inp t a b rst H)
    tyShift shift hshiftW hshift' (Nat.le_refl t) port hport

/-- Physical flags port of the original Dynamic path. -/
theorem butterflyGeneralTableDynamic_out_flags (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=false) (hv : (butterflyDynamicReplicate p).TreeValid) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (nl : Netlist BF) (hgen : butterfly p=.ok nl) (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (a b : ℕ → TV) (rst : ℕ → Bool) (H : ButterflyGeneralTablePhysicalPrefix p inp t a b rst)
    (tyShift : Ty) (shift : ℕ → ℕ) (hshiftW : tyShift.w=1)
    (hshift : ∀ s ≤ t, inp 4 s=some ⟨tyShift,shift s⟩) :
    nl.out inp fuel 3 t=some ⟨{w:=p.nInputs},Casper.concat ((List.range p.nInputs).map fun i =>
      (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs
        (butterflyDynamicFlags p q o shift (butterflyGeneralTableA p a)
          (butterflyGeneralTableB p stage q o b rst) s).bits i ≠ 0 then 1 else 0) t,1))⟩ := by
  rw [butterflyGeneralTable_out p stage d q o hq ho nl hgen inp fuel 3 t]
  have hshift' : ∀ s ≤ t, ((butterflyRunOutInputs inp t)[3]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩ := by
    intro s hs
    simpa [butterflyRunOutInputs,show s<t+1 by omega] using hshift s hs
  exact butterflyGeneralTableDynamic_sem_flags p stage d hg hh hv q o hq ho fuel t t
    (butterflyRunOutInputs inp t) a b rst (butterflyGeneralTable_physical_prefix p stage d inp t a b rst H)
    tyShift shift hshiftW hshift' (Nat.le_refl t)

end Casper.Blocks
