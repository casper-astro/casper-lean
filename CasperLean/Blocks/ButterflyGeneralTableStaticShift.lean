/- Source table-twiddle butterfly: actual StaticShift data and stock flags. -/
import CasperLean.Blocks.ButterflyGeneralTableProofs
import CasperLean.Blocks.ButterflyStaticShiftOutputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Both physical data halves of the original StaticShift branch, with the actual
table ROM coefficient stream and child conversion retained. -/
theorem butterflyGeneralTableStaticShift_sem_data (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=true) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array TGStream) (a b : ℕ → TV) (rst : ℕ → Bool)
    (H : ButterflyGeneralTablePrefix p ins T a b rst)  (ht : t ≤ T)
    (port : ℕ) (hport : port<2) :
    ((Netlist.sem fuel (butterfly p) ins T)[port]?.bind (·[t]?)).getD none=
      some ⟨{w:=2*p.nInputs*p.inputBitWidth},field [2*p.nInputs*p.inputBitWidth,2*p.nInputs*p.inputBitWidth]
        (butterflyStaticShiftData p q o (butterflyGeneralTableA p a)
        (butterflyGeneralTableB p stage q o b rst) t).bits port⟩ := by
  obtain ⟨plan,hp,storage⟩ := butterflyGeneralTable_plan p stage d
  have hf : 0<p.FFTSize := by
    have h1:=d.table.stage_lower
    have h2:=d.table.stage_upper
    change stage ≤ p.FFTSize at h2
    omega
  exact butterflyStaticShift_sem_data_value p d.synchronous hg hh d.table.inputs_pos d.table.input_width_pos d.table.input_bp hf
    (by simp [butterflyGeneralTable_type p stage d]) q o
    (butterflyGeneralTableTwSem p stage plan q o)
    (butterflyGeneralTable_subSem p stage d plan hp q o hq ho)
    (by rw [hq]; exact butterflyGeneralTable_quant q)
    (by rw [ho]; exact butterflyGeneralTable_overflow p q o)
    fuel T t ins {w:=2*p.nInputs*p.inputBitWidth} {w:=2*p.nInputs*(p.inputBitWidth+1)} 
    (butterflyGeneralTableA p a) (butterflyGeneralTableB p stage q o b rst)
    (butterflyGeneralTable_prefix p stage d plan hp storage q o _ ins T a b rst H) ht port hport

/-- The physical flag bus uses the original stock converter predicate and its
one-cycle comparison register; no ideal-overflow or zero-flag claim is assumed. -/
theorem butterflyGeneralTableStaticShift_sem_flags (p : ButterflyP) (stage : ℕ) (d : ButterflyGeneralTableDomain p stage)
    (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=true) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array TGStream) (a b : ℕ → TV) (rst : ℕ → Bool)
    (H : ButterflyGeneralTablePrefix p ins T a b rst)  (ht : t ≤ T) :
    ((Netlist.sem fuel (butterfly p) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.nInputs},Casper.concat ((List.range p.nInputs).map fun i =>
        (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs
          (butterflyStaticShiftFlags p q o (butterflyGeneralTableA p a)
        (butterflyGeneralTableB p stage q o b rst) s).bits i ≠ 0 then 1 else 0) t,1))⟩ := by
  obtain ⟨plan,hp,storage⟩ := butterflyGeneralTable_plan p stage d
  have hf : 0<p.FFTSize := by
    have h1:=d.table.stage_lower
    have h2:=d.table.stage_upper
    change stage ≤ p.FFTSize at h2
    omega
  exact butterflyStaticShift_sem_flags_value p d.synchronous hg hh d.table.inputs_pos d.table.input_width_pos d.table.input_bp hf
    (by simp [butterflyGeneralTable_type p stage d]) q o
    (butterflyGeneralTableTwSem p stage plan q o)
    (butterflyGeneralTable_subSem p stage d plan hp q o hq ho)
    (by rw [hq]; exact butterflyGeneralTable_quant q)
    (by rw [ho]; exact butterflyGeneralTable_overflow p q o)
    fuel T t ins {w:=2*p.nInputs*p.inputBitWidth} {w:=2*p.nInputs*(p.inputBitWidth+1)} 
    (butterflyGeneralTableA p a) (butterflyGeneralTableB p stage q o b rst)
    (butterflyGeneralTable_prefix p stage d plan hp storage q o _ ins T a b rst H) ht

end Casper.Blocks
