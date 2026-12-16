/- All-cycle source-stage identification from concrete resolved-zero callbacks.
The source architecture, packing, UserData binding and scalar RAM fold are
proved; Float-to-uint64 zero and final zero interpretation remain explicit. -/
import CasperLean.Blocks.BusSinglePortRamResolvedZero

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem source_bits_pos (p : FftStageNP) (e : FftStageNBramSourceExecution p) :
    0<busSpramZeroBits (fftStageNBramParams p) := by
  simp only [busSpramZeroBits,fftStageNBramParams,List.map_replicate,List.sum_replicate]
  exact Nat.mul_pos (Nat.mul_pos (by omega) e.inputsPositive) e.widthPositive

/-- A complete source execution whose resolved physical image is zero draws
exactly the original zero-initialized child, including the actual chosen layout. -/
theorem fsbSourceGeneratedChild_resolved_zero (p : FftStageNP)
    (e : FftStageNBramSourceExecution p) (hd : 0<fftStageNDistance p) (hf : 0<p.maxFanout)
    (hz : ∀ r i, (busSpramSourceFinalOutput e.final).words r i=0) :
    fsbSourceGeneratedChild p e=busSinglePortRamZero (fftStageNBramParams p) := by
  have hb := source_bits_pos p e
  have spec := busSpramSourceFinalOutput_spec (fftStageNDepth p) _ "Speed"
    e.translate hb e.capacity e.shape e.final e.success
  have legal := fsbZeroValid p e.inputsPositive e.widthPositive hd hf
    (by simpa [fsbZeroBits] using e.capacity)
  rw [fsbSourceGeneratedChild_eq,busSpramSourceSuffix_resolved_zero _ e.final.word rfl _
    spec.2.2.1 e.rows spec.2.2.2.1 hz]
  exact (busSinglePortRamZero_generate _ legal e.final.word
    (busSpramSourceLayout_selected (fftStageNDepth p) _ "Speed" e.translate hb e.capacity
      e.shape e.final e.success)).symm

/-- The source-bound enclosing stage context is the original stage context at
every cycle, not only after RAM washout. Actual child semantics are equal. -/
theorem fftStageNSyncBramSourceGenerated_resolved_zero (p : FftStageNP)
    (e : FftStageNBramSourceExecution p) (hd : 0<fftStageNDistance p) (hf : 0<p.maxFanout)
    (hz : ∀ r i, (busSpramSourceFinalOutput e.final).words r i=0) :
    fftStageNSyncBramSourceGenerated p e=fftStageNSyncBramResolved p := by
  simp only [fftStageNSyncBramSourceGenerated,fftStageNSyncBramResolved,
    fsbSourceGeneratedChild_resolved_zero p e hd hf hz]

/-- Resolved uint64 zero columns imply the accepted physical source payload is
zero. All packing/layout success is derived from successful mask resolution;
no complete-execution or matrix-shape hypothesis is required. -/
theorem fsbPackedSourceExecutionOfCallbacks_zero (p : FftStageNP)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (hcap : busSpramZeroBits (fftStageNBramParams p) ≤ 7344)
    (toUnsigned : Unit → Except String (BusSpramResolvedColumns (fftStageNDepth p)
      ((fftStageNBramParams p).lanes.map Prod.fst).length))
    (hz : toUnsigned ()=.ok (fun _ _=>0))
    (mask : BusSpramPackMask) (hm : ∀ n, ∃ value, mask n=.ok value)
    (resolve : BusSpramPackResolve) (hr : ∀ w r b, resolve w r b 0=0) :
    let e := fsbPackedSourceExecutionOfCallbacks p hn hw hcap toUnsigned ⟨_,hz⟩ mask hm resolve
    ∀ r i, (busSpramSourceFinalOutput e.final).words r i=0 := by
  dsimp only
  let e := fsbPackedSourceExecutionOfCallbacks p hn hw hcap toUnsigned ⟨_,hz⟩ mask hm resolve
  have hs := e.success
  rw [fsbPackedSourceExecutionOfCallbacks_translate] at hs
  exact busSpramPackLayout_zero (fftStageNDepth p) (fftStageNDepth p) "Speed"
    ((fftStageNBramParams p).lanes.map Prod.fst) ((fftStageNBramParams p).lanes.map Prod.snd)
    (source_bits_pos p e) hcap toUnsigned hz mask resolve hr e.final hs

/-- Concrete resolved-zero callback facts suffice to identify the full original
stage context. This leaves precisely the original numerical zero conversions
explicit, rather than asserting an opaque Float/Xilinx identity. -/
theorem fftStageNSyncBramPackedZero_eq (p : FftStageNP)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (hd : 0<fftStageNDistance p) (hf : 0<p.maxFanout)
    (hcap : busSpramZeroBits (fftStageNBramParams p) ≤ 7344)
    (toUnsigned : Unit → Except String (BusSpramResolvedColumns (fftStageNDepth p)
      ((fftStageNBramParams p).lanes.map Prod.fst).length))
    (hz : toUnsigned ()=.ok (fun _ _=>0))
    (mask : BusSpramPackMask) (hm : ∀ n, ∃ value, mask n=.ok value)
    (resolve : BusSpramPackResolve) (hr : ∀ w r b, resolve w r b 0=0) :
    fftStageNSyncBramSourceGenerated p
      (fsbPackedSourceExecutionOfCallbacks p hn hw hcap toUnsigned ⟨_,hz⟩ mask hm resolve)=
      fftStageNSyncBramResolved p :=
  fftStageNSyncBramSourceGenerated_resolved_zero p _ hd hf
    (fsbPackedSourceExecutionOfCallbacks_zero p hn hw hcap toUnsigned hz mask hm resolve hr)

/-- On each supported source stage branch, a resolved zero image gives equality
with the actual original initializer's complete runner at every cycle. No
presence, fitted-word, or RAM-washout assumption is required. -/
theorem fftStageNSyncBramSourceGenerated_zero_sem (p : FftStageNP)
    (e : FftStageNBramSourceExecution p) (d : FftStageNSyncBramInitDomain p e.final.word)
    (hz : ∀ r i, (busSpramSourceFinalOutput e.final).words r i=0)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T : ℕ) (ins : Array FSBStream) :
    Netlist.sem fuel (.ok (fsbRaw (fftStageNSyncBramSourceGenerated p e)).clean) ins T=
      Netlist.sem fuel (fftStageN p) ins T := by
  have hd : 0<fftStageNDistance p := by
    cases d with
    | pass d => exact d.data.distancePositive
    | two d => exact d.data.distancePositive
    | table d => exact d.data.distancePositive
  have hf : 0<p.maxFanout := by
    cases d with
    | pass d => exact d.data.fanoutPositive
    | two d => exact d.data.fanoutPositive
    | table d => exact d.data.fanoutPositive
  have hgen : fftStageN p=.ok (fsbRaw (fftStageNSyncBramResolved p)) := by
    cases d with
    | pass d => exact fftStageN_sync_bram_pass_generate p e.final.word d q o hq ho
    | two d => exact fftStageN_sync_bram_two_generate p e.final.word d q o hq ho
    | table d => exact fftStageN_sync_bram_table_generate p e.final.word d q o hq ho
  rw [fftStageNSyncBramSourceGenerated_resolved_zero p e hd hf hz,hgen,fsbRaw_clean]

end Casper.Blocks
