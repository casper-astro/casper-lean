/- Present, fixed-tag samples of the alternate synchronous initialized bank
child. Initial words may be arbitrary; no source numeric conversion is assumed. -/
import CasperLean.Blocks.FftStageNSyncBramInitChild

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Every actual initialized bank emits a fixed-tag sample on a complete
physical circular-RAM input prefix, including before its initial words wash out. -/
theorem busSpramInitBank_present (p : BusSinglePortRamZeroP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) (ins : Array BszStream) (T i t : ℕ)
    (h : BusSpramZeroTypedPrefix p word ins T)
    (hi : i<busSpramZeroCount p word) (ht : t≤T)
    (hsync : p.async=false) (haReg : p.addrRegister=true)
    (hdReg : p.dinRegister=true) (hwReg : p.weRegister=true)
    (haddr : ∀ u≤T, h.addr u=u%p.depth) (hwe : ∀ u≤T, h.we u=1) :
    ∃ bits, (busSpramZeroPort T (busSpramInitBram p word init ins T i) 1)[t]?.getD none =
      some ⟨(busSpramZeroBankData p word ins T i 0 h hi).ty,bits⟩ := by
  have hdepth : 0<p.depth := by have hh := h.legal.depth; omega
  let : NeZero p.depth := ⟨by omega⟩
  let F := p.fanLatency
  let aty : Ty := {w:=busSpramZeroAddrWidth p,arith:=.unsigned,bp:=0}
  let ty := (busSpramZeroBankData p word ins T i 0 h hi).ty
  let addr : ℕ → Fin p.depth := fun s =>
    if hf : F ≤ s then ⟨(s-F)%p.depth,Nat.mod_lt _ hdepth⟩ else ⟨0,hdepth⟩
  let data : ℕ → ℕ := fun s => delayed F 0
    (fun u => Casper.field (busExpandWidths (busSpramZeroDataLanes p word)) (h.data u) i) s
  let we : ℕ → Bool := fun s => decide (F ≤ s)
  let src := busSpramZeroBankInputArray p word ins T i
  have ha : ∀s≤T,spramInput src 0 s=some ⟨aty,(addr s).val⟩ := by
    intro s hs
    have hv := busSpramZeroRing_addr_input p word ins T i s h haReg haddr hs
    by_cases hf : F ≤ s <;> simpa [src,aty,addr,F,delayed,hf] using hv
  have hd : ∀s≤T,spramInput src 1 s=some ⟨ty,data s⟩ := by
    intro s hs
    simpa [src,ty,data,F] using busSpramZeroRing_data_input p word ins T i s h hi hdReg hs
  have hw : ∀s≤T,spramInput src 2 s=some ⟨{w:=1,bool:=true},reorderBit (we s)⟩ := by
    intro s hs
    have hv := busSpramZeroRing_we_input p word ins T i s h hwReg hwe hs
    by_cases hf : F ≤ s <;> simpa [src,we,F,delayed,reorderBit,hf] using hv
  have hv := spramInitSem_hw (init i) src T p.bramLatency t ty aty {w:=1,bool:=true}
    (fun a => (init i ty).getD a.val 0) addr data we (fun _ => rfl) ha hd hw ht
  refine ⟨Reorder.HW.spram p.bramLatency 0 (fun a => (init i ty).getD a.val 0) we addr data t,?_⟩
  rw [busSpramZeroPort_sample _ T 0 t]
  change ((runBlockStreams ins T (busSpramInitRam p init i)
    (busSpramZeroBramInputs p word ins T i))[0]?.bind (·[t]?)).getD none = _
  simp only [busSpramInitRam,hsync,Bool.false_eq_true,↓reduceIte]
  rw [run_lib_sample _ _ _ _ _ _ _ _ 0 t (by omega)]
  exact hv

/-- The real split-bank-join child always emits a present word of its declared
packed width on this prefix, for arbitrary translated bank initializers. -/
theorem busSpramInitRaw_sem_data_present (p : BusSinglePortRamZeroP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) (ins : Array BszStream) (T t fuel : ℕ)
    (h : BusSpramZeroTypedPrefix p word ins T) (ht : t≤T)
    (hsync : p.async=false) (haReg : p.addrRegister=true)
    (hdReg : p.dinRegister=true) (hwReg : p.weRegister=true)
    (haddr : ∀ u≤T, h.addr u=u%p.depth) (hwe : ∀ u≤T, h.we u=1) :
    ∃ bits, ((Netlist.sem fuel (.ok (busSpramInitRaw p word init).clean) ins T)[0]?.bind
      (·[t]?)).getD none=some ⟨{w:=busSpramZeroBits p},bits⟩ := by
  let N := busSpramZeroCount p word
  let srcs := ((List.range N).map fun i =>
    busSpramZeroPort T (busSpramInitBram p word init ins T i) 1).toArray
  let v : ℕ → TV := fun i =>
    {(busSpramZeroBankWord p word ins T t h i) with bits :=
      (((busSpramZeroPort T (busSpramInitBram p word init ins T i) 1)[t]?.getD none).map TV.bits).getD 0}
  have hN : 1≤N := busSpramZeroCount_pos p h.legal word h.selectedWord
  have hsrc : ∀ q<N, (srcs[q]?.bind (·[t]?)).getD none=some (v q) := by
    intro q hq
    obtain ⟨bits,hbits⟩ := busSpramInitBank_present p word init ins T q t h hq ht
      hsync haReg hdReg hwReg haddr hwe
    have hq' : q<busSpramZeroCount p word := hq
    simp [srcs,v,busSpramZeroBankWord,hq',hbits,
      show (List.range N)[q]?=some q by simp [hq]]
  have hw : ((List.range N).map fun i => (v i).ty.w).sum=busSpramZeroBits p := by
    simpa [v,N] using busSpramZeroBankWords_width p word ins T t h
  have hpack := busCreate_sem_value N hN 64 T t srcs v ht hsrc
  have hb : (busSpramZeroPort T (busSpramInitBussify p word init ins T) 1)[t]?.getD none =
      some ⟨{w:=busSpramZeroBits p},Casper.concat ((List.range N).map fun q => ((v q).bits,(v q).ty.w))⟩ := by
    rw [busSpramZeroPort_sample _ T 0 t]
    change ((runBlockStreams ins T (bussifyPrim N) srcs.toList)[0]?.bind (·[t]?)).getD none = _
    simp only [bussifyPrim]
    rw [run_lib_sample]
    simpa [hw] using hpack
    all_goals omega
  rw [busSpramInitRaw_clean p word init (by omega : 0<busSpramZeroCount p word)]
  change ∃ bits, (((busSpramInitRaw p word init).run ins T)[0]?.bind (·[t]?)).getD none =
    some ⟨{w:=busSpramZeroBits p},bits⟩
  rw [busSpramInitRaw_run]
  refine ⟨Casper.concat ((List.range N).map fun q => ((v q).bits,(v q).ty.w)),?_⟩
  simpa [busSpramInitOutputs] using hb

/-- Stage-parameter specialization, valid before and after RAM washout. -/
theorem fsbRam_init_sem_present (p : FftStageNP) (word : ℕ) (h : FftStageNSyncBramDataDomain p word)
    (init : ℕ → Ty → List ℕ) (T t : ℕ) (addr data we : FSBStream) (x : ℕ → ℕ)
    (ha : ∀ s≤T, addr[s]?.getD none=some ⟨{w:=fftStageNDistance p},s%fftStageNDepth p⟩)
    (hx : ∀ s≤T, data[s]?.getD none=some ⟨{w:=fsdPackedWidth p},x s⟩)
    (hw : ∀ s≤T, we[s]?.getD none=some (syncTV true)) (ht : t≤T) :
    ∃ bits, ((Netlist.sem 64 (.ok (busSpramInitRaw (fftStageNBramParams p) word init).clean)
      #[addr,data,we] T)[0]?.bind (·[t]?)).getD none=some ⟨{w:=fsdPackedWidth p},bits⟩ := by
  let r := fftStageNBramParams p
  let is : Array FSBStream := #[addr,data,we]
  have legal : BusSpramZeroValid r := fsbZeroValid p h.inputsPositive h.widthPositive
    h.distancePositive h.fanoutPositive h.capacity
  let pref : BusSpramZeroTypedPrefix r word is T := {
    legal:=legal, selectedWord:=h.selectedWord,
    addrTy:={w:=fftStageNDistance p}, dataTy:={w:=fsdPackedWidth p},
    weTy:={w:=1,bool:=true}, enTy:={w:=1},
    addr:=fun s => s%fftStageNDepth p, data:=x, we:=fun _ => 1, en:=fun _ => 0,
    addrWidth:=(fsbZeroAddrWidth p h.distancePositive).symm,
    dataWidth:=(fsbZeroBits p).symm,
    weWidth:=rfl, enWidth:=rfl,
    addrPresent:=by intro s hs; simpa [is] using ha s hs,
    dataPresent:=by intro s hs; simpa [is] using hx s hs,
    wePresent:=by intro s hs; simpa [is,syncTV] using hw s hs,
    enPresent:=by simp [r,fftStageNBramParams],
    addrTree:=by simpa [r,fftStageNBramParams] using h.addrTree,
    weTree:=by simpa [r,fftStageNBramParams,h.sync] using h.weTree,
    enTree:=by simp [r,fftStageNBramParams] }
  have hv := busSpramInitRaw_sem_data_present r word init is T t 64 pref ht rfl rfl rfl rfl
    (by intro s hs; rfl) (by intro s hs; rfl)
  simpa [r,is,fsbZeroBits] using hv

end Casper.Blocks
