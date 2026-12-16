/- Initialized RAM specialization at the exact source FFT-stage parameters.
This is an explicit alternate initialized child; the frozen stage initializer
continues to select busSinglePortRamZero. -/
import CasperLean.Blocks.FftStageNSyncBramData
import CasperLean.Blocks.BusSinglePortRamInitWashout

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The actual initialized bank graph has the same source-stage circular delay
after washout, for every already-translated initial bank word. -/
theorem fsbRam_init_sem_after (p : FftStageNP) (word : ℕ) (h : FftStageNSyncBramDataDomain p word)
    (init : ℕ → Ty → List ℕ) (T t : ℕ) (addr data we : FSBStream) (x : ℕ → ℕ)
    (ha : ∀ s≤T, addr[s]?.getD none=some ⟨{w:=fftStageNDistance p},s%fftStageNDepth p⟩)
    (hx : ∀ s≤T, data[s]?.getD none=some ⟨{w:=fsdPackedWidth p},x s⟩)
    (hw : ∀ s≤T, we[s]?.getD none=some (syncTV true)) (ht : t≤T)
    (hsettled : fftStageNDepth p+fftStageNFanLatency p+p.bramLatency ≤ t) :
    ((Netlist.sem 64 (.ok (busSpramInitRaw (fftStageNBramParams p) word init).clean) #[addr,data,we] T)[0]?.bind
      (·[t]?)).getD none=some ⟨{w:=fsdPackedWidth p},fsbRamDelay p x t⟩ := by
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
  have hv := busSpramInitRaw_sem_data_after r word init is T t 64 pref ht rfl rfl rfl rfl
    (by intro s hs; rfl) (by intro s hs; rfl) hsettled
  rw [show busSpramZeroBits r=fsdPackedWidth p from fsbZeroBits p] at hv
  simpa [r,is,pref,fftStageNBramParams,fsbRamDelay,delayed,hsettled] using hv


/-- The two actual child semantics agree after the washout threshold. This
statement does not identify the source's numeric zero-vector conversion. -/
theorem fsbRam_init_eq_zero_after (p : FftStageNP) (word : ℕ)
    (h : FftStageNSyncBramDataDomain p word) (init : ℕ → Ty → List ℕ)
    (T t : ℕ) (addr data we : FSBStream) (x : ℕ → ℕ)
    (ha : ∀ s≤T, addr[s]?.getD none=some ⟨{w:=fftStageNDistance p},s%fftStageNDepth p⟩)
    (hx : ∀ s≤T, data[s]?.getD none=some ⟨{w:=fsdPackedWidth p},x s⟩)
    (hw : ∀ s≤T, we[s]?.getD none=some (syncTV true)) (ht : t≤T)
    (hsettled : fftStageNDepth p+fftStageNFanLatency p+p.bramLatency ≤ t) :
    ((Netlist.sem 64 (.ok (busSpramInitRaw (fftStageNBramParams p) word init).clean)
      #[addr,data,we] T)[0]?.bind (·[t]?)).getD none =
    ((Netlist.sem 64 (busSinglePortRamZero (fftStageNBramParams p))
      #[addr,data,we] T)[0]?.bind (·[t]?)).getD none := by
  rw [fsbRam_init_sem_after p word h init T t addr data we x ha hx hw ht hsettled,
    fsbRam_sem_value p word h T t addr data we x ha hx hw ht]

end Casper.Blocks
