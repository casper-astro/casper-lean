/- Actual circular-RAM and commutator data paths of the synchronous BRAM stage. -/
import CasperLean.Blocks.FftStageNSyncBramParams
import CasperLean.Blocks.FftStageNSyncBramControls
import CasperLean.Blocks.FftStageNSyncDistData
import CasperLean.Blocks.BusSinglePortRamZeroRingValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The supported translated-zero child and exact source replication-tree domain.
The child is the existing zero-initialized model; correspondence of the source
numeric zero-vector conversion to this translation is a separate boundary. -/
structure FftStageNSyncBramDataDomain (p : FftStageNP) (word : ℕ) : Prop where
  sync : p.async=false
  inputsPositive : 0<p.nInputs
  widthPositive : 0<p.inputBitWidth
  distancePositive : 0<fftStageNDistance p
  fanoutPositive : 0<p.maxFanout
  capacity : fsdPackedWidth p≤7344
  selectedWord : busSpramWordSize? (fftStageNBramParams p).depth
    (busSpramZeroBits (fftStageNBramParams p)) (fftStageNBramParams p).optimization=some word
  addrTree : 0<fftStageNFanLatency p →
    (⟨busSpramZeroReplications (fftStageNBramParams p) word,
      fftStageNFanLatency p,false,false⟩ : BusReplicateP).TreeValid
  weTree : 0<fftStageNFanLatency p →
    (⟨busSpramZeroReplications (fftStageNBramParams p) word,
      fftStageNFanLatency p,false,true⟩ : BusReplicateP).TreeValid

def fsbFront (p : FftStageNP) (x : ℕ → ℕ) : ℕ → ℕ :=
  delayed (fftStageNFanLatency p+p.bramLatency) 0 x

def fsbRamDelay (p : FftStageNP) (x : ℕ → ℕ) : ℕ → ℕ :=
  delayed (fftStageNDepth p+fftStageNFanLatency p+p.bramLatency) 0
    (fun s => x s%2^(fsdPackedWidth p))

def fsbMuxBits (p : FftStageNP) (swap : Bool) (x y : ℕ → ℕ) (rst : ℕ → Bool) : ℕ → ℕ :=
  delayed (fftStageNMuxLatency p) 0 (fun s =>
    if fsbSelect p rst s=0 then (if swap then fsbRamDelay p y s else fsbFront p x s)
    else (if swap then fsbFront p x s else fsbRamDelay p y s))

def fsbDataB (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) : ℕ → ℕ :=
  delayed (fftStageNFanLatency p+p.bramLatency) 0 (fsbMuxBits p true x y rst)

def fsbDataA (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) : ℕ → ℕ :=
  fsbRamDelay p (fsbMuxBits p false x y rst)

/-- A real stage RAM child, supplied with the actual free-running counter and
constant write-enable streams, performs the circular read-before-write delay. -/
theorem fsbRam_sem_value (p : FftStageNP) (word : ℕ) (h : FftStageNSyncBramDataDomain p word)
    (T t : ℕ) (addr data we : FSBStream) (x : ℕ → ℕ)
    (ha : ∀ s≤T, addr[s]?.getD none=some ⟨{w:=fftStageNDistance p},s%fftStageNDepth p⟩)
    (hx : ∀ s≤T, data[s]?.getD none=some ⟨{w:=fsdPackedWidth p},x s⟩)
    (hw : ∀ s≤T, we[s]?.getD none=some (syncTV true)) (ht : t≤T) :
    ((Netlist.sem 64 (busSinglePortRamZero (fftStageNBramParams p)) #[addr,data,we] T)[0]?.bind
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
  have hv := busSpramZeroRing_sem_data r word is T t 64 pref ht rfl rfl rfl rfl
    (by intro s hs; rfl) (by intro s hs; rfl)
  rw [show busSpramZeroBits r=fsdPackedWidth p from fsbZeroBits p] at hv
  simpa [r,is,pref,fftStageNBramParams,fsbRamDelay] using hv

/-- First actual bank receives the physical B input and the free-running address. -/
theorem fsbDelay0_value (p : FftStageNP) (word : ℕ) (h : FftStageNSyncBramDataDomain p word)
    (ins : Array FSBStream) (T : ℕ) (y : ℕ → ℕ)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},y s⟩)
    (t : ℕ) (ht : t≤T) :
    ((fsbDelay0 (fftStageNSyncBramResolved p) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsbRamDelay p y t⟩ := by
  have hr := fsbRam_sem_value p word h T t
    (fsbAt (fsbAddr0 (fftStageNSyncBramResolved p) ins T) T 0) (fsbInput ins T 1)
    (fsbAt (fsbWe0 (fftStageNSyncBramResolved p) ins T) T 0) y
    (by intro s hs; simpa [fsbAt_sample,fftStageNSyncBramResolved] using
      fsbAddr0_value (fftStageNSyncBramResolved p) ins T s hs)
    (by intro s hs; simpa only [fsbInput_sample _ _ _ _ hs] using hy s hs)
    (by intro s hs; simpa [fsbAt_sample] using fsbWe0_value (fftStageNSyncBramResolved p) ins T s hs) ht
  unfold fsbDelay0 fsbStep
  simp only [fsbPrim,fftStageNSyncBramResolved]
  rw [run_lib_sample _ _ _ _ _ _ _ _ 0 t (by omega)]
  exact hr

section Data
variable (p : FftStageNP) (word : ℕ) (h : FftStageNSyncBramDataDomain p word)
  (ins : Array FSBStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
  (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},x s⟩)
  (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},y s⟩)
  (hr : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
include h hx hy hr

/-- The source mux1 selects between the aligned A input and the first RAM. -/
theorem fsbMux1_value (t : ℕ) (ht : t≤T) :
    ((fsbMux1 (fftStageNSyncBramResolved p) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsbMuxBits p false x y rst t⟩ := by
  apply fsdMux_run_value ins T _ _ _ _ _ (fsbSelect p rst) (fsbFront p x) (fsbRamDelay p y)
  · intro s hs
    simpa only [fsbAt_sample,fftStageNSyncBramResolved] using
      fsbSlice1_value (fftStageNSyncBramResolved p) ins T rst hr s hs
  · intro s hs
    simpa only [fsbAt_sample,fftStageNSyncBramResolved,fsbFront] using
      fsbDin1_value (fftStageNSyncBramResolved p) ins T _ x hx s hs
  · intro s hs
    simpa only [fsbAt_sample] using fsbDelay0_value p word h ins T y hy s hs
  · intro s _
    exact fsbSelect_lt p rst s
  · exact ht

/-- Mux0 uses the same selector and reverses its two data inputs. -/
theorem fsbMux0_value (t : ℕ) (ht : t≤T) :
    ((fsbMux0 (fftStageNSyncBramResolved p) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsbMuxBits p true x y rst t⟩ := by
  apply fsdMux_run_value ins T _ _ _ _ _ (fsbSelect p rst) (fsbRamDelay p y) (fsbFront p x)
  · intro s hs
    simpa only [fsbAt_sample,fftStageNSyncBramResolved] using
      fsbSlice1_value (fftStageNSyncBramResolved p) ins T rst hr s hs
  · intro s hs
    simpa only [fsbAt_sample] using fsbDelay0_value p word h ins T y hy s hs
  · intro s hs
    simpa only [fsbAt_sample,fftStageNSyncBramResolved,fsbFront] using
      fsbDin1_value (fftStageNSyncBramResolved p) ins T _ x hx s hs
  · intro s _
    exact fsbSelect_lt p rst s
  · exact ht

/-- Butterfly B traverses the original BRAM-alignment and fanout register. -/
theorem fsbDmux0_value (t : ℕ) (ht : t≤T) :
    ((fsbDmux0 (fftStageNSyncBramResolved p) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsbDataB p x y rst t⟩ := by
  apply cosinRunDelay_value ins T _ true _ _ (fsbMuxBits p true x y rst) _ t ht
  intro s hs
  simpa only [fsbAt_sample] using fsbMux0_value p word h ins T x y rst hx hy hr s hs

/-- Butterfly A traverses the second actual circular zero-initialized RAM. -/
theorem fsbDelay1_value (t : ℕ) (ht : t≤T) :
    ((fsbDelay1 (fftStageNSyncBramResolved p) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsbDataA p x y rst t⟩ := by
  have hv := fsbRam_sem_value p word h T t
    (fsbAt (fsbAddr1 (fftStageNSyncBramResolved p) ins T) T 0)
    (fsbAt (fsbMux1 (fftStageNSyncBramResolved p) ins T) T 0)
    (fsbAt (fsbWe1 (fftStageNSyncBramResolved p) ins T) T 0)
    (fsbMuxBits p false x y rst)
    (by intro s hs; simpa [fsbAt_sample,fftStageNSyncBramResolved] using
      fsbAddr1_value (fftStageNSyncBramResolved p) ins T s hs)
    (by intro s hs; simpa only [fsbAt_sample] using
      fsbMux1_value p word h ins T x y rst hx hy hr s hs)
    (by intro s hs; simpa [fsbAt_sample] using fsbWe1_value (fftStageNSyncBramResolved p) ins T s hs) ht
  unfold fsbDelay1 fsbStep
  simp only [fsbPrim,fftStageNSyncBramResolved]
  rw [run_lib_sample _ _ _ _ _ _ _ _ 0 t (by omega)]
  exact hv

end Data
end Casper.Blocks
