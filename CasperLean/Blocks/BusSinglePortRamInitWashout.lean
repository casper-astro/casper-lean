/- Post-write equivalence of the actual initialized bank graph and the existing
zero-translated graph. This is not a numerical source-initializer translation. -/
import CasperLean.Blocks.BusSinglePortRamInitRunProofs
import CasperLean.Blocks.BusSinglePortRamInitStructure
import CasperLean.Blocks.BusSinglePortRamZeroRingValues
import CasperLean.Blocks.SpramInitWashout

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Each initialized physical bank forgets its initial words after one complete
cyclic tour and the two actual register paths. -/
theorem busSpramInitBank_after (p : BusSinglePortRamZeroP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) (ins : Array BszStream) (T i t : ℕ)
    (h : BusSpramZeroTypedPrefix p word ins T)
    (hi : i<busSpramZeroCount p word) (ht : t≤T)
    (hsync : p.async=false) (haReg : p.addrRegister=true)
    (hdReg : p.dinRegister=true) (hwReg : p.weRegister=true)
    (haddr : ∀ u≤T, h.addr u=u%p.depth) (hwe : ∀ u≤T, h.we u=1)
    (hsettled : p.depth+p.fanLatency+p.bramLatency ≤ t) :
    (busSpramZeroPort T (busSpramInitBram p word init ins T i) 1)[t]?.getD none =
      some ⟨(busSpramZeroBankData p word ins T i 0 h hi).ty,
        Casper.field (busExpandWidths (busSpramZeroDataLanes p word))
          (h.data (t-(p.depth+p.fanLatency+p.bramLatency))) i⟩ := by
  let : NeZero p.depth := ⟨by have := h.legal.depth; omega⟩
  have hv := spramInitSem_cyclic_fan_after (init i)
    (busSpramZeroBankInputArray p word ins T i) p.fanLatency p.bramLatency T t
    (busSpramZeroBankData p word ins T i 0 h hi).ty
    {w:=busSpramZeroAddrWidth p,arith:=.unsigned,bp:=0} {w:=1,bool:=true}
    (fun u => Casper.field (busExpandWidths (busSpramZeroDataLanes p word)) (h.data u) i)
    (fun s hs => busSpramZeroRing_addr_input p word ins T i s h haReg haddr hs)
    (fun s hs => busSpramZeroRing_data_input p word ins T i s h hi hdReg hs)
    (fun s hs => busSpramZeroRing_we_input p word ins T i s h hwReg hwe hs)
    ht hsettled
  rw [busSpramZeroPort_sample _ T 0 t]
  change ((runBlockStreams ins T (busSpramInitRam p init i)
    (busSpramZeroBramInputs p word ins T i))[0]?.bind (·[t]?)).getD none = _
  simp only [busSpramInitRam,hsync,Bool.false_eq_true,↓reduceIte]
  rw [run_lib_sample]
  exact hv
  all_goals omega

/-- No equality of initializers is needed for the settled bank samples. -/
theorem busSpramInitBank_eq_zero_after (p : BusSinglePortRamZeroP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) (ins : Array BszStream) (T i t : ℕ)
    (h : BusSpramZeroTypedPrefix p word ins T)
    (hi : i<busSpramZeroCount p word) (ht : t≤T)
    (hsync : p.async=false) (haReg : p.addrRegister=true)
    (hdReg : p.dinRegister=true) (hwReg : p.weRegister=true)
    (haddr : ∀ u≤T, h.addr u=u%p.depth) (hwe : ∀ u≤T, h.we u=1)
    (hsettled : p.depth+p.fanLatency+p.bramLatency ≤ t) :
    (busSpramZeroPort T (busSpramInitBram p word init ins T i) 1)[t]?.getD none =
      some (busSpramZeroBankWord p word ins T t h i) := by
  have hz := busSpramZeroRing_bank_value p word ins T i t h hi ht hsync
    haReg hdReg hwReg haddr hwe
  have hw := busSpramZeroBankWord_sample p word ins T t i h hi ht
  rw [hz] at hw
  rw [busSpramInitBank_after p word init ins T i t h hi ht hsync haReg hdReg hwReg haddr hwe hsettled]
  simpa only [delayed,hsettled,↓reduceIte] using hw

/-- The original actual bus_create child packs the now equal bank samples. -/
theorem busSpramInitBussify_eq_zero_after (p : BusSinglePortRamZeroP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) (ins : Array BszStream) (T t : ℕ)
    (h : BusSpramZeroTypedPrefix p word ins T) (ht : t≤T)
    (hsync : p.async=false) (haReg : p.addrRegister=true)
    (hdReg : p.dinRegister=true) (hwReg : p.weRegister=true)
    (haddr : ∀ u≤T, h.addr u=u%p.depth) (hwe : ∀ u≤T, h.we u=1)
    (hsettled : p.depth+p.fanLatency+p.bramLatency ≤ t) :
    (busSpramZeroPort T (busSpramInitBussify p word init ins T) 1)[t]?.getD none =
      (busSpramZeroPort T (busSpramZeroBussify p word ins T) 1)[t]?.getD none := by
  let N := busSpramZeroCount p word
  let srcs := ((List.range N).map fun i =>
    busSpramZeroPort T (busSpramInitBram p word init ins T i) 1).toArray
  have hN : 1≤N := busSpramZeroCount_pos p h.legal word h.selectedWord
  have hsrc : ∀ q<N, (srcs[q]?.bind (·[t]?)).getD none =
      some (busSpramZeroBankWord p word ins T t h q) := by
    intro q hq
    simpa [srcs,show (List.range N)[q]?=some q by simp [hq]] using
      busSpramInitBank_eq_zero_after p word init ins T q t h hq ht hsync
        haReg hdReg hwReg haddr hwe hsettled
  rw [busSpramZeroBussify_value p word ins T t h ht]
  have hpack := busCreate_sem_value N hN 64 T t srcs
    (busSpramZeroBankWord p word ins T t h) ht hsrc
  rw [busSpramZeroPort_sample _ T 0 t]
  change ((runBlockStreams ins T (bussifyPrim N) srcs.toList)[0]?.bind (·[t]?)).getD none = _
  simp only [bussifyPrim]
  rw [run_lib_sample]
  exact hpack
  all_goals omega

/-- Actual enclosing run agrees at physical data output with the existing
zero-translated generated semantics after washout. -/
theorem busSpramInitRaw_run_data_eq_zero (p : BusSinglePortRamZeroP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) (ins : Array BszStream) (T t fuel : ℕ)
    (h : BusSpramZeroTypedPrefix p word ins T) (ht : t≤T)
    (hsync : p.async=false) (haReg : p.addrRegister=true)
    (hdReg : p.dinRegister=true) (hwReg : p.weRegister=true)
    (haddr : ∀ u≤T, h.addr u=u%p.depth) (hwe : ∀ u≤T, h.we u=1)
    (hsettled : p.depth+p.fanLatency+p.bramLatency ≤ t) :
    (((busSpramInitRaw p word init).run ins T)[0]?.bind (·[t]?)).getD none =
      ((Netlist.sem fuel (busSinglePortRamZero p) ins T)[0]?.bind (·[t]?)).getD none := by
  rw [busSpramInitRaw_run,busSinglePortRamZero_sem p h.legal word h.selectedWord fuel T ins]
  simpa [busSpramInitOutputs,busSpramZeroOutputs] using
    busSpramInitBussify_eq_zero_after p word init ins T t h ht hsync
      haReg hdReg hwReg haddr hwe hsettled

/-- Exact packed result with arbitrary bank initializers. Split/join retain
only the declared bus bits, including a short leading bank. -/
theorem busSpramInitRaw_run_data_after (p : BusSinglePortRamZeroP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) (ins : Array BszStream) (T t : ℕ)
    (h : BusSpramZeroTypedPrefix p word ins T) (ht : t≤T)
    (hsync : p.async=false) (haReg : p.addrRegister=true)
    (hdReg : p.dinRegister=true) (hwReg : p.weRegister=true)
    (haddr : ∀ u≤T, h.addr u=u%p.depth) (hwe : ∀ u≤T, h.we u=1)
    (hsettled : p.depth+p.fanLatency+p.bramLatency ≤ t) :
    (((busSpramInitRaw p word init).run ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=busSpramZeroBits p},
        h.data (t-(p.depth+p.fanLatency+p.bramLatency)) % 2^busSpramZeroBits p⟩ := by
  rw [busSpramInitRaw_run_data_eq_zero p word init ins T t 64 h ht hsync
    haReg hdReg hwReg haddr hwe hsettled,
    busSpramZeroRing_sem_data p word ins T t 64 h ht hsync haReg hdReg hwReg haddr hwe]
  simp only [delayed,hsettled,↓reduceIte]

/-- The same post-washout value through the actual cleaned graph semantics.
This initialized specialization is explicit, not a replacement for the frozen
FFT initializer's zero-only child. -/
theorem busSpramInitRaw_sem_data_after (p : BusSinglePortRamZeroP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) (ins : Array BszStream) (T t fuel : ℕ)
    (h : BusSpramZeroTypedPrefix p word ins T) (ht : t≤T)
    (hsync : p.async=false) (haReg : p.addrRegister=true)
    (hdReg : p.dinRegister=true) (hwReg : p.weRegister=true)
    (haddr : ∀ u≤T, h.addr u=u%p.depth) (hwe : ∀ u≤T, h.we u=1)
    (hsettled : p.depth+p.fanLatency+p.bramLatency ≤ t) :
    ((Netlist.sem fuel (.ok (busSpramInitRaw p word init).clean) ins T)[0]?.bind
      (·[t]?)).getD none = some ⟨{w:=busSpramZeroBits p},
        h.data (t-(p.depth+p.fanLatency+p.bramLatency)) % 2^busSpramZeroBits p⟩ := by
  rw [busSpramInitRaw_clean p word init
    (busSpramZeroCount_pos p h.legal word h.selectedWord)]
  exact busSpramInitRaw_run_data_after p word init ins T t h ht hsync
    haReg hdReg hwReg haddr hwe hsettled

end Casper.Blocks
