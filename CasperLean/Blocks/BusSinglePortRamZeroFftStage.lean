/- Direct FFT-stage parameter form of the actual synchronous banked RAM ring. -/
import CasperLean.Blocks.BusSinglePortRamZeroRingValues
import CasperLean.Blocks.FftStageN

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

theorem fftStageNBram_totalBits (p : FftStageNP) :
    busSpramZeroBits (fftStageNBramParams p)=2*p.nInputs*p.inputBitWidth := by
  simp [busSpramZeroBits,fftStageNBramParams,List.sum_replicate,Nat.mul_comm,
    Nat.mul_left_comm]

/-- The exact child that the synchronous BRAM stage generator binds. The
source's selected word size and Float-derived fanout validity remain in `h`.
Its zero init and aligned write-enable startup are included in the ring proof. -/
theorem fftStageNBram_sem_ring_value (p : FftStageNP) (word : ℕ)
    (ins : Array BszStream) (T t fuel : ℕ)
    (h : BusSpramZeroTypedPrefix (fftStageNBramParams p) word ins T)
    (ht : t≤T)
    (haddr : ∀ u≤T, h.addr u=u%fftStageNDepth p)
    (hwe : ∀ u≤T, h.we u=1) :
    ((Netlist.sem fuel (busSinglePortRamZero (fftStageNBramParams p)) ins T)[0]?.bind
      (·[t]?)).getD none =
      some ⟨{w:=2*p.nInputs*p.inputBitWidth},
        delayed (fftStageNDepth p+fftStageNFanLatency p+p.bramLatency) 0
          (fun u => h.data u % 2^(2*p.nInputs*p.inputBitWidth)) t⟩ := by
  have hr := busSpramZeroRing_sem_data (fftStageNBramParams p) word ins T t fuel h ht
    (by rfl) (by rfl) (by rfl) (by rfl)
    (by simpa [fftStageNBramParams] using haddr) hwe
  rw [fftStageNBram_totalBits p] at hr
  simpa [fftStageNBramParams] using hr

/-- The full physical packed word remains zero until the source BRAM path's
ring, fanout, and read latencies have all elapsed. -/
theorem fftStageNBram_sem_ring_startup (p : FftStageNP) (word : ℕ)
    (ins : Array BszStream) (T t fuel : ℕ)
    (h : BusSpramZeroTypedPrefix (fftStageNBramParams p) word ins T)
    (ht : t≤T)
    (haddr : ∀ u≤T, h.addr u=u%fftStageNDepth p)
    (hwe : ∀ u≤T, h.we u=1)
    (hstart : t<fftStageNDepth p+fftStageNFanLatency p+p.bramLatency) :
    ((Netlist.sem fuel (busSinglePortRamZero (fftStageNBramParams p)) ins T)[0]?.bind
      (·[t]?)).getD none = some ⟨{w:=2*p.nInputs*p.inputBitWidth},0⟩ := by
  simpa [delayed_of_lt 0 _ hstart] using
    fftStageNBram_sem_ring_value p word ins T t fuel h ht haddr hwe

end Casper.Blocks
