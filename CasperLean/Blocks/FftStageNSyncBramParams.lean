/- The exact zero-RAM configuration used by the synchronous BRAM FFT stage. -/
import CasperLean.Blocks.FftStageNSyncBramPrimitives
import CasperLean.Blocks.BusSinglePortRamZeroGenerator

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

theorem fsbZeroBits (p : FftStageNP) :
    busSpramZeroBits (fftStageNBramParams p)=fsdPackedWidth p := by
  simp [busSpramZeroBits,fftStageNBramParams,fsdPackedWidth]

theorem fsbDepth_positive (p : FftStageNP) : 0<fftStageNDepth p := by
  simp [fftStageNDepth]

theorem fsbDepth_ge_two (p : FftStageNP) (hd : 0<fftStageNDistance p) :
    2≤fftStageNDepth p := by
  have h : 2^1≤2^fftStageNDistance p := Nat.pow_le_pow_right (by decide) hd
  simpa [fftStageNDepth] using h

/-- Both physical address counters have the address width selected by the RAM. -/
theorem fsbZeroAddrWidth (p : FftStageNP) (hd : 0<fftStageNDistance p) :
    busSpramZeroAddrWidth (fftStageNBramParams p)=fftStageNDistance p := by
  let d := fftStageNDistance p
  have hd' : 0<d := hd
  have hp : 2≤2^d := by
    have h : 2^1≤2^d := Nat.pow_le_pow_right (by decide) hd'
    simpa using h
  have hp0 : 0<2^(d-1) := by positivity
  have hds : d-1+1=d := by omega
  have he : 2^d=2^(d-1)*2 := by
    calc
      2^d=2^(d-1+1) := by rw [hds]
      _=2^(d-1)*2 := Nat.pow_succ 2 (d-1)
  have hne : 2^d-1≠0 := by omega
  have hlo : 2^(d-1)≤2^d-1 := by omega
  have hhi : 2^d-1<2^(d-1+1) := by rw [hds]; omega
  have hlog : Nat.log2 (2^d-1)=d-1 := (Nat.log2_eq_iff hne).2 ⟨hlo,hhi⟩
  simp [busSpramZeroAddrWidth,fftStageNBramParams,fftStageNDepth,show ¬2^d≤1 by omega,hlog,d]
  omega

/-- Explicit legal source model domain, including the translated-zero capacity bound. -/
theorem fsbZeroValid (p : FftStageNP) (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (hd : 0<fftStageNDistance p) (hf : 0<p.maxFanout) (hc : fsdPackedWidth p≤7344) :
    BusSpramZeroValid (fftStageNBramParams p) := by
  constructor
  · simp [fftStageNBramParams,show p.nInputs≠0 by omega]
  · intro x hx
    simp only [fftStageNBramParams,List.mem_replicate] at hx
    rcases hx with ⟨_,rfl⟩
    exact hw
  · exact fsbDepth_ge_two p hd
  · exact hf
  · simpa [fsbZeroBits] using hc

/-- The actual source bank-word search succeeds under that width bound. -/
theorem fsbZeroSelectedWord (p : FftStageNP) (hc : fsdPackedWidth p≤7344) :
    ∃ word, busSpramWordSize? (fftStageNBramParams p).depth
      (busSpramZeroBits (fftStageNBramParams p)) (fftStageNBramParams p).optimization=some word := by
  apply busSpramWordSize_exists
  simpa [fsbZeroBits] using hc

end Casper.Blocks
