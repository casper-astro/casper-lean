/- Source parameter closure and generated-child success for the synchronous biplex chain. -/
import CasperLean.Blocks.BiplexCoreFormats
import CasperLean.Blocks.BiplexCoreStructure
import CasperLean.Blocks.FftStageNSyncDomain

namespace Casper.Blocks
open Casper.HW Casper.Fixed

/-- Stock fixed-point biplex masks. The BRAM premise contains only the original
numeric/capacity/replication-tree domain, never assumed child execution or arithmetic.
Source correspondence still requires bramLatencyText to be the actual num2str result. -/
structure BiplexCoreSyncDomain (p : BiplexCoreP) : Prop where
  inputs_pos : 0<p.nInputs
  fft_min : 2≤p.FFTSize
  input_width_pos : 0<p.inputBitWidth
  cap_pos : p.bitgrowth=true → 0<p.maxBits
  binpt_nonneg : 0≤biplexCoreBinPt p
  input_bp : biplexCoreBinPt p≤biplexCoreStageWidth p 1
  fanout_pos : 0<p.maxFanout
  coeff_width : p.coeffBitWidth=18
  coeff_limit : p.coeffsBitLimit=8
  sharing : p.coeffSharing=true
  decimation : p.coeffDecimation=true
  synchronous : p.async=false
  fixed_point : p.floatingPoint=false
  stage_two_mca : 0<twiddleStageTwoMca
    (butterflyTwiddleParams (fftStageNButterfly (biplexCoreStageParams p 2)))
  stage_two_alignment : 2≤p.bramLatency+p.multLatency+
    butterflyPassAddL (fftStageNButterfly (biplexCoreStageParams p 2))
  bram_domain : ∀ k, 1≤k → k≤p.FFTSize →
    fftStageNUsesBram (biplexCoreStageParams p k)=true →
    ∃ word, FftStageNSyncBramDataDomain (biplexCoreStageParams p k) word
  shift_schedule : p.hardcodeShifts=true → p.FFTSize≤p.shiftSchedule.length
  multiplier_codes : ∀ j<p.FFTSize, biplexCoreMultCode p (j+1)≤2
  bram_text : biplexCoreBramTextValid p=true

/-- Every source-selected stage satisfies one of the six established contracts. -/
theorem biplexCore_sync_stage_domain (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (k : ℕ) (hk : 1≤k) (hN : k≤p.FFTSize) :
    FftStageNSyncDomain (biplexCoreStageParams p k) := by
  have hw := biplexCore_stage_width_pos p k hk d.input_width_pos d.cap_pos
  have hb := biplexCore_stage_binpt_le p k hk d.binpt_nonneg d.input_bp
  by_cases h1 : k=1
  · subst k
    cases hr : fftStageNUsesBram (biplexCoreStageParams p 1)
    · exact .distPass ⟨rfl,by change 0<p.FFTSize; have := d.fft_min; omega,
        d.inputs_pos,hw,hb,d.synchronous,hr,d.fixed_point⟩
    · obtain ⟨word,hd⟩ := d.bram_domain 1 (by omega) hN hr
      exact .bramPass word ⟨hd,rfl,by change 1≤p.FFTSize; have := d.fft_min; omega,hb,hr,d.fixed_point⟩
  · by_cases h2 : k=2
    · subst k
      cases hr : fftStageNUsesBram (biplexCoreStageParams p 2)
      · exact .distTwo ⟨rfl,d.fft_min,d.inputs_pos,hw,hb,d.synchronous,hr,
          d.fixed_point,d.stage_two_mca,d.stage_two_alignment⟩
      · obtain ⟨word,hd⟩ := d.bram_domain 2 (by omega) hN hr
        exact .bramTwo word ⟨hd,rfl,d.fft_min,hb,hr,d.fixed_point,d.stage_two_mca,d.stage_two_alignment⟩
    · have hk3 : 3≤k := by omega
      cases hr : fftStageNUsesBram (biplexCoreStageParams p k)
      · exact .distTable ⟨hk3,hN,d.inputs_pos,hw,hb,d.fanout_pos,d.coeff_width,
          d.coeff_limit,d.sharing,d.decimation,d.synchronous,hr,d.fixed_point⟩
      · obtain ⟨word,hd⟩ := d.bram_domain k hk hN hr
        exact .bramTable word ⟨hd,hk3,hN,hb,d.coeff_width,d.coeff_limit,
          d.sharing,d.decimation,hr,d.fixed_point⟩

/-- Each actual stage initializer succeeds from parent mask conditions alone. -/
theorem biplexCore_sync_child_success (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q)
    (ho : p.overflow=twiddleGeneralOverflowString o)
    (k : ℕ) (hk : 1≤k) (hN : k≤p.FFTSize) :
    ∃ nl, fftStageN (biplexCoreStageParams p k)=.ok nl :=
  fftStageN_sync_success _ (biplexCore_sync_stage_domain p d k hk hN) q o hq ho

/-- The full source initializer binds successful actual stage runners without
assuming a child generator or semantic equation. -/
theorem biplexCore_sync_success (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q)
    (ho : p.overflow=twiddleGeneralOverflowString o) :
    ∃ nl, biplexCore p=.ok nl := by
  have hs : ∀ k, ∃ nl : Netlist FSN,
      (1≤k ∧ k≤p.FFTSize) → fftStageN (biplexCoreStageParams p k)=.ok nl := by
    intro k
    by_cases hk : 1≤k ∧ k≤p.FFTSize
    · obtain ⟨nl,hg⟩ := biplexCore_sync_child_success p d q o hq ho k hk.1 hk.2
      exact ⟨nl,fun _ => hg⟩
    · exact ⟨fsdRaw (fftStageNSyncDistResolved (biplexCoreStageParams p k)),fun h => False.elim (hk h)⟩
  choose children hchildren using hs
  refine ⟨biplexCoreRaw p (biplexCoreBoundStages p children),
    biplexCore_generate_clean p children d.inputs_pos d.fft_min ?_ ?_ d.bram_text ?_⟩
  · cases hh : p.hardcodeShifts
    · simp
    · have h := d.shift_schedule hh
      simp [show ¬p.shiftSchedule.length<p.FFTSize by omega]
  · simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq]
    exact d.multiplier_codes
  · intro j hj
    exact hchildren (j+1) ⟨by omega,by omega⟩

end Casper.Blocks
