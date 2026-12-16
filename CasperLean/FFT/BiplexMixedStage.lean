/- Source-selected distributed/BRAM stage framing and arithmetic. -/
import CasperLean.FFT.BiplexLocalRecurrence
import CasperLean.Blocks.FftStageNSyncBramFrameProofs

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- A BRAM commutator's first complete pair is later by the two actual BRAM
alignment latencies. -/
theorem biplexBramFrameStart_eq (p : FftStageNP) (t0 : ℕ) :
    fsbFrameStart p t0=fsdFrameStart p t0+2*p.bramLatency := by
  simp [fsbFrameStart,fsdFrameStart]
  omega

/-- Both physical memory paths satisfy the same local arithmetic domain. -/
theorem biplexLocal_mixed_domain (p : FftStageNP) (d : FftStageNSyncDomain p) :
    BiplexLocalDomain p := by
  cases d with
  | distPass h =>
    exact biplexLocal_domain p (.distPass h) h.distributed
  | distTwo h =>
    exact biplexLocal_domain p (.distTwo h) h.distributed
  | distTable h =>
    exact biplexLocal_domain p (.distTable h) h.distributed
  | bramPass word h =>
    refine ⟨h.data.sync,?_,?_,?_⟩ <;> intros <;> have := h.stage_one <;> omega
  | bramTwo word h =>
    refine ⟨h.data.sync,fun _ => h.mca,fun _ => ?_,?_⟩
    · exact h.alignment
    · intro h1 h2
      exact False.elim (h2 h.stage_two)
  | bramTable word h =>
    refine ⟨h.data.sync,?_,?_,fun _ _ => (fsbTable_butterfly_domain p word h).table⟩
    all_goals intro hs; have := h.stage_lower; omega

/-- The BRAM stage uses the same butterfly arithmetic, fed by its original
RAM/mux data and sync streams. This is a source-value factorization. -/
theorem biplexBramArithmetic_eq (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (hd : fftStageNUsesBram p=true) (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ) :
    fsnOutput p q o x y shift rst t port=
      fsdFrameArithmetic p q o (fsbDataA p x y rst) (fsbDataB p x y rst) shift (fsbSync p rst) t port := by
  have hshift : fsdShiftBit p shift = (fun t => shift t/2^(p.FFTStage-1)%2) := rfl
  by_cases h1 : p.FFTStage=1
  · simp [fsnOutput,hd,h1,fsdFrameArithmetic,fsdFrameOperandA,fsdFrameOperandB,
      fsbPassOutput,fsbPassData,fsnOutputWidth,fsbTableOutputWidth,hshift]
  · by_cases h2 : p.FFTStage=2
    · simp [fsnOutput,hd,h2,fsdFrameArithmetic,fsdFrameOperandA,fsdFrameOperandB,
        fsbTwoOutput,fsbTwoData,fsbTwoOperandA,fsbTwoOperandB,fsnOutputWidth,
        fsbTableOutputWidth,hshift]
    · simp [fsnOutput,hd,h1,h2,fsdFrameArithmetic,fsdFrameOperandA,fsdFrameOperandB,
        fsbTableOutput,fsbTableData,fsbTableA,fsbTableB,
        fsnOutputWidth,fsbTableOutputWidth,hshift]
      rfl

/-- After their own marker, the two memory implementations pair the same
unrestricted source words and preserve the same source masks. -/
theorem biplexBramFrame_pairs_eq (p : FftStageNP) (t0 index : ℕ) (x y : ℕ → ℕ) :
    fsbDataA p x y (syncImpulse t0) (fsbFrameStart p t0+index)=
      fsdDataA p x y (syncImpulse t0) (fsdFrameStart p t0+index) ∧
    fsbDataB p x y (syncImpulse t0) (fsbFrameStart p t0+index)=
      fsdDataB p x y (syncImpulse t0) (fsdFrameStart p t0+index) := by
  obtain ⟨b,j,hj,hpos | hpos⟩ := fsbFrame_offset_cases p index
  · rw [hpos]
    have hb := fsbFrame_pair_A p t0 b j hj x y
    have hd := fsdFrame_pair_A p t0 b j hj x y
    have hh := And.intro (hb.1.trans hd.1.symm) (hb.2.trans hd.2.symm)
    simpa only [Nat.add_assoc] using hh
  · rw [hpos]
    have hb := fsbFrame_pair_B p t0 b j hj x y
    have hd := fsdFrame_pair_B p t0 b j hj x y
    have hh := And.intro (hb.1.trans hd.1.symm) (hb.2.trans hd.2.symm)
    simpa only [Nat.add_assoc] using hh

/-- Exact BRAM marker; it remains one cycle before the first paired data. -/
theorem biplexBramFrame_sync (p : FftStageNP) (t0 : ℕ) :
    fsbSync p (syncImpulse t0)=syncImpulse (fsbFrameStart p t0-1) := by
  funext t
  simp only [fsbSync_impulse,syncImpulse,fsbFrameStart,Nat.add_sub_cancel_right]

end Casper.FFT
