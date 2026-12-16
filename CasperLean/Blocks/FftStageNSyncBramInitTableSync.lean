/- Actual unrestricted synchronous table twiddle under the Boolean reset tag. -/
import CasperLean.Blocks.FftStageNSyncBramInitTableControl

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

structure FsbTableRawSyncPrefix (p : TwiddleP) (ins : Array TGStream) (T : ℕ)
    (a b : ℕ → ℕ) (rst : ℕ → Bool) : Prop where
  aPresent : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=tgDataWidth p},a s⟩
  bPresent : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=tgDataWidth p},b s⟩
  resetPresent : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (rst s))

/-- The already-proved metadata retag preserves raw data and all child state. -/
theorem fsbTableRaw_normalized (p : TwiddleP) (ins : Array TGStream) (T : ℕ)
    (a b : ℕ → ℕ) (rst : ℕ → Bool) (H : FsbTableRawSyncPrefix p ins T a b rst) :
    FsbTableRawPrefix p (tgtResetInputs ins T rst) T a b rst where
  aPresent := by intro s hs; rw [tgtResetInputs_data ins T rst 0 s (by omega) hs]; exact H.aPresent s hs
  bPresent := by intro s hs; rw [tgtResetInputs_data ins T rst 1 s (by omega) hs]; exact H.bPresent s hs
  resetPresent := tgtResetInputs_reset ins T rst

/-- Actual table twiddle A and B outputs, with arbitrary startup raw words and
the physical Boolean reset tag. Original frame carry and ROM values remain. -/
theorem fsbTableRaw_sync_values (p : TwiddleP) (ha : p.async=false) (stage : ℕ)
    (d : TwiddleGeneralTableDomain p stage) (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf)
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FsbTableRawSyncPrefix p ins T a b rst) (ht : t≤T) :
    ((twiddleGeneralRunStreams (tgTableStageContext p stage plan q o) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=tgDataWidth p},delayed (tgTableLatency p) 0 (fsbTableRawA p a b rst) t⟩ ∧
    ((twiddleGeneralRunStreams (tgTableStageContext p stage plan q o) ins T)[1]?.bind (·[t]?)).getD none=
      some (fsbTableRawOutput p stage q o a b rst t) := by
  let c := tgTableStageContext p stage plan q o
  let ins' := tgtResetInputs ins T rst
  have he := tgtTableRun_syncTV (twiddleGeneralTableStageP p stage) (by simpa [twiddleGeneralTableStageP] using ha)
    plan q o ins T (fun s => ⟨{w:=tgDataWidth p},a s⟩)
    (fun s => ⟨{w:=tgDataWidth p},b s⟩) rst H.aPresent H.bPresent H.resetPresent
  change twiddleGeneralRunStreams c ins T=twiddleGeneralRunStreams c ins' T at he
  have hn : FsbTableRawPrefix p ins' T a b rst := fsbTableRaw_normalized p ins T a b rst H
  have hA := fsbTableRaw_expand1_A p ha stage d plan hp storage q o ins' T t a b rst hn ht
  have hB := fsbTableRaw_convert_value p ha stage d plan hp storage q o ins' T t a b rst hn ht
  have hca : (tgTableStageContext p stage plan q o).p.async = false := by
    simpa [tgTableStageContext, twiddleGeneralTableContext, twiddleGeneralTableStageP] using ha
  rw [he]
  constructor
  · simpa [twiddleGeneralRunStreams,hca,tgAt,tgNone,run_sample_default,c] using hA
  · simpa [twiddleGeneralRunStreams,hca,tgAt,tgNone,run_sample_default,c] using hB

end Casper.Blocks
