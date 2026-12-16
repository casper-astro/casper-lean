/- Source-generated initialized stage domains for the actual biplex parent.
Each reached BRAM stage carries a real layout/translation execution, such as
one constructed from the proved packing callbacks. No child semantics or
numerical zero equality is assumed. -/
import CasperLean.Blocks.BiplexCoreInitGraph
import CasperLean.Blocks.FftStageNSyncBramSourceZero

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Only a reached source-selected BRAM stage needs an initializer execution. -/
def BciSourceIndex (p : BiplexCoreP) (k : ℕ) : Prop :=
  1≤k ∧ k≤p.FFTSize ∧ fftStageNUsesBram (biplexCoreStageParams p k)=true
instance (p : BiplexCoreP) (k : ℕ) : Decidable (BciSourceIndex p k) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Actual successful source translation executions; their row/column and
success fields may all be derived by the packing constructors. The numerical
callbacks themselves are not replaced by arbitrary child functions. -/
structure BiplexCoreInitSourcePlan (p : BiplexCoreP) where
  stage : ∀ k, BciSourceIndex p k → FftStageNBramSourceExecution (biplexCoreStageParams p k)

private theorem source_bits_pos (p : FftStageNP) (e : FftStageNBramSourceExecution p) :
    0<busSpramZeroBits (fftStageNBramParams p) := by
  simp only [busSpramZeroBits,fftStageNBramParams,List.map_replicate,List.sum_replicate]
  exact Nat.mul_pos (Nat.mul_pos (by omega) e.inputsPositive) e.widthPositive

/-- The selected parent bank width is the original source loop's final width. -/
def bciSourceWords (p : BiplexCoreP) (plan : BiplexCoreInitSourcePlan p) (k : ℕ) : ℕ :=
  if hk : BciSourceIndex p k then (plan.stage k hk).final.word else 0

/-- Concrete source execution proves the same selected word used by the
existing source parameter domain, including its replication-tree obligations. -/
theorem bciSourceWords_selected (p : BiplexCoreP) (plan : BiplexCoreInitSourcePlan p)
    (k : ℕ) (hk : BciSourceIndex p k) :
    busSpramWordSize? (fftStageNBramParams (biplexCoreStageParams p k)).depth
      (busSpramZeroBits (fftStageNBramParams (biplexCoreStageParams p k)))
      (fftStageNBramParams (biplexCoreStageParams p k)).optimization=some (bciSourceWords p plan k) := by
  let e := plan.stage k hk
  have he := busSpramSourceLayout_selected (fftStageNDepth (biplexCoreStageParams p k)) _ "Speed"
    e.translate (source_bits_pos _ e) e.capacity e.shape e.final e.success
  simpa only [bciSourceWords,hk,↓reduceDIte,e,fftStageNBramParams] using he

private theorem domain_word (p : FftStageNP) (d : FftStageNSyncDomain p) (word : ℕ)
    (hw : fftStageNUsesBram p=true →
      busSpramWordSize? (fftStageNBramParams p).depth (busSpramZeroBits (fftStageNBramParams p))
        (fftStageNBramParams p).optimization=some word) : FftStageNSyncInitDomain p word := by
  cases d with
  | distPass h => exact .distPass h
  | distTwo h => exact .distTwo h
  | distTable h => exact .distTable h
  | bramPass old h =>
    have he : old=word := Option.some.inj (h.data.selectedWord.symm.trans (hw h.use_bram))
    subst old
    exact .bramPass h
  | bramTwo old h =>
    have he : old=word := Option.some.inj (h.data.selectedWord.symm.trans (hw h.use_bram))
    subst old
    exact .bramTwo h
  | bramTable old h =>
    have he : old=word := Option.some.inj (h.data.selectedWord.symm.trans (hw h.use_bram))
    subst old
    exact .bramTable h

/-- Source parameter closure supplies the initialized-parent domain at the
actual callback-selected words. Existing fanout/Float tree premises are kept
by equality of the selected words, not silently discharged or changed. -/
theorem biplexCoreInitSource_domain (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (plan : BiplexCoreInitSourcePlan p) : BiplexCoreInitDomain p (bciSourceWords p plan) := by
  refine ⟨d,?_⟩
  intro k hk hN
  apply domain_word _ (biplexCore_sync_stage_domain p d k hk hN)
  intro hb
  exact bciSourceWords_selected p plan k ⟨hk,hN,hb⟩

/-- Source output columns are exactly the bank count of the actual selected
stage, proved from the real successful architecture loop. -/
theorem bciSourceExecution_columns (p : FftStageNP) (e : FftStageNBramSourceExecution p) :
    (busSpramSourceFinalOutput e.final).columns=busSpramZeroCount (fftStageNBramParams p) e.final.word :=
  (busSpramSourceFinalOutput_spec (fftStageNDepth p) _ "Speed" e.translate
    (source_bits_pos p e) e.capacity e.shape e.final e.success).2.2.1

/-- The source's accepted layout contains at least one bank. -/
theorem bciSourceExecution_nonempty (p : FftStageNP) (e : FftStageNBramSourceExecution p) :
    0<(busSpramSourceFinalOutput e.final).columns :=
  (busSpramSourceFinalOutput_spec (fftStageNDepth p) _ "Speed" e.translate
    (source_bits_pos p e) e.capacity e.shape e.final e.success).2.2.2.1

/-- Actual translated source columns bound to each bank's UserData. Outside
reached BRAM stages, this value is unused and does not replace any generator. -/
def bciSourceInits (p : BiplexCoreP) (plan : BiplexCoreInitSourcePlan p) (k : ℕ) : ℕ → Ty → List ℕ :=
  if hk : BciSourceIndex p k then
    let e := plan.stage k hk
    fsbSourceInit (biplexCoreStageParams p k) e.final.word (busSpramSourceFinalOutput e.final)
      (bciSourceExecution_columns _ e)
  else fun _ _ => []

/-- Complete actual source-resolved BRAM stage generation, or the unchanged
original distributed stage. Every original source child runner is retained. -/
def bciSourceStage (p : BiplexCoreP) (plan : BiplexCoreInitSourcePlan p) (k : ℕ) :
    Except String (Netlist FSN) :=
  if hk : BciSourceIndex p k then
    .ok (fsbRaw (fftStageNSyncBramSourceGenerated (biplexCoreStageParams p k) (plan.stage k hk))).clean
  else fftStageN (biplexCoreStageParams p k)

/-- The source-generated stage is exactly the actual initialized child used
by the parent recurrence, including its original cleaned graph and payload. -/
theorem bciSourceStage_eq_init (p : BiplexCoreP) (plan : BiplexCoreInitSourcePlan p)
    (k : ℕ) (hk : 1≤k) (hN : k≤p.FFTSize) :
    bciSourceStage p plan k=
      fsnInitStage (biplexCoreStageParams p k) (bciSourceWords p plan k) (bciSourceInits p plan k) := by
  cases hb : fftStageNUsesBram (biplexCoreStageParams p k)
  · have hh : ¬BciSourceIndex p k := by simp [BciSourceIndex,hb]
    simp [bciSourceStage,fsnInitStage,hh,hb]
  · have hh : BciSourceIndex p k := ⟨hk,hN,hb⟩
    let e := plan.stage k hh
    simp only [bciSourceStage,bciSourceWords,bciSourceInits,hh,↓reduceDIte,fsnInitStage,hb,↓reduceIte]
    rw [fftStageNSyncBramSourceGenerated_eq,fftStageNSyncBramSourceBound_eq _ _ _ _ e.rows
      (bciSourceExecution_nonempty _ e)]
    rfl

end Casper.Blocks
