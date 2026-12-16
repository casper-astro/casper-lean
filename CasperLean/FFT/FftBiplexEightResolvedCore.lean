/- The source eight-point biplex core with only stage three's shared cosine image resolved. -/
import CasperLean.FFT.FftBiplexEightResolvedStageGraph
import CasperLean.FFT.FftBiplexEightResolvedNumericDft
import CasperLean.Blocks.BiplexCoreStageSourceProofs
import CasperLean.Blocks.BiplexCoreSyncStageBridge
import CasperLean.Blocks.FftBiplexCoreInputs

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- Select the original generated children at stages one and two, and the
declared resolved child at stage three. The fallback is outside the proved
source domain. -/
def fftBiplexEightResolvedChild (k : ℕ) : Netlist FSN :=
  if k=3 then fftBiplexEightResolvedStage
  else match fftStageN (biplexCoreStageParams (fftBiplexCoreParams fftBiplexEightP) k) with
    | .ok nl => nl
    | .error _ => fftBiplexEightResolvedStage

def fftBiplexEightResolvedStageSource (k : ℕ) : Except String (Netlist FSN) :=
  if k=3 then .ok fftBiplexEightResolvedStage
  else fftStageN (biplexCoreStageParams (fftBiplexCoreParams fftBiplexEightP) k)

theorem fftBiplexEightResolved_stage_table_domain :
    FftStageNSyncDistTableDomain fftBiplexEightResolvedStageP := by
  constructor <;> decide

/-- A total selection of the source's original successful children. -/
def fftBiplexEightStockChild (k : ℕ) : Netlist FSN :=
  match fftStageN (biplexCoreStageParams (fftBiplexCoreParams fftBiplexEightP) k) with
  | .ok nl => nl
  | .error _ => fftBiplexEightResolvedStage

theorem fftBiplexEight_stock_child (k : ℕ) (hk : 1≤k) (hN : k≤3) :
    fftStageN (biplexCoreStageParams (fftBiplexCoreParams fftBiplexEightP) k)=
      .ok (fftBiplexEightStockChild k) := by
  obtain ⟨nl,hnl⟩ := biplexCore_sync_child_success
    (fftBiplexCoreParams fftBiplexEightP) fftBiplexEight_core_domain
    .roundInf .saturate rfl rfl k hk (by change k≤3; exact hN)
  simp [fftBiplexEightStockChild,hnl]

/-- The actual original first two stage generators are successful, while the
resolved third child is selected explicitly. -/
theorem fftBiplexEightResolved_stage_source (k : ℕ) (hk : 1≤k) (hN : k≤3) :
    fftBiplexEightResolvedStageSource k=.ok (fftBiplexEightResolvedChild k) := by
  by_cases h3 : k=3
  · simp [fftBiplexEightResolvedStageSource,fftBiplexEightResolvedChild,h3]
  · have hg := biplexCore_sync_child_success
      (fftBiplexCoreParams fftBiplexEightP) fftBiplexEight_core_domain
      .roundInf .saturate rfl rfl k hk (by change k≤3; exact hN)
    obtain ⟨nl,hnl⟩ := hg
    simp [fftBiplexEightResolvedStageSource,fftBiplexEightResolvedChild,h3,hnl]

/-- The real source parent constructor, retaining the original stage wrappers,
order, wires, names and cleanup. -/
def fftBiplexEightResolvedCore : Except String (Netlist BiplexNode) :=
  biplexCoreStageSource (fftBiplexCoreParams fftBiplexEightP)
    fftBiplexEightResolvedStageSource

theorem fftBiplexEightResolved_core_generate :
    fftBiplexEightResolvedCore=.ok
      (biplexCoreRaw (fftBiplexCoreParams fftBiplexEightP)
        (biplexCoreBoundStages (fftBiplexCoreParams fftBiplexEightP)
          fftBiplexEightResolvedChild)) := by
  exact biplexCoreStageSource_generate _ _ _
    fftBiplexEight_core_domain.inputs_pos fftBiplexEight_core_domain.fft_min
    (by decide) (by decide) fftBiplexEight_core_domain.bram_text
    (by intro k hk hN; apply fftBiplexEightResolved_stage_source k hk; change k≤3 at hN; exact hN)

theorem fftBiplexEightResolved_core_run_domain :
    FftBiplexCoreSourceRunDomain fftBiplexEightP fftBiplexEightResolvedCore := by
  exact fftBiplexStageSource_runDomain fftBiplexEightP fftBiplexEight_run_domain
    fftBiplexEightResolvedStageSource fftBiplexEightResolvedChild
    fftBiplexEight_core_domain
    (by intro k hk hN; apply fftBiplexEightResolved_stage_source k hk; change k≤3 at hN; exact hN)

theorem fftBiplexEightResolved_run_domain :
    FftBiplexCoreSourceRunDomain fftBiplexEightP fftBiplexEightResolvedCore :=
  fftBiplexEightResolved_core_run_domain

/-- The resolved parent uses the source's exact first-stage drawing. -/
theorem fftBiplexEightResolved_stage_one (ins : Array BcsStream) (T : ℕ) :
    bcsStageOutputs (fftBiplexCoreParams fftBiplexEightP)
      fftBiplexEightResolvedChild ins T 1 =
      biplexCoreSyncStageOutputs (fftBiplexCoreParams fftBiplexEightP) ins T 1 := by
  have he : bcsStageOutputs (fftBiplexCoreParams fftBiplexEightP)
      fftBiplexEightResolvedChild ins T 1 =
      bcsStageOutputs (fftBiplexCoreParams fftBiplexEightP)
        fftBiplexEightStockChild ins T 1 := by
    rfl
  rw [he]
  exact bcsStageOutputs_eq_sync _ fftBiplexEight_core_domain .roundInf .saturate
    rfl rfl fftBiplexEightStockChild
    (by intro j hj; apply fftBiplexEight_stock_child (j+1) (by omega); change j<3 at hj; omega)
    ins T 1 (by omega) (by decide)

/-- The resolved parent also uses the source's exact second-stage drawing and
receives its actual bit-accurate four-port output. -/
theorem fftBiplexEightResolved_stage_two (ins : Array BcsStream) (T : ℕ) :
    bcsStageOutputs (fftBiplexCoreParams fftBiplexEightP)
      fftBiplexEightResolvedChild ins T 2 =
      biplexCoreSyncStageOutputs (fftBiplexCoreParams fftBiplexEightP) ins T 2 := by
  have he : bcsStageOutputs (fftBiplexCoreParams fftBiplexEightP)
      fftBiplexEightResolvedChild ins T 2 =
      bcsStageOutputs (fftBiplexCoreParams fftBiplexEightP)
        fftBiplexEightStockChild ins T 2 := by
    rfl
  rw [he]
  exact bcsStageOutputs_eq_sync _ fftBiplexEight_core_domain .roundInf .saturate
    rfl rfl fftBiplexEightStockChild
    (by intro j hj; apply fftBiplexEight_stock_child (j+1) (by omega); change j<3 at hj; omega)
    ins T 2 (by omega) (by decide)

/-- The resolved third child receives the original source stage-two streams,
including the unchanged overflow, sync and dynamic-shift wires. -/
def fftBiplexEightResolvedStageInputs (ins : Array BcsStream) (T : ℕ) : Array FSDStream :=
  fsnCascadeInputs (bcsStageOutputs (fftBiplexCoreParams fftBiplexEightP)
    fftBiplexEightResolvedChild ins T 2) T (fsdInput ins T 1)

theorem fftBiplexEightResolved_stage_three_inputs (ins : Array BcsStream) (T : ℕ) :
    fftBiplexEightResolvedStageInputs ins T =
      biplexCoreSyncInputs (fftBiplexCoreParams fftBiplexEightP) ins T 2 := by
  rw [fftBiplexEightResolvedStageInputs,fftBiplexEightResolved_stage_two]
  rfl

/-- The actual first two children establish every typed input required by the
resolved third child, at all clocks including the startup interval. -/
theorem fftBiplexEightResolved_stage_three_prefix
    (ins : Array BcsStream) (T : ℕ) (tyShift : Ty)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : BiplexCoreSyncInputPrefix (fftBiplexCoreParams fftBiplexEightP)
      ins T tyShift x y shift rst)
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams fftBiplexEightP) tyShift) :
    FftStageNSyncPrefix fftBiplexEightResolvedStageP
      (fftBiplexEightResolvedStageInputs ins T) T
      (biplexCoreSyncTrace (fftBiplexCoreParams fftBiplexEightP) .roundInf .saturate
        x y shift rst 2).a
      (biplexCoreSyncTrace (fftBiplexCoreParams fftBiplexEightP) .roundInf .saturate
        x y shift rst 2).b
      (biplexCoreSyncTrace (fftBiplexCoreParams fftBiplexEightP) .roundInf .saturate
        x y shift rst 2).sync := by
  rw [fftBiplexEightResolved_stage_three_inputs]
  exact (biplexCore_sync_inputs_prefix _ fftBiplexEight_core_domain
    .roundInf .saturate rfl rfl ins T tyShift x y shift rst H G 2 (by decide)).1

/-- The concrete physical four-port prefix feeds the source's original first
two stage graphs, with no bound on raw input bits. -/
theorem fftBiplexEightResolved_physical_core_prefix
    (x : Bool → ℕ → ℕ) (T t0 : ℕ) :
    BiplexCoreSyncInputPrefix (fftBiplexCoreParams fftBiplexEightP)
      (fbrCoreInputs fftBiplexEightP (fftBiplexEightInputs x T t0) T) T
      {w:=3} (x false) (x true) (fun _ => 0) (syncImpulse t0) := by
  have h := fbrCore_input_prefix fftBiplexEightP (fftBiplexEightInputs x T t0) T
    (by decide) (by decide) {w:=3} (fftBiplexEightValues x) (fun _ => 0)
    (syncImpulse t0) (fftBiplexEight_input_prefix x T t0)
  change BiplexCoreSyncInputPrefix (fftBiplexCoreParams fftBiplexEightP)
    (fbrCoreInputs fftBiplexEightP (fftBiplexEightInputs x T t0) T) T
    {w:=3} (fftBiplexEightResolvedInput x false) (fftBiplexEightResolvedInput x true)
      (fun _ => 0) (syncImpulse t0) at h
  rw [fftBiplexEightResolvedInput_eq x false,fftBiplexEightResolvedInput_eq x true] at h
  exact h

theorem fftBiplexEightResolved_stage_three_outputs (ins : Array BcsStream) (T : ℕ) :
    bcsStageOutputs (fftBiplexCoreParams fftBiplexEightP)
      fftBiplexEightResolvedChild ins T 3 =
      fftBiplexEightResolvedStage.run (fftBiplexEightResolvedStageInputs ins T) T := by
  change (List.range 4).toArray.map (fun k =>
    (fftBiplexEightResolvedStage.run (fftBiplexEightResolvedStageInputs ins T) T)[k]?.getD
      (Array.replicate (T+1) none)) = _
  have hs : (fftBiplexEightResolvedStage.run (fftBiplexEightResolvedStageInputs ins T) T).size=4 := by
    rw [fftBiplexEightResolvedStage_run]
    rfl
  apply Array.ext
  · simp [hs]
  · intro i hi hi'
    simp [hi']

/-- Actual finite-prefix parent execution, with the resolved third child and
unchanged physical source output order. -/
theorem fftBiplexEightResolved_core_sem (fuel : ℕ) (ins : Array BcsStream) (T : ℕ) :
    Netlist.sem fuel fftBiplexEightResolvedCore ins T =
      #[bcsAt (bcsStageOutputs (fftBiplexCoreParams fftBiplexEightP)
          fftBiplexEightResolvedChild ins T 3) T 3,
        bcsAt (bcsStageOutputs (fftBiplexCoreParams fftBiplexEightP)
          fftBiplexEightResolvedChild ins T 3) T 0,
        bcsAt (bcsStageOutputs (fftBiplexCoreParams fftBiplexEightP)
          fftBiplexEightResolvedChild ins T 3) T 1,
        bcsAt (bcsStageOutputs (fftBiplexCoreParams fftBiplexEightP)
          fftBiplexEightResolvedChild ins T 3) T 2] := by
  exact biplexCoreStageSource_sem _ _ _
    fftBiplexEight_core_domain.inputs_pos fftBiplexEight_core_domain.fft_min
    (by decide) (by decide) (by decide) fftBiplexEight_core_domain.bram_text
    (by intro k hk hN; apply fftBiplexEightResolved_stage_source k hk; change k≤3 at hN; exact hN)
    fuel ins T

end Casper.FFT
