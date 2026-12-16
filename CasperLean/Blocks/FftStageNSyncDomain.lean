/- Unified synchronous source-stage domain and branch-selected observables. -/
import CasperLean.Blocks.FftStageNSyncDistPassStartup
import CasperLean.Blocks.FftStageNSyncDistTwoStartup
import CasperLean.Blocks.FftStageNSyncDistTableOutput
import CasperLean.Blocks.FftStageNSyncBramPassOutput
import CasperLean.Blocks.FftStageNSyncBramTwoStartup
import CasperLean.Blocks.FftStageNSyncBramTableUnified

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Exactly the six already-proved source stage domains. BRAM cases carry the
selected real bank word and the original replication-tree constraints. -/
inductive FftStageNSyncDomain (p : FftStageNP) : Prop where
  | distPass : FftStageNSyncDistPassDomain p → FftStageNSyncDomain p
  | bramPass : (word : ℕ) → FftStageNSyncBramPassDomain p word → FftStageNSyncDomain p
  | distTwo : FftStageNSyncDistTwoDomain p → FftStageNSyncDomain p
  | bramTwo : (word : ℕ) → FftStageNSyncBramTwoDomain p word → FftStageNSyncDomain p
  | distTable : FftStageNSyncDistTableDomain p → FftStageNSyncDomain p
  | bramTable : (word : ℕ) → FftStageNSyncBramTableDomain p word → FftStageNSyncDomain p

/-- Present physical packed words and Boolean sync. Only a table-stage A word
requires fit: its real scalar multiplier path includes the unmasked bypass. -/
structure FftStageNSyncPrefix (p : FftStageNP) (ins : Array (Array (Option TV))) (T : ℕ)
    (x y : ℕ → ℕ) (rst : ℕ → Bool) : Prop where
  aPresent : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},x s⟩
  bPresent : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},y s⟩
  resetPresent : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s))
  aFit : 3≤p.FFTStage → ∀ s≤T, x s<2^(fsdPackedWidth p)

/-- The source stage output chosen by its actual stage number and RAM mask. -/
def fsnOutput (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ) : TV :=
  if p.FFTStage=1 then
    if fftStageNUsesBram p then fsbPassOutput p q o x y shift rst t port
    else fsdPassOutput p q o x y shift rst t port
  else if p.FFTStage=2 then
    if fftStageNUsesBram p then fsbTwoOutput p q o x y shift rst t port
    else fsdTwoOutput p q o x y shift rst t port
  else if fftStageNUsesBram p then fsbTableOutput p q o x y shift rst t port
    else fsdTableOutput p q o x y shift rst t port

def fsnOutputWidth (p : FftStageNP) : ℕ :=
  2*p.nInputs*(p.inputBitWidth+if p.bitgrowth then 1 else 0)

def fsnSyncSource (p : FftStageNP) (rst : ℕ → Bool) : ℕ → Bool :=
  if fftStageNUsesBram p then fsbSync p rst else fsdSync p rst

def fsnSyncLatency (p : FftStageNP) : ℕ :=
  if p.FFTStage=1 then butterflySyncLatency (fftStageNButterfly p)
  else if p.FFTStage=2 then butterflyStageTwoLatency (fftStageNButterfly p)+butterflySyncLatency (fftStageNButterfly p)
  else butterflyGeneralTableTotalLatency (fftStageNButterfly p)

def fsnSync (p : FftStageNP) (rst : ℕ → Bool) : ℕ → Bool :=
  delayed (fsnSyncLatency p) false (fsnSyncSource p rst)

def fsnChildFlags (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : ℕ :=
  if p.FFTStage=1 then
    if fftStageNUsesBram p then fsbPassChildFlags p q o x y shift rst t
    else fsdPassChildFlags p q o x y shift rst t
  else if p.FFTStage=2 then
    if fftStageNUsesBram p then fsbTwoChildFlags p q o x y shift rst t
    else fsdTwoChildFlags p q o x y shift rst t
  else if fftStageNUsesBram p then fsbTableFlags p q o x y shift rst t
    else fsdTableChildFlags p q o x y shift rst t

def fsnFlags (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift ext : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : ℕ :=
  delayed 1 0 (fun s =>
    if fftStageNUsesBram p then fsbOrBits p.nInputs (fsnChildFlags p q o x y shift rst s) (ext s)
    else fsdFlagOr p.nInputs (fsnChildFlags p q o x y shift rst s) (ext s)) t

/-- Each branch binds actual generated children; no library oracle is assumed. -/
theorem fftStageN_sync_success (p : FftStageNP) (d : FftStageNSyncDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o) :
    ∃ nl, fftStageN p=.ok nl := by
  cases d with
  | distPass h => exact ⟨_,fftStageN_sync_dist_pass_generate p h q o hq ho⟩
  | bramPass word h => exact ⟨_,fftStageN_sync_bram_pass_generate p word h q o hq ho⟩
  | distTwo h => exact ⟨_,fftStageN_sync_dist_two_generate p h q o hq ho⟩
  | bramTwo word h => exact ⟨_,fftStageN_sync_bram_two_generate p word h q o hq ho⟩
  | distTable h => exact ⟨_,fftStageN_sync_dist_table_generate p h q o hq ho⟩
  | bramTable word h => exact ⟨_,fftStageN_sync_bram_table_generate p word h q o hq ho⟩

theorem fftStageN_sync_domain_bounds (p : FftStageNP) (d : FftStageNSyncDomain p) :
    0<p.nInputs ∧ 0<p.inputBitWidth ∧ 1≤p.FFTStage ∧ p.FFTStage≤p.FFTSize := by
  cases d with
  | distPass h => exact ⟨h.inputs_pos,h.input_width_pos,by rw [h.stage_one],by rw [h.stage_one]; exact h.fft_pos⟩
  | bramPass _ h => exact ⟨h.data.inputsPositive,h.data.widthPositive,by rw [h.stage_one],by rw [h.stage_one]; exact h.fft_size⟩
  | distTwo h => exact ⟨h.inputs_pos,h.input_width_pos,by rw [h.stage_two]; omega,by rw [h.stage_two]; exact h.fft_min⟩
  | bramTwo _ h => exact ⟨h.data.inputsPositive,h.data.widthPositive,by rw [h.stage_two]; omega,by rw [h.stage_two]; exact h.fft_size⟩
  | distTable h => exact ⟨h.inputs_pos,h.input_width_pos,by have := h.stage_lower; omega,h.stage_upper⟩
  | bramTable _ h => exact ⟨h.data.inputsPositive,h.data.widthPositive,by have := h.stage_lower; omega,h.stage_upper⟩

end Casper.Blocks
