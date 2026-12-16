/- Actual synchronous stage with distributed or source-resolved initialized RAM. -/
import CasperLean.Blocks.FftStageNSyncDistHistoryOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

/-- The six established source domains with the real BRAM word explicit. -/
inductive FftStageNSyncInitDomain (p : FftStageNP) (word : ℕ) : Prop where
  | distPass : FftStageNSyncDistPassDomain p → FftStageNSyncInitDomain p word
  | bramPass : FftStageNSyncBramPassDomain p word → FftStageNSyncInitDomain p word
  | distTwo : FftStageNSyncDistTwoDomain p → FftStageNSyncInitDomain p word
  | bramTwo : FftStageNSyncBramTwoDomain p word → FftStageNSyncInitDomain p word
  | distTable : FftStageNSyncDistTableDomain p → FftStageNSyncInitDomain p word
  | bramTable : FftStageNSyncBramTableDomain p word → FftStageNSyncInitDomain p word

theorem fsnInitDomain_sync (p : FftStageNP) (word : ℕ) (d : FftStageNSyncInitDomain p word) :
    FftStageNSyncDomain p := by
  cases d with
  | distPass h => exact .distPass h
  | bramPass h => exact .bramPass word h
  | distTwo h => exact .distTwo h
  | bramTwo h => exact .bramTwo word h
  | distTable h => exact .distTable h
  | bramTable h => exact .bramTable word h

theorem fsnInitDomain_bram (p : FftStageNP) (word : ℕ) (d : FftStageNSyncInitDomain p word)
    (hb : fftStageNUsesBram p=true) : FftStageNSyncBramInitDomain p word := by
  cases d with
  | distPass h => rw [h.distributed] at hb; contradiction
  | bramPass h => exact .pass h
  | distTwo h => rw [h.distributed] at hb; contradiction
  | bramTwo h => exact .two h
  | distTable h => rw [h.distributed] at hb; contradiction
  | bramTable h => exact .table h

theorem fsnInitDomain_dist (p : FftStageNP) (word : ℕ) (d : FftStageNSyncInitDomain p word)
    (hb : fftStageNUsesBram p=false) : FftStageNSyncDistHistoryDomain p := by
  cases d with
  | distPass h => exact .pass h
  | bramPass h => rw [h.use_bram] at hb; contradiction
  | distTwo h => exact .two h
  | bramTwo h => rw [h.use_bram] at hb; contradiction
  | distTable h => exact .table h
  | bramTable h => rw [h.use_bram] at hb; contradiction

/-- Exact existing distributed source stage, or the same source-stage graph
with explicit initialized bank semantics in the BRAM branch. -/
def fsnInitStage (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ) : Except String (Netlist FSN) :=
  if fftStageNUsesBram p then .ok (fftStageNSyncBramInitGraph p word init).clean else fftStageN p

def fsnInitCutoff (p : FftStageNP) : ℕ :=
  if fftStageNUsesBram p then fsbInitSourceCutoff p else 0

/-- Both actual stage data ports at or after its initialized-memory cutoff.
The source branch, original child runners and fixed finite prefix are retained. -/
theorem fsnInit_sem_data_after (p : FftStageNP) (word : ℕ) (d : FftStageNSyncInitDomain p word)
    (init : ℕ → Ty → List ℕ) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSBStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t≤T) (hp : port<2) (hc : fsnInitCutoff p≤t) :
    ((Netlist.sem fuel (fsnInitStage p word init) ins T)[port]?.bind (·[t]?)).getD none=
      some (fsnOutput p q o x y shift rst t port) := by
  have hbase := fftStageN_sync_sem_data p (fsnInitDomain_sync p word d) q o hq ho fuel T t port ins x y shift rst
    H tyShift hsw hshift hv ht hp
  cases hb : fftStageNUsesBram p
  · simpa [fsnInitStage,hb] using hbase
  · have hcut : fsbInitSourceCutoff p≤t := by simpa [fsnInitCutoff,hb] using hc
    have he := fftStageNSyncBramInit_sem_data_after p word (fsnInitDomain_bram p word d hb)
      init q o hq ho fuel T t port ins x y shift rst H tyShift hsw hshift hv ht hp hcut
    simpa [fsnInitStage,hb] using he.trans hbase

/-- The physical sync tag is retained on each real stage branch after the
initialized-memory cutoff; the earlier table carry remains outside this claim. -/
theorem fsnInit_sem_sync_after (p : FftStageNP) (word : ℕ) (d : FftStageNSyncInitDomain p word)
    (init : ℕ → Ty → List ℕ) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSBStream) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncPrefix p ins T x y rst) (ht : t≤T) (hc : fsnInitCutoff p≤t) :
    ((Netlist.sem fuel (fsnInitStage p word init) ins T)[3]?.bind (·[t]?)).getD none=
      some (syncTV (fsnSync p rst t)) := by
  have hbase := fftStageN_sync_sem_sync p (fsnInitDomain_sync p word d) q o hq ho fuel T t ins x y rst H ht
  cases hb : fftStageNUsesBram p
  · simpa [fsnInitStage,hb] using hbase
  · have hcut : fsbInitSourceCutoff p≤t := by simpa [fsnInitCutoff,hb] using hc
    have he := fftStageNSyncBramInit_sem_sync_after p word (fsnInitDomain_bram p word d hb)
      init q o hq ho fuel T t ins x y rst H ht hcut
    simpa [fsnInitStage,hb] using he.trans hbase

/-- The matching original source and every alternate initialized stage succeed;
no replacement library semantics or choice of output values is assumed. -/
theorem fsnInitStage_success (p : FftStageNP) (word : ℕ) (d : FftStageNSyncInitDomain p word)
    (init : ℕ → Ty → List ℕ) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o) :
    ∃ nl, fsnInitStage p word init=.ok nl := by
  cases hb : fftStageNUsesBram p
  · obtain ⟨nl,h⟩ := fftStageN_sync_success p (fsnInitDomain_sync p word d) q o hq ho
    exact ⟨nl,by simpa [fsnInitStage,hb] using h⟩
  · exact ⟨(fftStageNSyncBramInitGraph p word init).clean,by simp [fsnInitStage,hb]⟩

end Casper.Blocks
