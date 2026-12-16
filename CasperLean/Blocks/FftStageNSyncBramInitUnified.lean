/- Source-selected initialized BRAM-stage data suffix, with a concrete
resolved source matrix binding and no numerical translation assumption. -/
import CasperLean.Blocks.FftStageNSyncBramInitTableAfter
import CasperLean.Blocks.FftStageNSyncBramSourceBinding
import CasperLean.Blocks.FftStageNSyncDomain

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The three supported synchronous BRAM-stage source branches, retaining the
actual chosen word, RAM validity, and each branch's original constraints. -/
inductive FftStageNSyncBramInitDomain (p : FftStageNP) (word : ℕ) : Prop where
  | pass : FftStageNSyncBramPassDomain p word → FftStageNSyncBramInitDomain p word
  | two : FftStageNSyncBramTwoDomain p word → FftStageNSyncBramInitDomain p word
  | table : FftStageNSyncBramTableDomain p word → FftStageNSyncBramInitDomain p word

/-- The real source-selected latency after memory initialization has washed out. -/
def fsbInitSourceCutoff (p : FftStageNP) : ℕ :=
  if p.FFTStage=1 then fsbInitPassCutoff p
  else if p.FFTStage=2 then fsbInitTwoCutoff p
  else fsbInitTableCutoff p

/-- Actual physical data ports agree with the original generated zero-resolved
stage after the source-selected memory and butterfly cutoff. The synchronized
prefix requires a fitted A word only for table stages, never for RAM startup. -/
theorem fftStageNSyncBramInit_sem_data_after (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramInitDomain p word) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSBStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t≤T) (hp : port<2) (hc : fsbInitSourceCutoff p≤t) :
    ((Netlist.sem fuel (.ok (fftStageNSyncBramInitGraph p word init).clean) ins T)[port]?.bind
      (·[t]?)).getD none=
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none := by
  cases d with
  | pass d =>
    have H' : FftStageNSyncBramPassPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent⟩
    apply fftStageNSyncBramInitPass_sem_data_after p word d init q o hq ho fuel T t port ins x y shift rst
      H' tyShift hsw hshift hv ht hp
    simpa [fsbInitSourceCutoff,d.stage_one] using hc
  | two d =>
    have H' : FftStageNSyncBramTwoPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent⟩
    apply fftStageNSyncBramInitTwo_sem_data_after p word d init q o hq ho fuel T t port ins x y shift rst
      H' tyShift hsw hshift hv ht hp
    simpa [fsbInitSourceCutoff,d.stage_two] using hc
  | table d =>
    have H' : FftStageNSyncBramPrefix p ins T x y rst :=
      ⟨H.aPresent,H.bPresent,H.resetPresent,H.aFit d.stage_lower⟩
    apply fftStageNSyncBramInitTable_sem_data_after p word d init q o hq ho fuel T t port ins x y shift rst
      H' tyShift hsw hshift hv ht hp
    have h1 : p.FFTStage≠1 := by have := d.stage_lower; omega
    have h2 : p.FFTStage≠2 := by have := d.stage_lower; omega
    simpa [fsbInitSourceCutoff,h1,h2] using hc

/-- The same late physical agreement for the concrete source suffix bound to
its resolved matrix columns. The matrix is explicit; this result does not
assert how MATLAB's numerical translator produces it. -/
theorem fftStageNSyncBramSourceBound_sem_data_after (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramInitDomain p word) (out : BusSpramTranslationOutput)
    (hcols : out.columns=busSpramZeroCount (fftStageNBramParams p) word)
    (hrows : out.rows=fftStageNDepth p) (hn : 0<out.columns)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSBStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t≤T) (hp : port<2) (hcut : fsbInitSourceCutoff p≤t) :
    ((Netlist.sem fuel (.ok (fsbRaw (fftStageNSyncBramSourceBound p word out hcols)).clean) ins T)[port]?.bind
      (·[t]?)).getD none=
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none := by
  rw [fftStageNSyncBramSourceBound_eq p word out hcols hrows hn]
  exact fftStageNSyncBramInit_sem_data_after p word d (fsbSourceInit p word out hcols)
    q o hq ho fuel T t port ins x y shift rst H tyShift hsw hshift hv ht hp hcut

end Casper.Blocks
