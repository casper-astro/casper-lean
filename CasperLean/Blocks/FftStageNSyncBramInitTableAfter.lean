/- Initialized table-stage data agree after actual memory and butterfly latencies. -/
import CasperLean.Blocks.FftStageNSyncBramInitTableCausality

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- At every settled input clock the actual frame splitter recovers the
ordinary fitted stage operands, even if earlier initialized words overflowed. -/
theorem fsbInitTable_fields_after (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTableDomain p word) (init : ℕ → Ty → List ℕ)
    (ins : Array FSBStream) (T s : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramPrefix p ins T x y rst) (hs : s≤T) (hc : fsbInitCutoff p ≤ s) :
    fsbTableRawA (butterflyTwiddleParams (fftStageNButterfly p))
      (fsbInitSecond p word init ins T) (fsbInitBypass p word init ins T x rst) (fsbSync p rst) s=
        fsbDataA p x y rst s ∧
    fsbTableRawB (butterflyTwiddleParams (fftStageNButterfly p))
      (fsbInitSecond p word init ins T) (fsbInitBypass p word init ins T x rst) (fsbSync p rst) s=
        fsbDataB p x y rst s := by
  have he := fsbInitData_after p word d.data init ins T x y rst
    H.aPresent H.bPresent H.resetPresent s hs hc
  have ha : fsbInitSecond p word init ins T s < 2^(tgDataWidth (butterflyTwiddleParams (fftStageNButterfly p))) := by
    rw [he.1]
    simpa [butterflyTwiddleParams,fftStageNButterfly,tgDataWidth,fsdPackedWidth] using fsbDataA_fit p x y rst s
  have hb : fsbInitBypass p word init ins T x rst s < 2^(tgDataWidth (butterflyTwiddleParams (fftStageNButterfly p))) := by
    rw [he.2]
    simpa [butterflyTwiddleParams,fftStageNButterfly,tgDataWidth,fsdPackedWidth] using
      fsbDataB_fit p x y rst T s hs H.aFit
  have hf := fsbTableRaw_fields_fitted (butterflyTwiddleParams (fftStageNButterfly p))
    (by simpa [butterflyTwiddleParams,fftStageNButterfly] using d.data.sync)
    (fsbInitSecond p word init ins T) (fsbInitBypass p word init ins T x rst) (fsbSync p rst) s ha hb
  simpa [he.1,he.2] using hf

/-- Both real table-twiddle operands agree after their actual coefficient,
multiplier, and conversion delays have passed a settled memory sample. -/
theorem fsbInitTableOperand_after (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTableDomain p word) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf) (ins : Array FSBStream) (T t : ℕ)
    (x y : ℕ → ℕ) (rst : ℕ → Bool) (H : FftStageNSyncBramPrefix p ins T x y rst)
    (ht : t≤T) (hc : fsbInitCutoff p+butterflyGeneralTableLatency (fftStageNButterfly p)≤t) :
    fsbInitTableA p word init ins T x rst t=fsbTableA p x y rst t ∧
    fsbInitTableB p word init q o ins T x rst t=fsbTableB p q o x y rst t := by
  let bp := fftStageNButterfly p
  let tp := butterflyTwiddleParams bp
  let L := butterflyGeneralTableLatency bp
  have htlat : L≤t := by dsimp [L,bp] at *; omega
  have hs : fsbInitCutoff p≤t-L := by dsimp [L,bp] at *; omega
  have hf := fsbInitTable_fields_after p word d init ins T (t-L) x y rst H (by omega) hs
  have hb : ∀ s, fsbInitCutoff p ≤ s → s≤T →
      (fsbTableRawBTV tp (fsbInitSecond p word init ins T)
        (fsbInitBypass p word init ins T x rst) (fsbSync p rst) s).bits =
      (fsbPackedB p x y rst s).bits := by
    intro s hsc hst
    exact (fsbInitTable_fields_after p word d init ins T s x y rst H hst hsc).2
  have hout := fsbTable_suffix tp p.FFTStage q o
    (fsbTableRawBTV tp (fsbInitSecond p word init ins T) (fsbInitBypass p word init ins T x rst) (fsbSync p rst))
    (fsbPackedB p x y rst) (fsbSync p rst) (fsbInitCutoff p) T t hb ht
    (by simpa [tp,L,bp,butterflyGeneralTableLatency] using hc)
  constructor
  · simpa [fsbInitTableA,fsbTableA,butterflyGeneralTableA,fsbPackedA,delayed,htlat,L,bp] using hf.1
  · simpa [fsbInitTableB,fsbTableRawOutput,fsbTableB,butterflyGeneralTableB,tp,bp] using congrArg TV.bits hout

/-- The complete table-stage cutoff includes both memory tours, all table
latencies and the source-selected butterfly arithmetic registers. -/
def fsbInitTableCutoff (p : FftStageNP) : ℕ :=
  fsbInitPassCutoff p+butterflyGeneralTableLatency (fftStageNButterfly p)

/-- The exact alternate and zero-initialized table outputs agree after the
physical cutoff, for every supported growth/static/dynamic mode. -/
theorem fsbInitTableOutput_after (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTableDomain p word) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf) (ins : Array FSBStream) (T t port : ℕ)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (H : FftStageNSyncBramPrefix p ins T x y rst)
    (ht : t≤T) (hc : fsbInitTableCutoff p≤t) :
    fsbInitTableOutput p word init q o ins T x shift rst t port =
      fsbTableOutput p q o x y shift rst t port := by
  let C := fsbInitCutoff p+butterflyGeneralTableLatency (fftStageNButterfly p)
  have ha : ∀ s, C ≤ s → s≤T →
      fsbInitTableA p word init ins T x rst s=fsbTableA p x y rst s := by
    intro s hs hst
    exact (fsbInitTableOperand_after p word d init q o ins T s x y rst H hst hs).1
  have hb : ∀ s, C ≤ s → s≤T →
      fsbInitTableB p word init q o ins T x rst s=fsbTableB p q o x y rst s := by
    intro s hs hst
    exact (fsbInitTableOperand_after p word d init q o ins T s x y rst H hst hs).2
  cases hg : p.bitgrowth
  · cases hh : p.hardcodeShifts
    · have hc' : C+butterflyPassAddL (fftStageNButterfly p)+1+
          (fftStageNButterfly p).convLatency≤t := by
        simp [fsbInitTableCutoff,fsbInitPassCutoff,hg,hh] at hc
        dsimp [C]; omega
      have he := fsbInitDynamic_suffix (fftStageNButterfly p) q o
        (fun s => shift s/2^(p.FFTStage-1)%2)
        (fsbInitTableA p word init ins T x rst) (fsbInitTableB p word init q o ins T x rst)
        (fsbTableA p x y rst) (fsbTableB p q o x y rst) C T t ha hb ht hc'
      simp [fsbInitTableOutput,fsbTableOutput,fsbInitTableData,fsbTableData,hg,hh,he]
    · have hc' : C+butterflyPassAddL (fftStageNButterfly p)+
          (fftStageNButterfly p).convLatency≤t := by
        simp [fsbInitTableCutoff,fsbInitPassCutoff,hg,hh] at hc
        dsimp [C]; omega
      have he := fsbInitStatic_suffix (fftStageNButterfly p) q o
        (fsbInitTableA p word init ins T x rst) (fsbInitTableB p word init q o ins T x rst)
        (fsbTableA p x y rst) (fsbTableB p q o x y rst) C T t ha hb ht hc'
      simp [fsbInitTableOutput,fsbTableOutput,fsbInitTableData,fsbTableData,hg,hh,he]
  · have hc' : C+butterflyPassAddL (fftStageNButterfly p)+
        (fftStageNButterfly p).convLatency≤t := by
      simp [fsbInitTableCutoff,fsbInitPassCutoff,hg] at hc
      dsimp [C]; omega
    have he := fsbInitGrowth_suffix (fftStageNButterfly p) q o
      (fsbInitTableA p word init ins T x rst) (fsbInitTableB p word init q o ins T x rst)
      (fsbTableA p x y rst) (fsbTableB p q o x y rst) C T t ha hb ht hc'
    simp [fsbInitTableOutput,fsbTableOutput,fsbInitTableData,fsbTableData,hg,he]

/-- Actual physical table-stage data agree after initialized memory washout
and all source-selected child latencies, without any startup-word fit premise. -/
theorem fftStageNSyncBramInitTable_sem_data_after (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTableDomain p word) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSBStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t≤T) (hp : port<2) (hc : fsbInitTableCutoff p≤t) :
    ((Netlist.sem fuel (.ok (fftStageNSyncBramInitGraph p word init).clean) ins T)[port]?.bind
      (·[t]?)).getD none=
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none := by
  rw [fftStageNSyncBramInitTable_sem_data p word d init q o hq ho fuel T t port ins x y shift rst
      H tyShift hsw hshift hv ht hp,
    fftStageN_sync_bram_table_sem_data p word d q o hq ho fuel T ins x y shift rst
      H tyShift hsw hshift hv t port ht hp,
    fsbInitTableOutput_after p word d init q o ins T t port x y shift rst H ht hc]

end Casper.Blocks
