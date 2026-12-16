/- All-cycle typed presence for composing arbitrary initialized stages. -/
import CasperLean.Blocks.FftStageNSyncInitHistory

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Exact initialized BRAM data output, selected by the original stage mask. -/
def fsbInitAnyOutput (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf) (ins : Array FSBStream) (T : ℕ)
    (x shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ) : TV :=
  if p.FFTStage=1 then fsbInitPassOutput p word init q o ins T x shift rst t port
  else if p.FFTStage=2 then fsbInitTwoOutput p word init q o ins T x shift rst t port
  else fsbInitTableOutput p word init q o ins T x shift rst t port

/-- Each actual initialized BRAM output exists on the finite typed prefix;
no condition is imposed on any initialized payload's raw bits. -/
theorem fsbInitAny_sem_data (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramInitDomain p word)
    (init : ℕ → Ty → List ℕ) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSBStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t≤T) (hp : port<2) :
    ((Netlist.sem fuel (.ok (fftStageNSyncBramInitGraph p word init).clean) ins T)[port]?.bind
      (·[t]?)).getD none=some (fsbInitAnyOutput p word init q o ins T x shift rst t port) := by
  cases d with
  | pass d =>
    have H' : FftStageNSyncBramPassPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent⟩
    simpa [fsbInitAnyOutput,d.stage_one] using
      fftStageNSyncBramInitPass_sem_data p word d init q o hq ho fuel T t port ins x y shift rst
        H' tyShift hsw hshift hv ht hp
  | two d =>
    have H' : FftStageNSyncBramTwoPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent⟩
    simpa [fsbInitAnyOutput,d.stage_two] using
      fftStageNSyncBramInitTwo_sem_data p word d init q o hq ho fuel T t port ins x y shift rst
        H' tyShift hsw hshift hv ht hp
  | table d =>
    have H' : FftStageNSyncBramPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent,H.aFit d.stage_lower⟩
    have h1 : p.FFTStage≠1 := by have := d.stage_lower; omega
    have h2 : p.FFTStage≠2 := by have := d.stage_lower; omega
    simpa [fsbInitAnyOutput,h1,h2] using
      fftStageNSyncBramInitTable_sem_data p word d init q o hq ho fuel T t port ins x y shift rst
        H' tyShift hsw hshift hv ht hp

private theorem fsnInit_field_fit (w bits port : ℕ) (hp : port<2) :
    Casper.field [w,w] bits port<2^w := by
  have h := Casper.field_lt [w,w] bits port
  interval_cases port <;> simpa using h

/-- The packed output is always fitted because its actual final splitter
masks each field, even when the earlier initial payload was unbounded. -/
theorem fsbInitAnyOutput_fit (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf) (ins : Array FSBStream) (T : ℕ)
    (x shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ) (hp : port<2) :
    (fsbInitAnyOutput p word init q o ins T x shift rst t port).bits<2^(fsnOutputWidth p) := by
  unfold fsbInitAnyOutput
  split_ifs <;>
    change Casper.field [fsbTableOutputWidth p,fsbTableOutputWidth p] _ port<2^(fsbTableOutputWidth p) <;>
    exact fsnInit_field_fit _ _ port hp

theorem fsbInitAnyOutput_ty (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf) (ins : Array FSBStream) (T : ℕ)
    (x shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ) :
    (fsbInitAnyOutput p word init q o ins T x shift rst t port).ty={w:=fsnOutputWidth p} := by
  unfold fsbInitAnyOutput
  split_ifs <;> rfl

/-- Both actual mixed-memory stage data ports have correct tags and fitted
words on every finite-prefix clock, including initialized startup. -/
theorem fsnInit_sem_data_present (p : FftStageNP) (word : ℕ) (d : FftStageNSyncInitDomain p word)
    (init : ℕ → Ty → List ℕ) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSBStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t≤T) (hp : port<2) :
    ∃ bits, bits<2^(fsnOutputWidth p) ∧
      ((Netlist.sem fuel (fsnInitStage p word init) ins T)[port]?.bind (·[t]?)).getD none=
        some ⟨{w:=fsnOutputWidth p},bits⟩ := by
  cases hb : fftStageNUsesBram p
  · let out := fsnOutput p q o x y shift rst t port
    have h := fftStageN_sync_sem_data p (fsnInitDomain_sync p word d) q o hq ho fuel T t port ins x y shift rst
      H tyShift hsw hshift hv ht hp
    refine ⟨out.bits,fsnOutput_fit p q o x y shift rst t port hp,?_⟩
    change ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=some out at h
    have he : out=⟨{w:=fsnOutputWidth p},out.bits⟩ :=
      fsnOutput_eq p q o x y shift rst t port
    rw [he] at h
    simpa only [fsnInitStage,hb,Bool.false_eq_true,↓reduceIte] using h
  · let out := fsbInitAnyOutput p word init q o ins T x shift rst t port
    have h := fsbInitAny_sem_data p word (fsnInitDomain_bram p word d hb) init q o hq ho fuel T t port
      ins x y shift rst H tyShift hsw hshift hv ht hp
    refine ⟨out.bits,fsbInitAnyOutput_fit p word init q o ins T x shift rst t port hp,?_⟩
    have he : out=⟨{w:=fsnOutputWidth p},out.bits⟩ := by
      cases ho' : out with
      | mk ty bits =>
        have hty := fsbInitAnyOutput_ty p word init q o ins T x shift rst t port
        change out.ty=_ at hty
        simp only [ho'] at hty
        cases hty
        rfl
    change ((Netlist.sem fuel (.ok (fftStageNSyncBramInitGraph p word init).clean) ins T)[port]?.bind
      (·[t]?)).getD none=some out at h
    rw [he] at h
    simpa only [fsnInitStage,hb,↓reduceIte] using h

end Casper.Blocks
