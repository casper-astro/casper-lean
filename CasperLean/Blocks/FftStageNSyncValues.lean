/- Uniform physical data, sync and flag values of all six synchronous stage cases. -/
import CasperLean.Blocks.FftStageNSyncDomain

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- In non-dynamic modes the unused shift type is arbitrary. Choosing a wide
placeholder discharges conservative lower-level width premises without imposing
an irrelevant physical input constraint. -/
def fsnShiftTy (p : FftStageNP) (ty : Ty) : Ty :=
  if p.bitgrowth || p.hardcodeShifts then {w:=p.FFTStage} else ty

theorem fsnShiftTy_width (p : FftStageNP) (ty : Ty)
    (hw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ ty.w) :
    p.FFTStage ≤ (fsnShiftTy p ty).w := by
  cases hg : p.bitgrowth <;> cases hh : p.hardcodeShifts <;>
    simp [fsnShiftTy,hg,hh,hw]

theorem fsnShiftTy_present (p : FftStageNP) (ty : Ty) (ins : Array (Array (Option TV)))
    (T : ℕ) (shift : ℕ → ℕ)
    (hs : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨ty,shift s⟩) :
    p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨fsnShiftTy p ty,shift s⟩ := by
  intro hg hh s hst
  simpa [fsnShiftTy,hg,hh] using hs hg hh s hst

/-- Both physical data samples of the actual generated synchronous stage. -/
theorem fftStageN_sync_sem_data (p : FftStageNP) (d : FftStageNSyncDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array (Array (Option TV))) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t≤T) (hp : port<2) :
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=
      some (fsnOutput p q o x y shift rst t port) := by
  have hw := fsnShiftTy_width p tyShift hsw
  have hs := fsnShiftTy_present p tyShift ins T shift hshift
  cases d with
  | distPass h =>
    have hpref : FftStageNSyncDistPassPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent⟩
    have hw' : 1≤(fsnShiftTy p tyShift).w := by rw [h.stage_one] at hw; exact hw
    have hc := fftStageN_sync_dist_pass_sem_data p h q o hq ho fuel T t port ins x y shift rst hpref
      (fsnShiftTy p tyShift) hw' hs hv ht hp
    simpa [fsnOutput,h.stage_one,h.distributed] using hc
  | bramPass word h =>
    have hpref : FftStageNSyncBramPassPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent⟩
    have hc := fftStageN_sync_bram_pass_sem_data p word h q o hq ho fuel T t port ins x y shift rst hpref
      (fsnShiftTy p tyShift) (by intro _ _; exact hw) hs hv ht hp
    simpa [fsnOutput,h.stage_one,h.use_bram] using hc
  | distTwo h =>
    have hpref : FftStageNSyncDistTwoPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent⟩
    have hw' : 2≤(fsnShiftTy p tyShift).w := by rw [h.stage_two] at hw; exact hw
    have hc := fftStageN_sync_dist_two_sem_data p h q o hq ho fuel T t port ins x y shift rst hpref
      (fsnShiftTy p tyShift) hw' hs hv ht hp
    simpa [fsnOutput,h.stage_two,h.distributed] using hc
  | bramTwo word h =>
    have hpref : FftStageNSyncBramTwoPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent⟩
    have hc := fftStageN_sync_bram_two_sem_data p word h q o hq ho fuel T t port ins x y shift rst hpref
      (fsnShiftTy p tyShift) (by intro _ _; exact hw) hs hv ht hp
    simpa [fsnOutput,h.stage_two,h.use_bram] using hc
  | distTable h =>
    have hpref : FftStageNSyncDistPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent,H.aFit h.stage_lower⟩
    have hc := fftStageN_sync_dist_table_sem_data p h q o hq ho fuel T t port ins x y shift rst hpref
      (fsnShiftTy p tyShift) hw hs hv ht hp
    have h1 : p.FFTStage≠1 := by have := h.stage_lower; omega
    have h2 : p.FFTStage≠2 := by have := h.stage_lower; omega
    simpa [fsnOutput,h1,h2,h.distributed] using hc
  | bramTable word h =>
    have hpref : FftStageNSyncBramPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent,H.aFit h.stage_lower⟩
    have hc := fftStageN_sync_bram_table_sem_data p word h q o hq ho fuel T ins x y shift rst hpref
      (fsnShiftTy p tyShift) (by intro _ _; exact hw) hs hv t port ht hp
    have h1 : p.FFTStage≠1 := by have := h.stage_lower; omega
    have h2 : p.FFTStage≠2 := by have := h.stage_lower; omega
    simpa [fsnOutput,h1,h2,h.use_bram] using hc

/-- A Boolean delay and its zero/one encoding agree, including startup. -/
@[simp] theorem fsn_sync_encode (L t : ℕ) (x : ℕ → Bool) :
    (⟨{w:=1,bool:=true},delayed L 0 (fun s => if x s then 1 else 0) t⟩ : TV) =
      syncTV (delayed L false x t) := by
  by_cases hl : L≤t <;> simp [syncTV,delayed,hl]

/-- The physical synchronous control output stays Boolean and retains the
actual source countdown and branch-specific twiddle/butterfly delays. -/
theorem fftStageN_sync_sem_sync (p : FftStageNP) (d : FftStageNSyncDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncPrefix p ins T x y rst) (ht : t≤T) :
    ((Netlist.sem fuel (fftStageN p) ins T)[3]?.bind (·[t]?)).getD none=some (syncTV (fsnSync p rst t)) := by
  cases d with
  | distPass h =>
    have hc := fftStageN_sync_dist_pass_sem_sync p h q o hq ho fuel T t ins rst H.resetPresent ht
    simpa [fsnSync,fsnSyncLatency,fsnSyncSource,h.stage_one,h.distributed] using hc
  | bramPass word h =>
    have hpref : FftStageNSyncBramPassPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent⟩
    have hc := fftStageN_sync_bram_pass_sem_sync p word h q o hq ho fuel T t ins x y rst hpref ht
    simpa [fsnSync,fsnSyncLatency,fsnSyncSource,h.stage_one,h.use_bram] using hc
  | distTwo h =>
    have hpref : FftStageNSyncDistTwoPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent⟩
    have hc := fftStageN_sync_dist_two_sem_sync p h q o hq ho fuel T t ins x y rst hpref ht
    simpa [fsnSync,fsnSyncLatency,fsnSyncSource,h.stage_two,h.distributed] using hc
  | bramTwo word h =>
    have hpref : FftStageNSyncBramTwoPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent⟩
    have hc := fftStageN_sync_bram_two_sem_sync_combined p word h q o hq ho fuel T t ins x y rst hpref ht
    simpa [fsnSync,fsnSyncLatency,fsnSyncSource,h.stage_two,h.use_bram,fsbTwoLatency] using hc
  | distTable h =>
    have hpref : FftStageNSyncDistPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent,H.aFit h.stage_lower⟩
    have hc := fftStageN_sync_dist_table_sem_sync p h q o hq ho fuel T t ins x y rst hpref ht
    have h1 : p.FFTStage≠1 := by have := h.stage_lower; omega
    have h2 : p.FFTStage≠2 := by have := h.stage_lower; omega
    simpa [fsnSync,fsnSyncLatency,fsnSyncSource,h1,h2,h.distributed] using hc
  | bramTable word h =>
    have hpref : FftStageNSyncBramPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent,H.aFit h.stage_lower⟩
    have hc := fsbTable_sync p word h q o hq ho fuel T ins x y rst hpref t ht
    have h1 : p.FFTStage≠1 := by have := h.stage_lower; omega
    have h2 : p.FFTStage≠2 := by have := h.stage_lower; omega
    simpa [fsnSync,fsnSyncLatency,fsnSyncSource,h1,h2,h.use_bram] using hc

/-- The physical overflow port is the original registered bitwise merge of
the stock child flags with the matching-width incoming flag bus. -/
theorem fftStageN_sync_sem_flags (p : FftStageNP) (d : FftStageNSyncDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (x y shift ext : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (he : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨{w:=p.nInputs},ext s⟩) (ht : t≤T) :
    ((Netlist.sem fuel (fftStageN p) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.nInputs},fsnFlags p q o x y shift ext rst t⟩ := by
  have hw := fsnShiftTy_width p tyShift hsw
  have hs := fsnShiftTy_present p tyShift ins T shift hshift
  cases d with
  | distPass h =>
    have hpref : FftStageNSyncDistPassPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent⟩
    have hw' : 1≤(fsnShiftTy p tyShift).w := by rw [h.stage_one] at hw; exact hw
    have hc := fftStageN_sync_dist_pass_sem_flags p h q o hq ho fuel T t ins x y shift ext rst hpref
      (fsnShiftTy p tyShift) hw' hs hv he ht
    simpa [fsnFlags,fsnChildFlags,h.stage_one,h.distributed] using hc
  | bramPass word h =>
    have hpref : FftStageNSyncBramPassPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent⟩
    have hc := fftStageN_sync_bram_pass_sem_flags p word h q o hq ho fuel T t ins x y shift ext rst hpref
      (fsnShiftTy p tyShift) (by intro _ _; exact hw) hs hv he ht
    simpa [fsnFlags,fsnChildFlags,h.stage_one,h.use_bram] using hc
  | distTwo h =>
    have hpref : FftStageNSyncDistTwoPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent⟩
    have hw' : 2≤(fsnShiftTy p tyShift).w := by rw [h.stage_two] at hw; exact hw
    have hc := fftStageN_sync_dist_two_sem_flags p h q o hq ho fuel T t ins x y shift ext rst hpref
      (fsnShiftTy p tyShift) hw' hs hv he ht
    simpa [fsnFlags,fsnChildFlags,h.stage_two,h.distributed] using hc
  | bramTwo word h =>
    have hpref : FftStageNSyncBramTwoPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent⟩
    have hc := fftStageN_sync_bram_two_sem_flags p word h q o hq ho fuel T t ins x y shift ext rst hpref
      (fsnShiftTy p tyShift) (by intro _ _; exact hw) hs hv he ht
    simpa [fsnFlags,fsnChildFlags,h.stage_two,h.use_bram] using hc
  | distTable h =>
    have hpref : FftStageNSyncDistPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent,H.aFit h.stage_lower⟩
    have hc := fftStageN_sync_dist_table_sem_flags p h q o hq ho fuel T t ins x y shift ext rst hpref
      (fsnShiftTy p tyShift) hw hs hv he ht
    have h1 : p.FFTStage≠1 := by have := h.stage_lower; omega
    have h2 : p.FFTStage≠2 := by have := h.stage_lower; omega
    simpa [fsnFlags,fsnChildFlags,h1,h2,h.distributed] using hc
  | bramTable word h =>
    have hpref : FftStageNSyncBramPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent,H.aFit h.stage_lower⟩
    have hc := fftStageN_sync_bram_table_sem_flags p word h q o hq ho fuel T ins x y shift rst hpref
      (fsnShiftTy p tyShift) (by intro _ _; exact hw) hs hv ext he t ht
    have h1 : p.FFTStage≠1 := by have := h.stage_lower; omega
    have h2 : p.FFTStage≠2 := by have := h.stage_lower; omega
    simpa [fsnFlags,fsnChildFlags,h1,h2,h.use_bram] using hc

end Casper.Blocks
