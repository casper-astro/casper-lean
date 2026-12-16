/- Width, fit and cascade closure for actual synchronous stage outputs. -/
import CasperLean.Blocks.FftStageNSyncValues
import CasperLean.Blocks.FftStageNSyncDistFlagBounds

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The exact physical output tag, independent of source branch. -/
theorem fsnOutput_ty (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ) :
    (fsnOutput p q o x y shift rst t port).ty={w:=fsnOutputWidth p} := by
  unfold fsnOutput
  split_ifs <;> rfl

private theorem fsn_field_fit (w z port : ℕ) (hp : port<2) :
    Casper.field [w,w] z port<2^w := by
  interval_cases port <;> simp only [Casper.field]
  all_goals exact Nat.mod_lt _ (pow_pos (by omega) _)

/-- Both packed output words fit their declared width and can feed another stage. -/
theorem fsnOutput_fit (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ) (hp : port<2) :
    (fsnOutput p q o x y shift rst t port).bits<2^(fsnOutputWidth p) := by
  unfold fsnOutput
  split_ifs <;> change Casper.field [_ , _] _ port<2^(fsnOutputWidth p) <;>
    exact fsn_field_fit _ _ _ hp

/-- Both source memory branches implement the same width-n bitwise OR. -/
theorem fsnFlagOr_eq (n a b : ℕ) : fsbOrBits n a b=fsdFlagOr n a b := by
  simp [fsbOrBits,fsdFlagOr]

/-- The actual registered outgoing flag bus fits its physical lane count. -/
theorem fsnFlags_fit (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift ext : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) :
    fsnFlags p q o x y shift ext rst t<2^p.nInputs := by
  unfold fsnFlags
  by_cases h : 1≤t
  · simp only [delayed,h,↓reduceIte]
    split_ifs <;> simp [fsnFlagOr_eq,fsdFlagOr_lt]
  · simp [delayed,h]

/-- The physical unsigned packed type selected by a stage. -/
theorem fsnOutput_eq (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ) :
    fsnOutput p q o x y shift rst t port=
      ⟨{w:=fsnOutputWidth p},(fsnOutput p q o x y shift rst t port).bits⟩ := by
  cases h : fsnOutput p q o x y shift rst t port with
  | mk ty bits =>
    have ht := fsnOutput_ty p q o x y shift rst t port
    simp only [h] at ht ⊢
    simp [ht]

/-- Actual stage output streams wired to the next stage's five physical inputs.
The shift source is retained, and missing outputs remain missing. -/
def fsnCascadeInputs (outs : Array (Array (Option TV))) (T : ℕ)
    (shiftSource : Array (Option TV)) : Array (Array (Option TV)) :=
  #[fsdAt outs T 0,fsdAt outs T 1,fsdAt outs T 2,fsdAt outs T 3,shiftSource]

theorem fsnCascade_sample (outs : Array (Array (Option TV))) (T k t : ℕ)
    (shiftSource : Array (Option TV)) (hk : k<4) :
    ((fsnCascadeInputs outs T shiftSource)[k]?.bind (·[t]?)).getD none=
      ((outs[k]?.bind (·[t]?)).getD none) := by
  interval_cases k <;> simp [fsnCascadeInputs,fsdAt_sample]

theorem fsnCascade_shift (outs : Array (Array (Option TV))) (T t : ℕ)
    (shiftSource : Array (Option TV)) :
    ((fsnCascadeInputs outs T shiftSource)[4]?.bind (·[t]?)).getD none=shiftSource[t]?.getD none := by
  simp [fsnCascadeInputs]

/-- Forwarding the source shift stream preserves its actual finite-prefix samples. -/
theorem fsnCascade_shiftFrom (outs ins : Array (Array (Option TV))) (T t : ℕ) (ht : t≤T) :
    ((fsnCascadeInputs outs T (fsdInput ins T 4))[4]?.bind (·[t]?)).getD none=
      (ins[4]?.bind (·[t]?)).getD none := by
  rw [fsnCascade_shift,fsdInput_sample ins T 4 t ht]

/-- A real stage's two data outputs and Boolean sync constitute the next stage's
input prefix whenever source format propagation gives the displayed width equality. -/
theorem fftStageN_sync_cascade_prefix (p next : FftStageNP) (d : FftStageNSyncDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (hwidth : fsnOutputWidth p=fsdPackedWidth next) (shiftSource : Array (Option TV)) :
    FftStageNSyncPrefix next
      (fsnCascadeInputs (Netlist.sem fuel (fftStageN p) ins T) T shiftSource) T
      (fun s => (fsnOutput p q o x y shift rst s 0).bits)
      (fun s => (fsnOutput p q o x y shift rst s 1).bits) (fsnSync p rst) where
  aPresent := by
    intro s hs
    rw [fsnCascade_sample _ T 0 s shiftSource (by omega),
      fftStageN_sync_sem_data p d q o hq ho fuel T s 0 ins x y shift rst H tyShift hsw hshift hv hs (by omega),
      fsnOutput_eq,hwidth]
  bPresent := by
    intro s hs
    rw [fsnCascade_sample _ T 1 s shiftSource (by omega),
      fftStageN_sync_sem_data p d q o hq ho fuel T s 1 ins x y shift rst H tyShift hsw hshift hv hs (by omega),
      fsnOutput_eq,hwidth]
  resetPresent := by
    intro s hs
    rw [fsnCascade_sample _ T 3 s shiftSource (by omega),
      fftStageN_sync_sem_sync p d q o hq ho fuel T s ins x y rst H hs]
  aFit := by
    intro _ s _
    rw [←hwidth]
    exact fsnOutput_fit p q o x y shift rst s 0 (by omega)

/-- The next stage's incoming overflow sample is the actual preceding physical
flag output, when the source keeps the same lane count. -/
theorem fftStageN_sync_cascade_flags (p next : FftStageNP) (d : FftStageNSyncDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) (x y shift ext : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (he : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨{w:=p.nInputs},ext s⟩)
    (hlanes : p.nInputs=next.nInputs) (shiftSource : Array (Option TV)) :
    ∀ s≤T, ((fsnCascadeInputs (Netlist.sem fuel (fftStageN p) ins T) T shiftSource)[2]?.bind
      (·[s]?)).getD none=some ⟨{w:=next.nInputs},fsnFlags p q o x y shift ext rst s⟩ := by
  intro s hs
  rw [fsnCascade_sample _ T 2 s shiftSource (by omega),
    fftStageN_sync_sem_flags p d q o hq ho fuel T s ins x y shift ext rst H tyShift hsw hshift hv he hs,hlanes]

end Casper.Blocks
