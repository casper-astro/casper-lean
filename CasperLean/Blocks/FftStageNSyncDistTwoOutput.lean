/- Physical outputs of the source-initialized second distributed stage. -/
import CasperLean.Blocks.FftStageNSyncDistTwoFlags

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Original generated drawing and original `out` API; fuel does not replace any
nested runner with a recursive-evaluation assumption. -/
theorem fftStageN_sync_dist_two_out (p : FftStageNP) (d : FftStageNSyncDistTwoDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (nl : Netlist FSN) (hg : fftStageN p=.ok nl) (inp : ℕ → ℕ → Option TV) (fuel port t : ℕ) :
    nl.out inp fuel port t=
      ((Netlist.sem fuel (fftStageN p) (fsdOutInputs inp t) t)[port-1]?.bind (·[t]?)).getD none := by
  rw [fftStageN_sync_dist_two_generate p d q o hq ho] at hg
  cases Except.ok.inj hg
  rw [fsdRaw_out,fftStageN_sync_dist_two_sem p d q o hq ho]

/-- Present fixed-width physical data words; raw values are unrestricted. -/
structure FftStageNSyncDistTwoPhysicalPrefix (p : FftStageNP) (inp : ℕ → ℕ → Option TV) (T : ℕ)
    (x y : ℕ → ℕ) (rst : ℕ → Bool) : Prop where
  aPresent : ∀ s ≤ T, inp 1 s=some ⟨{w:=fsdPackedWidth p},x s⟩
  bPresent : ∀ s ≤ T, inp 2 s=some ⟨{w:=fsdPackedWidth p},y s⟩
  resetPresent : ∀ s ≤ T, inp 4 s=some (syncTV (rst s))

theorem fsdTwo_physical_prefix (p : FftStageNP) (inp : ℕ → ℕ → Option TV) (T : ℕ)
    (x y : ℕ → ℕ) (rst : ℕ → Bool) (H : FftStageNSyncDistTwoPhysicalPrefix p inp T x y rst) :
    FftStageNSyncDistTwoPrefix p (fsdOutInputs inp T) T x y rst where
  aPresent := by intro s hs; simpa [fsdOutInputs_sample inp T 0 s (by omega) hs] using H.aPresent s hs
  bPresent := by intro s hs; simpa [fsdOutInputs_sample inp T 1 s (by omega) hs] using H.bPresent s hs
  resetPresent := by intro s hs; simpa [fsdOutInputs_sample inp T 3 s (by omega) hs] using H.resetPresent s hs

/-- Both physical data ports of the exact source stage, in every shift mode. -/
theorem fftStageN_sync_dist_two_out_data (p : FftStageNP) (d : FftStageNSyncDistTwoDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (nl : Netlist FSN) (hg : fftStageN p=.ok nl) (inp : ℕ → ℕ → Option TV) (fuel t port : ℕ)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (H : FftStageNSyncDistTwoPhysicalPrefix p inp t x y rst)
    (tyShift : Ty) (hsw : 2 ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s ≤ t, inp 5 s=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false → (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (hport : port<2) :
    nl.out inp fuel (port+1) t=some (fsdTwoOutput p q o x y shift rst t port) := by
  rw [fftStageN_sync_dist_two_out p d q o hq ho nl hg inp fuel (port+1) t]
  simp only [Nat.add_sub_cancel_right]
  exact fftStageN_sync_dist_two_sem_data p d q o hq ho fuel t t port (fsdOutInputs inp t) x y shift rst
    (fsdTwo_physical_prefix p inp t x y rst H) tyShift hsw
    (by intro hg hh s hs; simpa [fsdOutInputs_sample inp t 4 s (by omega) hs] using hshift hg hh s hs)
    hv (Nat.le_refl t) hport

/-- Physical sync after the true reset countdown and stage-two and butterfly registers. -/
theorem fftStageN_sync_dist_two_out_sync (p : FftStageNP) (d : FftStageNSyncDistTwoDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (nl : Netlist FSN) (hg : fftStageN p=.ok nl) (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (x y : ℕ → ℕ) (rst : ℕ → Bool) (H : FftStageNSyncDistTwoPhysicalPrefix p inp t x y rst) :
    nl.out inp fuel 4 t=some ⟨{w:=1,bool:=true},delayed
      (butterflyStageTwoLatency (fftStageNButterfly p)+butterflySyncLatency (fftStageNButterfly p)) 0
      (fun s => if fsdSync p rst s then 1 else 0) t⟩ := by
  rw [fftStageN_sync_dist_two_out p d q o hq ho nl hg inp fuel 4 t]
  exact fftStageN_sync_dist_two_sem_sync p d q o hq ho fuel t t (fsdOutInputs inp t) x y rst
    (fsdTwo_physical_prefix p inp t x y rst H) (Nat.le_refl t)

/-- The physical flag bus includes the incoming flags at their source port. -/
theorem fftStageN_sync_dist_two_out_flags (p : FftStageNP) (d : FftStageNSyncDistTwoDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (nl : Netlist FSN) (hg : fftStageN p=.ok nl) (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (x y shift incoming : ℕ → ℕ) (rst : ℕ → Bool) (H : FftStageNSyncDistTwoPhysicalPrefix p inp t x y rst)
    (tyShift : Ty) (hsw : 2 ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s ≤ t, inp 5 s=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false → (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (hi : ∀ s ≤ t, inp 3 s=some ⟨{w:=p.nInputs},incoming s⟩) :
    nl.out inp fuel 3 t=some ⟨{w:=p.nInputs},delayed 1 0 (fun s => fsdFlagOr p.nInputs
      (fsdTwoChildFlags p q o x y shift rst s) (incoming s)) t⟩ := by
  rw [fftStageN_sync_dist_two_out p d q o hq ho nl hg inp fuel 3 t]
  exact fftStageN_sync_dist_two_sem_flags p d q o hq ho fuel t t (fsdOutInputs inp t) x y shift incoming rst
    (fsdTwo_physical_prefix p inp t x y rst H) tyShift hsw
    (by intro hg hh s hs; simpa [fsdOutInputs_sample inp t 4 s (by omega) hs] using hshift hg hh s hs)
    hv (by intro s hs; simpa [fsdOutInputs_sample inp t 2 s (by omega) hs] using hi s hs) (Nat.le_refl t)

/-- Final data words fit for the next source stage. -/
theorem fsdTwoOutput_fit (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ) (hp : port<2) :
    (fsdTwoOutput p q o x y shift rst t port).bits<2^(fsdTableOutputWidth p) := by
  interval_cases port <;> simp only [fsdTwoOutput,field]
  all_goals exact Nat.mod_lt _ (pow_pos (by omega) _)

end Casper.Blocks
