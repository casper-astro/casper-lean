/- Physical ports and startup for the source stage-one BRAM graph. -/
import CasperLean.Blocks.FftStageNSyncBramPassFlags

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Actual generated drawing's physical output is its original sem sample. -/
theorem fftStageN_sync_bram_pass_out (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramPassDomain p word)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (nl : Netlist FSN) (hg : fftStageN p=.ok nl) (inp : ℕ → ℕ → Option TV) (fuel port t : ℕ) :
    nl.out inp fuel port t=
      ((Netlist.sem fuel (fftStageN p) (fsbOutInputs inp t) t)[port-1]?.bind (·[t]?)).getD none := by
  rw [fftStageN_sync_bram_pass_generate p word d q o hq ho] at hg
  cases Except.ok.inj hg
  rw [fsbRaw_out,fftStageN_sync_bram_pass_sem p word d q o hq ho]

/-- Finite physical inputs require no raw-word fitting in pass-through mode. -/
structure FftStageNSyncBramPassPhysicalPrefix (p : FftStageNP) (inp : ℕ → ℕ → Option TV) (T : ℕ)
    (x y : ℕ → ℕ) (rst : ℕ → Bool) : Prop where
  aPresent : ∀ s≤T, inp 1 s=some ⟨{w:=fsdPackedWidth p},x s⟩
  bPresent : ∀ s≤T, inp 2 s=some ⟨{w:=fsdPackedWidth p},y s⟩
  resetPresent : ∀ s≤T, inp 4 s=some (syncTV (rst s))

theorem fsbOutInputs_sample (inp : ℕ → ℕ → Option TV) (T k t : ℕ) (hk : k<5) (ht : t≤T) :
    ((fsbOutInputs inp T)[k]?.bind (·[t]?)).getD none=inp (k+1) t := by
  simp [fsbOutInputs,hk,show t<T+1 by omega]

theorem fsbPass_physical_prefix (p : FftStageNP) (inp : ℕ → ℕ → Option TV) (T : ℕ)
    (x y : ℕ → ℕ) (rst : ℕ → Bool) (H : FftStageNSyncBramPassPhysicalPrefix p inp T x y rst) :
    FftStageNSyncBramPassPrefix p (fsbOutInputs inp T) T x y rst where
  aPresent := by intro s hs; simpa [fsbOutInputs_sample inp T 0 s (by omega) hs] using H.aPresent s hs
  bPresent := by intro s hs; simpa [fsbOutInputs_sample inp T 1 s (by omega) hs] using H.bPresent s hs
  resetPresent := by intro s hs; simpa [fsbOutInputs_sample inp T 3 s (by omega) hs] using H.resetPresent s hs

/-- Both physical data ports, including all three original shift branches. -/
theorem fftStageN_sync_bram_pass_out_data (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramPassDomain p word)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (nl : Netlist FSN) (hg : fftStageN p=.ok nl) (inp : ℕ → ℕ → Option TV) (fuel t port : ℕ)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (H : FftStageNSyncBramPassPhysicalPrefix p inp t x y rst)
    (tyShift : Ty) (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤t, inp 5 s=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid) (hp : port<2) :
    nl.out inp fuel (port+1) t=some (fsbPassOutput p q o x y shift rst t port) := by
  rw [fftStageN_sync_bram_pass_out p word d q o hq ho nl hg inp fuel (port+1) t]
  simp only [Nat.add_sub_cancel_right]
  exact fftStageN_sync_bram_pass_sem_data p word d q o hq ho fuel t t port (fsbOutInputs inp t) x y shift rst
    (fsbPass_physical_prefix p inp t x y rst H) tyShift hsw
    (by intro hgr hh s hs; simpa [fsbOutInputs_sample inp t 4 s (by omega) hs] using hshift hgr hh s hs)
    hv (Nat.le_refl t) hp

/-- Physical sync follows the real cyclic countdown and source butterfly delay. -/
theorem fftStageN_sync_bram_pass_out_sync (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramPassDomain p word)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (nl : Netlist FSN) (hg : fftStageN p=.ok nl) (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (x y : ℕ → ℕ) (rst : ℕ → Bool) (H : FftStageNSyncBramPassPhysicalPrefix p inp t x y rst) :
    nl.out inp fuel 4 t=some ⟨{w:=1,bool:=true},delayed
      (butterflySyncLatency (fftStageNButterfly p)) 0 (fun s => if fsbSync p rst s then 1 else 0) t⟩ := by
  rw [fftStageN_sync_bram_pass_out p word d q o hq ho nl hg inp fuel 4 t]
  exact fftStageN_sync_bram_pass_sem_sync p word d q o hq ho fuel t t (fsbOutInputs inp t) x y rst
    (fsbPass_physical_prefix p inp t x y rst H) (Nat.le_refl t)

/-- Physical flag output is the source one-cycle bitwise merge. -/
theorem fftStageN_sync_bram_pass_out_flags (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramPassDomain p word)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (nl : Netlist FSN) (hg : fftStageN p=.ok nl) (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (x y shift ext : ℕ → ℕ) (rst : ℕ → Bool) (H : FftStageNSyncBramPassPhysicalPrefix p inp t x y rst)
    (tyShift : Ty) (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤t, inp 5 s=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (he : ∀ s≤t, inp 3 s=some ⟨{w:=p.nInputs},ext s⟩) :
    nl.out inp fuel 3 t=some ⟨{w:=p.nInputs},delayed 1 0
      (fun s => fsbOrBits p.nInputs (fsbPassChildFlags p q o x y shift rst s) (ext s)) t⟩ := by
  rw [fftStageN_sync_bram_pass_out p word d q o hq ho nl hg inp fuel 3 t]
  exact fftStageN_sync_bram_pass_sem_flags p word d q o hq ho fuel t t (fsbOutInputs inp t) x y shift ext rst
    (fsbPass_physical_prefix p inp t x y rst H) tyShift hsw
    (by intro hgr hh s hs; simpa [fsbOutInputs_sample inp t 4 s (by omega) hs] using hshift hgr hh s hs)
    hv (by intro s hs; simpa [fsbOutInputs_sample inp t 2 s (by omega) hs] using he s hs) (Nat.le_refl t)

/-- Each physical data word fits its declared width for the following stage. -/
theorem fsbPassOutput_fit (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ) (hp : port<2) :
    (fsbPassOutput p q o x y shift rst t port).bits<2^(fsbTableOutputWidth p) := by
  interval_cases port <;> simp only [fsbPassOutput,Casper.field]
  all_goals exact Nat.mod_lt _ (pow_pos (by omega) _)

/-- Converter startup yields zero data in each source shift mode. -/
theorem fsbPassData_startup (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) (ht : t<p.convLatency) :
    (fsbPassData p q o x y shift rst t).bits=0 := by
  cases hg : p.bitgrowth
  · cases hh : p.hardcodeShifts
    · simp only [fsbPassData,hg,hh,Bool.false_eq_true,↓reduceIte,butterflyDynamicData]
      rw [busConvertOutput_startup _ _ _ t (by exact ht)]
    · simp only [fsbPassData,hg,hh,Bool.false_eq_true,↓reduceIte,butterflyStaticShiftData]
      rw [busConvertOutput_startup _ _ _ t (by exact ht)]
  · simp only [fsbPassData,hg,↓reduceIte,butterflyGrowthData]
    rw [busConvertOutput_startup _ _ _ t (by exact ht)]

/-- The actual data ports are zero through the source converter's fill interval. -/
theorem fftStageN_sync_bram_pass_sem_data_startup (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramPassDomain p word) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSBStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramPassPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t≤T) (hp : port<2) (hstart : t<p.convLatency) :
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsbTableOutputWidth p},0⟩ := by
  rw [fftStageN_sync_bram_pass_sem_data p word d q o hq ho fuel T t port ins x y shift rst H
    tyShift hsw hshift hv ht hp]
  simp [fsbPassOutput,fsbPassData_startup p q o x y shift rst t hstart,Casper.field]

/-- Physical sync has the actual original butterfly register startup. -/
theorem fsbPass_sync_startup (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramPassDomain p word)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSBStream) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramPassPrefix p ins T x y rst) (ht : t≤T)
    (hstart : t<butterflySyncLatency (fftStageNButterfly p)) :
    ((Netlist.sem fuel (fftStageN p) ins T)[3]?.bind (·[t]?)).getD none=some ⟨{w:=1,bool:=true},0⟩ := by
  rw [fftStageN_sync_bram_pass_sem_sync p word d q o hq ho fuel T t ins x y rst H ht,delayed_of_lt 0 _ hstart]

end Casper.Blocks
