/- All-cycle actual data streams used to compose the alternate BRAM stage with
its real butterfly. Arbitrary initialization is retained before washout. -/
import CasperLean.Blocks.FftStageNSyncBramInitFrame

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The actual second memory's output bits, including arbitrary startup. -/
def fsbInitSecond (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (ins : Array FSBStream) (T t : ℕ) : ℕ :=
  ((((fsbDelay1 (fftStageNSyncBramInitialized p word init) ins T)[0]?.bind (·[t]?)).getD none).map TV.bits).getD 0

/-- The exact registered output of the other commutating mux. -/
def fsbInitBypass (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (ins : Array FSBStream) (T : ℕ) (x : ℕ → ℕ) (rst : ℕ → Bool) : ℕ → ℕ :=
  delayed (fftStageNFanLatency p+p.bramLatency) 0
    (fsbInitMuxBits p true x rst (fsbInitFirst p word init ins T))

section Inputs
variable (p : FftStageNP) (word : ℕ) (h : FftStageNSyncBramDataDomain p word)
  (init : ℕ → Ty → List ℕ) (ins : Array FSBStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
  (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},x s⟩)
  (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},y s⟩)
  (hr : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
include h hx hy hr

/-- The true second-memory output is present even before its two-tour cutoff. -/
theorem fsbInitSecond_value (t : ℕ) (ht : t≤T) :
    ((fsbDelay1 (fftStageNSyncBramInitialized p word init) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsbInitSecond p word init ins T t⟩ := by
  let c := fftStageNSyncBramInitialized p word init
  let data := fsbInitMuxBits p false x rst (fsbInitFirst p word init ins T)
  have hp := fsbRam_init_sem_present p word h init T t
    (fsbAt (fsbAddr1 c ins T) T 0) (fsbAt (fsbMux1 c ins T) T 0)
    (fsbAt (fsbWe1 c ins T) T 0) data
    (by intro s hs; simpa [fsbAt_sample,c,fftStageNSyncBramInitialized] using fsbAddr1_value c ins T s hs)
    (by intro s hs; simpa only [fsbAt_sample,data,c] using
      fsbInitMux1_value p word h init ins T x y rst hx hy hr s hs)
    (by intro s hs; simpa [fsbAt_sample] using fsbWe1_value c ins T s hs) ht
  have hv : ∃ bits, ((fsbDelay1 c ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},bits⟩ := by
    unfold fsbDelay1 fsbStep
    simp only [fsbPrim,c,fftStageNSyncBramInitialized]
    rw [run_lib_sample _ _ _ _ _ _ _ _ 0 t (by omega)]
    simpa [c,fftStageNSyncBramInitialized] using hp
  obtain ⟨bits,hbits⟩ := hv
  simp [fsbInitSecond,c,hbits]

/-- The real bypass register uses the actual mux history, including startup. -/
theorem fsbInitBypass_value (t : ℕ) (ht : t≤T) :
    ((fsbDmux0 (fftStageNSyncBramInitialized p word init) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsbInitBypass p word init ins T x rst t⟩ := by
  let c := fftStageNSyncBramInitialized p word init
  have hv := cosinRunDelay_value ins T (fftStageNFanLatency p+p.bramLatency) true
    (fsbAt (fsbMux0 c ins T) T 0) {w:=fsdPackedWidth p}
    (fsbInitMuxBits p true x rst (fsbInitFirst p word init ins T))
    (fun s hs => by simpa only [fsbAt_sample,c] using
      fsbInitMux0_value p word h init ins T x y rst hx hy hr s hs) t ht
  change ((fsbDmux0 c ins T)[0]?.bind (·[t]?)).getD none=_ at hv
  exact hv

/-- The actual data inputs presented to the real butterfly are fixed-tagged on
all cycles; only their post-cutoff numerical values are identified with zero. -/
theorem fsbInitButterflyInputs_all (t : ℕ) (ht : t≤T) :
    ((fsbInitButterflyInputs p word init ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsbInitSecond p word init ins T t⟩ ∧
    ((fsbInitButterflyInputs p word init ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsbInitBypass p word init ins T x rst t⟩ := by
  constructor
  · simpa [fsbInitButterflyInputs] using
      fsbInitSecond_value p word h init ins T x y rst hx hy hr t ht
  · simpa [fsbInitButterflyInputs] using
      fsbInitBypass_value p word h init ins T x y rst hx hy hr t ht

/-- After washout, the alternate stage's actual butterfly inputs have exactly
the existing source values, not merely matching declared widths. -/
theorem fsbInitData_after (t : ℕ) (ht : t≤T) (hsettled : fsbInitCutoff p≤t) :
    fsbInitSecond p word init ins T t=fsbDataA p x y rst t ∧
    fsbInitBypass p word init ins T x rst t=fsbDataB p x y rst t := by
  have hall := fsbInitButterflyInputs_all p word h init ins T x y rst hx hy hr t ht
  have hafter := fsbInitButterflyInputs_after p word h init ins T x y rst hx hy hr t ht hsettled
  exact ⟨congrArg TV.bits (Option.some.inj (hall.1.symm.trans hafter.1)),
    congrArg TV.bits (Option.some.inj (hall.2.symm.trans hafter.2))⟩

end Inputs
end Casper.Blocks
