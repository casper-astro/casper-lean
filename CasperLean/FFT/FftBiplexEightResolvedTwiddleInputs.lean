/- Actual resolved coefficient and delayed packed input frame. -/
import CasperLean.FFT.FftBiplexEightResolvedCoeffGen
import CasperLean.Blocks.TwiddleGeneralTableInputs
namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
local notation "P" => fftBiplexEightResolvedTwiddleP
local notation "C" => fftBiplexEightResolvedTwiddleContext

abbrev FftBiplexEightResolvedTwiddlePrefix (ins : Array TGStream) (T : ℕ)
    (a b : ℕ → TV) (rst : ℕ → Bool) :=
  TwiddleGeneralInputPrefix P ins T a b (fun s => syncTV (rst s)) (fun _ => syncTV false)

def fftBiplexEightResolvedFrame (a b : ℕ → TV) (rst : ℕ → Bool) (t : ℕ) : ℕ :=
  tgFrameBits P (b t).bits (syncTV (rst t)).bits (a t).bits 0

def fftBiplexEightResolvedSide (a : ℕ → TV) (rst : ℕ → Bool) (t : ℕ) : ℕ :=
  tgSideBits P (syncTV (rst t)).bits (a t).bits 0

def fftBiplexEightResolvedCoefficientTimed (rst : ℕ → Bool) (t : ℕ) : TV :=
  coeffGenStageResolvedCanonicalValue fftBiplexEightResolvedCoeffP 3 true
    fftBiplexEightResolvedWords rst (fun _ => true) t

theorem fftBiplexEightResolvedCoeff_sem (ins : Array TGStream) (T fuel : ℕ) :
    Netlist.sem fuel (coeffGen fftBiplexEightResolvedCoeffP
      fftBiplexEightResolvedCosinOverride) ins T = (C).coeff ins T := by
  exact coeffGenTable_sem fftBiplexEightResolvedCoeffP 0 1 [2,3] (by decide) rfl
    fftBiplexEightResolvedCosinOverride fftBiplexEightResolvedPlan
    fftBiplexEightResolved_plan.1 fuel T ins

theorem fftBiplexEightResolvedTwiddle_coefficient
    (ins : Array TGStream) (T t : ℕ) (rst : ℕ → Bool) (ht : t≤T)
    (hr : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (rst s))) :
    (tgAt (tgCoeff C ins T) T 0)[t]?.getD none =
      some (fftBiplexEightResolvedCoefficientTimed rst t) := by
  rw [tgCoeff_sample C ins T 0 t (by decide)]
  let src := #[tgInput ins T 2,tgAt (tgCreate C ins T) T 0]
  have h := fftBiplexEightResolved_coeff_sem_value src T rst
    (fun s hs => by simpa [src,tgInput_sample _ _ _ _ hs] using hr s hs) 64 t ht
  rw [fftBiplexEightResolvedCoeff_sem] at h
  exact h

theorem fftBiplexEightResolvedTwiddle_frame
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool)
    (ht : t≤T) (H : FftBiplexEightResolvedTwiddlePrefix ins T a b rst) :
    (tgAt (tgCreate C ins T) T 0)[t]?.getD none =
      some ⟨{w:=73},fftBiplexEightResolvedFrame a b rst t⟩ := by
  exact tgCreate_frame C ins T t (a t) (b t) (syncTV (rst t)) (syncTV false) ht
    (H.aWidth t ht) (H.bWidth t ht) (H.sWidth t ht) (H.eWidth t ht)
    (H.aPresent t ht) (H.bPresent t ht) (H.sPresent t ht) (H.ePresent t ht)

theorem fftBiplexEightResolvedTwiddle_misc
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool)
    (ht : t≤T) (H : FftBiplexEightResolvedTwiddlePrefix ins T a b rst) :
    (tgAt (tgCoeff C ins T) T 1)[t]?.getD none =
      some ⟨{w:=73},delayed (tgTableCoeffLatency P) 0
        (fftBiplexEightResolvedFrame a b rst) t⟩ := by
  rw [tgCoeff_sample C ins T 1 t (by decide)]
  let src := #[tgInput ins T 2,tgAt (tgCreate C ins T) T 0]
  have h := fftBiplexEightResolved_coeff_sem_misc src T {w:=73}
    (fftBiplexEightResolvedFrame a b rst)
    (fun s hs => fftBiplexEightResolvedTwiddle_frame ins T s a b rst hs H) 64 t ht
  rw [fftBiplexEightResolvedCoeff_sem] at h
  exact h

end Casper.FFT
