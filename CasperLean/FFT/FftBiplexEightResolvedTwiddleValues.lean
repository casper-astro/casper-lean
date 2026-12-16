/- Actual multiplication and conversion with the declared coefficient stream. -/
import CasperLean.FFT.FftBiplexEightResolvedTwiddleExpand
import CasperLean.Blocks.TwiddleGeneralTableValues
namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
local notation "P" => fftBiplexEightResolvedTwiddleP
local notation "C" => fftBiplexEightResolvedTwiddleContext

def fftBiplexEightResolvedProduct (b : ℕ → TV) (rst : ℕ → Bool) (t : ℕ) : TV :=
  busMultTwiddleOutput (twiddleGeneralMultCfg P) (twiddleGeneralMultLatency P)
    (fun s => (fftBiplexEightResolvedCoefficientTimed rst s).bits)
    (delayed (tgTableCoeffLatency P) 0 (fun s => (b s).bits)) t

def fftBiplexEightResolvedTwiddleOutput (b : ℕ → TV) (rst : ℕ → Bool) (t : ℕ) : TV :=
  busConvertOutput (busConvertUniformRealLanes 1 37 19 34 17 true true .roundInf .saturate)
    (P).convLatency (fun s => (fftBiplexEightResolvedProduct b rst s).bits) t

private theorem mult_valid : (twiddleGeneralMultCfg P).Valid := ⟨by decide,by decide,by decide,by decide,by decide⟩

theorem fftBiplexEightResolvedCoefficient_ty (rst : ℕ → Bool) (t : ℕ) :
    fftBiplexEightResolvedCoefficientTimed rst t =
      ⟨{w:=36},(fftBiplexEightResolvedCoefficientTimed rst t).bits⟩ := rfl

theorem fftBiplexEightResolvedTwiddle_mult
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool)
    (ht : t≤T) (H : FftBiplexEightResolvedTwiddlePrefix ins T a b rst) :
    (tgAt (tgMult C ins T) T 0)[t]?.getD none =
      some (fftBiplexEightResolvedProduct b rst t) := by
  let src := #[tgAt (tgCoeff C ins T) T 0,tgAt (tgExpand C ins T) T 0,tgAt (tgExpand C ins T) T 1]
  have hA : ∀ s≤T, (src[0]?.bind (·[s]?)).getD none=
      some ⟨{w:=36},(fftBiplexEightResolvedCoefficientTimed rst s).bits⟩ := by
    intro s hs
    rw [←fftBiplexEightResolvedCoefficient_ty]
    exact fftBiplexEightResolvedTwiddle_coefficient ins T s rst hs H.sPresent
  have hB : ∀ s≤T, (src[1]?.bind (·[s]?)).getD none=
      some ⟨{w:=36},delayed (tgTableCoeffLatency P) 0 (fun u => (b u).bits) s⟩ :=
    fun s hs => (fftBiplexEightResolvedTwiddle_expand ins T s a b rst hs H).1
  have hfit : ∀ s≤T, (fftBiplexEightResolvedCoefficientTimed rst s).bits<2^(2*(twiddleGeneralMultCfg P).cw) :=
    fun s _ => fftBiplexEightResolved_coeff_value_fitted rst (fun _ => true) s
  have h := busMultTwiddle_sem_value (twiddleGeneralMultCfg P) (twiddleGeneralMultLatency P)
    true (twiddleGeneralMultImpl P) mult_valid 64 T t src {w:=36} {w:=36}
    (fun s => (fftBiplexEightResolvedCoefficientTimed rst s).bits)
    (delayed (tgTableCoeffLatency P) 0 (fun s => (b s).bits)) ht rfl rfl hfit hA hB
  rw [busMultTwiddle_sem _ _ true _ mult_valid] at h
  rw [tgMult_sample C ins T 0 t (by omega)]
  exact h

theorem fftBiplexEightResolvedTwiddle_mult_misc
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool)
    (ht : t≤T) (H : FftBiplexEightResolvedTwiddlePrefix ins T a b rst) :
    (tgAt (tgMult C ins T) T 1)[t]?.getD none =
      some ⟨{w:=37},delayed (tgTableCoeffLatency P+(P).multLatency+(P).addLatency) 0
        (fftBiplexEightResolvedSide a rst) t⟩ := by
  let src := #[tgAt (tgCoeff C ins T) T 0,tgAt (tgExpand C ins T) T 0,tgAt (tgExpand C ins T) T 1]
  have hx : ∀ s≤T, (src[2]?.bind (·[s]?)).getD none=
      some ⟨{w:=37},delayed (tgTableCoeffLatency P) 0 (fftBiplexEightResolvedSide a rst) s⟩ :=
    fun s hs => (fftBiplexEightResolvedTwiddle_expand ins T s a b rst hs H).2
  have h := busMultTwiddle_sem_misc_value (twiddleGeneralMultCfg P) (twiddleGeneralMultLatency P)
    (twiddleGeneralMultImpl P) mult_valid 64 T t src {w:=37}
    (delayed (tgTableCoeffLatency P) 0 (fftBiplexEightResolvedSide a rst)) ht hx
  rw [busMultTwiddle_sem _ _ true _ mult_valid] at h
  rw [tgMult_sample C ins T 1 t (by omega)]
  change (((C).mult src T)[1]?.bind (·[t]?)).getD none =
    some ⟨{w:=37},delayed ((P).multLatency+(P).addLatency) 0
      (delayed (tgTableCoeffLatency P) 0 (fftBiplexEightResolvedSide a rst)) t⟩ at h
  simpa only [delayed_delayed,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

theorem fftBiplexEightResolvedProduct_ty (b : ℕ → TV) (rst : ℕ → Bool) (t : ℕ) :
    (fftBiplexEightResolvedProduct b rst t).ty={w:=74} := by
  have h := busMultComplexOutput_width (twiddleGeneralMultCfg P).lanes (twiddleGeneralMultLatency P)
    (fun s => replicatedBits (twiddleGeneralMultCfg P).n (2*(twiddleGeneralMultCfg P).cw)
      ((fftBiplexEightResolvedCoefficientTimed rst s).bits))
    (delayed (tgTableCoeffLatency P) 0 (fun s => (b s).bits)) t
  have hw : (fftBiplexEightResolvedProduct b rst t).ty.w=(P).nInputs*(2*((P).inputBitWidth+(P).coeffBitWidth+1)) := by
    simpa [fftBiplexEightResolvedProduct,busMultTwiddleOutput,busMultTwiddleOutput_widths,
      BusMultTwiddleCfg.outputWidths,twiddleGeneralMultCfg] using h
  change (fftBiplexEightResolvedProduct b rst t).ty.w=74 at hw
  have he : (fftBiplexEightResolvedProduct b rst t).ty={w:=(fftBiplexEightResolvedProduct b rst t).ty.w} := rfl
  rw [he,hw]

theorem fftBiplexEightResolvedTwiddle_convert
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool)
    (ht : t≤T) (H : FftBiplexEightResolvedTwiddlePrefix ins T a b rst) :
    (tgAt (tgConvert C ins T) T 0)[t]?.getD none =
      some (fftBiplexEightResolvedTwiddleOutput b rst t) := by
  let src := #[tgAt (tgMult C ins T) T 0,tgAt (tgMult C ins T) T 1]
  have hx : ∀ s≤T, (src[0]?.bind (·[s]?)).getD none=
      some ⟨{w:=74},(fftBiplexEightResolvedProduct b rst s).bits⟩ := by
    intro s hs
    have h := fftBiplexEightResolvedTwiddle_mult ins T s a b rst hs H
    have he : fftBiplexEightResolvedProduct b rst s=
        ⟨{w:=74},(fftBiplexEightResolvedProduct b rst s).bits⟩ := by
      have hty := fftBiplexEightResolvedProduct_ty b rst s
      cases hv : fftBiplexEightResolvedProduct b rst s with
      | mk ty bits => simp only [hv] at hty; cases hty; rfl
    rw [he] at h
    exact h
  have h := busConvertTwiddle_sem_value 1 18 18 (by omega) 17 (by omega) (by omega)
    .roundInf .saturate (P).convLatency 64 T t src {w:=74}
    (fun s => (fftBiplexEightResolvedProduct b rst s).bits) ht rfl hx
  rw [busConvertTwiddle_sem 1 18 18 (by omega)] at h
  rw [tgConvert_sample C ins T 0 t (by omega)]
  exact h

theorem fftBiplexEightResolvedTwiddle_convert_misc
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool)
    (ht : t≤T) (H : FftBiplexEightResolvedTwiddlePrefix ins T a b rst) :
    (tgAt (tgConvert C ins T) T 1)[t]?.getD none =
      some ⟨{w:=37},delayed (tgTableCoeffLatency P+(P).multLatency+(P).addLatency+(P).convLatency) 0
        (fftBiplexEightResolvedSide a rst) t⟩ := by
  let src := #[tgAt (tgMult C ins T) T 0,tgAt (tgMult C ins T) T 1]
  have hx : ∀ s≤T, (src[1]?.bind (·[s]?)).getD none=
      some ⟨{w:=37},delayed (tgTableCoeffLatency P+(P).multLatency+(P).addLatency) 0
        (fftBiplexEightResolvedSide a rst) s⟩ :=
    fun s hs => fftBiplexEightResolvedTwiddle_mult_misc ins T s a b rst hs H
  have h := busConvertTwiddle_sem_misc_value 1 18 18 (by omega) 17
    .roundInf .saturate (P).convLatency 64 T t src {w:=37}
    (delayed (tgTableCoeffLatency P+(P).multLatency+(P).addLatency) 0
      (fftBiplexEightResolvedSide a rst)) ht hx
  rw [busConvertTwiddle_sem 1 18 18 (by omega)] at h
  rw [tgConvert_sample C ins T 1 t (by omega)]
  change (((C).convert src T)[1]?.bind (·[t]?)).getD none =
    some ⟨{w:=37},delayed (P).convLatency 0
      (delayed (tgTableCoeffLatency P+(P).multLatency+(P).addLatency) 0
        (fftBiplexEightResolvedSide a rst)) t⟩ at h
  simpa only [delayed_delayed,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h
end Casper.FFT
