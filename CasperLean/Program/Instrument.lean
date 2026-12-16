import CasperLean.Program.Polyphase

namespace Casper.Program
open Casper.Generated Casper.FFT

def channelWord (u v : ℕ → IQ) (phase : ℕ → Fin 8) (k : Fin 8) :=
  uniformFFT 3 (fun i => firWord (phase i) (u i) (v i)) k

noncomputable def idealChannel (u v : ℕ → IQ) (phase : ℕ → Fin 8) (k : Fin 8) :=
  dft 8 (biplexForwardRoot 3) (fun i => iq (weighted (phase i) (u i) (v i))/2) k/8

/-- Digital adapter, taken literally from the assembled top: sign zero and bits 32:22. -/
def toAccum (raw : ℕ) := raw/2^22 % 2048

theorem adapter_error (raw : ℕ) (hr : raw<2^33) :
    |(toAccum raw:ℝ)/16384-(raw:ℝ)/68719476736| ≤ 1/16384 := by
  have lo := Nat.div_mul_le_self raw 4194304
  have hi : raw < raw / 4194304 * 4194304 + 4194304 := by omega
  have L : (raw / 4194304:ℕ)* (4194304:ℝ) ≤ raw := by exact_mod_cast lo
  have H : (raw:ℝ) < (raw / 4194304:ℕ)*(4194304:ℝ)+4194304 := by exact_mod_cast hi
  unfold toAccum
  norm_num at hr ⊢
  rw [Nat.mod_eq_of_lt (show raw/4194304<2048 by omega)]
  rw [abs_le]; constructor <;> linarith

theorem idealChannel_bound (a b : ℕ → IQ) (phase : ℕ → Fin 8) (k : Fin 8)
    (ha : ∀ i<8, ‖iq (a i)‖ ≤ 32) (hb : ∀ i<8, ‖iq (b i)‖ ≤ 32) :
    ‖idealChannel a b phase k‖ ≤ 32400 := by
  let y := fun i => iq (weighted (phase i) (a i) (b i))/2
  have h := dft8_stable y (fun _ => 0) k 32400 (fun i hi => by
    simpa [y] using (fir_headroom (phase i) _ _ (ha i hi) (hb i hi)).1)
  simpa [idealChannel,y,dft] using h

noncomputable def reportedBudget : ℝ := (4/131072)*(1/2+4/131072) + 1/16384

theorem channel_power_budget (a b : ℕ → IQ) (phase : ℕ → Fin 8) (k : Fin 8)
    (ha : ∀ i<8, ‖iq (a i)‖ ≤ 32) (hb : ∀ i<8, ‖iq (b i)‖ ≤ 32) :
    let y := channelWord a b phase k
    let z := idealChannel a b phase k
    |(toAccum (powerBits y):ℝ)/16384-‖z/131072‖^2| ≤ reportedBudget := by
  let y := channelWord a b phase k
  let z := idealChannel a b phase k
  have bound : ‖z‖ ≤ 32400 := idealChannel_bound _ _ _ _ ha hb
  have err : ‖iq y-z‖ ≤ 4 := channelized_forward _ _ _ _ ha hb
  have ht := dist_triangle (iq y) z 0
  simp only [dist_eq_norm,sub_zero] at ht
  have yn : ‖iq y‖ ≤ 32404 := by linarith
  have guard := uniformFFT_guard 3 (by decide)
    (fun i => firWord (phase i) (a i) (b i)) k
    (fun i hi => (fir_headroom _ _ _ (ha i hi) (hb i hi)).2)
  have pow : (powerBits y:ℝ)/68719476736 = ‖iq y/131072‖^2 := by
    convert power_no_wrap y guard.1 guard.2 using 1; norm_num
  have cap : ‖iq y/131072‖ ≤ (1/4:ℝ) := by rw [norm_div]; norm_num; linarith
  have rawOk : powerBits y < 2^33 := by
    have sq := mul_self_le_mul_self (norm_nonneg _) cap
    norm_num only [Nat.reducePow]
    exact_mod_cast (show (powerBits y:ℝ) < 8589934592 by nlinarith [sq])
  have quant := adapter_error _ rawOk
  have hz : ‖z/131072‖ ≤ (1/4:ℝ) := by rw [norm_div]; norm_num; linarith
  have he : ‖iq y/131072 - z/131072‖ ≤ (4/131072:ℝ) := by
    rw [←sub_div,norm_div]; norm_num; linarith
  have pe := power_error _ _ _ _ hz he
  rw [←pow] at pe
  change |(toAccum (powerBits y):ℝ)/16384-‖z/131072‖^2| ≤ reportedBudget
  calc
    _ ≤ |(toAccum (powerBits y):ℝ)/16384-(powerBits y:ℝ)/68719476736| +
        |(powerBits y:ℝ)/68719476736-‖z/131072‖^2| := abs_sub_le _ _ _
    _ ≤ _ := by unfold reportedBudget; linarith

/-- Any four successive frames, one selected natural bin. The digital accumulator
is signed 16-bit, but these nonnegative converted powers sum to at most 8188. -/
theorem four_reports_fit (raw : ℕ → ℕ) :
    ∑ f ∈ Finset.range 4, toAccum (raw f) ≤ 8188 := by
  calc
    _ ≤ ∑ _f ∈ Finset.range 4, 2047 := Finset.sum_le_sum fun i _ => by
      unfold toAccum; omega
    _ = _ := by decide

/-- Four consecutive frames f*4..f*4+3, natural bin j. Each old/new PFB
pair has phase i; the second event is exactly eight input clocks after the first.
Input clock 10 follows the supported cold sync at clock 9. -/
theorem integration_window (adc : ℕ → IQ) (f : ℕ) (j : Fin 8)
    (ha : ∀ t≥10, ‖iq (adc t)‖ ≤ 32) :
    let old := fun v i => adc (10+32*f+8*v+i)
    let new := fun v i => adc (18+32*f+8*v+i)
    let phase := fun i => (⟨i%8,Nat.mod_lt _ (by decide)⟩ : Fin 8)
    |(∑ v ∈ Finset.range 4, (toAccum (powerBits (channelWord (old v) (new v) phase j)):ℝ)/16384) -
      ∑ v ∈ Finset.range 4, ‖idealChannel (old v) (new v) phase j/131072‖^2| ≤ 4*reportedBudget := by
  dsimp only
  apply integration_error 4
  intro v _
  exact channel_power_budget _ _ _ j (fun i _ => ha _ (by omega)) (fun i _ => ha _ (by omega))

/-- A physical result port at its scheduled integration clock, for either lane.
The explicit pin equation is supplied by the checked component and wiring contracts. -/
theorem reported_integration (adc : ℕ → IQ) (report : ℕ → ℕ) (f : ℕ) (j : Fin 8)
    (ha : ∀ t≥10, ‖iq (adc t)‖ ≤ 32)
    (pins : report (108+32*f+j) = ∑ v ∈ Finset.range 4,
      toAccum (powerBits (channelWord (fun i => adc (10+32*f+8*v+i))
        (fun i => adc (18+32*f+8*v+i)) (fun i => ⟨i%8,Nat.mod_lt _ (by decide)⟩) j))) :
    |(report (108+32*f+j):ℝ)/16384 - ∑ v ∈ Finset.range 4,
      ‖idealChannel (fun i => adc (10+32*f+8*v+i)) (fun i => adc (18+32*f+8*v+i))
        (fun i => ⟨i%8,Nat.mod_lt _ (by decide)⟩) j/131072‖^2| ≤ 4*reportedBudget := by
  rw [pins,Nat.cast_sum,Finset.sum_div]
  exact integration_window adc f j ha
end Casper.Program
