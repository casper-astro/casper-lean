/- Finite-frame magnitude induction from format and control conditions. -/
import CasperLean.FFT.BiplexTwiddleNorm
import CasperLean.FFT.BiplexErrorConeFrame

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The actual stage commutator preserves the chosen finite FFT frame and
returns a valid predecessor port. -/
theorem biplexSwap_frame_predecessor (N k frame j port : ℕ)
    (hk : k + 1 ≤ N) (hj : j < 2 ^ N) (hp : port < 2) :
    let ij := biplexSwap (2 ^ (N - (k + 1))) (2 ^ N * frame + j) port
    2 ^ N * frame ≤ ij.1 ∧ ij.1 < 2 ^ N * (frame + 1) ∧ ij.2 < 2 := by
  have hperiod : (2 * 2 ^ (N - (k + 1))) * 2 ^ k = 2 ^ N := by
    calc
      _ = 2 ^ (N - (k + 1) + k + 1) := by simp only [pow_add, pow_one]; ring
      _ = 2 ^ N := by congr 1; omega
  have hsame := biplexSwap_same_multiple (2 ^ (N - (k + 1)))
    (2 ^ N * frame + j) port (2 ^ k) (by positivity) hp
  rw [hperiod, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hj, Nat.add_zero] at hsame
  let ij := biplexSwap (2 ^ (N - (k + 1))) (2 ^ N * frame + j) port
  have hm := Nat.mod_lt ij.1 (show 0 < 2 ^ N by positivity)
  have hd := Nat.div_add_mod ij.1 (2 ^ N)
  change ij.1 / 2 ^ N = frame at hsame
  rw [hsame] at hd
  have hupper : ij.1 < 2 ^ N * (frame + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  change 2 ^ N * frame ≤ ij.1 ∧ ij.1 < 2 ^ N * (frame + 1) ∧ ij.2 < 2
  exact ⟨by omega, hupper, Nat.mod_lt _ (by decide)⟩

/-- Pure numerical and source-control conditions on proposed stage magnitude
bounds. These refer to formats, source control clocks and scalar allowances,
not to the run's intermediate operands or converter outputs. -/
structure BiplexMixedRangeConditions (p : BiplexCoreP) (shift : ℕ → ℕ)
    (t0 frame : ℕ) (γ R : ℕ → ℝ) : Prop where
  widths : ∀ k, k + 1 ≤ p.FFTSize → 1 < (biplexCoreStageParams p (k + 1)).inputBitWidth
  table : ∀ k, 3 ≤ k + 1 → k + 1 ≤ p.FFTSize → R k ≤ biplexMixedTableInputLimit p k
  output : ∀ k, k + 1 ≤ p.FFTSize → ∀ j < 2 ^ p.FFTSize,
    R k + biplexTwiddleNormEnvelope (biplexCoreBinPt p) k (R k) ≤
      (biplexOutputOperandHeadroom (fftStageNButterfly (biplexCoreStageParams p (k + 1)))
        (biplexMixedStageControl p shift t0 k (2 ^ p.FFTSize * frame + j)) : ℝ) *
        ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ)
  gain : ∀ k, k + 1 ≤ p.FFTSize → ∀ j < 2 ^ p.FFTSize,
    ‖biplexMixedStageScale p shift t0 k (2 ^ p.FFTSize * frame + j)‖ ≤ γ (k + 1)
  step : ∀ k, k + 1 ≤ p.FFTSize →
    γ (k + 1) * (R k + biplexTwiddleNormEnvelope (biplexCoreBinPt p) k (R k)) +
      ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ) ≤ R (k + 1)

/-- One actual stage is safe and obeys the next magnitude allowance when
both source predecessors obey the previous allowance. -/
theorem biplexMixedRangeConditions_step (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ)
    (t0 lane frame k j : ℕ) (γ R : ℕ → ℝ)
    (hq : q.mode ≠ .truncate) (hl : lane < p.nInputs)
    (C : BiplexMixedRangeConditions p shift t0 frame γ R)
    (hk : k + 1 ≤ p.FFTSize) (hj : j < 2 ^ p.FFTSize)
    (hprev : ∀ port < 2,
      ‖biplexMixedObservedComplex p q o x y shift t0 lane k
        (biplexSwap (2 ^ (p.FFTSize - (k + 1))) (2 ^ p.FFTSize * frame + j) port).1
        (biplexSwap (2 ^ (p.FFTSize - (k + 1))) (2 ^ p.FFTSize * frame + j) port).2‖ ≤ R k) :
    BiplexMixedStageOperandHeadroom p q o x y shift t0 lane k (2 ^ p.FFTSize * frame + j) ∧
    ∀ port < 2,
      ‖biplexMixedObservedComplex p q o x y shift t0 lane (k + 1)
        (2 ^ p.FFTSize * frame + j) port‖ ≤ R (k + 1) := by
  have hhead := biplexMixedStageHeadroom_of_norm_bound p d q o x y shift t0 lane k
    (2 ^ p.FFTSize * frame + j) (R k) hq hk (C.widths k hk) hl
    (hprev 0 (by decide)) (hprev 1 (by decide)) (fun ht => C.table k ht hk) (C.output k hk j hj)
  refine ⟨hhead, ?_⟩
  intro port hp
  have htw := biplexMixedStageTwiddled_norm_envelope p d q o x y shift t0 lane k
    (2 ^ p.FFTSize * frame + j) (R k) hq hk (C.widths k hk) hl
    (hprev 1 (by decide)) hhead.2
  have hnorm := biplexMixedObservedComplex_norm_step p d q o x y shift t0 lane k
    (2 ^ p.FFTSize * frame + j) port hq (C.widths k hk) hl hp hhead
  have hgain := C.gain k hk j hj
  have hg : 0 ≤ γ (k + 1) := le_trans (norm_nonneg _) hgain
  have hsum := add_le_add (hprev 0 (by decide)) htw
  exact le_trans hnorm (le_trans
    (add_le_add (mul_le_mul hgain hsum (by positivity) hg) le_rfl) (C.step k hk))

/-- Bounds on just one input frame propagate through every actual mixed-memory
stage. Converter headroom is established during the induction, before its LSB
rounding estimate is used. -/
theorem biplexMixedRangeConditions_frame (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ)
    (t0 lane frame : ℕ) (γ R : ℕ → ℝ)
    (hq : q.mode ≠ .truncate) (hl : lane < p.nInputs)
    (C : BiplexMixedRangeConditions p shift t0 frame γ R)
    (hinput : ∀ j < 2 ^ p.FFTSize, ∀ port < 2,
      ‖biplexMixedObservedComplex p q o x y shift t0 lane 0
        (2 ^ p.FFTSize * frame + j) port‖ ≤ R 0) :
    ∀ k, k ≤ p.FFTSize → ∀ j < 2 ^ p.FFTSize, ∀ port < 2,
      ‖biplexMixedObservedComplex p q o x y shift t0 lane k
        (2 ^ p.FFTSize * frame + j) port‖ ≤ R k := by
  intro k
  induction k with
  | zero => intro _; exact hinput
  | succ k ih =>
    intro hk j hj port hp
    apply (biplexMixedRangeConditions_step p d q o x y shift t0 lane frame k j γ R
      hq hl C hk hj ?_).2 port hp
    intro r hr
    let ij := biplexSwap (2 ^ (p.FFTSize - (k + 1))) (2 ^ p.FFTSize * frame + j) r
    obtain ⟨hlo, hhi, hp'⟩ := biplexSwap_frame_predecessor p.FFTSize k frame j r hk hj hr
    have hi : ij.1 - 2 ^ p.FFTSize * frame < 2 ^ p.FFTSize := by
      change ij.1 < 2 ^ p.FFTSize * (frame + 1) at hhi
      rw [Nat.mul_add, Nat.mul_one] at hhi
      omega
    have he : 2 ^ p.FFTSize * frame + (ij.1 - 2 ^ p.FFTSize * frame) = ij.1 := by
      change 2 ^ p.FFTSize * frame ≤ ij.1 at hlo
      omega
    have h := ih (by omega) (ij.1 - 2 ^ p.FFTSize * frame) hi ij.2 hp'
    simpa only [he] using h

/-- The same finite-frame induction discharges every actual operand headroom
predicate needed by the physical numeric FFT bounds. -/
theorem biplexMixedRangeConditions_headroom (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ)
    (t0 lane frame : ℕ) (γ R : ℕ → ℝ)
    (hq : q.mode ≠ .truncate) (hl : lane < p.nInputs)
    (C : BiplexMixedRangeConditions p shift t0 frame γ R)
    (hinput : ∀ j < 2 ^ p.FFTSize, ∀ port < 2,
      ‖biplexMixedObservedComplex p q o x y shift t0 lane 0
        (2 ^ p.FFTSize * frame + j) port‖ ≤ R 0) :
    ∀ k, k + 1 ≤ p.FFTSize → ∀ j < 2 ^ p.FFTSize,
      BiplexMixedStageOperandHeadroom p q o x y shift t0 lane k (2 ^ p.FFTSize * frame + j) := by
  intro k hk j hj
  apply (biplexMixedRangeConditions_step p d q o x y shift t0 lane frame k j γ R
    hq hl C hk hj ?_).1
  intro r hr
  let ij := biplexSwap (2 ^ (p.FFTSize - (k + 1))) (2 ^ p.FFTSize * frame + j) r
  obtain ⟨hlo, hhi, hp⟩ := biplexSwap_frame_predecessor p.FFTSize k frame j r hk hj hr
  have hi : ij.1 - 2 ^ p.FFTSize * frame < 2 ^ p.FFTSize := by
    change ij.1 < 2 ^ p.FFTSize * (frame + 1) at hhi
    rw [Nat.mul_add, Nat.mul_one] at hhi
    omega
  have he : 2 ^ p.FFTSize * frame + (ij.1 - 2 ^ p.FFTSize * frame) = ij.1 := by
    change 2 ^ p.FFTSize * frame ≤ ij.1 at hlo
    omega
  have h := biplexMixedRangeConditions_frame p d q o x y shift t0 lane frame γ R
    hq hl C hinput k (by omega) (ij.1 - 2 ^ p.FFTSize * frame) hi ij.2 hp
  simpa only [he] using h

end Casper.FFT
