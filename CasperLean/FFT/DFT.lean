/-
  The mathematics under every CASPER FFT, independent of hardware.

  * `dft N ω x k = ∑_{n<N} x n · ω^(n k)`, over any commutative ring.
  * `dft_split`: decimation in time. A length-`2M` DFT is the length-`M` DFTs of the even and
    odd samples, combined with the twiddle `ω^k`. True for **every** `ω`, every `k`.
  * `fft_eq_dft`: so the recursive radix-2 FFT equals the DFT, again for every `ω`.
  * `dft_butterfly`: when `ω^M = -1` (e.g. `ω` a primitive `2M`-th root of unity), the upper
    half of the spectrum is the same two sub-DFTs combined with a minus sign. This is the
    radix-2 butterfly `(E + ω^k O, E - ω^k O)` that the hardware draws.
  * `fftB_eq_dft`: the FFT written with butterflies (only `k < M` computed per level, the
    upper half by subtraction) also equals the DFT, given the root-of-unity condition.
  * `twoReal`: two real signals packed as `a + i b` into one complex DFT are separated by
    `A k = (Z k + conj (Z (-k))) / 2`, `B k = (Z k - conj (Z (-k))) / (2i)`.
-/
import CasperLean.Mathlib
import Mathlib.Analysis.Complex.Basic

open Finset

namespace Casper.FFT

variable {R : Type*} [CommRing R]

-- [F1] The FFT lesson explains each input to this sum and its normalization.
/-- Discrete Fourier transform of length `N` with kernel `ω` (no normalization). -/
def dft (N : ℕ) (ω : R) (x : ℕ → R) (k : ℕ) : R := ∑ n ∈ range N, x n * ω ^ (n * k)

/-- Even samples. -/
def ev (x : ℕ → R) : ℕ → R := fun n => x (2 * n)
/-- Odd samples. -/
def od (x : ℕ → R) : ℕ → R := fun n => x (2 * n + 1)

theorem sum_range_two_mul (M : ℕ) (f : ℕ → R) :
    ∑ n ∈ range (2 * M), f n = ∑ n ∈ range M, f (2 * n) + ∑ n ∈ range M, f (2 * n + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    ring

/-- **Decimation in time**, for every `ω` and every `k`. -/
theorem dft_split (M : ℕ) (ω : R) (x : ℕ → R) (k : ℕ) :
    dft (2 * M) ω x k = dft M (ω ^ 2) (ev x) k + ω ^ k * dft M (ω ^ 2) (od x) k := by
  unfold dft ev od
  rw [sum_range_two_mul, mul_sum]
  congr 1
  · refine sum_congr rfl fun n _ => ?_
    rw [← pow_mul]; congr 2; ring
  · refine sum_congr rfl fun n _ => ?_
    rw [← pow_mul, mul_left_comm, ← pow_add]; congr 2; ring

/-- The recursive radix-2 FFT of length `2^m`. -/
def fft : ℕ → R → (ℕ → R) → ℕ → R
  | 0, _, x, _ => x 0
  | m + 1, ω, x, k => fft m (ω ^ 2) (ev x) k + ω ^ k * fft m (ω ^ 2) (od x) k

/-- **The FFT is the DFT**, for every `ω`. -/
theorem fft_eq_dft (m : ℕ) (ω : R) (x : ℕ → R) (k : ℕ) : fft m ω x k = dft (2 ^ m) ω x k := by
  induction m generalizing ω x with
  | zero => simp [fft, dft]
  | succ m ih => rw [fft, ih, ih, show (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m by ring, dft_split]

/-- A length-`M` DFT with kernel `ω²` repeats with period `M` once `ω^(2M) = 1`. -/
theorem dft_periodic (M : ℕ) (ω : R) (y : ℕ → R) (k : ℕ) (h : ω ^ (2 * M) = 1) :
    dft M (ω ^ 2) y (k + M) = dft M (ω ^ 2) y k := by
  unfold dft
  refine sum_congr rfl fun n _ => ?_
  have : (ω ^ 2) ^ (n * (k + M)) = (ω ^ 2) ^ (n * k) := by
    rw [mul_add, pow_add, ← pow_mul ω 2 (n * M), show 2 * (n * M) = (2 * M) * n by ring,
      pow_mul ω (2 * M) n, h, one_pow, mul_one]
  rw [this]

/-- **Butterfly.** If `ω^M = -1`, the upper half is `E - ω^k O`. -/
theorem dft_butterfly (M : ℕ) (ω : R) (x : ℕ → R) (k : ℕ) (h : ω ^ M = -1) :
    dft (2 * M) ω x (k + M) = dft M (ω ^ 2) (ev x) k - ω ^ k * dft M (ω ^ 2) (od x) k := by
  have h2 : ω ^ (2 * M) = 1 := by rw [mul_comm, pow_mul, h]; norm_num
  rw [dft_split, dft_periodic _ _ _ _ h2, dft_periodic _ _ _ _ h2, pow_add, h]
  ring

-- [F3] The butterfly combines an even part and an odd part using a sum and a difference.
/-- The FFT written with butterflies: each level computes `k < M` directly and the upper half
by subtraction. Indices outside `[0, 2^m)` are reduced mod the length first. -/
def fftB : ℕ → R → (ℕ → R) → ℕ → R
  | 0, _, x, _ => x 0
  | m + 1, ω, x, k =>
    let j := k % 2 ^ m
    let E := fftB m (ω ^ 2) (ev x) j
    let O := fftB m (ω ^ 2) (od x) j
    if k % 2 ^ (m + 1) < 2 ^ m then E + ω ^ j * O else E - ω ^ j * O

-- [F4] This hypothesis can fail; see the checked two-point example in FFTWalkthrough.lean.
/-- The root-of-unity condition every level of a length-`2^m` FFT needs. -/
def HalfNeg (m : ℕ) (ω : R) : Prop := m = 0 ∨ ω ^ 2 ^ (m - 1) = -1

theorem HalfNeg.sq {m : ℕ} {ω : R} (h : HalfNeg (m + 1) ω) : HalfNeg m (ω ^ 2) := by
  rcases m with _ | m
  · exact Or.inl rfl
  · right
    rcases h with h | h
    · omega
    · have h' : ω ^ 2 ^ (m + 1) = -1 := by simpa using h
      show (ω ^ 2) ^ 2 ^ (m + 1 - 1) = -1
      rw [Nat.add_sub_cancel, ← pow_mul, show 2 * 2 ^ m = 2 ^ (m + 1) by ring, h']

/-- **The butterfly FFT is the DFT**, given the root-of-unity condition, for `k < 2^m`. -/
theorem fftB_eq_dft (m : ℕ) (ω : R) (x : ℕ → R) (k : ℕ) (hω : HalfNeg m ω) (hk : k < 2 ^ m) :
    fftB m ω x k = dft (2 ^ m) ω x k := by
  induction m generalizing ω x k with
  | zero => simp at hk; subst hk; simp [fftB, dft]
  | succ m ih =>
    have hω' := hω.sq
    simp only [fftB]
    have hj : k % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
    rw [ih _ _ _ hω' hj, ih _ _ _ hω' hj, Nat.mod_eq_of_lt hk]
    rw [show (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m by ring]
    split_ifs with hlow
    · rw [Nat.mod_eq_of_lt hlow, dft_split]
    · have hhalf : ω ^ 2 ^ m = -1 := by
        rcases hω with h | h
        · omega
        · simpa using h
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 ^ m := ⟨k - 2 ^ m, by omega⟩
      have hj' : (j + 2 ^ m) % 2 ^ m = j := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by rw [pow_succ] at hk; omega)]
      rw [hj', dft_butterfly _ _ _ _ hhalf]

/-! ### Two real signals in one complex DFT -/

/-- **Separation.** If `Z = DFT(a + i b)` for real `a`, `b`, then `A k = (Z k + conj Z(-k)) / 2`
and `B k = (Z k - conj Z(-k)) / (2i)`, where `-k` is taken mod `N`. -/
theorem twoReal (N : ℕ) (ω : ℂ) (hω : ω ^ N = 1) (hω' : starRingEnd ℂ ω = ω⁻¹)
    (a b : ℕ → ℝ) (k : ℕ) (hk : k ≤ N) :
    let Z := dft N ω (fun n => (a n : ℂ) + Complex.I * b n)
    let Zc := starRingEnd ℂ (Z (N - k))
    dft N ω (fun n => (a n : ℂ)) k = (Z k + Zc) / 2 ∧
    dft N ω (fun n => (b n : ℂ)) k = (Z k - Zc) / (2 * Complex.I) := by
  intro Z Zc
  -- conjugating a real signal's DFT at `N - k` gives its DFT at `k`
  have conjReal : ∀ c : ℕ → ℝ, starRingEnd ℂ (dft N ω (fun n => (c n : ℂ)) (N - k)) =
      dft N ω (fun n => (c n : ℂ)) k := by
    intro c
    unfold dft
    rw [map_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [map_mul, map_pow, Complex.conj_ofReal, hω', inv_pow]
    congr 1
    have h1 : ω ^ (n * k) * ω ^ (n * (N - k)) = 1 := by
      rw [← pow_add, ← mul_add, Nat.add_sub_cancel' hk, mul_comm, pow_mul, hω, one_pow]
    exact (eq_inv_of_mul_eq_one_left h1).symm
  have lin : ∀ j, Z j = dft N ω (fun n => (a n : ℂ)) j + Complex.I * dft N ω (fun n => (b n : ℂ)) j := by
    intro j
    simp only [Z, dft, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  have hZc : Zc = dft N ω (fun n => (a n : ℂ)) k - Complex.I * dft N ω (fun n => (b n : ℂ)) k := by
    simp only [Zc, lin, map_add, map_mul, Complex.conj_I, conjReal]
    ring
  rw [hZc, lin]
  constructor
  · ring
  · field_simp
    ring

end Casper.FFT
