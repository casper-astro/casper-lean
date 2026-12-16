import CasperLean.Program.Quarter

namespace Casper.Program
open Casper.Generated Casper.FFT

def put18 (v : IQ) : C18 := (BitVec.ofInt 18 v.1,BitVec.ofInt 18 v.2)
def stageWithQuarter (l j : ℕ) (add : Bool) (a b : IQ) : IQ :=
  if l=2 ∧ j=1 then asIQ (quarterPins add (put18 a) (put18 b)) else intButterfly l j add a b

def fftWithQuarter : ℕ → (ℕ → IQ) → ℕ → IQ
  | 0,x,_ => x 0
  | m+1,x,k =>
    let j := k%2^m
    stageWithQuarter (m+1) j (decide (k%2^(m+1)<2^m))
      (fftWithQuarter m (fun i => x (2*i)) j)
      (fftWithQuarter m (fun i => x (2*i+1)) j)

private theorem put_back (x : ℤ) (h : -65536 ≤ x ∧ x ≤ 65535) :
    (BitVec.ofInt 18 x).toInt = x := BitVec.toInt_ofInt_eq_self (by decide) (by norm_num; omega) (by norm_num; omega)

theorem fftWithQuarter_eq (m : ℕ) (hm : m≤4) (x : ℕ → IQ) (k : ℕ)
    (hx : ∀ i<2^m, ‖iq (x i)‖ ≤ 32768) : fftWithQuarter m x k = uniformFFT m x k := by
  induction m generalizing k x with
  | zero => rfl
  | succ m ih =>
    let j := k%2^m
    let a := uniformFFT m (fun i => x (2*i)) j
    let b := uniformFFT m (fun i => x (2*i+1)) j
    have he i (hi : i<2^m) := hx (2*i) (by rw [pow_succ]; omega)
    have ho i (hi : i<2^m) := hx (2*i+1) (by rw [pow_succ]; omega)
    simp only [fftWithQuarter,uniformFFT,ih (by omega) _ _ he, ih (by omega) _ _ ho]
    change stageWithQuarter (m+1) j _ a b = _
    unfold stageWithQuarter
    split
    · rename_i guard
      have ar := uniformFFT_guard m (by omega) _ j he
      have br := uniformFFT_guard m (by omega) _ j ho
      change (-65536 ≤ a.1 ∧ a.1 ≤ 65535) ∧ (-65536 ≤ a.2 ∧ a.2 ≤ 65535) at ar
      change (-65536 ≤ b.1 ∧ b.1 ≤ 65535) ∧ (-65536 ≤ b.2 ∧ b.2 ≤ 65535) at br
      have sig (v : IQ) (h : (-65536 ≤ v.1 ∧ v.1 ≤ 65535) ∧ (-65536 ≤ v.2 ∧ v.2 ≤ 65535)) :
          asIQ (put18 v)=v := by simp [asIQ,put18,put_back _ h.1,put_back _ h.2]
      rw [quarter_refines, sig a ar, sig b br]
      · change intButterfly 2 1 _ a b = intButterfly (m+1) j _ a b
        rw [guard.1,guard.2]
      · intro v hv
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl|rfl|rfl|rfl <;>
          simp [put18,put_back _ ar.1,put_back _ ar.2,put_back _ br.1,put_back _ br.2,ar,br]
    · rfl

theorem eight_typed_forward (x : ℕ → IQ) (k : Fin 8) (hx : ∀ i<8, ‖iq (x i)‖ ≤ 32768) :
    ‖iq (fftWithQuarter 3 x k) -
      dft 8 (biplexForwardRoot 3) (fun i => iq (x i)) k/(8:ℂ)‖ ≤ 3 := by
  rw [fftWithQuarter_eq _ (by decide) _ _ hx]
  have h := uniformFFT_forward 3 (Or.inl rfl) x k hx
  norm_num at h ⊢
  exact h
end Casper.Program
