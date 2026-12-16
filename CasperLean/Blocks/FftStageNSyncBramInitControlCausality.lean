/- Finite control-history forgetting for initialized FFT-stage composition. -/
import CasperLean.Blocks.FftStageNSyncBramInitSyncWitness

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The real sync countdown cannot exceed its original load value. -/
theorem fsbInit_syncCount_le (D : ℕ) (rst : ℕ → Bool) (t : ℕ) : syncCount D rst t≤D := by
  induction t with
  | zero => simp [syncCount]
  | succ t ih =>
    rw [syncCount]
    split_ifs <;> omega

theorem fsbInit_syncCount_succ (D : ℕ) (rst : ℕ → Bool) (t : ℕ) :
    syncCount D rst (t+1)=if rst t then D else syncCount D rst t-1 := by
  simp only [syncCount]
  split_ifs <;> omega

/-- Equal suffix inputs either synchronize the actual countdowns, or both
remaining old countdowns have lost at least one count per observed cycle. -/
theorem fsbInit_syncCount_envelope (D C T k : ℕ) (x y : ℕ → Bool)
    (h : ∀ s, C ≤ s → s≤T → x s=y s) (hk : C+k≤T) :
    syncCount D x (C+k)=syncCount D y (C+k) ∨
      (syncCount D x (C+k)≤D-k ∧ syncCount D y (C+k)≤D-k) := by
  induction k with
  | zero =>
    right
    simpa using ⟨fsbInit_syncCount_le D x C,fsbInit_syncCount_le D y C⟩
  | succ k ih =>
    have hi := ih (by omega)
    have he := h (C+k) (by omega) (by omega)
    rw [show C+(k+1)=C+k+1 by omega,fsbInit_syncCount_succ,fsbInit_syncCount_succ,he]
    cases hy : y (C+k)
    · simp only [Bool.false_eq_true,↓reduceIte]
      rcases hi with hi | ⟨ha,hb⟩
      · left; rw [hi]
      · right; constructor <;> omega
    · simp

/-- After D equal-input cycles, different older countdown histories have
converged, even if the common suffix contains new resets. -/
theorem fsbInit_syncCount_suffix (D C T t : ℕ) (x y : ℕ → Bool)
    (h : ∀ s, C ≤ s → s≤T → x s=y s) (ht : t≤T) (hc : C+D≤t) :
    syncCount D x t=syncCount D y t := by
  have hv := fsbInit_syncCount_envelope D C T (t-C) x y h (by omega)
  have he : C+(t-C)=t := by omega
  rw [he] at hv
  rcases hv with he | ⟨ha,hb⟩
  · exact he
  · have hz : D-(t-C)=0 := by omega
    rw [hz] at ha hb
    omega

/-- The actual sync_delay output forgets arbitrary prior input history after
its finite countdown flush. The D=0 bypass is covered as well. -/
theorem fsbInit_syncOutput_suffix (D C T t : ℕ) (x y : ℕ → Bool)
    (h : ∀ s, C ≤ s → s≤T → x s=y s) (ht : t≤T) (hc : C+D≤t) :
    syncOutput D x t=syncOutput D y t := by
  by_cases hD : D=0
  · simp [syncOutput,hD,h t (by omega) ht]
  · simp [syncOutput,hD,fsbInit_syncCount_suffix D C T t x y h ht hc]

/-- An actual shared reset synchronizes two modulo phase counters; any earlier
reset history is irrelevant after that update. -/
theorem fsbInit_phase_common_reset (w : ℕ) (x y : ℕ → Bool) (R T t : ℕ)
    (he : ∀ s, R ≤ s → s≤T → x s=y s) (hr : x R=true)
    (ht : t≤T) (hc : R+1≤t) :
    twiddleStageTwoPhase w false x (fun _ => false) t=
      twiddleStageTwoPhase w false y (fun _ => false) t := by
  let k := t-(R+1)
  have hinit : twiddleStageTwoPhase w false x (fun _ => false) (R+1)=
      twiddleStageTwoPhase w false y (fun _ => false) (R+1) := by
    have hy : y R=true := by rw [←he R (by omega) (by omega)]; exact hr
    simp [twiddleStageTwoPhase,hr,hy]
  have hi : ∀ k, R+1+k≤T →
      twiddleStageTwoPhase w false x (fun _ => false) (R+1+k)=
        twiddleStageTwoPhase w false y (fun _ => false) (R+1+k) := by
    intro k
    induction k with
    | zero => intro _; simpa using hinit
    | succ k ih =>
      intro hk
      have hv := ih (by omega)
      have hr' := he (R+1+k) (by omega) (by omega)
      rw [show R+1+(k+1)=R+1+k+1 by omega,twiddleStageTwoPhase,twiddleStageTwoPhase,hr',hv]
  simpa [k,show R+1+(t-(R+1))=t by omega] using hi k (by dsimp [k]; omega)

end Casper.Blocks
