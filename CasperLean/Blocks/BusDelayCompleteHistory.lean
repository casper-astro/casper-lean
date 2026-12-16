import CasperLean.Blocks.SyncDelayEnComplete
import CasperLean.Blocks.BusDelayEnabledRunOutput
namespace Casper.Blocks
open Casper.HW

/-- Independent admission history, newest admitted event first. Disabled data
samples do not enter the sequence; every enabled sample appears exactly once. -/
def enabledHistory (x : ℕ → ℕ) (e : ℕ → Bool) : ℕ → List ℕ
  | 0 => []
  | t+1 => if e t then x t :: enabledHistory x e t else enabledHistory x e t

/-- The implementation chain selects exactly the Lth most recent admitted
sample, or typed-zero startup before that many events exist. -/
theorem enabledPipeline_history (L : ℕ) (x : ℕ → ℕ) (e : ℕ → Bool) (t : ℕ) :
    enabledPipeline L x e t =
      if L=0 then x t else (enabledHistory x e t)[L-1]?.getD 0 := by
  induction t generalizing L with
  | zero =>
    cases L <;> simp [enabledPipeline,enabledRegister,enabledHistory]
  | succ t ih =>
    cases L with
    | zero => rfl
    | succ L =>
      rw [enabledPipeline_succ_time]
      cases he : e t
      · simp [he,enabledHistory,ih]
      · cases L <;> simp [he,enabledHistory,ih]

/-- Every accepted sample has a precise rank in every later history. This
identity statement is independent of values, so equal data cannot hide loss,
duplication or reordering. -/
theorem enabledHistory_identity (x : ℕ → ℕ) (e : ℕ → Bool) (n t : ℕ)
    (hnt : n < t) (hen : e n = true) :
    (enabledHistory x e t)[enabledCount e t-enabledCount e (n+1)]? = some (x n) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hnt' : n < t
    · have hp := ih hnt'
      have hc := enabledCount_mono e (show n+1 ≤ t by omega)
      cases he : e t
      · simpa [enabledHistory,enabledCount,he] using hp
      · have hi : enabledCount e t+1-enabledCount e (n+1) =
            (enabledCount e t-enabledCount e (n+1))+1 := by omega
        simp only [enabledHistory,he,↓reduceIte]
        rw [show enabledCount e (t+1)=enabledCount e t+1 by simp [enabledCount,he],hi]
        simpa using hp
    · have heq : n=t := by omega
      subst n
      simp [enabledHistory,hen]

/-- An input admitted at n reaches the output after precisely L-1 later
service events, even with arbitrary stalls and data before/after it. -/
theorem enabledPipeline_delivery (L : ℕ) (hL : 0 < L) (x : ℕ → ℕ)
    (e : ℕ → Bool) (n t : ℕ) (hnt : n < t) (hen : e n = true)
    (hservice : enabledCount e t = enabledCount e (n+1)+(L-1)) :
    enabledPipeline L x e t = x n := by
  rw [enabledPipeline_history]
  have hi : enabledCount e t-enabledCount e (n+1)=L-1 := by omega
  rw [if_neg (by omega),← hi,enabledHistory_identity x e n t hnt hen]
  rfl

/-- Explicit finite input-side service implies eventual delivery; no output
assumption, fixed wall-clock enable schedule or all-enabled shortcut is used. -/
theorem enabledPipeline_progress (L : ℕ) (hL : 0 < L) (x : ℕ → ℕ)
    (e : ℕ → Bool) (n t : ℕ) (hnt : n+1 ≤ t) (hen : e n = true)
    (hservice : enabledCount e (n+1)+(L-1) ≤ enabledCount e t) :
    ∃ u, n < u ∧ u ≤ t ∧ enabledPipeline L x e u = x n := by
  obtain ⟨u,hnu,hut,hcount⟩ := enabledCount_reaches e (n+1) (L-1) t hnt hservice
  exact ⟨u,by omega,hut,enabledPipeline_delivery L hL x e n u (by omega) hen hcount⟩

/-- Admitted event indices preserve order and cannot merge. -/
theorem enabledHistory_index_order (e : ℕ → Bool) (a b t : ℕ)
    (ha : a < b) (hb : b < t) (hea : e a = true) (heb : e b = true) :
    enabledCount e t-enabledCount e (b+1) <
      enabledCount e t-enabledCount e (a+1) := by
  have hab := enabledCount_mono e (show a+1 ≤ b by omega)
  have hbt := enabledCount_mono e (show b+1 ≤ t by omega)
  have hstep : enabledCount e (b+1)=enabledCount e b+1 := by simp [enabledCount,heb]
  rw [hstep] at hbt ⊢
  omega

end Casper.Blocks
