import Std
import CasperLean.Blocks.DecFirConfiguration
import CasperLean.Blocks.FirDblTapPipeline

/-! Unconditional sync_pipeline followed by the real tree's sync transport. -/

namespace Casper.DecFir

theorem sync_powTwo_mono (a b : Nat) (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction b generalizing a with
  | zero =>
    have ha : a = 0 := by omega
    simp [ha]
  | succ b ih =>
    by_cases same : a = b + 1
    · simp [same]
    · have hab : a ≤ b := by omega
      have prior := ih a hab
      rw [Nat.pow_succ]
      omega

/-- The recursive integer height is exactly the least sufficient binary-tree
height. On positive inputs this characterizes the source's ceil(log2 n),
including odd sizes; it is not merely a sufficient capacity estimate. -/
theorem ceilLog2_le_iff (n k : Nat) : ceilLog2 n ≤ k ↔ n ≤ 2 ^ k := by
  induction k generalizing n with
  | zero =>
    rw [ceilLog2]
    by_cases small : n ≤ 1
    · simp [small]
    · simp only [ite_eq_right small, Nat.pow_zero]
      omega
  | succ k ih =>
    by_cases small : n ≤ 1
    · have positive : 1 ≤ 2 ^ (k + 1) := by
        simpa using sync_powTwo_mono 0 (k + 1) (Nat.zero_le _)
      have bound : n ≤ 2 ^ (k + 1) := Nat.le_trans small positive
      rw [ceilLog2, ite_eq_left small]
      simp [bound]
    · rw [ceilLog2, ite_eq_right small, Nat.pow_succ]
      have half := ih ((n + 1) / 2)
      constructor
      · intro height
        have reducedHeight : ceilLog2 ((n + 1) / 2) ≤ k := by omega
        have capacity := half.1 reducedHeight
        omega
      · intro capacity
        have reducedCapacity : (n + 1) / 2 ≤ 2 ^ k := by omega
        have height := half.2 reducedCapacity
        omega

theorem sync_ceilLog2_cover (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  exact (ceilLog2_le_iff n (ceilLog2 n)).1 (Nat.le_refl _)

theorem ceilLog2_minimal (n : Nat) :
    n ≤ 2 ^ ceilLog2 n ∧ ∀ k, n ≤ 2 ^ k → ceilLog2 n ≤ k := by
  exact ⟨sync_ceilLog2_cover n, fun k h => (ceilLog2_le_iff n k).2 h⟩

def syncPreExecute (c : Config) (input : Nat → Bool) : Nat → Bool :=
  Casper.FirDblTap.pipeline false c.preSyncLatency input

def syncExecute (c : Config) (input : Nat → Bool) : Nat → Bool :=
  Casper.FirDblTap.pipeline false c.outerLatency (syncPreExecute c input)

def syncPreSpec (c : Config) (input : Nat → Bool) (t : Nat) : Bool :=
  if t < c.preSyncLatency then false else input (t - c.preSyncLatency)

def syncSpec (c : Config) (input : Nat → Bool) (t : Nat) : Bool :=
  if t < c.pipelineDepth then false else input (t - c.pipelineDepth)

theorem sync_pre_execute_correct (c : Config) (input : Nat → Bool) (t : Nat) :
    syncPreExecute c input t = syncPreSpec c input t :=
  Casper.FirDblTap.pipeline_eq_delayed false c.preSyncLatency input t

theorem sync_execute_correct (c : Config) (input : Nat → Bool) (t : Nat) :
    syncExecute c input t = syncSpec c input t := by
  unfold syncExecute syncPreExecute
  rw [Casper.FirDblTap.pipeline_compose, Casper.FirDblTap.pipeline_eq_delayed]
  rfl

theorem sync_transport (c : Config) (input : Nat → Bool) (t : Nat) :
    syncExecute c input t =
      if t < c.pipelineDepth then false else input (t - c.pipelineDepth) :=
  sync_execute_correct c input t

theorem sync_delivery (c : Config) (input : Nat → Bool) (s : Nat) :
    syncExecute c input (s + c.pipelineDepth) = input s := by
  simp [sync_transport]

theorem sync_startup (c : Config) (input : Nat → Bool) (t : Nat)
    (early : t < c.pipelineDepth) : syncExecute c input t = false := by
  simp [sync_transport, early]

theorem sync_output_iff (c : Config) (input : Nat → Bool) (t : Nat) :
    syncExecute c input t = true ↔ ∃ s, t = s + c.pipelineDepth ∧ input s = true := by
  constructor
  · intro h
    have le : c.pipelineDepth ≤ t := by
      apply Nat.le_of_not_lt
      intro he
      rw [sync_startup c input t he] at h
      contradiction
    exact ⟨t - c.pipelineDepth, by omega, by simpa [sync_transport, Nat.not_lt.mpr le] using h⟩
  · rintro ⟨s,rfl,hs⟩
    rw [sync_delivery, hs]

theorem adjacent_sync_preserved (c : Config) (input : Nat → Bool) (s : Nat) :
    (syncExecute c input (s + c.pipelineDepth), syncExecute c input (s + c.pipelineDepth + 1)) =
      (input s, input (s + 1)) := by
  rw [show s + c.pipelineDepth + 1 = s + 1 + c.pipelineDepth by omega, sync_delivery, sync_delivery]

theorem sync_execute_causal (c : Config) (t : Nat) (x y : Nat → Bool)
    (h : ∀ s, s ≤ t → x s = y s) : syncExecute c x t = syncExecute c y t := by
  simp [sync_transport, h _ (Nat.sub_le t c.pipelineDepth)]

theorem sync_prefix_consistent (c : Config) (n : Nat) (x y : Nat → Bool)
    (h : ∀ s, s < n → x s = y s) :
    ∀ t, t < n → syncExecute c x t = syncExecute c y t := by
  intro t ht
  apply sync_execute_causal
  intro s hs
  exact h s (by omega)

def syncWitnessConfig (delay : Nat) : Config :=
  { lanes := 1, columns := 1, folded := false, coeffs := [⟨1, 1⟩]
    outWidth := 8, outBP := 0, coeffWidth := 8, coeffBP := 0
    addLatency := 0, multLatency := delay, convLatency := 0, lshift := 0
    quantization := .truncate, absorbAdders := false, adderImpl := .fabric }

theorem sync_witness_latency (delay : Nat) :
    (syncWitnessConfig delay).preSyncLatency = delay ∧
      (syncWitnessConfig delay).outerLatency = 0 := by
  simp [syncWitnessConfig, Config.preSyncLatency, Config.outerLatency, ceilLog2]

theorem sync_witness_valid (delay : Nat) : (syncWitnessConfig delay).Valid := by
  simp [Config.Valid, syncWitnessConfig, Config.originalColumns, selectFold]

theorem sync_zero_one_boundary :
    syncExecute (syncWitnessConfig 0) (fun _ => true) 0 = true ∧
      syncExecute (syncWitnessConfig 1) (fun _ => true) 0 = false ∧
      syncExecute (syncWitnessConfig 1) (fun _ => true) 1 = true := by
  decide

theorem sync_threshold_boundary :
    syncExecute (syncWitnessConfig 51) (fun _ => true) 51 = true ∧
    syncExecute (syncWitnessConfig 52) (fun _ => true) 52 = true ∧
    syncExecute (syncWitnessConfig 52) (fun _ => true) 53 = true := by
  simp only [sync_transport]
  decide

theorem sync_productive_all_latencies (delay s : Nat) :
    (syncWitnessConfig delay).Valid ∧
      syncExecute (syncWitnessConfig delay) (fun t => t == s) (s + delay) = true := by
  refine ⟨sync_witness_valid delay, ?_⟩
  simpa [Config.pipelineDepth, (sync_witness_latency delay).1, (sync_witness_latency delay).2]
    using sync_delivery (syncWitnessConfig delay) (fun t => t == s) s

end Casper.DecFir
