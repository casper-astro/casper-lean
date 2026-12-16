import CasperLean.Blocks.SincosContract

namespace Casper.Blocks.SincosFamily

def selected (c : Config) : Waveform → Bool
  | .sine => hasSine c.mode
  | .cosine => hasCosine c.mode

theorem outputAt_data (c : Config) (images : Images c) (ins : Inputs α)
    (initial : α) (w : Waveform) (t : Nat)
    (hd : c.depthBits ≠ 0) (hw : selected c w = true) :
    outputAt (generate c images) ins initial (dataPort c w) t =
      dataSpec c images ins w t := by
  cases w with
  | sine => exact outputAt_sine c images ins initial t hd hw
  | cosine => exact outputAt_cosine c images ins initial t hd hw

/-- Register initialization is a present formatted zero with no event origin.
It does not assert a physical validity signal. -/
theorem data_startup (c : Config) (images : Images c) (ins : Inputs α)
    (initial : α) (w : Waveform) (t : Nat)
    (hd : c.depthBits ≠ 0) (hw : selected c w = true) (ht : t < c.latency) :
    outputAt (generate c images) ins initial (dataPort c w) t =
      some ⟨.data (word c 0), none⟩ := by
  rw [outputAt_data c images ins initial w t hd hw]
  simp [dataSpec, delaySpec, ht]

/-- Every present legal address is delivered at exactly its source clock plus
the common latency, even if later/current inputs are missing. -/
theorem data_delivery (c : Config) (images : Images c) (ins : Inputs α)
    (initial : α) (w : Waveform) (s : Nat) (a : Fin (2 ^ c.depthBits))
    (hd : c.depthBits ≠ 0) (hw : selected c w = true)
    (ha : addressAt ins (thetaPort c) s = some a.val) :
    outputAt (generate c images) ins initial (dataPort c w) (s + c.latency) =
      some ⟨.data (word c (images w a).val), some s⟩ := by
  rw [outputAt_data c images ins initial w (s + c.latency) hd hw]
  simp [dataSpec, delaySpec, coefficientSample, ha, a.isLt]

theorem sync_delivery (c : Config) (images : Images c) (ins : Inputs α)
    (initial value : α) (s : Nat) (hd : c.depthBits ≠ 0)
    (hs : c.handleSync = true) (hv : syncAt ins 1 s = some value) :
    outputAt (generate c images) ins initial 1 (s + c.latency) =
      some ⟨.sync value, some s⟩ := by
  rw [outputAt_sync c images ins initial (s + c.latency) hd hs]
  simp [syncSpec, hv]

/-- A delivered data event identifies its unique source clock.  Identical
coefficient words at several addresses cannot disguise duplication/reordering. -/
theorem data_origin_clock (c : Config) (images : Images c) (ins : Inputs α)
    (initial : α) (w : Waveform) (t s : Nat)
    (hd : c.depthBits ≠ 0) (hw : selected c w = true)
    (ho : originOf (outputAt (generate c images) ins initial (dataPort c w) t) = some s) :
    t = s + c.latency := by
  rw [outputAt_data c images ins initial w t hd hw] at ho
  by_cases ht : t < c.latency
  · simp [dataSpec, delaySpec, ht, originOf] at ho
  · cases ha : addressAt ins (thetaPort c) (t - c.latency) with
    | none => simp [dataSpec, delaySpec, ht, coefficientSample, ha, originOf] at ho
    | some a =>
      by_cases hab : a < 2 ^ c.depthBits
      · simp [dataSpec, delaySpec, ht, coefficientSample, ha, hab, originOf] at ho
        omega
      · simp [dataSpec, delaySpec, ht, coefficientSample, ha, hab, originOf] at ho

theorem no_event_duplication (c : Config) (images : Images c) (ins : Inputs α)
    (initial : α) (w : Waveform) (s t u : Nat)
    (hd : c.depthBits ≠ 0) (hw : selected c w = true)
    (ht : originOf (outputAt (generate c images) ins initial (dataPort c w) t) = some s)
    (hu : originOf (outputAt (generate c images) ins initial (dataPort c w) u) = some s) :
    t = u := by
  rw [data_origin_clock c images ins initial w t s hd hw ht,
    data_origin_clock c images ins initial w u s hd hw hu]

theorem event_order (c : Config) (images : Images c) (ins : Inputs α)
    (initial : α) (w : Waveform) (s r t u : Nat)
    (hd : c.depthBits ≠ 0) (hw : selected c w = true)
    (ht : originOf (outputAt (generate c images) ins initial (dataPort c w) t) = some s)
    (hu : originOf (outputAt (generate c images) ins initial (dataPort c w) u) = some r) :
    (t < u ↔ s < r) := by
  rw [data_origin_clock c images ins initial w t s hd hw ht,
    data_origin_clock c images ins initial w u r hd hw hu]
  omega

theorem data_sync_alignment (c : Config) (images : Images c) (ins : Inputs α)
    (initial value : α) (w : Waveform) (s : Nat) (a : Fin (2 ^ c.depthBits))
    (hd : c.depthBits ≠ 0) (hw : selected c w = true) (hs : c.handleSync = true)
    (ha : addressAt ins (thetaPort c) s = some a.val) (hv : syncAt ins 1 s = some value) :
    originOf (outputAt (generate c images) ins initial (dataPort c w) (s + c.latency)) = some s ∧
    originOf (outputAt (generate c images) ins initial 1 (s + c.latency)) = some s := by
  rw [data_delivery c images ins initial w s a hd hw ha,
    sync_delivery c images ins initial value s hd hs hv]
  simp [originOf]

/-- Arbitrary changes to every input other than the theta value are irrelevant
to a data output. In particular, sync is not an enable, reset or resync. -/
theorem sync_does_not_control_data (c : Config) (images : Images c)
    (ins other : Inputs α) (initial : α) (w : Waveform) (t : Nat)
    (hd : c.depthBits ≠ 0) (hw : selected c w = true)
    (h : ∀ s, addressAt ins (thetaPort c) s = addressAt other (thetaPort c) s) :
    outputAt (generate c images) ins initial (dataPort c w) t =
      outputAt (generate c images) other initial (dataPort c w) t := by
  rw [outputAt_data c images ins initial w t hd hw,
    outputAt_data c images other initial w t hd hw]
  simp only [dataSpec, delaySpec, coefficientSample, h]

theorem sync_independent_of_theta (c : Config) (images : Images c)
    (ins other : Inputs α) (initial : α) (t : Nat)
    (hd : c.depthBits ≠ 0) (hs : c.handleSync = true)
    (h : ∀ s, syncAt ins 1 s = syncAt other 1 s) :
    outputAt (generate c images) ins initial 1 t =
      outputAt (generate c images) other initial 1 t := by
  rw [outputAt_sync c images ins initial t hd hs,
    outputAt_sync c images other initial t hd hs]
  simp only [syncSpec, h]

/-- Exact width, sign and signed binary point are carried with every delivered
word; no arithmetic or truncation occurs in the pipeline after ROM resolution. -/
theorem delivered_format (c : Config) (images : Images c) (w : Waveform)
    (a : Fin (2 ^ c.depthBits)) :
    (word c (images w a).val).width = c.bitWidth ∧
    (word c (images w a).val).binaryPoint = coefficientBinPoint c.bitWidth c.symmetric ∧
    (word c (images w a).val).signed = true ∧
    (word c (images w a).val).bits < 2 ^ c.bitWidth := by
  exact ⟨rfl, rfl, rfl, (images w a).isLt⟩

/-- All active configuration classes have a productive, arbitrary-long legal
input witness, including every positive depth/width and every latency. -/
theorem productive_witness (c : Config) (images : Images c) (initial value : α)
    (w : Waveform) (hd : c.depthBits ≠ 0) (hw : selected c w = true) :
    ∃ ins : Inputs α, ∀ s,
      outputAt (generate c images) ins initial (dataPort c w) (s + c.latency) =
        some ⟨.data (word c (images w ⟨0, Nat.pow_pos (by decide)⟩).val), some s⟩ := by
  refine ⟨portInputs c (fun _ => some 0) (fun _ => some value), ?_⟩
  intro s
  exact data_delivery c images _ initial w s ⟨0, Nat.pow_pos (by decide)⟩ hd hw
    (portInputs_theta c _ _ s)

/-- Sufficient service is entirely input-side: present in-range addresses.
There is no fairness or downstream-ready assumption because no such port exists. -/
theorem unbounded_progress (c : Config) (images : Images c) (ins : Inputs α)
    (initial : α) (w : Waveform) (hd : c.depthBits ≠ 0) (hw : selected c w = true)
    (service : ∀ s, ∃ a : Fin (2 ^ c.depthBits), addressAt ins (thetaPort c) s = some a.val) :
    ∀ bound, ∃ t, bound ≤ t ∧
      originOf (outputAt (generate c images) ins initial (dataPort c w) t) = some bound := by
  intro bound
  obtain ⟨a, ha⟩ := service bound
  refine ⟨bound + c.latency, by omega, ?_⟩
  rw [data_delivery c images ins initial w bound a hd hw ha]
  rfl

/-- The first data port actually delivers the cosine stream, including startup. -/
theorem cosine_only_first_data (c : Config) (images : Images c) (ins : Inputs α)
    (initial : α) (t : Nat) (hm : c.mode = .cosine) (hd : c.depthBits ≠ 0) :
    outputAt (generate c images) ins initial (if c.handleSync then 2 else 1) t =
      dataSpec c images ins .cosine t := by
  have h := outputAt_cosine c images ins initial t hd (by simp [hm, hasCosine])
  cases hs : c.handleSync <;> simpa [dataPort, inputBase, hm, hs] using h

end Casper.Blocks.SincosFamily
