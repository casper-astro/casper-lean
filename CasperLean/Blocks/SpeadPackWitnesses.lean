import CasperLean.Blocks.SpeadPackProofs

namespace Casper.SpeadPack

/-- A legacy cached graph with stale direct-bit constants must be redrawn. -/
def staleGraph : Graph :=
  { ports := [⟨8, 7, true⟩]
    constants := [32769, 32770, 32771, 32772, 32775]
    itemCount := 5, payloadStages := 6, muxInputs := 7, padBits := 3 }

def changedWidth : Parameters :=
  { defaultParameters with directIds := [7], indirectIds := [] }

theorem stale_direct_mask_redraw :
    initializeResolved changedWidth staleGraph = .redrawn (redraw changedWidth) ∧
    staleGraph.constants ≠ encodedIds changedWidth := by decide

/-- Advertised length is live; EOF is not gated by valid. -/
def idleLengthOne (_ : Nat) : Input := ⟨false, false, 0, fun _ => 1⟩

theorem eof_without_valid :
    (output defaultConfig idleLengthOne 6).eof = true ∧
    (output defaultConfig idleLengthOne 6).valid = false := by decide

/-- Constructive service for every configuration: arm at clock 0, valid from clock 1.
Payload and header values remain arbitrary functions; equal payloads do not erase identity. -/
def operatingInput (data : Nat → Nat) (headers : Nat → Nat → Nat) (t : Nat) : Input :=
  ⟨decide (t = 0), decide (0 < t), data t, headers t⟩

theorem rising_threshold (d t : Nat) :
    rising (fun k => decide (d < k)) t = decide (t = d + 1) := by
  cases t with
  | zero => simp [rising, delayBool]
  | succ t =>
    simp only [rising, delayBool, Nat.succ_eq_add_one, Nat.le_add_left,
      if_true, Nat.add_sub_cancel]
    by_cases h : d < t
    · simp [h, show d < t + 1 by omega, show t ≠ d by omega]
    · by_cases hs : d < t + 1
      · have ht : t = d := by omega
        subst t
        simp
      · simp [hs, show t ≠ d by omega]

theorem latch_interval (start stop t : Nat) (h : start < stop) :
    latch (fun k => decide (k = stop)) (fun k => decide (k = start)) t =
      decide (start < t ∧ t ≤ stop) := by
  induction t with
  | zero => simp [latch]
  | succ t ih =>
    rw [latch, ih]
    by_cases hr : t = stop
    · subst t
      simp
    · by_cases hs : t = start
      · subst t
        simp [show start ≠ stop by omega, show start + 1 ≤ stop by omega]
      · have he : (start < t + 1 ∧ t + 1 ≤ stop) ↔ (start < t ∧ t ≤ stop) := by omega
        simp [hr, hs, he]

theorem operating_sync (data : Nat → Nat) (headers : Nat → Nat → Nat) (t : Nat) :
    specificationSync (operatingInput data headers) t = decide (t = 1) := by
  have hr : rising (fun k => decide (0 < k)) =
      fun k => decide (k = 1) := by
    funext k
    exact rising_threshold 0 k
  simp only [specificationSync, operatingInput, hr]
  rw [latch_interval 0 1 t (by decide)]
  by_cases h : t = 1
  · simp [h]
  · simp [h]

theorem operating_payload (c : Config) (data : Nat → Nat)
    (headers : Nat → Nat → Nat) (t : Nat) :
    payloadValid c (operatingInput data headers) t = decide (c.payloadDelay < t) := by
  simp only [payloadValid, delayBool, operatingInput]
  by_cases h : c.payloadDelay < t
  · simp [show c.payloadDelay ≤ t by omega, show 0 < t - c.payloadDelay by omega, h]
  · by_cases he : c.payloadDelay ≤ t
    · have ht : t = c.payloadDelay := by omega
      simp [ht]
    · simp [h, he]

theorem operating_header (c : Config) (data : Nat → Nat)
    (headers : Nat → Nat → Nat) (t : Nat) :
    specificationHeader c (operatingInput data headers) t =
      decide (1 < t ∧ t ≤ c.payloadDelay + 1) := by
  have hp : payloadValid c (operatingInput data headers) =
      fun k => decide (c.payloadDelay < k) := funext (operating_payload c data headers)
  have hr : rising (fun k => decide (c.payloadDelay < k)) =
      fun k => decide (k = c.payloadDelay + 1) := funext (rising_threshold c.payloadDelay)
  have hs : specificationSync (operatingInput data headers) =
      fun k => decide (k = 1) := funext (operating_sync data headers)
  simp only [specificationHeader, hp, hr, hs]
  exact latch_interval 1 (c.payloadDelay + 1) t (by simp [Config.payloadDelay] <;> omega)

theorem epoch_interval (d t : Nat) (hd : 1 ≤ d) :
    epochCount (fun k => decide (k = 1)) (fun k => decide (1 < k ∧ k ≤ d + 1)) t =
      min d (t - 2) := by
  induction t with
  | zero => simp [epochCount]
  | succ t ih =>
    rw [epochCount, ih]
    by_cases hr : t = 1
    · subst t
      simp
    · by_cases he : 1 < t ∧ t ≤ d + 1
      · have ha : min d (t - 2) = t - 2 := Nat.min_eq_right (by omega)
        have hb : min d (t + 1 - 2) = t + 1 - 2 := Nat.min_eq_right (by omega)
        simp [hr, he, ha, hb]
        omega
      · simp [hr, he]
        omega

theorem operating_epoch (c : Config) (data : Nat → Nat)
    (headers : Nat → Nat → Nat) (t : Nat) :
    epochCount (specificationSync (operatingInput data headers))
      (specificationHeader c (operatingInput data headers)) t = min c.payloadDelay (t - 2) := by
  have hs : specificationSync (operatingInput data headers) =
      fun k => decide (k = 1) := funext (operating_sync data headers)
  have hh : specificationHeader c (operatingInput data headers) =
      fun k => decide (1 < k ∧ k ≤ c.payloadDelay + 1) := funext (operating_header c data headers)
  rw [hs, hh]
  exact epoch_interval c.payloadDelay t (by simp [Config.payloadDelay] <;> omega)

/-- A satisfiable, parameterized input-side service condition, independent of implementation outputs. -/
theorem useful_operation (c : Config) (data : Nat → Nat)
    (headers : Nat → Nat → Nat) (t : Nat) (ht : 1 ≤ t) :
    PayloadService c (operatingInput data headers) t := by
  simp only [PayloadService, operating_epoch, Config.slots, Config.payloadDelay]
  omega

/-- Unbounded progress: every later clock delivers a valid tagged payload, for every H. -/
theorem productive_delivery (c : Config) (data : Nat → Nat)
    (headers : Nat → Nat → Nat) (t : Nat) (ht : 1 ≤ t) :
    (output c (operatingInput data headers) (t + c.outputLatency)).data = data t % 2 ^ c.wordBits ∧
    (output c (operatingInput data headers) (t + c.outputLatency)).valid = true ∧
    (output c (operatingInput data headers) (t + c.outputLatency)).origin = .payload (some t) := by
  have h := payload_delivery c (operatingInput data headers) t (useful_operation c data headers t ht)
  simpa [operatingInput, show 0 < t by omega] using h

/-- The source Assert-domain has a productive witness for every supported configuration. -/
theorem typed_useful_operation (c : Config) :
    ∃ x, LegalInput c x ∧ ∀ t, 1 ≤ t →
      PayloadService c x t ∧ (output c x (t + c.outputLatency)).valid = true ∧
      (output c x (t + c.outputLatency)).origin = .payload (some t) := by
  refine ⟨operatingInput (fun _ => 0) (fun _ _ => 0), ?_, ?_⟩
  · intro t
    constructor
    · exact Nat.pow_pos (by decide)
    · intro i hi hh
      exact Nat.pow_pos (by decide)
  · intro t ht
    have hp := productive_delivery c (fun _ => 0) (fun _ _ => 0) t ht
    exact ⟨useful_operation c _ _ t ht, hp.2⟩

theorem operating_selector (c : Config) (data : Nat → Nat)
    (headers : Nat → Nat → Nat) (t : Nat) :
    (run c (operatingInput data headers) t).selector = min c.slots (t - 2) := by
  rw [circuit_specification]
  simp only [specificationControl, operating_epoch, Config.slots, Config.payloadDelay]
  omega

theorem operating_preamble (c : Config) (data : Nat → Nat) (headers : Nat → Nat → Nat) :
    (output c (operatingInput data headers) 3).data = prefixWord c % 2 ^ c.wordBits ∧
    (output c (operatingInput data headers) 3).valid = true ∧
    (output c (operatingInput data headers) 3).origin = .preamble := by
  have hs : (run c (operatingInput data headers) 2).selector = 0 := by
    rw [operating_selector]
    simp
  have hh : (run c (operatingInput data headers) 2).headerArmed = true := by
    rw [circuit_specification]
    simp [specificationControl, operating_header, Config.payloadDelay]
  simp [output, hs, mux, busy, writingHeader, hh, Config.slots]

/-- Every ordinary header is sampled at the qualified valid edge (clock 1). -/
theorem operating_item (c : Config) (data : Nat → Nat) (headers : Nat → Nat → Nat)
    (i : Nat) (hi : 1 ≤ i) (hh : i ≤ c.headers) (hf : i ≠ 4) :
    (output c (operatingInput data headers) (i + 3)).data =
      ((c.headerIds[i - 1]?.getD 0) * 2 ^ c.valueBits + headers 1 i % 2 ^ c.valueBits) % 2 ^ c.wordBits ∧
    (output c (operatingInput data headers) (i + 3)).valid = true ∧
    (output c (operatingInput data headers) (i + 3)).origin = .item i (some 1) := by
  have hc : i + 3 = (i + 2) + 1 := by omega
  have hs : (run c (operatingInput data headers) (i + 2)).selector = i := by
    rw [operating_selector]
    simp only [Config.slots]
    omega
  have ha : (run c (operatingInput data headers) (i + 2)).headerArmed = true := by
    rw [circuit_specification]
    simp only [specificationControl, operating_header, Config.payloadDelay]
    simp [show 1 < i + 2 by omega, show i + 2 ≤ c.headers + 2 + 1 by omega]
  rw [hc]
  simp [output, hs, mux, show i ≠ 0 by omega, hh, itemWord, concatenate,
    headerLow, hf, headerDelay, delayedClock, delay, operatingInput,
    busy, writingHeader, ha, Config.slots, show i < c.headers + 1 by omega]

/-- No earlier ready: simultaneous ready/valid cannot arm a header start. -/
def simultaneousInput (t : Nat) : Input :=
  ⟨decide (t = 1), decide (t = 1), 42, fun _ => 1⟩

theorem simultaneous_ready_is_too_late :
    newSync simultaneousInput 1 (run defaultConfig simultaneousInput 1) = false ∧
    (run defaultConfig simultaneousInput 2).armed = false ∧
    (output defaultConfig simultaneousInput 11).valid = true ∧
    (output defaultConfig simultaneousInput 11).origin = .preamble := by decide

/-- A new sync during an unfinished header sequence restarts the selector and reports overflow. -/
def overlappingInput (t : Nat) : Input :=
  ⟨decide (t = 0 ∨ t = 3), decide (t = 1 ∨ t = 2 ∨ t = 4), 42, fun _ => 1⟩

theorem overlapping_sync_reports_overflow :
    (output defaultConfig overlappingInput 4).overflow = true ∧
    (run defaultConfig overlappingInput 5).selector = 0 ∧
    (output defaultConfig overlappingInput 6).origin = .preamble := by decide

/-- Changing the header value at the qualified valid edge exercises the repaired
combinational length conversion. -/
def changingHeaderInput : Nat → Input :=
  operatingInput (fun _ => 0) (fun t _ => if t = 0 then 1 else 2)

theorem changed_header_four_uses_current_value :
    (output defaultConfig changingHeaderInput 7).data = 8388612 * 2 ^ 40 + 16 ∧
    (output defaultConfig changingHeaderInput 7).data ≠ 8388612 * 2 ^ 40 + 8 ∧
    (output defaultConfig changingHeaderInput 7).origin = .item 4 (some 1) := by decide

end Casper.SpeadPack
