import CasperLean.Blocks.SpeadPackWitnesses

namespace Casper.SpeadPack

/-- Item four samples the same qualified valid edge as every other header.
The repaired zero-latency Convert maps its word length to the byte field. -/
theorem operating_item_four (c : Config) (data : Nat → Nat)
    (headers : Nat → Nat → Nat) (hh : 4 ≤ c.headers) :
    (output c (operatingInput data headers) 7).data =
      ((c.headerIds[3]?.getD 0) * 2 ^ c.valueBits +
        narrowedLength c (headers 1 4 % 2 ^ c.valueBits) * 2 ^ c.padBits) %
        2 ^ c.wordBits ∧
    (output c (operatingInput data headers) 7).valid = true ∧
    (output c (operatingInput data headers) 7).origin =
      .item 4 (some 1) := by
  have hs : (run c (operatingInput data headers) 6).selector = 4 := by
    rw [operating_selector]
    simp only [Config.slots]
    omega
  have ha : (run c (operatingInput data headers) 6).headerArmed = true := by
    rw [circuit_specification]
    simp only [specificationControl, operating_header, Config.payloadDelay]
    simp [show 6 ≤ c.headers + 2 + 1 by omega]
  simp [output, hs, mux, hh, itemWord, concatenate, headerLow, headerDelay,
    delayedClock, delay, operatingInput, busy, writingHeader, ha, Config.slots,
    show 4 < c.headers + 1 by omega]

/-- Finite service advertised by the length item: ready at zero, N valid inputs
at clocks 1 through N, then drain. Other header fields and data are arbitrary. -/
def packetInput (length : Nat) (data : Nat → Nat) (headers : Nat → Nat → Nat)
    (t : Nat) : Input :=
  ⟨decide (t = 0), decide (0 < t ∧ t ≤ length), data t,
    fun i => if i = 4 then length else headers t i⟩

theorem rising_finite_interval (delay length t : Nat) (hl : 0 < length) :
    rising (fun k => decide (delay < k ∧ k ≤ delay + length)) t =
      decide (t = delay + 1) := by
  cases t with
  | zero => simp [rising, delayBool]
  | succ t =>
    simp only [rising, delayBool, Nat.succ_eq_add_one, Nat.le_add_left,
      if_true, Nat.add_sub_cancel]
    by_cases ht : t = delay
    · subst t
      simp [show delay + 1 ≤ delay + length by omega]
    · by_cases hv : delay < t + 1 ∧ t + 1 ≤ delay + length
      · have hp : delay < t ∧ t ≤ delay + length := by omega
        simp [hv, hp, ht]
      · simp [hv, ht]

theorem packet_sync (length : Nat) (data : Nat → Nat)
    (headers : Nat → Nat → Nat) (hl : 0 < length) (t : Nat) :
    specificationSync (packetInput length data headers) t = decide (t = 1) := by
  have hr : rising (fun k => decide (0 < k ∧ k ≤ length)) =
      fun k => decide (k = 1) := by
    funext k
    simpa using rising_finite_interval 0 length k hl
  simp only [specificationSync, packetInput, hr]
  rw [latch_interval 0 1 t (by decide)]
  by_cases h : t = 1
  · simp [h]
  · simp [h]

theorem packet_payload (c : Config) (length : Nat) (data : Nat → Nat)
    (headers : Nat → Nat → Nat) (t : Nat) :
    payloadValid c (packetInput length data headers) t =
      decide (c.payloadDelay < t ∧ t ≤ c.payloadDelay + length) := by
  simp only [payloadValid, delayBool, packetInput]
  by_cases h : c.payloadDelay ≤ t
  · have hi : (0 < t - c.payloadDelay ∧ t - c.payloadDelay ≤ length) ↔
        (c.payloadDelay < t ∧ t ≤ c.payloadDelay + length) := by omega
    simp only [h, if_true, hi]
  · simp [h, show ¬c.payloadDelay < t by omega]

theorem packet_header (c : Config) (length : Nat) (data : Nat → Nat)
    (headers : Nat → Nat → Nat) (hl : 0 < length) (t : Nat) :
    specificationHeader c (packetInput length data headers) t =
      decide (1 < t ∧ t ≤ c.payloadDelay + 1) := by
  have hp : payloadValid c (packetInput length data headers) =
      fun k => decide (c.payloadDelay < k ∧ k ≤ c.payloadDelay + length) :=
    funext (packet_payload c length data headers)
  have hr : rising (fun k => decide (c.payloadDelay < k ∧ k ≤ c.payloadDelay + length)) =
      fun k => decide (k = c.payloadDelay + 1) :=
    funext (fun k => rising_finite_interval c.payloadDelay length k hl)
  have hs : specificationSync (packetInput length data headers) =
      fun k => decide (k = 1) := funext (packet_sync length data headers hl)
  simp only [specificationHeader, hp, hr, hs]
  exact latch_interval 1 (c.payloadDelay + 1) t (by simp [Config.payloadDelay] <;> omega)

theorem packet_header_epoch (c : Config) (length : Nat) (data : Nat → Nat)
    (headers : Nat → Nat → Nat) (hl : 0 < length) (t : Nat) :
    epochCount (specificationSync (packetInput length data headers))
      (specificationHeader c (packetInput length data headers)) t =
        min c.payloadDelay (t - 2) := by
  have hs : specificationSync (packetInput length data headers) =
      fun k => decide (k = 1) := funext (packet_sync length data headers hl)
  have hh : specificationHeader c (packetInput length data headers) =
      fun k => decide (1 < k ∧ k ≤ c.payloadDelay + 1) :=
    funext (packet_header c length data headers hl)
  rw [hs, hh]
  exact epoch_interval c.payloadDelay t (by simp [Config.payloadDelay] <;> omega)

/-- The finite stream itself establishes service; no output schedule is assumed. -/
theorem packet_service (c : Config) (length : Nat) (data : Nat → Nat)
    (headers : Nat → Nat → Nat) (hl : 0 < length) (t : Nat) (ht : 1 ≤ t) :
    PayloadService c (packetInput length data headers) t := by
  simp only [PayloadService, packet_header_epoch c length data headers hl,
    Config.slots, Config.payloadDelay]
  omega

/-- Payload clocks 1..N are delivered exactly once with their original identities.
After N the same delay path is invalid, so the final pipeline drain is explicit. -/
theorem finite_packet_delivery (c : Config) (length : Nat) (data : Nat → Nat)
    (headers : Nat → Nat → Nat) (hl : 0 < length) (t : Nat) (ht : 1 ≤ t) :
    (output c (packetInput length data headers) (t + c.outputLatency)).data =
      data t % 2 ^ c.wordBits ∧
    (output c (packetInput length data headers) (t + c.outputLatency)).valid =
      decide (t ≤ length) ∧
    (output c (packetInput length data headers) (t + c.outputLatency)).origin =
      .payload (some t) := by
  have h := payload_delivery c (packetInput length data headers) t
    (packet_service c length data headers hl t ht)
  simpa [packetInput, show 0 < t by omega] using h

theorem epoch_finite_payload (delay length t : Nat) (hd : 1 ≤ delay) :
    epochCount (fun k => decide (k = 1))
      (fun k => decide (delay < k ∧ k ≤ delay + length)) t =
        min length (t - (delay + 1)) := by
  induction t with
  | zero => simp [epochCount]
  | succ t ih =>
    rw [epochCount, ih]
    by_cases hr : t = 1
    · subst t
      simp [show 2 ≤ delay + 1 by omega]
    · by_cases he : delay < t ∧ t ≤ delay + length
      · have ha : min length (t - (delay + 1)) = t - (delay + 1) :=
          Nat.min_eq_right (by omega)
        have hb : min length (t + 1 - (delay + 1)) = t + 1 - (delay + 1) :=
          Nat.min_eq_right (by omega)
        simp [hr, he, ha, hb]
        omega
      · simp [hr, he]
        omega

theorem packet_data_count (c : Config) (length : Nat) (data : Nat → Nat)
    (headers : Nat → Nat → Nat) (hl : 0 < length) (t : Nat) :
    (run c (packetInput length data headers) t).dataCount =
      min length (t - (c.payloadDelay + 1)) % c.counterModulus := by
  rw [circuit_specification]
  simp only [specificationControl]
  have hs : specificationSync (packetInput length data headers) =
      fun k => decide (k = 1) := funext (packet_sync length data headers hl)
  have hp : payloadValid c (packetInput length data headers) =
      fun k => decide (c.payloadDelay < k ∧ k ≤ c.payloadDelay + length) :=
    funext (packet_payload c length data headers)
  rw [hs, hp, epoch_finite_payload c.payloadDelay length t]
  simp [Config.payloadDelay]

/-- With a stable representable advertised length and no counter wrap, EOF marks
the last valid payload. The global contract still retains ungated EOF outside it. -/
theorem finite_packet_eof (c : Config) (length : Nat) (data : Nat → Nat)
    (headers : Nat → Nat → Nat) (hc : Encodable c) (hl : 0 < length)
    (hcount : length ≤ c.counterModulus) (hvalue : length < 2 ^ c.valueBits)
    (t : Nat) (ht : 1 ≤ t) (hend : t ≤ length) :
    (output c (packetInput length data headers) (t + c.outputLatency)).eof =
      decide (t = length) := by
  have hclock : t + c.outputLatency = (t + c.payloadDelay) + 1 := by
    simp [Config.outputLatency, Config.payloadDelay]
    omega
  have hcounter : (run c (packetInput length data headers) (t + c.payloadDelay)).dataCount =
      t - 1 := by
    rw [packet_data_count c length data headers hl]
    have hi : t + c.payloadDelay - (c.payloadDelay + 1) = t - 1 := by omega
    rw [hi, Nat.min_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
  have hfill : 5 ≤ t + c.payloadDelay := by
    have hpos := (family_positive c hc).2.2.1
    omega
  rw [hclock]
  simp only [output, eofCompare, hcounter, delay, hfill, if_true,
    packetInput, Nat.mod_eq_of_lt hvalue]
  have hi : ((t - 1 : Nat) : Int) = (length : Int) - 1 ↔ t = length := by omega
  simp only [↓reduceIte, Nat.mod_eq_of_lt hvalue, hi]

/-- An upstream protocol defect: a one-word packet asserts EOF on its third
header item, before any payload. The comparator is deliberately not repaired. -/
theorem finite_packet_early_header_eof (c : Config) (data : Nat → Nat)
    (headers : Nat → Nat → Nat) (hc : Encodable c) :
    (output c (packetInput 1 data headers) 6).eof = true ∧
    (output c (packetInput 1 data headers) 6).valid = true ∧
    (output c (packetInput 1 data headers) 6).origin = .item 3 (some 1) := by
  have hsize := family_positive c hc
  have hcounter : (run c (packetInput 1 data headers) 5).dataCount = 0 := by
    rw [packet_data_count c 1 data headers (by decide)]
    simp [Nat.sub_eq_zero_of_le (show 5 ≤ c.payloadDelay + 1 by omega)]
  have hs : (run c (packetInput 1 data headers) 5).selector = 3 := by
    rw [circuit_specification]
    simp only [specificationControl, packet_header_epoch c 1 data headers (by decide)]
    omega
  have ha : (run c (packetInput 1 data headers) 5).headerArmed = true := by
    rw [circuit_specification]
    simp only [specificationControl, packet_header c 1 data headers (by decide)]
    simp [show 5 ≤ c.payloadDelay + 1 by omega]
  have hv : 1 < 2 ^ c.valueBits := by
    have hb : 0 < c.valueBits := by
      rcases hc with ⟨_, _, _, hb, _⟩
      omega
    cases h : c.valueBits with
    | zero => omega
    | succ n =>
      rw [Nat.pow_succ]
      have hp : 0 < 2 ^ n := Nat.pow_pos (by decide)
      omega
  simp [output, eofCompare, hcounter, delay, packetInput, Nat.mod_eq_of_lt hv,
    hs, mux, show 3 ≤ c.headers by omega, headerDelay, delayedClock,
    busy, writingHeader, ha, show 3 < c.slots by omega]

/-- Legal unsigned zero payloads and zero non-length fields witness finite useful
operation for every encodable configuration and every positive fitting length. -/
theorem typed_finite_packet (c : Config) (length : Nat) (hc : Encodable c)
    (hl : 0 < length) (hcount : length ≤ c.counterModulus)
    (hvalue : length < 2 ^ c.valueBits) :
    ∃ x, LegalInput c x ∧
      (∀ t, 1 ≤ t → t ≤ length →
        (output c x (t + c.outputLatency)).valid = true ∧
        (output c x (t + c.outputLatency)).origin = .payload (some t) ∧
        (output c x (t + c.outputLatency)).eof = decide (t = length)) ∧
      (∀ t, length < t → (output c x (t + c.outputLatency)).valid = false) := by
  refine ⟨packetInput length (fun _ => 0) (fun _ _ => 0), ?_, ?_, ?_⟩
  · intro t
    constructor
    · exact Nat.pow_pos (by decide)
    · intro i hi hh
      simp only [packetInput]
      split
      · exact hvalue
      · exact Nat.pow_pos (by decide)
  · intro t ht hend
    have hd := finite_packet_delivery c length (fun _ => 0) (fun _ _ => 0) hl t ht
    exact ⟨by simpa [hend] using hd.2.1, hd.2.2,
      finite_packet_eof c length _ _ hc hl hcount hvalue t ht hend⟩
  · intro t ht
    have hd := finite_packet_delivery c length (fun _ => 0) (fun _ _ => 0) hl t (by omega)
    simpa [show ¬t ≤ length by omega] using hd.2.1

end Casper.SpeadPack
