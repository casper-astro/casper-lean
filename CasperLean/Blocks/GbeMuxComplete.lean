import CasperLean.Core.Ports
import CasperLean.Blocks.GbeMux
import CasperLean.Blocks.GbeMuxSource

namespace Casper.GbeMux

/- Generic bit-level implementation bridge using core/Std lemmas. -/

theorem pack_getLsbD {f : Format} (x : Lane f) (k : Nat) :
    (pack x).getLsbD k = fieldBit x k := by
  unfold pack fieldBit busWidth
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ofBool]
  by_cases hd : k < f.dataBits
  · simp only [hd, ↓reduceIte]
  · by_cases hi : k < f.dataBits + f.ipBits
    · have hip : k - f.dataBits < f.ipBits := by omega
      simp only [hd, hi, hip, ↓reduceIte]
    · have hip : ¬ k - f.dataBits < f.ipBits := by omega
      simp only [hd, hi, hip, ↓reduceIte]
      by_cases h0 : k = f.dataBits + f.ipBits
      · have hs : k - f.dataBits - f.ipBits = 0 := by omega
        rw [if_pos h0, hs]
        simp
      · by_cases h1 : k = f.dataBits + f.ipBits + 1
        · have hs : k - f.dataBits - f.ipBits = 1 := by omega
          rw [if_neg h0, if_pos h1, hs]
          simp
        · by_cases h2 : k = f.dataBits + f.ipBits + 2
          · have hs : k - f.dataBits - f.ipBits = 2 := by omega
            rw [if_neg h0, if_neg h1, if_pos h2, hs]
            simp
          · have hs0 : ¬ k - f.dataBits - f.ipBits < 1 := by omega
            have hs1 : ¬ k - f.dataBits - f.ipBits - 1 < 1 := by omega
            have hs2 : k - f.dataBits - f.ipBits - 1 - 1 ≠ 0 := by omega
            rw [if_neg h0, if_neg h1, if_neg h2]
            simp only [hs0, hs1, hs2, ↓reduceIte, decide_false, Bool.false_and]

theorem readBits_getLsbD (bits : Nat → Bool) (start n k : Nat) :
    (readBits bits start n).getLsbD k =
      if k < n then bits (start + k) else false := by
  induction n with
  | zero => simp [readBits]
  | succ n ih =>
    simp only [readBits, BitVec.getLsbD_cons, ih]
    by_cases heq : k = n
    · subst k
      simp
    · by_cases hlt : k < n
      · have hs : k < n + 1 := by omega
        simp [heq, hlt, hs]
      · have hs : ¬ k < n + 1 := by omega
        simp [heq, hlt, hs]

theorem readBits_congr (bits bits' : Nat → Bool) (start n : Nat)
    (h : ∀ k, k < n → bits (start + k) = bits' (start + k)) :
    readBits bits start n = readBits bits' start n := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro k hk
  simp only [readBits_getLsbD, hk, ↓reduceIte]
  exact h k hk

theorem extract_eq_readBits {w : Nat} (b : BitVec w) (bits : Nat → Bool)
    (h : ∀ k, b.getLsbD k = bits k) (start n : Nat) :
    b.extractLsb' start n = readBits bits start n := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro k hk
  rw [BitVec.getLsbD_extractLsb', readBits_getLsbD]
  simpa only [hk, decide_true, Bool.true_and, ↓reduceIte] using h (start + k)

theorem readBits_of_bitvec {w : Nat} (b : BitVec w) (start n : Nat) :
    readBits b.getLsbD start n = b.extractLsb' start n := by
  exact (extract_eq_readBits b b.getLsbD (fun _ => rfl) start n).symm

theorem widened_pack_getLsbD {f : Format} (x : Lane f) (w : Nat)
    (hw : busWidth f ≤ w) (k : Nat) :
    ((pack x).setWidth w).getLsbD k = fieldBit x k := by
  rw [← BitVec.setWidth'_eq (x := pack x) hw]
  rw [BitVec.getLsbD_setWidth', pack_getLsbD]

theorem selectedBus_getLsbD {f0 f1 : Format} (s : State) (i : Input f0 f1)
    (k : Nat) :
    (selectedBus s i).getLsbD k =
      (if s.select then fieldBit i.lane1 else fieldBit i.lane0) k := by
  cases hs : s.select with
  | false =>
    simpa [selectedBus, hs] using
      widened_pack_getLsbD i.lane0 (max (busWidth f0) (busWidth f1))
        (Nat.le_max_left (busWidth f0) (busWidth f1)) k
  | true =>
    simpa [selectedBus, hs] using
      widened_pack_getLsbD i.lane1 (max (busWidth f0) (busWidth f1))
        (Nat.le_max_right (busWidth f0) (busWidth f1)) k

theorem output_eq_specOutput {f0 f1 : Format} (s : State) (i : Input f0 f1) :
    output s i = specOutput s.select i := by
  have hb := selectedBus_getLsbD s i
  have hdata := extract_eq_readBits (selectedBus s i)
    (if s.select then fieldBit i.lane1 else fieldBit i.lane0) hb 0 64
  have hip := extract_eq_readBits (selectedBus s i)
    (if s.select then fieldBit i.lane1 else fieldBit i.lane0) hb 64 32
  simp only [output, decode, specOutput, hdata, hip, hb]

theorem packet_readBits_data (x : Lane packetFormat) :
    readBits (fieldBit x) 0 64 = x.data := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro k hk
  rw [readBits_getLsbD]
  simp only [hk, ↓reduceIte, Nat.zero_add]
  simp only [fieldBit, packetFormat, hk, ↓reduceIte]

theorem packet_readBits_ip (x : Lane packetFormat) :
    readBits (fieldBit x) 64 32 = x.destIp := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro k hk
  have hlow : ¬ 64 + k < 64 := by omega
  have hip : 64 + k < 64 + 32 := by omega
  have hsub : 64 + k - 64 = k := by omega
  rw [readBits_getLsbD]
  simp only [hk, ↓reduceIte]
  simp only [fieldBit, packetFormat, hlow, hip, hsub, ↓reduceIte]

theorem packet_fieldBit_discard (x : Lane packetFormat) :
    fieldBit x 96 = x.discard := by
  simp [fieldBit, packetFormat]

theorem packet_fieldBit_eof (x : Lane packetFormat) :
    fieldBit x 97 = x.eof := by
  simp [fieldBit, packetFormat]

theorem packet_fieldBit_valid (x : Lane packetFormat) :
    fieldBit x 98 = x.valid := by
  simp [fieldBit, packetFormat]

theorem specOutput_eq_packetSpec (select : Bool)
    (i : Input packetFormat packetFormat) :
    specOutput select i = packetSpec select i := by
  cases select <;>
    simp [specOutput, packetSpec, packet_readBits_data, packet_readBits_ip,
      packet_fieldBit_valid, packet_fieldBit_eof, packet_fieldBit_discard]

theorem output_eq_packetSpec (s : State) (i : Input packetFormat packetFormat) :
    output s i = packetSpec s.select i := by
  rw [output_eq_specOutput, specOutput_eq_packetSpec]


theorem remembered_zero (fallback : Bool) (event value : Nat → Bool) :
    remembered fallback event value 0 = fallback := rfl

theorem remembered_succ (fallback : Bool) (event value : Nat → Bool) (t : Nat) :
    remembered fallback event value (t + 1) =
      if event t then value t else remembered fallback event value t := by
  cases h : event t <;> simp [remembered, latest, h]

theorem latest_before (event : Nat → Bool) (t k : Nat)
    (h : latest event t = some k) : k < t := by
  induction t with
  | zero => simp [latest] at h
  | succ t ih =>
    cases he : event t
    · simp [latest, he] at h
      exact Nat.lt_trans (ih h) (Nat.lt_succ_self t)
    · simp [latest, he] at h
      omega

theorem latest_was_event (event : Nat → Bool) (t k : Nat)
    (h : latest event t = some k) : event k = true := by
  induction t with
  | zero => simp [latest] at h
  | succ t ih =>
    cases he : event t
    · exact ih (by simpa [latest, he] using h)
    · have hk : t = k := by simpa [latest, he] using h
      simpa [← hk] using he

theorem marker0_succ {f0 f1 : Format} (input : Nat → Input f0 f1) (t : Nat) :
    marker0 input (t + 1) = if (input t).lane0.valid then
      (input t).lane0.eof || (input t).lane0.discard else marker0 input t := by
  exact remembered_succ _ _ _ _

theorem marker1_succ {f0 f1 : Format} (input : Nat → Input f0 f1) (t : Nat) :
    marker1 input (t + 1) = if (input t).lane1.valid then
      (input t).lane1.eof || (input t).lane1.discard else marker1 input t := by
  exact remembered_succ _ _ _ _

theorem selected_succ {f0 f1 : Format} (input : Nat → Input f0 f1) (t : Nat) :
    selected input (t + 1) = if request0 input t then false
      else if request1 input t then true else selected input t := by
  change remembered false _ _ (t + 1) = _
  rw [remembered_succ]
  cases h0 : request0 input t <;> cases h1 : request1 input t <;>
    simp [h0, h1, selected]

theorem specState_next {f0 f1 : Format} (input : Nat → Input f0 f1) (t : Nat) :
    next (specState input t) (input t) = specState input (t + 1) := by
  have register_self (old enable reset : Bool) :
      register old enable enable reset =
        if reset then false else if enable then true else old := by
    cases enable <;> cases reset <;> rfl
  unfold next
  rw [register_self]
  cases h0 : (input t).lane0.valid <;> cases h1 : (input t).lane1.valid <;>
    simp only [register, specState, marker0_succ, marker1_succ, selected_succ,
      terminal, setWire, resetWire, request0, request1, h0, h1]
    <;> simp

theorem stateAt_eq_specState {f0 f1 : Format} (input : Nat → Input f0 f1) (t : Nat) :
    stateAt input t = specState input t := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [stateAt, step, ih] using specState_next input t

theorem run_eq_specification {f0 f1 : Format} (input : Nat → Input f0 f1) (t : Nat) :
    run input t = specification input t := by
  simpa [run, step, stateAt_eq_specState, specification, specState]
    using output_eq_specOutput (specState input t) (input t)

theorem complete_contract {f0 f1 : Format} (input : Nat → Input f0 f1) (t : Nat) :
    stateAt input t = specState input t ∧ run input t = specification input t :=
  ⟨stateAt_eq_specState input t, run_eq_specification input t⟩

theorem packet_run (input : Nat → Input packetFormat packetFormat) (t : Nat) :
    run input t = packetSpec (stateAt input t).select (input t) := by
  exact output_eq_packetSpec _ _

theorem packet_run_history (input : Nat → Input packetFormat packetFormat) (t : Nat) :
    run input t = packetSpec (selected input t) (input t) := by
  simpa [stateAt_eq_specState, specState] using packet_run input t

theorem acknowledgement_routing {f0 f1 : Format} (s : State) (i : Input f0 f1) :
    ((output s i).ack0 || (output s i).ack1) = i.rdAck ∧
    ((output s i).ack0 && (output s i).ack1) = false ∧
    (output s i).status = s.select := by
  cases h : s.select <;> simp [output, decode, h]

theorem selector_reset_priority {f0 f1 : Format} (s : State) (i : Input f0 f1)
    (h : resetWire s i = true) : (next s i).select = false := by
  simp [next, register, h]

theorem selector_hold {f0 f1 : Format} (s : State) (i : Input f0 f1)
    (h0 : resetWire s i = false) (h1 : setWire s i = false) :
    (next s i).select = s.select := by
  simp [next, register, h0, h1]

theorem marker_registers {f0 f1 : Format} (s : State) (i : Input f0 f1) :
    (next s i).remember0 = (if i.lane0.valid then i.lane0.eof || i.lane0.discard else s.remember0) ∧
    (next s i).remember1 = (if i.lane1.valid then i.lane1.eof || i.lane1.discard else s.remember1) := by
  cases h0 : i.lane0.valid <;> cases h1 : i.lane1.valid <;>
    simp [next, register, terminal, h0, h1]

theorem next_independent_ack {f0 f1 : Format} (s : State) (i : Input f0 f1) (a b : Bool) :
    next s { i with rdAck := a } = next s { i with rdAck := b } := rfl

theorem state_independent_ack {f0 f1 : Format} (i j : Nat → Input f0 f1)
    (h0 : ∀ t, (i t).lane0 = (j t).lane0) (h1 : ∀ t, (i t).lane1 = (j t).lane1)
    (t : Nat) : stateAt i t = stateAt j t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [stateAt, step, next, setWire, resetWire, ih, h0 t, h1 t]

theorem state_prefix {f0 f1 : Format} (i j : Nat → Input f0 f1) (n : Nat)
    (h : ∀ t, t < n → i t = j t) : stateAt i n = stateAt j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp : stateAt i n = stateAt j n := ih (fun t ht => h t (by omega))
    simp [stateAt, step, hp, h n (by omega)]

theorem output_prefix {f0 f1 : Format} (i j : Nat → Input f0 f1) (n t : Nat)
    (h : ∀ k, k < n → i k = j k) (ht : t < n) : run i t = run j t := by
  have hs := state_prefix i j t (fun k hk => h k (by omega))
  simp [run, step, hs, h t ht]

theorem trace_length {f0 f1 : Format} (input : Nat → Input f0 f1) (n : Nat) :
    (trace input n).length = n := by simp [trace]

theorem transfer_origin {f0 f1 : Format} (input : Nat → Input f0 f1) (t : Nat)
    (event : Nat × Bool) (h : transfer input t = some event) :
    event.1 = t ∧ event.2 = (stateAt input t).select := by
  unfold transfer at h
  split at h
  · have he : (t, (run input t).status) = event := Option.some.inj h
    subst event
    simp [run, step, output, decode]
  · simp at h

theorem transfer_no_duplicate {f0 f1 : Format} (input : Nat → Input f0 f1) (t u : Nat)
    (event : Nat × Bool) (ht : transfer input t = some event)
    (hu : transfer input u = some event) : t = u := by
  have h1 := (transfer_origin input t event ht).1
  have h2 := (transfer_origin input u event hu).1
  omega

theorem transfer_order {f0 f1 : Format} (input : Nat → Input f0 f1) (t u : Nat)
    (first second : Nat × Bool) (ht : transfer input t = some first)
    (hu : transfer input u = some second) (htu : t < u) : first.1 < second.1 := by
  simpa [(transfer_origin input t first ht).1, (transfer_origin input u second hu).1] using htu

theorem transfer_eq_admission (input : Nat → Input packetFormat packetFormat) (t : Nat) :
    transfer input t = admission input t := by
  cases hs : (stateAt input t).select <;>
    cases h0 : (input t).lane0.valid <;> cases h1 : (input t).lane1.valid <;>
    cases ha : (input t).rdAck <;>
    simp [transfer, admission, packet_run, packetSpec, hs, h0, h1, ha]

theorem transferTrace_eq_admissionTrace
    (input : Nat → Input packetFormat packetFormat) (n : Nat) :
    transferTrace input n = admissionTrace input n := by
  have h : transfer input = admission input := funext (transfer_eq_admission input)
  simp only [transferTrace, admissionTrace, h]

theorem admitted_payload (input : Nat → Input packetFormat packetFormat) (t : Nat) :
    let x := if (stateAt input t).select then (input t).lane1 else (input t).lane0
    (run input t).data = x.data ∧ (run input t).ipAddr = x.destIp ∧
      (run input t).valid = x.valid ∧ (run input t).discard = x.discard ∧
      (run input t).eof = (x.valid && x.eof) := by
  cases hs : (stateAt input t).select <;> simp [packet_run, packetSpec, hs] <;> exact ⟨rfl, rfl⟩

theorem selected_true_persists {f0 f1 : Format} (input : Nat → Input f0 f1)
    (start n : Nat) (hs : selected input start = true)
    (h : ∀ k, k < n → request0 input (start + k) = false) :
    selected input (start + n) = true := by
  induction n with
  | zero => simpa using hs
  | succ n ih =>
    have hp := ih (fun k hk => h k (by omega))
    rw [Nat.add_succ, selected_succ]
    simp [h n (by omega), hp]

theorem selected_false_persists {f0 f1 : Format} (input : Nat → Input f0 f1)
    (start n : Nat) (hs : selected input start = false)
    (h : ∀ k, k < n → request1 input (start + k) = false) :
    selected input (start + n) = false := by
  induction n with
  | zero => simpa using hs
  | succ n ih =>
    have hp := ih (fun k hk => h k (by omega))
    rw [Nat.add_succ, selected_succ]
    simp [h n (by omega), hp]

theorem lane1_progress (input : Nat → Input packetFormat packetFormat) (u wait : Nat)
    (reset_clear : request0 input u = false) (request : request1 input u = true)
    (no_reset : ∀ k, k < wait → request0 input (u + 1 + k) = false)
    (available : (input (u + 1 + wait)).lane1.valid = true)
    (service : (input (u + 1 + wait)).rdAck = true) :
    transfer input (u + 1 + wait) = some (u + 1 + wait, true) := by
  have hs : selected input (u + 1) = true := by simp [selected_succ, reset_clear, request]
  have hp := selected_true_persists input (u + 1) wait hs no_reset
  simp [transfer, packet_run_history, packetSpec, hp, available, service]

theorem lane0_progress (input : Nat → Input packetFormat packetFormat) (u wait : Nat)
    (request : request0 input u = true)
    (no_set : ∀ k, k < wait → request1 input (u + 1 + k) = false)
    (available : (input (u + 1 + wait)).lane0.valid = true)
    (service : (input (u + 1 + wait)).rdAck = true) :
    transfer input (u + 1 + wait) = some (u + 1 + wait, false) := by
  have hs : selected input (u + 1) = false := by simp [selected_succ, request]
  have hp := selected_false_persists input (u + 1) wait hs no_set
  simp [transfer, packet_run_history, packetSpec, hp, available, service]

theorem zero_latency_startup (i : Input packetFormat packetFormat) :
    run (fun _ => i) 0 = packetSpec false i := by
  simpa [stateAt, initial] using packet_run (fun _ => i) 0


/-! Source-preserving operation and counterexample witnesses.
These declarations belong inside namespace Casper.GbeMux after packet_run and
output_eq_packetSpec are available. No external primitive claim is introduced. -/

/-- A canonical typed lane used only to describe concrete input-side histories. -/
def witnessLane (data : BitVec 64) (ip : BitVec 32)
    (valid eof discard : Bool) : Lane packetFormat :=
  ⟨data, ip, valid, eof, discard⟩

def witnessIdle : Lane packetFormat := witnessLane 0 0 false false false

/-- Permanently valid lane 0 with downstream service; lane 1 remains idle. -/
def lane0Witness (data : BitVec 64) (ip : BitVec 32) :
    Nat → Input packetFormat packetFormat :=
  fun _ => ⟨witnessLane data ip true false false, witnessIdle, true⟩

/-- Useful operation is satisfiable for every canonical payload and IP. -/
theorem lane0_witness_state (data : BitVec 64) (ip : BitVec 32) (t : Nat) :
    stateAt (lane0Witness data ip) t = initial := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp [stateAt, step, ih, next, register, resetWire, setWire,
        terminal, initial, lane0Witness, witnessLane, witnessIdle]

/-- Every clock of this indefinitely serviceable input history produces a word. -/
theorem lane0_productive_forever (data : BitVec 64) (ip : BitVec 32) (t : Nat) :
    run (lane0Witness data ip) t =
      ⟨data, true, ip, false, false, true, false, false⟩ := by
  rw [packet_run, lane0_witness_state]
  rfl

/-- Prime the remembered marker, terminate lane 0, then service lane 1 forever. -/
def lane1Witness (data : BitVec 64) (ip : BitVec 32) :
    Nat → Input packetFormat packetFormat
  | 0 => ⟨witnessIdle, witnessLane data ip true false false, false⟩
  | 1 => ⟨witnessLane 0 0 true true false,
      witnessLane data ip true false false, false⟩
  | _ + 2 => ⟨witnessIdle, witnessLane data ip true false false, true⟩

/-- The lane 1 witness reaches its selected state in exactly two clock updates. -/
theorem lane1_witness_state (data : BitVec 64) (ip : BitVec 32) (n : Nat) :
    stateAt (lane1Witness data ip) (n + 2) = ⟨true, false, true⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change next (stateAt (lane1Witness data ip) (n + 2))
        (lane1Witness data ip (n + 2)) = ⟨true, false, true⟩
      rw [ih]
      rfl

/-- Arbitrary lane 1 data and metadata are delivered indefinitely after priming. -/
theorem lane1_productive_forever (data : BitVec 64) (ip : BitVec 32) (n : Nat) :
    run (lane1Witness data ip) (n + 2) =
      ⟨data, true, ip, false, false, false, true, true⟩ := by
  rw [packet_run, lane1_witness_state]
  rfl

/-- With lane 0 always invalid, its remembered terminal flag and selector remain
false for every finite prefix, independently of widths, payloads and ack history. -/
theorem lane1_starvation_state {f0 f1 : Format} (input : Nat → Input f0 f1)
    (idle0 : ∀ k, (input k).lane0.valid = false) (t : Nat) :
    (stateAt input t).remember0 = false ∧
    (stateAt input t).select = false := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
      constructor
      · simp [stateAt, step, next, register, idle0 t, ih.1]
      · simp [stateAt, step, next, register, setWire, resetWire,
          terminal, idle0 t, ih.1, ih.2]

/-- Lane 1 is never acknowledged on the starvation history, even under arbitrary
and continuous downstream acknowledgement. -/
theorem lane1_starvation_ack {f0 f1 : Format} (input : Nat → Input f0 f1)
    (idle0 : ∀ k, (input k).lane0.valid = false) (t : Nat) :
    (run input t).ack1 = false ∧ (run input t).status = false := by
  have hs := (lane1_starvation_state input idle0 t).2
  simp [run, step, output, decode, hs]

/-- For canonical packet widths, starvation also means no output-valid event. -/
theorem lane1_starvation_no_output (input : Nat → Input packetFormat packetFormat)
    (idle0 : ∀ k, (input k).lane0.valid = false) (t : Nat) :
    (run input t).valid = false ∧ (run input t).ack1 = false := by
  have hs := (lane1_starvation_state input idle0 t).2
  rw [packet_run]
  simp [packetSpec, hs, idle0 t]

/-- Continuously offered lane 1 words and continuous downstream service do not
suffice to obtain a lane 1 transfer from initialization. -/
def starvedLane1Witness (data : BitVec 64) (ip : BitVec 32) :
    Nat → Input packetFormat packetFormat :=
  fun _ => ⟨witnessIdle, witnessLane data ip true false false, true⟩

theorem lane1_can_starve_forever (data : BitVec 64) (ip : BitVec 32) (t : Nat) :
    (starvedLane1Witness data ip t).lane1.valid = true ∧
    (starvedLane1Witness data ip t).rdAck = true ∧
    (run (starvedLane1Witness data ip) t).valid = false ∧
    (run (starvedLane1Witness data ip) t).ack1 = false := by
  have h := lane1_starvation_no_output (starvedLane1Witness data ip)
    (fun _ => rfl) t
  exact ⟨rfl, rfl, h.1, h.2⟩

/-- Simultaneous terminal/valid events activate both selector controls; the
modeled reset-before-enable primitive gives lane 0 priority. -/
theorem simultaneous_terminal_reset_priority {f0 f1 : Format}
    (s : State) (i : Input f0 f1)
    (v0 : i.lane0.valid = true) (v1 : i.lane1.valid = true)
    (e0 : i.lane0.eof = true) (e1 : i.lane1.eof = true) :
    setWire s i = true ∧ resetWire s i = true ∧ (next s i).select = false := by
  simp [setWire, resetWire, terminal, next, register, v0, v1, e0, e1]

/-- Both lanes continuously offering terminal words exposes fixed reset priority. -/
def bothTerminalWitness (data0 data1 : BitVec 64) (ip0 ip1 : BitVec 32) :
    Nat → Input packetFormat packetFormat :=
  fun _ => ⟨witnessLane data0 ip0 true true false,
    witnessLane data1 ip1 true true false, true⟩

theorem both_terminal_selected_zero (data0 data1 : BitVec 64)
    (ip0 ip1 : BitVec 32) (t : Nat) :
    (stateAt (bothTerminalWitness data0 data1 ip0 ip1) t).select = false := by
  cases t with
  | zero => rfl
  | succ t =>
      simp [stateAt, step, next, register, resetWire, terminal,
        bothTerminalWitness, witnessLane]

/-- Even with every offered word terminal and every clock serviced, lane 1 can
be excluded indefinitely by the represented reset priority. -/
theorem simultaneous_terminal_starvation (data0 data1 : BitVec 64)
    (ip0 ip1 : BitVec 32) (t : Nat) :
    (run (bothTerminalWitness data0 data1 ip0 ip1) t).status = false ∧
    (run (bothTerminalWitness data0 data1 ip0 ip1) t).ack1 = false := by
  rw [packet_run]
  simp [packetSpec, both_terminal_selected_zero, bothTerminalWitness]

/-- Prime h1 to false, then hold both valid inputs stable with rdAck=false.
The terminal lane 0 word requests a switch without being acknowledged. -/
def stalledSwitchWitness (data0 data1 : BitVec 64) (ip0 ip1 : BitVec 32) :
    Nat → Input packetFormat packetFormat
  | 0 => ⟨witnessIdle, witnessLane data1 ip1 true false false, false⟩
  | _ + 1 => ⟨witnessLane data0 ip0 true true false,
      witnessLane data1 ip1 true false false, false⟩

/-- Two adjacent clocks have identical source inputs and no acknowledgement, but
select different valid words. Payload identities are not collapsed. -/
theorem stalled_switch_witness (data0 data1 : BitVec 64) (ip0 ip1 : BitVec 32) :
    stalledSwitchWitness data0 data1 ip0 ip1 1 =
      stalledSwitchWitness data0 data1 ip0 ip1 2 ∧
    (stalledSwitchWitness data0 data1 ip0 ip1 1).rdAck = false ∧
    (run (stalledSwitchWitness data0 data1 ip0 ip1) 1).valid = true ∧
    (run (stalledSwitchWitness data0 data1 ip0 ip1) 2).valid = true ∧
    (run (stalledSwitchWitness data0 data1 ip0 ip1) 1).data = data0 ∧
    (run (stalledSwitchWitness data0 data1 ip0 ip1) 2).data = data1 ∧
    (run (stalledSwitchWitness data0 data1 ip0 ip1) 1).status = false ∧
    (run (stalledSwitchWitness data0 data1 ip0 ip1) 2).status = true := by
  simp [packet_run, packetSpec, stateAt, step, next, register, setWire,
    resetWire, terminal, initial, stalledSwitchWitness, witnessLane, witnessIdle]

/-- A distinguishing payload choice makes the failed stalled-output guarantee
observable in data as well as the status identity. -/
theorem stalled_output_can_change (data0 data1 : BitVec 64) (ip0 ip1 : BitVec 32)
    (distinct : data0 ≠ data1) :
    (run (stalledSwitchWitness data0 data1 ip0 ip1) 1).data ≠
      (run (stalledSwitchWitness data0 data1 ip0 ip1) 2).data := by
  simpa [packet_run, packetSpec, stateAt, step, next, register, setWire,
    resetWire, terminal, initial, stalledSwitchWitness, witnessLane, witnessIdle]
    using distinct

/-- Invalid EOF is suppressed, while discard and the selected acknowledgement
remain asserted: the eight public ports are signals, not optional events. -/
theorem invalid_sideband_witness (data : BitVec 64) (ip : BitVec 32) :
    output initial
      (⟨witnessLane data ip false true true, witnessIdle, true⟩ :
        Input packetFormat packetFormat) =
      ⟨data, false, ip, false, true, true, false, false⟩ := by
  rw [output_eq_packetSpec]
  rfl

/-- All Boolean input flag configurations of the zero-width resolved model.
There is no source mask rejection of these raw inputs; vendor legality is outside
this executable bit-vector model. Fixed output slices still have exact semantics. -/
def zeroWidthWitness (valid eof discard : Bool) : Input ⟨0, 0⟩ ⟨0, 0⟩ :=
  ⟨⟨0, 0, valid, eof, discard⟩, ⟨0, 0, false, false, false⟩, true⟩

theorem zero_width_full_partition (valid eof discard : Bool) :
    output initial (zeroWidthWitness valid eof discard) =
      ⟨BitVec.ofNat 64 ((if valid then 4 else 0) +
          (if eof then 2 else 0) + (if discard then 1 else 0)),
        false, 0, false, false, true, false, false⟩ := by
  cases valid <;> cases eof <;> cases discard <;> decide

/-- A noncanonical 65-bit payload places its high bit at the fixed IP LSB. -/
def widthShiftWitness : Input ⟨65, 31⟩ ⟨65, 31⟩ :=
  ⟨⟨18446744073709551616, 0, true, false, false⟩,
    ⟨0, 0, false, false, false⟩, true⟩

theorem noncanonical_width_misalignment :
    output initial widthShiftWitness =
      ⟨0, true, 1, false, false, true, false, false⟩ := by decide


end Casper.GbeMux

/-! Generic resolved-width event semantics and productive histories.
All widths below are mathematical BitVec widths; no vendor type legality is
asserted. Output events use the saved fixed valid slice at bit 98. -/
namespace Casper.GbeMux

/-- The public valid signal reads exactly bit 98 of the lane selected by the
independent input-event history, even when that bit is not the lane valid flag. -/
theorem run_valid_history {f0 f1 : Format} (input : Nat → Input f0 f1) (t : Nat) :
    (run input t).valid =
      (if selected input t then fieldBit (input t).lane1
        else fieldBit (input t).lane0) 98 := by
  rw [run_eq_specification]
  rfl

theorem run_status_history {f0 f1 : Format} (input : Nat → Input f0 f1) (t : Nat) :
    (run input t).status = selected input t := by
  rw [run_eq_specification]
  rfl

/-- An exact input-only characterization of every generic output event. -/
theorem transfer_history {f0 f1 : Format} (input : Nat → Input f0 f1) (t : Nat) :
    transfer input t =
      if ((if selected input t then fieldBit (input t).lane1
        else fieldBit (input t).lane0) 98 && (input t).rdAck)
      then some (t, selected input t) else none := by
  simp only [transfer, run_valid_history, run_status_history]

/-- Unsigned widening does not create bits above the source lane's packed width. -/
theorem fieldBit_out_of_range {f : Format} (x : Lane f) (k : Nat)
    (outside : busWidth f ≤ k) : fieldBit x k = false := by
  rw [← pack_getLsbD]
  exact BitVec.getLsbD_of_ge (pack x) k outside

/-- A short selected lane cannot produce output-valid, even when the other lane
is wide enough to make the full-precision mux bus extend past bit 98. -/
theorem selected_lane0_short_no_transfer {f0 f1 : Format}
    (input : Nat → Input f0 f1) (t : Nat)
    (grant : selected input t = false) (short : busWidth f0 ≤ 98) :
    (run input t).valid = false ∧ transfer input t = none := by
  have hv : (run input t).valid = false := by
    simpa [run_valid_history, grant] using
      fieldBit_out_of_range (input t).lane0 98 short
  exact ⟨hv, by simp [transfer, hv]⟩

theorem selected_lane1_short_no_transfer {f0 f1 : Format}
    (input : Nat → Input f0 f1) (t : Nat)
    (grant : selected input t = true) (short : busWidth f1 ≤ 98) :
    (run input t).valid = false ∧ transfer input t = none := by
  have hv : (run input t).valid = false := by
    simpa [run_valid_history, grant] using
      fieldBit_out_of_range (input t).lane1 98 short
  exact ⟨hv, by simp [transfer, hv]⟩

/-- The short/short width class has no output transfers under any control,
payload, acknowledgement, or history. Progress is impossible in this class. -/
theorem short_buses_no_transfer {f0 f1 : Format}
    (input : Nat → Input f0 f1) (short0 : busWidth f0 ≤ 98)
    (short1 : busWidth f1 ≤ 98) (t : Nat) :
    (run input t).valid = false ∧ transfer input t = none := by
  cases hs : selected input t with
  | false => exact selected_lane0_short_no_transfer input t hs short0
  | true => exact selected_lane1_short_no_transfer input t hs short1

/-- Every finite observed transfer trace is empty in the short/short class. -/
theorem short_buses_empty_trace {f0 f1 : Format}
    (input : Nat → Input f0 f1) (short0 : busWidth f0 ≤ 98)
    (short1 : busWidth f1 ≤ 98) (n : Nat) : transferTrace input n = [] := by
  have h : ∀ t, transfer input t = none :=
    fun t => (short_buses_no_transfer input short0 short1 t).2
  simp [transferTrace, h]

/-- Generic lane 1 progress uses the source-selected bit 98, plus an input-side
grant and non-opposing requests. It does not assume a future output event. -/
theorem generic_lane1_progress {f0 f1 : Format} (input : Nat → Input f0 f1)
    (u wait : Nat) (reset_clear : request0 input u = false)
    (request : request1 input u = true)
    (no_reset : ∀ k, k < wait → request0 input (u + 1 + k) = false)
    (available : fieldBit (input (u + 1 + wait)).lane1 98 = true)
    (service : (input (u + 1 + wait)).rdAck = true) :
    transfer input (u + 1 + wait) = some (u + 1 + wait, true) := by
  have hs : selected input (u + 1) = true := by
    simp [selected_succ, reset_clear, request]
  have hp := selected_true_persists input (u + 1) wait hs no_reset
  simp [transfer_history, hp, available, service]

/-- Generic lane 0 progress retains the same reset-first grant discipline. -/
theorem generic_lane0_progress {f0 f1 : Format} (input : Nat → Input f0 f1)
    (u wait : Nat) (request : request0 input u = true)
    (no_set : ∀ k, k < wait → request1 input (u + 1 + k) = false)
    (available : fieldBit (input (u + 1 + wait)).lane0 98 = true)
    (service : (input (u + 1 + wait)).rdAck = true) :
    transfer input (u + 1 + wait) = some (u + 1 + wait, false) := by
  have hs : selected input (u + 1) = false := by
    simp [selected_succ, request]
  have hp := selected_false_persists input (u + 1) wait hs no_set
  simp [transfer_history, hp, available, service]

/-- All payload/IP bits are one, with independently chosen Boolean flags. -/
def genericWitnessLane (f : Format) (valid eof discard : Bool) : Lane f :=
  ⟨BitVec.allOnes f.dataBits, BitVec.allOnes f.ipBits, valid, eof, discard⟩

def genericWitnessIdle (f : Format) : Lane f := ⟨0, 0, false, false, false⟩

/-- Every existing packed bit is one when all three flags are also one. -/
theorem generic_full_fieldBit (f : Format) (k : Nat) (inside : k < busWidth f) :
    fieldBit (genericWitnessLane f true true true) k = true := by
  by_cases hd : k < f.dataBits
  · simp [fieldBit, genericWitnessLane, hd]
  · by_cases hi : k < f.dataBits + f.ipBits
    · have hip : k - f.dataBits < f.ipBits := by omega
      simp [fieldBit, genericWitnessLane, hd, hi, hip]
    · have hp : k = f.dataBits + f.ipBits ∨
          k = f.dataBits + f.ipBits + 1 ∨
          k = f.dataBits + f.ipBits + 2 := by
        simp only [busWidth] at inside
        omega
      rcases hp with h | h | h <;>
        simp [fieldBit, genericWitnessLane, hd, hi, h]

/-- Lane 0 is continually offered and serviced, with every packed bit set. -/
def genericLane0Witness (f0 f1 : Format) : Nat → Input f0 f1 :=
  fun _ => ⟨genericWitnessLane f0 true true true, genericWitnessIdle f1, true⟩

theorem generic_lane0_witness_selector (f0 f1 : Format) (t : Nat) :
    (stateAt (genericLane0Witness f0 f1) t).select = false := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp [stateAt, step, next, register, setWire, resetWire, terminal,
        genericLane0Witness, genericWitnessLane, genericWitnessIdle, ih]

/-- For every lane 0 width that contains bit 98, and every other-lane width,
this explicit history has a valid, acknowledged lane 0 transfer at every clock. -/
theorem generic_lane0_productive_forever (f0 f1 : Format)
    (capable : 98 < busWidth f0) (t : Nat) :
    (genericLane0Witness f0 f1 t).lane0.valid = true ∧
    (genericLane0Witness f0 f1 t).rdAck = true ∧
    (run (genericLane0Witness f0 f1) t).valid = true ∧
    transfer (genericLane0Witness f0 f1) t = some (t, false) := by
  have hs : selected (genericLane0Witness f0 f1) t = false := by
    simpa [stateAt_eq_specState, specState] using
      generic_lane0_witness_selector f0 f1 t
  have hb := generic_full_fieldBit f0 98 capable
  have hv : (run (genericLane0Witness f0 f1) t).valid = true := by
    simpa [run_valid_history, hs, genericLane0Witness] using hb
  have ht : transfer (genericLane0Witness f0 f1) t = some (t, false) := by
    simp [transfer_history, hs, genericLane0Witness, hb]
  exact ⟨rfl, rfl, hv, ht⟩

/-- Prime the remembered marker with a nonterminal lane 1 offer, terminate
lane 0 at clock 1, then offer and service all-one lane 1 words indefinitely. -/
def genericLane1Witness (f0 f1 : Format) : Nat → Input f0 f1
  | 0 => ⟨genericWitnessIdle f0, genericWitnessLane f1 true false false, false⟩
  | 1 => ⟨genericWitnessLane f0 true true false,
      genericWitnessLane f1 true false false, false⟩
  | _ + 2 => ⟨genericWitnessIdle f0, genericWitnessLane f1 true true true, true⟩

theorem generic_lane1_witness_state (f0 f1 : Format) (n : Nat) :
    stateAt (genericLane1Witness f0 f1) (n + 3) = ⟨true, true, true⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change next (stateAt (genericLane1Witness f0 f1) (n + 3))
        (genericLane1Witness f0 f1 (n + 3)) = ⟨true, true, true⟩
      rw [ih]
      rfl

/-- Lane 1 is selected from clock 2 onward, including the first transfer. -/
theorem generic_lane1_witness_selector (f0 f1 : Format) (n : Nat) :
    (stateAt (genericLane1Witness f0 f1) (n + 2)).select = true := by
  cases n with
  | zero => rfl
  | succ n =>
      change (stateAt (genericLane1Witness f0 f1) (n + 3)).select = true
      rw [generic_lane1_witness_state]

/-- Every lane 1 width that contains bit 98 has an indefinitely productive
history after two clock updates, even when lane 0 has zero-width fields. -/
theorem generic_lane1_productive_forever (f0 f1 : Format)
    (capable : 98 < busWidth f1) (n : Nat) :
    (genericLane1Witness f0 f1 (n + 2)).lane1.valid = true ∧
    (genericLane1Witness f0 f1 (n + 2)).rdAck = true ∧
    (run (genericLane1Witness f0 f1) (n + 2)).valid = true ∧
    transfer (genericLane1Witness f0 f1) (n + 2) = some (n + 2, true) := by
  have hs : selected (genericLane1Witness f0 f1) (n + 2) = true := by
    simpa [stateAt_eq_specState, specState] using
      generic_lane1_witness_selector f0 f1 n
  have hb := generic_full_fieldBit f1 98 capable
  have hv : (run (genericLane1Witness f0 f1) (n + 2)).valid = true := by
    simpa [run_valid_history, hs, genericLane1Witness] using hb
  have ht : transfer (genericLane1Witness f0 f1) (n + 2) = some (n + 2, true) := by
    simp [transfer_history, hs, genericLane1Witness, hb]
  exact ⟨rfl, rfl, hv, ht⟩

end Casper.GbeMux

namespace Casper.GbeMux
namespace Simulink
open Casper.Simulink

inductive LanePin | data | destIp | valid | eof | discard
inductive OutPin | data | valid | ipAddr | eof | discard | ack0 | ack1 | status

def laneTy (f : Format) : LanePin → Casper.HW.Ty
  | .data => packed f.dataBits
  | .destIp => unsignedTy f.ipBits
  | _ => flagTy

def inputs (f0 f1 : Format) : Ports :=
  ⟨Sum (Bool × LanePin) Unit, Sum.elim
    (fun p => laneTy (if p.1 then f1 else f0) p.2) (fun _ => flagTy), false⟩

def outputs : Ports :=
  ⟨OutPin, fun
    | .data => packed 64
    | .ipAddr => unsignedTy 32
    | _ => flagTy, false⟩

def pins {f0 f1 : Format} (x : Stream (inputs f0 f1)) (t : Nat) : Input f0 f1 :=
  let d := (x t).data
  ⟨⟨d (.inl (false, .data)), d (.inl (false, .destIp)), d (.inl (false, .valid)) == 1,
     d (.inl (false, .eof)) == 1, d (.inl (false, .discard)) == 1⟩,
   ⟨d (.inl (true, .data)), d (.inl (true, .destIp)), d (.inl (true, .valid)) == 1,
     d (.inl (true, .eof)) == 1, d (.inl (true, .discard)) == 1⟩,
   d (.inr ()) == 1⟩

def frame (o : Output) : PortFrame outputs :=
  ⟨fun
    | .data => o.data
    | .ipAddr => o.ipAddr
    | .valid => BitVec.ofBool o.valid
    | .eof => BitVec.ofBool o.eof
    | .discard => BitVec.ofBool o.discard
    | .ack0 => BitVec.ofBool o.ack0
    | .ack1 => BitVec.ofBool o.ack1
    | .status => BitVec.ofBool o.status, false⟩

def block (f0 f1 : Format) : SimulinkBlock (inputs f0 f1) outputs :=
  ⟨fun x t => frame (run (pins x) t)⟩

theorem spec (f0 f1 : Format) :
    Spec (block f0 f1) (fun x t => frame (specification (pins x) t)) := by
  intro x
  funext t
  exact congrArg frame (complete_contract (pins x) t).2

end Simulink
end Casper.GbeMux
