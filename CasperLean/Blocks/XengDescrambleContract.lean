import CasperLean.Core.Ports
import CasperLean.Blocks.XengDescrambleCircuit

namespace CasperLean.Blocks.XengDescramble

/-- The mask's integer ceiling logarithm always supplies sufficient capacity. -/
theorem ceilLog2_capacity (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  by_cases hn : n ≤ 1
  · simp [ceilLog2, hn]
  · have hz : n - 1 ≠ 0 := by omega
    have hl : (n - 1).log2 < (n - 1).log2 + 1 := by omega
    have hp := (Nat.log2_lt hz).mp hl
    simp only [ceilLog2, ite_eq_right hn]
    omega

theorem planner_widening (c : Config) : inputWidth c ≤ paddedWidth c :=
  ceilLog2_capacity _

def maskReadConfig (c : Config) : Read.Config :=
  ⟨gap c, readStop c, readWidth c, gapWidth c⟩

theorem readWords_positive (c : Config) (h : Resolved c) : 0 < readWords c := by
  have hd : 0 < c.demux := by
    rcases h.2.2.2.1 with hd | hd | hd | hd <;> omega
  have he : 0 < elements c := by
    have ha := h.1
    unfold elements
    omega
  exact Nat.mul_pos hd he

/-- Width and terminal-count obligations are consequences of the mask planner,
not extra environmental hypotheses imposed on the circuit's users. -/
theorem mask_read_service_from_positive (c : Config) (hw : 0 < readWords c) :
    Read.ServiceConfig (maskReadConfig c) (readWords c) := by
  constructor
  · exact hw
  · rfl
  · change readWords c ≤ 2 ^ ceilLog2 (readStop c + 1)
    by_cases hg : gap c = 0
    · have hs : readStop c + 1 = readWords c := by
        simp only [readStop, ite_eq_left hg]
        omega
      rw [hs]
      exact ceilLog2_capacity _
    · have hb := ceilLog2_capacity (readWords c + 1)
      simp only [readStop, ite_eq_right hg]
      omega
  · intro hg
    change readWords c < 2 ^ ceilLog2 (readStop c + 1)
    have hz : gap c ≠ 0 := hg
    have hb := ceilLog2_capacity (readWords c + 1)
    simp only [readStop, ite_eq_right hz]
    omega
  · change gap c < 2 ^ max 1 (ceilLog2 (gap c + 1))
    have hb := ceilLog2_capacity (gap c + 1)
    have hm : 2 ^ ceilLog2 (gap c + 1) ≤
        2 ^ max 1 (ceilLog2 (gap c + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
    omega

theorem resolved_read_service (c : Config) (h : Resolved c) :
    Read.ServiceConfig (maskReadConfig c) (readWords c) :=
  mask_read_service_from_positive c (readWords_positive c h)

/-- Every demux choice has a productive read schedule at the library defaults. -/
theorem four_demux_service_witnesses :
    Read.ServiceConfig (maskReadConfig ⟨8,4,128,1⟩) 36 ∧
    Read.ServiceConfig (maskReadConfig ⟨8,4,128,2⟩) 72 ∧
    Read.ServiceConfig (maskReadConfig ⟨8,4,128,4⟩) 144 ∧
    Read.ServiceConfig (maskReadConfig ⟨8,4,128,8⟩) 288 := by
  exact ⟨resolved_read_service _ (by decide),
    resolved_read_service _ (by decide),
    resolved_read_service _ (by decide),
    resolved_read_service _ (by decide)⟩

theorem odd_antenna_service_witness :
    Read.ServiceConfig (maskReadConfig ⟨7,4,128,8⟩) 224 :=
  resolved_read_service _ odd_antenna_witness

theorem non_power_two_service_witness :
    Read.ServiceConfig (maskReadConfig ⟨6,4,128,4⟩) 84 :=
  resolved_read_service _ non_power_two_witness

theorem dense_service_witness :
    Read.ServiceConfig (maskReadConfig ⟨4,2,24,8⟩) 80 :=
  resolved_read_service _ dense_witness.1

theorem output_space_service_witness :
    elaborate ⟨4,1,1,8⟩ = .outputSpaceError ∧
    Parent.preflight ⟨6,4,7,2⟩ = some .outputSpace ∧
    Parent.preflight ⟨6,4,8,2⟩ = none ∧
    Read.ServiceConfig (maskReadConfig ⟨6,4,8,2⟩) 42 :=
  ⟨by decide, by decide, by decide, resolved_read_service _ (by decide)⟩

/-- All mathematically supported configurations inherit exact ordered delivery. -/
theorem resolved_read_delivery (c : Config) (hc : Resolved c)
    (i : Nat) (hi : i < readWords c) :
    Read.observe (maskReadConfig c)
      (Read.advance (maskReadConfig c) Read.initial (i * (gap c + 1) + gap c)) =
      (i, true) :=
  Read.service_delivery _ _ (resolved_read_service c hc) i hi

theorem demux_positive (c : Config) (h : Resolved c) : 0 < c.demux := by
  rcases h.2.2.2.1 with hd | hd | hd | hd <;> omega

theorem memory_spare_word (c : Config) (h : Resolved c) : readWords c < memoryDepth c := by
  have hd := demux_positive c h
  simp only [readWords, memoryDepth, Nat.add_mul, Nat.one_mul]
  rw [Nat.mul_comm c.demux]
  omega

theorem public_width (c : Config) (h : Resolved c) :
    Circuit.narrowWidth c = outputWidth c := by
  rcases h.2.2.2.1 with hd | hd | hd | hd <;>
    simp [Circuit.narrowWidth, outputWidth, packedWidth, Circuit.mode, hd, Data.Demux.lanes] <;> omega

theorem input_width_positive (c : Config) (h : Resolved c) : 0 < inputWidth c := by
  have hb := h.2.1
  unfold inputWidth
  omega

theorem read_addresses_in_memory (c : Config) (h : Resolved c)
    (i : Nat → Input (Circuit.Payload c)) (t : Nat) :
    (Circuit.readTrace c i t).element < memoryDepth c := by
  have hb := Read.run_address_le _ _ (resolved_read_service c h) (Circuit.starts c i) t
  have hd := memory_spare_word c h
  change (Read.run (maskReadConfig c) (Circuit.starts c i) t).element < memoryDepth c
  omega

/-- The independent output contract simplifies for the entire resolved domain:
read addresses cannot leave RAM. Collision observations remain explicit. -/
theorem output_value_history (c : Config) (h : Resolved c)
    (i : Nat → Input (Circuit.Payload c)) (t : Nat) :
    (Circuit.run c i (t+1)).output.acc =
      if Circuit.hits c (Circuit.requests c i t) (Circuit.readTrace c i t).element then
        .collision (Circuit.readTrace c i t).element (Circuit.requests c i t).address
      else .defined (Circuit.expectedCell c i t (Circuit.readTrace c i t).element) := by
  simpa [read_addresses_in_memory c h i t] using (Circuit.output_contract c i t).acc

/-- The exact signed value of every physical RAM component, at the unchanged
binary point 2*(inputBits-1). Only conjugation can wrap; widening cannot. -/
theorem stored_signed_exact (c : Config) (hc : Resolved c) (t a : Nat)
    (q : Circuit.Request c) (r : Fin (Circuit.mode c).lanes) :
    ((Circuit.storedCell c t q a).bits.extractLsb'
      (((Circuit.mode c).lanes - 1 - r.val) * paddedWidth c) (paddedWidth c)).toInt =
    (Data.selectConjugate q.conjugated q.data.payload
      (Data.readComponent (Circuit.mode c) (Circuit.chunk c a) r)).toInt := by
  rw [Circuit.stored_component]
  exact BitVec.toInt_signExtend_of_le hc.2.2.2.2.2.2.2

/-- Identity and value are connected to the original public input clock, not
inferred from payload equality. -/
theorem original_input_component (c : Config) (i : Nat → Input (Circuit.Payload c))
    (t a : Nat) (r : Fin (Circuit.mode c).lanes) :
    ((Circuit.storedCell c (t+2) (Circuit.requests c i (t+2)) a).bits).extractLsb'
      (((Circuit.mode c).lanes - 1 - r.val) * paddedWidth c) (paddedWidth c) =
    (Data.selectConjugate (Circuit.requests c i (t+2)).conjugated (i t).acc
      (Data.readComponent (Circuit.mode c) (Circuit.chunk c a) r)).signExtend (paddedWidth c) := by
  rw [Circuit.stored_component, (Circuit.request_input_identity c i t).2]

def wordAddress (c : Config) (wide : Nat) (k : Fin (Circuit.mode c).factor) : Nat :=
  wide * (Circuit.mode c).factor + k.val

theorem wordAddress_div (c : Config) (wide : Nat) (k : Fin (Circuit.mode c).factor) :
    wordAddress c wide k / (Circuit.mode c).factor = wide := by
  simp [wordAddress, Nat.add_div, Nat.div_eq_of_lt k.isLt, Data.factor_pos]
  exact Nat.mod_lt _ (Data.factor_pos _)

theorem wordAddress_mod (c : Config) (wide : Nat) (k : Fin (Circuit.mode c).factor) :
    wordAddress c wide k % (Circuit.mode c).factor = k.val := by
  simp [wordAddress, Nat.add_mod, Nat.mod_eq_of_lt k.isLt]

theorem wordAddress_injective (c : Config) (a b : Nat)
    (k l : Fin (Circuit.mode c).factor) (h : wordAddress c a k = wordAddress c b l) :
    a = b ∧ k = l := by
  constructor
  · have hd := congrArg (fun n => n / (Circuit.mode c).factor) h
    simpa only [wordAddress_div] using hd
  · apply Fin.ext
    have hm := congrArg (fun n => n % (Circuit.mode c).factor) h
    simpa only [wordAddress_mod] using hm

/-- A reset generated by the input controls followed by a long enough interval
without another start delivers each advertised narrow address at its exact
clock. No correctness of the scheduler is assumed by the environment. -/
theorem public_delivery (c : Config) (hc : Resolved c)
    (i : Nat → Input (Circuit.Payload c)) (base word : Nat)
    (hi : word < readWords c)
    (hs : Circuit.starts c i base = true)
    (armed : Circuit.readArmed c i (base+1) = true)
    (hq : ∀ j, j < word * (gap c + 1) + gap c →
      Circuit.starts c i (base+1+j) = false) :
    (Circuit.readTrace c i (base+1+(word * (gap c + 1)+gap c))).element = word ∧
    (Circuit.run c i (base+1+(word * (gap c + 1)+gap c)+1)).output.valid = true := by
  have hr := Read.restart_delivery _ _ (resolved_read_service c hc)
    (Circuit.starts c i) base word hi hs hq
  constructor
  · exact congrArg Prod.fst hr
  · have hv := congrArg Prod.snd hr
    have ho := (Circuit.output_contract c i (base+1+(word * (gap c + 1)+gap c))).valid
    rw [ho, show Circuit.readArmed c i (base+1+(word * (gap c + 1)+gap c)) = true from
      Casper.XengDescrambleGate.stays_armed _ _ _ _ armed, Bool.and_true]
    exact hv

/-- Combining ordered service and latest-event RAM semantics yields actual
delivery of the named stored event. The guards are concrete input-side memory
and restart conditions, including absence of overwrite and collision. -/
theorem public_event_delivery (c : Config) (hc : Resolved c)
    (i : Nat → Input (Circuit.Payload c)) (base a w n : Nat)
    (ha : a < readWords c)
    (hs : Circuit.starts c i base = true)
    (armed : Circuit.readArmed c i (base+1) = true)
    (hq : ∀ j, j < a * (gap c + 1)+gap c → Circuit.starts c i (base+1+j) = false)
    (ht : w+1+n = base+1+(a * (gap c + 1)+gap c))
    (hw : Circuit.hits c (Circuit.requests c i w) a = true)
    (hm : ∀ j, j ≤ n → Circuit.hits c (Circuit.requests c i (w+1+j)) a = false) :
    (Circuit.run c i (w+1+n+1)).output.valid = true ∧
    (Circuit.run c i (w+1+n+1)).output.acc =
      .defined (Circuit.storedCell c w (Circuit.requests c i w) a) := by
  have hp := public_delivery c hc i base a ha hs armed hq
  constructor
  · simpa [ht] using hp.2
  · apply Circuit.stored_event_delivery c i w n a hw hm
    · simpa [ht] using hp.1
    · have hd := memory_spare_word c hc; omega

/-- Child-composition theorem: the top interpreter really executes the two
independently specified controllers. It is not Netlist.run or a vendor model. -/
theorem child_composition (c : Config) (i : Nat → Input (Circuit.Payload c)) (t : Nat) :
    (Circuit.run c i t).write = Circuit.writeTrace c i t ∧
    (Circuit.run c i t).read = Circuit.readTrace c i t ∧
    WriteClockLaws c (Circuit.writeTrace c i t) (Circuit.writeTrace c i (t+1))
      (Circuit.tagInput c (i t) t) ∧
    Read.ClockLaws (Circuit.readConfig c) (Circuit.readTrace c i t) (Circuit.starts c i t)
      (Circuit.readTrace c i (t+1)) (Read.observe (Circuit.readConfig c) (Circuit.readTrace c i t)) := by
  exact ⟨Circuit.write_projection c i t, Circuit.read_projection c i t,
    write_execution_contract c _ _ t, Read.clock_laws _ _ _⟩

namespace WriteBounds

private theorem ceilingCapacity (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  by_cases hn : n ≤ 1
  · simp [ceilLog2, hn]
  · have hz : n - 1 ≠ 0 := by omega
    have hl : (n - 1).log2 < (n - 1).log2 + 1 := by omega
    have hp := (Nat.log2_lt hz).mp hl
    simp only [ceilLog2, ite_eq_right hn]
    omega

private theorem bitLengthCapacity (n : Nat) : n < 2 ^ bitLength n := by
  by_cases hn : n = 0
  · subst n; decide
  · exact (Nat.log2_lt hn).mp (show n.log2 < n.log2 + 1 by omega)

theorem demux_positive (c : Config) (h : Resolved c) : 0 < c.demux := by
  rcases h.2.2.2.1 with hd | hd | hd | hd <;> omega

theorem taps_positive (c : Config) : 0 < taps c := by unfold taps; omega

theorem validCount_positive (c : Config) (h : Resolved c) : 0 < validCount c :=
  Nat.mul_pos h.1 (taps_positive c)

theorem elements_positive (c : Config) (h : Resolved c) : 0 < elements c := by
  have ha := h.1
  unfold elements
  omega

/-- A count-limited primitive cannot leave its configured interval. The proof
also establishes that an ordinary increment never uses binary overflow. -/
theorem limitedCounter_interval (width lo hi value : Nat) (reset enable : Bool)
    (hlo : lo < hi) (hcap : hi ≤ 2 ^ width) (hv : lo ≤ value ∧ value < hi) :
    lo ≤ limitedCounter width lo (hi - 1) reset enable value ∧
      limitedCounter width lo (hi - 1) reset enable value < hi := by
  cases reset with
  | true => simpa [limitedCounter] using hlo
  | false =>
    cases enable with
    | false => simpa [limitedCounter] using hv
    | true =>
      by_cases ht : value = hi - 1
      · simpa [limitedCounter, ht] using hlo
      · have hn : value + 1 < hi := by omega
        have hm : value + 1 < 2 ^ width := by omega
        have hh : lo ≤ value + 1 ∧ value + 1 < hi := by omega
        simpa [limitedCounter, ht, Nat.mod_eq_of_lt hm] using hh

structure StateBounds (c : Config) (s : WriteState α) : Prop where
  front : s.front < pivot c
  back : pivot c ≤ s.back ∧ s.back < elements c
  element : s.element < validCount c
  tap : s.tap < taps c
  line : s.line < c.antennas

theorem initial_bounds (c : Config) (h : Resolved c) (zero : α) :
    StateBounds c (writeInit c zero) := by
  rcases h with ⟨ha, hbits, hacc, hd, hpdiv, hp, hpe, hpad⟩
  constructor
  · exact hp
  · exact ⟨Nat.le_refl _, hpe⟩
  · exact Nat.mul_pos ha (taps_positive c)
  · exact taps_positive c
  · exact ha

theorem step_bounds (c : Config) (hc : Resolved c) (s : WriteState α) (i : Input α)
    (h : StateBounds c s) : StateBounds c (writeStep c s i) := by
  have hp : 0 < pivot c := hc.2.2.2.2.2.1
  have hpe : pivot c < elements c := hc.2.2.2.2.2.2.1
  have hecap : elements c ≤ 2 ^ addressWidth c := ceilingCapacity _
  have hpcap : pivot c ≤ 2 ^ addressWidth c := by omega
  have he : 0 < elements c := elements_positive c hc
  constructor
  · exact (limitedCounter_interval (addressWidth c) 0 (pivot c) s.front
      s.resetDelay (s.validDelay2 && !lastTriangle s) hp hpcap
      ⟨Nat.zero_le _, h.front⟩).2
  · exact limitedCounter_interval (addressWidth c) (pivot c) (elements c) s.back
      s.resetDelay (s.validDelay2 && lastTriangle s && !blank s) hpe hecap h.back
  · have hvc : validCount c ≤ 2 ^ validWidth c := Nat.le_of_lt (bitLengthCapacity _)
    exact (limitedCounter_interval (validWidth c) 0 (validCount c) s.element
      (resetInput s i) s.validDelay1 (validCount_positive c hc) hvc
      ⟨Nat.zero_le _, h.element⟩).2
  · have htc : taps c ≤ 2 ^ tapWidth c := Nat.le_of_lt (bitLengthCapacity _)
    exact (limitedCounter_interval (tapWidth c) 0 (taps c) s.tap
      (resetInput s i) (lastTap c s || s.validDelay1) (taps_positive c) htc
      ⟨Nat.zero_le _, h.tap⟩).2
  · have hac : c.antennas ≤ 2 ^ antWidth c := ceilingCapacity _
    exact (limitedCounter_interval (antWidth c) 0 c.antennas s.line
      (resetInput s i) (lastTap c s && s.validDelay1) hc.1 hac
      ⟨Nat.zero_le _, h.line⟩).2

/-- All count-limited controller states remain in range under arbitrary legal
input histories, including stalls and simultaneous resets and enables. -/
theorem run_bounds (c : Config) (hc : Resolved c) (zero : α)
    (i : Nat → Input α) (t : Nat) : StateBounds c (writeRun c zero i t) := by
  induction t with
  | zero => exact initial_bounds c hc zero
  | succ t ih => exact step_bounds c hc _ _ ih

theorem writeAddress_lt (c : Config) (hc : Resolved c) (s : WriteState α)
    (h : StateBounds c s) : writeAddress s < elements c := by
  unfold writeAddress
  split
  · exact h.back.2
  · exact Nat.lt_trans h.front hc.2.2.2.2.2.2.1

theorem run_writeAddress_lt (c : Config) (hc : Resolved c) (zero : α)
    (i : Nat → Input α) (t : Nat) : writeAddress (writeRun c zero i t) < elements c :=
  writeAddress_lt c hc _ (run_bounds c hc zero i t)

theorem request_address_lt (c : Config) (hc : Resolved c)
    (i : Nat → Input (Circuit.Payload c)) (t : Nat) :
    (Circuit.requests c i t).address < elements c :=
  run_writeAddress_lt c hc (Circuit.zeroTagged c)
    (fun t => Circuit.tagInput c (i t) t) t

/-- Every one of the demux-factor narrow words of an accepted wide write is
inside the actual RAM depth. -/
theorem chunk_address_in_range (c : Config) (a k : Nat)
    (ha : a < elements c) (hk : k < c.demux) :
    a * c.demux + k < memoryDepth c := by
  have hm := Nat.mul_le_mul_right c.demux (show a + 1 ≤ elements c by omega)
  simp only [Nat.add_mul, Nat.one_mul] at hm
  unfold memoryDepth
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem chunk_quotient (a d k : Nat) (hk : k < d) :
    (a * d + k) / d = a := by
  apply Nat.div_eq_of_lt_le
  · omega
  · simp only [Nat.add_mul, Nat.one_mul]
    omega

theorem hits_every_chunk (c : Config) (hc : Resolved c) (r : Circuit.Request c)
    (he : r.enabled = true) (ha : r.address < elements c) (k : Nat) (hk : k < c.demux) :
    Circuit.hits c r (r.address * c.demux + k) = true := by
  have hb := chunk_address_in_range c r.address k ha hk
  have hq := chunk_quotient r.address c.demux k hk
  simp [Circuit.hits, he, hb, Circuit.mode_factor c hc, hq]

/-- Exact narrow-word write footprint: neither missing chunks nor unintended
addresses are concealed by equal payload values. -/
theorem hits_iff_chunk (c : Config) (hc : Resolved c) (r : Circuit.Request c)
    (he : r.enabled = true) (ha : r.address < elements c) (a : Nat) :
    Circuit.hits c r a = true ↔
      ∃ k, k < c.demux ∧ a = r.address * c.demux + k := by
  constructor
  · intro hh
    have hd := demux_positive c hc
    have hh' : a < memoryDepth c ∧ a / c.demux = r.address := by
      simpa [Circuit.hits, he, Circuit.mode_factor c hc] using hh
    have hq : a / c.demux = r.address := hh'.2
    refine ⟨a % c.demux, Nat.mod_lt _ hd, ?_⟩
    have hm := Nat.div_add_mod a c.demux
    rw [hq, Nat.mul_comm] at hm
    exact hm.symm
  · rintro ⟨k, hk, heq⟩
    subst a
    exact hits_every_chunk c hc r he ha k hk

theorem requested_write_covers_all_chunks (c : Config) (hc : Resolved c)
    (i : Nat → Input (Circuit.Payload c)) (t : Nat)
    (he : (Circuit.requests c i t).enabled = true) (a : Nat) :
    Circuit.hits c (Circuit.requests c i t) a = true ↔
      ∃ k, k < c.demux ∧ a = (Circuit.requests c i t).address * c.demux + k :=
  hits_iff_chunk c hc _ he (request_address_lt c hc i t) a

end WriteBounds


/-- A concrete legal service history: a continuously asserted window and valid,
with a fresh payload identity every clock and no externally asserted sync. -/
def continuousInput (payload : Nat → α) (t : Nat) : Input α :=
  ⟨payload t, true, false, true⟩

def numberedInput (t : Nat) : Input Nat := continuousInput id t

/-- Every nontrivial antenna configuration can actually accept a tagged payload.
The hypothesis restricts only configuration and the history is given explicitly. -/
theorem all_sizes_productive_prefix (c : Config) (hA : 2 ≤ c.antennas)
    (zero : α) (payload : Nat → α) :
    writeEnable (writeRun c zero (continuousInput payload) 3) = true ∧
    (writeRun c zero (continuousInput payload) 3).dataDelay2 = payload 1 := by
  have ht : taps c - 1 ≠ 0 := by simp only [taps]; omega
  have ht0 : 0 ≠ taps c - 1 := Ne.symm ht
  have hp : 1 < 2 ^ tapWidth c := by
    have h := Nat.two_pow_pos (taps c).log2
    simp only [tapWidth, bitLength, Nat.pow_succ]
    omega
  have hm : 1 % 2 ^ tapWidth c = 1 := Nat.mod_eq_of_lt hp
  simp [writeEnable, blank, lastTriangle, writeRun, writeStep, writeInit,
    continuousInput, extendedWindow, resetInput, lastTap, limitedCounter, ht0, hm]

/-- Input validity and window service give exact two-clock presence metadata,
without assuming a desired output contract. -/
theorem continuous_valid_after_two (c : Config) (zero : α)
    (payload : Nat → α) (t : Nat) :
    (writeRun c zero (continuousInput payload) (t+2)).validDelay2 = true := by
  rw [write_two_cycle_valid]
  simp [continuousInput, extendedWindow]

def denseConfig (d : Nat) : Config := ⟨4, 2, 3*d, d⟩
def spacedConfig (d : Nat) : Config := ⟨4, 2, 6*d, d⟩

/-- The hard error precedes the dense and spaced service branches. -/
theorem productive_all_mode_classes (d : Nat)
    (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) :
    elaborate ⟨4, 2, 1, d⟩ = .outputSpaceError ∧
    (Resolved (denseConfig d) ∧ insufficientSpace (denseConfig d) = false ∧
      gap (denseConfig d) = 0 ∧
      startRead (writeRun (denseConfig d) 0 numberedInput 11) = true ∧
      writeEnable (writeRun (denseConfig d) 0 numberedInput 3) = true) ∧
    (Resolved (spacedConfig d) ∧ insufficientSpace (spacedConfig d) = false ∧
      gap (spacedConfig d) = 1 ∧
      startRead (writeRun (spacedConfig d) 0 numberedInput 11) = true ∧
      writeEnable (writeRun (spacedConfig d) 0 numberedInput 3) = true) := by
  rcases hd with rfl | rfl | rfl | rfl <;> decide

/-- Observable chronological write events with payload identities retained.
The initial two pipeline-fill clocks are excluded; no blanked event is hidden. -/
def firstTraversalEvents (c : Config) : List (Nat × Nat) :=
  (List.range (validCount c)).filterMap fun tag =>
    let s := writeRun c 0 numberedInput (tag + 2)
    if writeEnable s then some (writeAddress s, s.dataDelay2) else none

/-- The odd-antenna loss and overwrite happen in actual writeRun execution,
not merely in a separately enumerated ideal tap traversal. -/
theorem odd_execution_overwrite :
    let c : Config := ⟨7,4,128,8⟩
    Resolved c ∧
    (firstTraversalEvents c).length = 25 ∧ elements c = 28 ∧
    writeEnable (writeRun c 0 numberedInput 5) = true ∧
    writeAddress (writeRun c 0 numberedInput 5) = 0 ∧
    (writeRun c 0 numberedInput 5).dataDelay2 = 3 ∧
    writeEnable (writeRun c 0 numberedInput 29) = true ∧
    writeAddress (writeRun c 0 numberedInput 29) = 0 ∧
    (writeRun c 0 numberedInput 29).dataDelay2 = 27 ∧
    startRead (writeRun c 0 numberedInput 23) = true := by decide

/-- Exact absent input identities in the source's first odd-antenna traversal. -/
theorem odd_execution_missing_identities :
    (firstTraversalEvents ⟨7,4,128,8⟩).map Prod.snd =
      (List.range 28).filter (fun tag => tag != 0 && tag != 4 && tag != 8) := by decide

def terminalStallInput (t : Nat) : Input Nat := ⟨t, t != 2, false, true⟩

/-- A real one-clock valid stall at the terminal tap changes the traversal;
the next valid payload is then blanked by the unadvanced line's metadata. -/
theorem terminal_stall_execution :
    let c : Config := ⟨4,2,24,8⟩
    (writeRun c 0 terminalStallInput 3).tap = 2 ∧
    (writeRun c 0 terminalStallInput 3).validDelay1 = false ∧
    (writeRun c 0 terminalStallInput 4).tap = 0 ∧
    (writeRun c 0 terminalStallInput 4).line = 0 ∧
    (writeRun c 0 terminalStallInput 4).element = 2 ∧
    (writeRun c 0 terminalStallInput 5).validDelay2 = true ∧
    (writeRun c 0 terminalStallInput 5).dataDelay2 = 3 ∧
    writeEnable (writeRun c 0 terminalStallInput 5) = false := by decide

def syncDuringValidInput (t : Nat) : Input Nat := ⟨t, true, t == 1, true⟩

/-- Delayed sync resets the input counters without flushing the two data/valid
registers or replacing the prior tap's blank/conjugation metadata. -/
theorem sync_reset_keeps_pending_payload :
    let c : Config := ⟨4,2,24,8⟩
    (writeRun c 0 syncDuringValidInput 3).element = 0 ∧
    (writeRun c 0 syncDuringValidInput 3).tap = 0 ∧
    (writeRun c 0 syncDuringValidInput 3).line = 0 ∧
    (writeRun c 0 syncDuringValidInput 3).resetDelay = true ∧
    (writeRun c 0 syncDuringValidInput 3).zeroDelay = false ∧
    (writeRun c 0 syncDuringValidInput 3).dataDelay2 = 1 ∧
    writeEnable (writeRun c 0 syncDuringValidInput 3) = true := by decide

def stopAtTriggerInput (t : Nat) : Input Nat := ⟨t, t < 9, false, true⟩

/-- The read trigger remains a single pulse when service stops at its compare
position; it is generated internally, never supplied as a witness input. -/
theorem held_trigger_one_pulse :
    let c : Config := ⟨4,2,24,8⟩
    (writeRun c 0 stopAtTriggerInput 11).element = 9 ∧
    (writeRun c 0 stopAtTriggerInput 12).element = 9 ∧
    startRead (writeRun c 0 stopAtTriggerInput 11) = true ∧
    startRead (writeRun c 0 stopAtTriggerInput 12) = false := by decide

/-- A count-limited zero-based counter implements modular event counting,
including exact terminal rollover, provided the terminal is representable. -/
theorem limited_counter_modular (width n t : Nat) (hn : 0 < n)
    (hwidth : n ≤ 2 ^ width) :
    limitedCounter width 0 (n-1) false true (t % n) = (t+1) % n := by
  have ht : t % n < n := Nat.mod_lt t hn
  have hstep : limitedCounter width 0 (n-1) false true (t % n) = (t % n + 1) % n := by
    by_cases hend : t % n = n-1
    · simp [limitedCounter, hend, show n-1+1 = n by omega]
    · have hsmall : t % n + 1 < n := by omega
      have hcap : t % n + 1 < 2 ^ width := by omega
      simp [limitedCounter, hend, Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt hcap]
  rw [hstep, Nat.mod_add_mod]

/-- Under explicit continuous input service, element_number follows the input
clock count modulo its configured frame size after the initial window reset. -/
theorem continuous_element_schedule (c : Config) (hA : 0 < c.antennas)
    (zero : α) (payload : Nat → α) (t : Nat) :
    (writeRun c zero (continuousInput payload) (t+1)).element = t % validCount c := by
  have hn : 0 < validCount c := by
    apply Nat.mul_pos hA
    simp [taps]
  have hcap : validCount c ≤ 2 ^ validWidth c := by
    apply Nat.le_of_lt
    apply (Nat.log2_lt (Nat.ne_of_gt hn)).mp
    simp [validWidth, bitLength]
  induction t with
  | zero =>
    simp [writeRun, writeStep, writeInit, continuousInput, resetInput, limitedCounter]
  | succ t ih =>
    change limitedCounter (validWidth c) 0 (validCount c - 1)
      (resetInput (writeRun c zero (continuousInput payload) (t+1))
        (continuousInput payload (t+1)))
      (writeRun c zero (continuousInput payload) (t+1)).validDelay1
      (writeRun c zero (continuousInput payload) (t+1)).element = (t+1) % validCount c
    have hr : resetInput (writeRun c zero (continuousInput payload) (t+1))
        (continuousInput payload (t+1)) = false := by
      simp [resetInput, writeRun, writeStep, continuousInput]
    have hv : (writeRun c zero (continuousInput payload) (t+1)).validDelay1 = true := by
      simp [writeRun, writeStep, continuousInput, extendedWindow]
    rw [hr, hv, ih]
    exact limited_counter_modular (validWidth c) (validCount c) t hn hcap

/-- The family generates a read-start pulse from input service for every
configuration with a nonzero reachable trigger, with exact clock indexing. -/
theorem continuous_generates_start (c : Config) (hA : 0 < c.antennas)
    (hP : 0 < triggerPosition c) (hPN : triggerPosition c < validCount c)
    (zero : α) (payload : Nat → α) :
    startRead (writeRun c zero (continuousInput payload) (triggerPosition c + 2)) = true := by
  have he := continuous_element_schedule c hA zero payload (triggerPosition c)
  have hep := continuous_element_schedule c hA zero payload (triggerPosition c - 1)
  have hpShape : triggerPosition c - 1 + 1 = triggerPosition c := by omega
  rw [hpShape] at hep
  have hprev : triggerPosition c - 1 < validCount c := by omega
  have hpd : (writeRun c zero (continuousInput payload) (triggerPosition c + 2)).pivotDelay = true := by
    change ((writeRun c zero (continuousInput payload) (triggerPosition c + 1)).element ==
      triggerPosition c) = true
    rw [he, Nat.mod_eq_of_lt hPN]
    simp
  have hpp : (writeRun c zero (continuousInput payload) (triggerPosition c + 2)).pivotPrevious = false := by
    change ((writeRun c zero (continuousInput payload) (triggerPosition c)).element ==
      triggerPosition c) = false
    rw [hep, Nat.mod_eq_of_lt hprev]
    simp only [beq_eq_false_iff_ne]
    omega
  simp [startRead, hpd, hpp]

/-- Resolved family parameters discharge the reachable-trigger side conditions. -/
theorem resolved_trigger_reachable (c : Config) (hc : Resolved c) :
    2 ≤ c.antennas ∧ 0 < triggerPosition c ∧ triggerPosition c < validCount c := by
  rcases hc with ⟨hA, hB, hL, hD, hInt, hPivot, hPivotE, hWidth⟩
  have ha2 : 2 ≤ c.antennas := by
    by_cases hn : 2 ≤ c.antennas
    · exact hn
    · have ha1 : c.antennas = 1 := by omega
      simp [pivot, validCount, taps, ha1] at hPivot
  have ht : 2 ≤ taps c := by simp only [taps]; omega
  have hN : 4 ≤ validCount c := Nat.mul_le_mul ha2 ht
  exact ⟨ha2, by unfold triggerPosition; omega, by unfold triggerPosition; omega⟩

/-- A productive input-side witness for every supported resolved family member. -/
theorem resolved_continuous_start (c : Config) (hc : Resolved c)
    (zero : α) (payload : Nat → α) :
    writeEnable (writeRun c zero (continuousInput payload) 3) = true ∧
    (writeRun c zero (continuousInput payload) 3).dataDelay2 = payload 1 ∧
    startRead (writeRun c zero (continuousInput payload) (triggerPosition c + 2)) = true := by
  obtain ⟨ha, hp, hpn⟩ := resolved_trigger_reachable c hc
  have hw := all_sizes_productive_prefix c ha zero payload
  exact ⟨hw.1, hw.2, continuous_generates_start c (by omega) hp hpn zero payload⟩



/-- A request is read directly from an arbitrary proposed state trace. This
specification helper does not execute a controller or the top-level circuit. -/
def traceRequest (c : Config) (states : Nat → Circuit.State c) (t : Nat) : Circuit.Request c :=
  Circuit.request c (states t).write

def traceStarts (c : Config) (states : Nat → Circuit.State c) (t : Nat) : Bool :=
  startRead (states t).write

/-- Independent memory specification: the newest earlier accepted write at an
address is found by searching the finite clock prefix backward. -/
def traceLastWrite (c : Config) (states : Nat → Circuit.State c) (t address : Nat) : Option Nat :=
  (List.range t).reverse.find? (fun k => Circuit.hits c (traceRequest c states k) address)

def traceExpectedCell (c : Config) (states : Nat → Circuit.State c) (t address : Nat) : Circuit.Cell c :=
  match traceLastWrite c states t address with
  | none => Circuit.initialCell c address
  | some k => Circuit.storedCell c k (traceRequest c states k) address

/-- All public output equations over a supplied state trace, independent of
recursive execution. Timing is explicit: these are the outputs at edge t+1. -/
structure TraceOutputLaws (c : Config) (states : Nat → Circuit.State c) (t : Nat) : Prop where
  acc : (states (t+1)).output.acc =
    if (states t).read.element < memoryDepth c then
      if Circuit.hits c (traceRequest c states t) (states t).read.element then
        .collision (states t).read.element (traceRequest c states t).address
      else .defined (traceExpectedCell c states t (states t).read.element)
    else .outOfRange (states t).read.element
  valid : (states (t+1)).output.valid =
    (decide (gap c ≤ (states t).read.delay) && !(states t).read.done &&
      (states (t+1)).readArmed)
  gate : (states (t+1)).readArmed = ((states t).readArmed || (states t).output.sync)
  sync : (states (t+1)).output.sync = (traceStarts c states t && (states t).pendingSync)

/-- Specification independence: this structure and its specification helpers
accept an arbitrary trace and use scalar controller equations, an existential
sync interval, a backward RAM event search, and exact word arithmetic. They do
not invoke Circuit.run, Circuit.step, controller runs, or executable trace
aliases. Only the refinement theorem below instantiates this specification with
an executable trace. Child-composition theorems remain separate evidence. -/
structure FullContract (c : Config) (i : Nat → Input (Circuit.Payload c))
    (states : Nat → Circuit.State c) : Prop where
  initialization : (states 0).write = writeInit c (Circuit.zeroTagged c) ∧
    (states 0).read = Read.initial ∧
    (∀ a, (states 0).memory a = Circuit.initialCell c a) ∧
    (states 0).pendingSync = false ∧ (states 0).readArmed = false ∧
    (states 0).output.valid = false ∧
    (states 0).output.sync = false ∧
    (states 0).output.acc = .defined ⟨0, .outputInitial⟩
  widths : Circuit.narrowWidth c = outputWidth c
  controllers : ∀ t,
    WriteClockLaws c (states t).write (states (t+1)).write (Circuit.tagInput c (i t) t) ∧
    Read.ClockLaws (maskReadConfig c) (states t).read (traceStarts c states t)
      (states (t+1)).read
      ((states t).read.element, decide (gap c ≤ (states t).read.delay) && !(states t).read.done)
  controllerSafety : ∀ t, WriteBounds.StateBounds c (states t).write
  memory : ∀ t a, (states t).memory a = traceExpectedCell c states t a
  outputs : ∀ t, TraceOutputLaws c states t
  syncHistory : ∀ t, (states t).pendingSync = true ↔
    Circuit.PendingSince (traceStarts c states) (fun k => (i k).sync) t
  identity : ∀ t, (traceRequest c states (t+2)).data.inputClock = some t ∧
    (traceRequest c states (t+2)).data.payload = (i t).acc
  origin : ∀ t a,
    (Circuit.storedCell c (t+2) (traceRequest c states (t+2)) a).origin =
      .written (t+2) (some t) (traceRequest c states (t+2)).address
        (Circuit.chunk c a).val (traceRequest c states (t+2)).conjugated
  addressSafety : ∀ t, (states t).read.element < memoryDepth c ∧
    (traceRequest c states t).address < elements c
  writeFootprint : ∀ t, (traceRequest c states t).enabled = true → ∀ a,
    Circuit.hits c (traceRequest c states t) a = true ↔
      ∃ k, k < c.demux ∧ a = (traceRequest c states t).address * c.demux + k
  componentBijection : ∀ conj,
    (∀ x : Fin 8, ∃ k : Fin (Circuit.mode c).factor, ∃ r : Fin (Circuit.mode c).lanes,
      Data.inputComponent conj (Circuit.mode c) k r = x) ∧
    (∀ (k l : Fin (Circuit.mode c).factor) (r s : Fin (Circuit.mode c).lanes),
      Data.inputComponent conj (Circuit.mode c) k r = Data.inputComponent conj (Circuit.mode c) l s →
      k = l ∧ r = s)
  numerical : ∀ t a (r : Fin (Circuit.mode c).lanes),
    ((Circuit.storedCell c t (traceRequest c states t) a).bits.extractLsb'
      (((Circuit.mode c).lanes - 1 - r.val) * paddedWidth c) (paddedWidth c)).toInt =
    (Data.selectConjugate (traceRequest c states t).conjugated (traceRequest c states t).data.payload
      (Data.readComponent (Circuit.mode c) (Circuit.chunk c a) r)).toInt
  originalComponent : ∀ t a (r : Fin (Circuit.mode c).lanes),
    ((Circuit.storedCell c (t+2) (traceRequest c states (t+2)) a).bits).extractLsb'
      (((Circuit.mode c).lanes - 1 - r.val) * paddedWidth c) (paddedWidth c) =
    (Data.selectConjugate (traceRequest c states (t+2)).conjugated (i t).acc
      (Data.readComponent (Circuit.mode c) (Circuit.chunk c a) r)).signExtend (paddedWidth c)
  progress : ∀ base word, word < readWords c → traceStarts c states base = true →
    Casper.XengDescrambleGate.armed (traceStarts c states) (fun k => (i k).sync) (base+1) = true →
    (∀ j, j < word*(gap c+1)+gap c → traceStarts c states (base+1+j) = false) →
    (states (base+1+(word*(gap c+1)+gap c))).read.element = word ∧
    (states (base+1+(word*(gap c+1)+gap c)+1)).output.valid = true
  eventProgress : ∀ base a w n, a < readWords c → traceStarts c states base = true →
    Casper.XengDescrambleGate.armed (traceStarts c states) (fun k => (i k).sync) (base+1) = true →
    (∀ j, j < a*(gap c+1)+gap c → traceStarts c states (base+1+j) = false) →
    w+1+n = base+1+(a*(gap c+1)+gap c) →
    Circuit.hits c (traceRequest c states w) a = true →
    (∀ j, j ≤ n → Circuit.hits c (traceRequest c states (w+1+j)) a = false) →
    (states (w+1+n+1)).output.valid = true ∧
    (states (w+1+n+1)).output.acc = .defined (Circuit.storedCell c w (traceRequest c states w) a)

/-- Proof-side bridge; this is not called by the specification. -/
theorem traceRequest_run (c : Config) (i : Nat → Input (Circuit.Payload c)) :
    traceRequest c (Circuit.run c i) = Circuit.requests c i := by
  funext t
  simp only [traceRequest, Circuit.write_projection, Circuit.requests]

theorem traceStarts_run (c : Config) (i : Nat → Input (Circuit.Payload c)) :
    traceStarts c (Circuit.run c i) = Circuit.starts c i := by
  funext t
  simp only [traceStarts, Circuit.write_projection, Circuit.starts]

theorem traceLastWrite_run (c : Config) (i : Nat → Input (Circuit.Payload c)) (t a : Nat) :
    traceLastWrite c (Circuit.run c i) t a = Circuit.lastWrite c i t a := by
  simp only [traceLastWrite, traceRequest_run, Circuit.lastWrite]

theorem traceExpectedCell_run (c : Config) (i : Nat → Input (Circuit.Payload c)) (t a : Nat) :
    traceExpectedCell c (Circuit.run c i) t a = Circuit.expectedCell c i t a := by
  simp only [traceExpectedCell, traceLastWrite_run, traceRequest_run, Circuit.expectedCell]
  rfl

theorem trace_output_refinement (c : Config) (i : Nat → Input (Circuit.Payload c)) (t : Nat) :
    TraceOutputLaws c (Circuit.run c i) t := by
  have ho := Circuit.output_contract c i t
  constructor
  · simpa only [Circuit.read_projection, traceRequest_run, traceExpectedCell_run] using ho.acc
  · simpa only [Circuit.read_projection, Circuit.armed_projection] using ho.valid
  · rfl
  · simpa only [traceStarts_run] using ho.sync

/-- The principal refinement theorem has no assumed child correctness or output
behavior. Its sole non-data premise is the explicit resolved parameter domain. -/
theorem full_contract (c : Config) (hc : Resolved c)
    (i : Nat → Input (Circuit.Payload c)) : FullContract c i (Circuit.run c i) := by
  constructor
  · exact ⟨rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact public_width c hc
  · intro t
    have hh := (child_composition c i t).2.2
    constructor
    · simpa only [Circuit.write_projection] using hh.1
    · simp only [Circuit.read_projection, traceStarts_run]
      exact hh.2
  · intro t
    rw [Circuit.write_projection]
    exact WriteBounds.run_bounds c hc _ _ t
  · intro t a
    rw [traceExpectedCell_run]
    exact Circuit.memory_history c i t a
  · exact trace_output_refinement c i
  · simpa only [traceStarts_run] using Circuit.pending_history c i
  · simpa only [traceRequest_run] using Circuit.request_input_identity c i
  · simpa only [traceRequest_run] using Circuit.stored_origin c i
  · intro t
    constructor
    · simpa only [Circuit.read_projection] using read_addresses_in_memory c hc i t
    · simpa only [traceRequest_run] using WriteBounds.request_address_lt c hc i t
  · simpa only [traceRequest_run] using WriteBounds.requested_write_covers_all_chunks c hc i
  · exact fun conj => Data.inputComponent_complete conj (Circuit.mode c)
  · exact fun t a r => stored_signed_exact c hc t a (traceRequest c (Circuit.run c i) t) r
  · simpa only [traceRequest_run] using original_input_component c i
  · simpa only [traceStarts_run, Circuit.read_projection, Circuit.readArmed] using public_delivery c hc i
  · simpa only [traceStarts_run, traceRequest_run, Circuit.readArmed] using public_event_delivery c hc i

end CasperLean.Blocks.XengDescramble

namespace CasperLean.Blocks.XengDescramble.Circuit.Witness

/-- A defined RAM observation carries both numerical bits and provenance. -/
def inspected {c : Config} (o : RamObservation c) : Option (Nat × Origin) :=
  match o with
  | .defined cell => some (cell.bits.toNat, cell.origin)
  | _ => none
def collided {c : Config} (o : RamObservation c) : Option (Nat × Nat) :=
  match o with
  | .collision a b => some (a, b)
  | _ => none

def smallConfig (d : Nat) : Config := ⟨4, 1, 3*d, d⟩
def idle (c : Config) (_ : Nat) : Input (Payload c) :=
  ⟨fun _ => 0, false, false, false⟩
def finiteFrame (c : Config) (t : Nat) : Input (Payload c) :=
  ⟨fun _ => BitVec.ofNat (inputWidth c) (t + 1), t < 12, t == 0, true⟩
def initialSync (c : Config) (t : Nat) : Input (Payload c) :=
  ⟨fun _ => BitVec.ofNat (inputWidth c) (t + 1), true, t == 0, true⟩

/-- Autonomous RAM reads are masked at startup in every mode. -/
theorem startup_image_all_modes (d : Nat) (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) :
    let c := smallConfig d
    Resolved c ∧
    inspected (run c (idle c) 0).output.acc = some (0, .outputInitial) ∧
    (run c (idle c) 0).output.valid = false ∧
    inspected (run c (idle c) 1).output.acc = some (1, .initialImage 0) ∧
    (run c (idle c) 1).output.valid = false ∧
    startRead (run c (idle c) 1).write = false := by
  rcases hd with rfl | rfl | rfl | rfl <;> decide

/-- The ungated data bus can carry initial RAM contents while valid stays low. -/
theorem startup_image_masked :
    let c := smallConfig 8
    narrowWidth c = 8 ∧
    inspected (run c (idle c) 15).output.acc = some (15, .initialImage 14) ∧
    inspected (run c (idle c) 16).output.acc = some (16, .initialImage 15) ∧
    (run c (idle c) 16).output.valid = false := by decide

/-- Pending sync is emitted at the start edge independently of the read gap. -/
theorem sync_without_valid_all_modes (d : Nat) (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) :
    let c : Config := ⟨4, 1, 15*d, d⟩
    Resolved c ∧ gap c = 4 ∧
    (run c (initialSync c) 12).pendingSync = true ∧
    startRead (run c (initialSync c) 12).write = true ∧
    (run c (initialSync c) 13).output.sync = true ∧
    (run c (initialSync c) 13).output.valid = false := by
  rcases hd with rfl | rfl | rfl | rfl <;> decide

/-- The explicit finite frame has no enabled write at any edge from fourteen. -/
theorem finite_frame_quiet (c : Config) (t : Nat) :
    (request c (run c (finiteFrame c) (14 + t)).write).enabled = false := by
  rw [write_projection]
  change writeEnable (writeRun c (zeroTagged c)
    (fun k => tagInput c (finiteFrame c k) k) (14 + t)) = false
  have ht : 14 + t = (12 + t) + 2 := by omega
  rw [ht]
  unfold writeEnable
  rw [write_two_cycle_valid]
  simp [finiteFrame, tagInput, show ¬ 12 + t < 12 by omega]

/-- Address one comes from input clock five after a sync at clock zero.
The dense first beat is at 14, one clock after sync_out. -/
theorem written_delivery_all_modes (d : Nat) (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) :
    let c := smallConfig d
    (run c (finiteFrame c) 13).output.sync = true ∧
    (run c (finiteFrame c) 13).output.valid = false ∧
    (run c (finiteFrame c) 14).output.valid = true ∧
    (run c (finiteFrame c) (14 + d)).output.valid = true ∧
    inspected (run c (finiteFrame c) (14 + d)).output.acc =
      some ((if d = 1 then 0x0606060606060606 else if d = 2 then 0x06060606
        else if d = 4 then 0x0606 else 6), .written 7 (some 5) 1 0 false) ∧
    (request c (run c (finiteFrame c) (14 + d)).write).enabled = false := by
  rcases hd with rfl | rfl | rfl | rfl <;> decide

/-- A pre-sync collision still writes memory but cannot assert public valid. -/
theorem collision_then_defined_delivery :
    let c := smallConfig 8
    let input := fun t => { finiteFrame c t with sync := false }
    collided (run c input 5).output.acc = some (4, 0) ∧
    (run c input 5).output.valid = false ∧
    inspected (run c input 6).output.acc =
      some (3, .written 4 (some 2) 0 5 false) := by decide

end CasperLean.Blocks.XengDescramble.Circuit.Witness

namespace CasperLean.Blocks.XengDescramble

/-- End-to-end composition of the fixed parent `xeng_init.m` guard, general-branch
child realization (`casper_library_correlator/xeng_descramble`, SID 411), and the
full synchronous circuit contract. -/
theorem parent_admitted_general_contract (e : Parent.Environment) (args : Mask.Args)
    (p : Parent.Drawing) (hv : Parent.validated e.resolver args = .ok (some p))
    (hp : Parent.preflight p.config = none) (hr : Resolved p.config)
    (hne : p.config.antennas ≠ 4) :
    (Parent.initParent e args).failure = none ∧
    Parent.Safe p.config ∧
    Graph.realize (Parent.selectChild p.config) =
      some ("casper_library_correlator/xeng_descramble",
        Graph.childSettings p.config, Graph.boundaryWires p.config, Graph.system 411) ∧
    ∀ i, FullContract p.config i (Circuit.run p.config i) := by
  have hsafe : Parent.Safe p.config := (Parent.preflight_iff p.config hr.1).mp hp
  have hadm : (Parent.initParent e args).failure = none :=
    (Parent.admission_iff e args p hv hr.1).mpr hsafe
  have hreal : Graph.realize (Parent.selectChild p.config) =
      some ("casper_library_correlator/xeng_descramble",
        Graph.childSettings p.config, Graph.boundaryWires p.config, Graph.system 411) := by
    rw [Parent.selectChild, ite_eq_right hne]
    rfl
  exact ⟨hadm, hsafe, hreal, fun i => full_contract p.config hr i⟩

end CasperLean.Blocks.XengDescramble

namespace CasperLean.Blocks.XengDescramble
namespace Simulink
open Casper.Simulink

def inputs (c : Config) : Ports :=
  join (single (packed (8 * inputWidth c))) (join (single flagTy) (single flagTy))

def outputs (c : Config) : Ports :=
  join (single (packed (Circuit.narrowWidth c))) (single flagTy)

def encode (c : Config) (x : Stream (inputs c)) (t : Nat) : Input (Circuit.Payload c) :=
  ⟨Data.unpack ((x t).data (.inl ())), ((x t).data (.inr (.inl ()))).getLsbD 0,
    (x t).sync, ((x t).data (.inr (.inr ()))).getLsbD 0⟩

/-- Use zero for undefined RAM words. Valid and sync remain independent pins. -/
def word (c : Config) : Circuit.RamObservation c → Circuit.Word c
  | .defined cell => cell.bits
  | .collision .. | .outOfRange .. => 0

def decode (c : Config) (y : Circuit.Output c) : PortFrame (outputs c) :=
  ⟨Casper.Simulink.sumCase (fun _ => word c y.acc) (fun _ => BitVec.ofBool y.valid), y.sync⟩

def block (c : Config) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => decode c (Circuit.run c (encode c x) t).output⟩

theorem spec (c : Config) (hc : Resolved c) (x : Stream (inputs c)) :
    ∃ states, FullContract c (encode c x) states ∧
      ∀ t, (block c).run x t = decode c (states t).output :=
  ⟨_, full_contract c hc (encode c x), fun _ => rfl⟩

end Simulink
end CasperLean.Blocks.XengDescramble
