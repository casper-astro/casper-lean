import CasperLean.Blocks.SharedBram

/-!
# Public raw-history word contract and source FIFO projection

The specification in this module searches the original public request history.
A read returns the payload of its latest matching write in the bus-selected
prefix: Wishbone excludes the current write; AXI and standalone include it.
If no write exists, it returns the output-munged
raw initial value. This remains the separately stated exact-word profile; it does
not assert that native MATLAB Float64 storage preserves arbitrary wide words.
-/

namespace Casper.SharedBram

universe u

private theorem word_lastWrite_cons (q : Request α depth)
    (h : List (Request α depth)) (a : Fin depth) :
    lastWrite (q :: h) a =
      if q.write && a == q.address then some (h.length, q) else lastWrite h a := by
  cases hb : q.write && a == q.address <;>
    simp [lastWrite, events, hb]

/-- Munging changes payloads but neither addresses, enables, event identities,
nor the identity of the latest matching writer. -/
theorem lastWrite_munge {w : Width} (h : List (Request (Word w) depth))
    (a : Fin depth) :
    lastWrite (h.map mungeRequest) a =
      (lastWrite h a).map (fun e => (e.1, mungeRequest e.2)) := by
  induction h with
  | nil => rfl
  | cons q h ih =>
    by_cases hw : q.write && a == q.address
    · simp [word_lastWrite_cons, mungeRequest, hw]
    · simp [word_lastWrite_cons, mungeRequest, hw, ih]

/-- The independent public-word specification searches unmodified requests.
Initial values intentionally have no input-lane permutation. -/
def rawWordCellSpec {w : Width} (initial : List (Word w))
    (h : List (Request (Word w) depth)) (a : Fin depth) : Word w :=
  match lastWrite h a with
  | none => reverseLanes (initial[a.val]?.getD (zeroWord w))
  | some (_, q) => q.data

def rawWordReadValue {w : Width} (initial : List (Word w)) (bus : Bus) :
    List (Request (Word w) depth) → Word w
  | [] => zeroWord w
  | q :: h => rawWordCellSpec initial (readHistory bus (q :: h)) q.address

def rawWordOutputSpec {w : Width} (initial : List (Word w)) (bus : Bus) (latency : Latency)
    (h : List (Request (Word w) depth)) : Option (Word w) :=
  match h with
  | [] => none
  | _ :: _ => some (rawWordReadValue initial bus (h.drop (lag latency)))

theorem reverse_zeroWord (w : Width) : reverseLanes (zeroWord w) = zeroWord w := rfl

/-- Both lane operations cancel on written cells; unwritten initial cells have
only the final output-lane operation, exactly as in the pinned initializer. -/
theorem cellSpec_munge_reverse {w : Width} (initial : List (Word w))
    (h : List (Request (Word w) depth)) (a : Fin depth) :
    reverseLanes (cellSpec (zeroWord w) initial (h.map mungeRequest) a).value =
      rawWordCellSpec initial h a := by
  cases hw : lastWrite h a with
  | none => simp [cellSpec, lastWrite_munge, rawWordCellSpec, hw]
  | some e =>
    rcases e with ⟨t, q⟩
    simp [cellSpec, lastWrite_munge, rawWordCellSpec, hw, mungeRequest,
      reverseLanes_involutive]

theorem munge_history_drop {w : Width} (h : List (Request (Word w) depth)) (k : Nat) :
    (h.map mungeRequest).drop k = (h.drop k).map mungeRequest := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    cases h with
    | nil => rfl
    | cons q h => simpa only [List.map_cons, List.drop_succ_cons] using ih h

theorem munge_readHistory {w : Width} (bus : Bus) (h : List (Request (Word w) depth)) :
    (readHistory bus h).map mungeRequest = readHistory bus (h.map mungeRequest) := by
  cases bus <;> simp [readHistory]

theorem readSpec_munge_reverse {w : Width} (initial : List (Word w))
    (bus : Bus) (h : List (Request (Word w) depth)) :
    reverseLanes (sampleValue (zeroWord w)
      (readSpec (zeroWord w) initial bus (h.map mungeRequest))) = rawWordReadValue initial bus h := by
  cases h with
  | nil => rfl
  | cons q h =>
    change reverseLanes
      (cellSpec (zeroWord w) initial (readHistory bus ((q :: h).map mungeRequest)) q.address).value =
      rawWordCellSpec initial (readHistory bus (q :: h)) q.address
    rw [← munge_readHistory]
    exact cellSpec_munge_reverse initial (readHistory bus (q :: h)) q.address

theorem wordSpec_raw_history (c : ResolvedConfig) (initial : List (Word c.config.width))
    (h : List (Request (Word c.config.width) c.depth)) :
    wordSpec c initial h = rawWordOutputSpec initial c.config.bus (pipeline c.config) h := by
  cases h with
  | nil => rfl
  | cons q h =>
    change some (reverseLanes (sampleValue (zeroWord c.config.width)
      (readSpec (zeroWord c.config.width) initial c.config.bus
        (((q :: h).map mungeRequest).drop (lag (pipeline c.config)))))) =
      some (rawWordReadValue initial c.config.bus ((q :: h).drop (lag (pipeline c.config))))
    rw [munge_history_drop, readSpec_munge_reverse]

/-- Full public pin-word contract against an independent original-history spec,
including arbitrary read-only events, initialization and delayed startup. -/
theorem word_raw_history_contract (c : ResolvedConfig) (initial : List (Word c.config.width))
    (h : List (Request (Word c.config.width) c.depth)) :
    wordOutput (wordRun c initial h) = rawWordOutputSpec initial c.config.bus (pipeline c.config) h := by
  rw [word_complete_contract, wordSpec_raw_history]

/-- Every read event is delivered, not just an event whose write-enable is true. -/
theorem word_read_event_delivery (c : ResolvedConfig) (initial : List (Word c.config.width))
    (input : Nat → Request (Word c.config.width) c.depth) (t : Nat) :
    wordOutput (wordRun c initial
      (history input (t + callbackDelay c.config.bus c.config.prim c.config.core + 1))) =
      some (rawWordCellSpec initial (readHistory c.config.bus (history input (t + 1))) (input t).address) := by
  rw [word_raw_history_contract, ← lag_matches_source c.config]
  change some (rawWordReadValue initial c.config.bus
    ((history input (t + lag (pipeline c.config) + 1)).drop (lag (pipeline c.config)))) = _
  rw [history_drop input _ _ (by omega)]
  have hsub : t + lag (pipeline c.config) + 1 - lag (pipeline c.config) = t + 1 := by omega
  rw [hsub]
  rfl

/-- Arbitrary read-after-write behavior, identifying the contributing last writer
by event identity rather than by comparing payloads. No current-write premise. -/
theorem word_last_writer_delivery (c : ResolvedConfig) (initial : List (Word c.config.width))
    (input : Nat → Request (Word c.config.width) c.depth) (t writer : Nat)
    (q : Request (Word c.config.width) c.depth)
    (hw : lastWrite (readHistory c.config.bus (history input (t + 1))) (input t).address = some (writer, q)) :
    wordOutput (wordRun c initial
      (history input (t + callbackDelay c.config.bus c.config.prim c.config.core + 1))) = some q.data := by
  rw [word_read_event_delivery]
  simp only [rawWordCellSpec, hw]

/-- A read without a matching write returns the output-munged raw initial value,
with zero padding when the initial vector is shorter than the memory. -/
theorem word_initial_read_delivery (c : ResolvedConfig) (initial : List (Word c.config.width))
    (input : Nat → Request (Word c.config.width) c.depth) (t : Nat)
    (hw : lastWrite (readHistory c.config.bus (history input (t + 1))) (input t).address = none) :
    wordOutput (wordRun c initial
      (history input (t + callbackDelay c.config.bus c.config.prim c.config.core + 1))) =
      some (reverseLanes (initial[(input t).address.val]?.getD (zeroWord c.config.width))) := by
  rw [word_read_event_delivery]
  simp only [rawWordCellSpec, hw]

theorem decoded_last_writer_delivery (c : ResolvedConfig) (initial : List (Word c.config.width))
    (input : Nat → Request (Word c.config.width) c.depth) (t writer : Nat)
    (q : Request (Word c.config.width) c.depth)
    (hw : lastWrite (readHistory c.config.bus (history input (t + 1))) (input t).address = some (writer, q)) :
    (wordOutput (wordRun c initial
      (history input (t + callbackDelay c.config.bus c.config.prim c.config.core + 1)))).map
        (decodedValue c.config.signed c.config.binPoint) =
      some (decodedValue c.config.signed c.config.binPoint q.data) := by
  rw [word_last_writer_delivery c initial input t writer q hw]
  rfl

/-- Wishbone delivers the cell before the distinguished request's write. -/
theorem word_wishbone_read_first (c : ResolvedConfig) (initial : List (Word c.config.width))
    (input : Nat → Request (Word c.config.width) c.depth) (t : Nat)
    (wishbone : c.config.bus = .wishbone) :
    wordOutput (wordRun c initial
      (history input (t + callbackDelay c.config.bus c.config.prim c.config.core + 1))) =
      some (rawWordCellSpec initial (history input t) (input t).address) := by
  rw [word_read_event_delivery]
  simp [readHistory, wishbone, history]

/-- Actual DWork projection includes every latency slot. The normalized fields
omitted in the one/two-slot cases are not physical storage. -/
def sourceFifo (latency : Latency) (s : ScalarState α depth) : List α :=
  match latency with
  | .one => [s.newest]
  | .two => [s.newest, s.oldest]
  | .three => [s.newest, s.middle, s.oldest]

theorem sourceFifo_length (c : Config) (s : ScalarState α depth) :
    (sourceFifo (pipeline c) s).length = callbackDelay c.bus c.prim c.core := by
  change (sourceFifo (pipeline c) s).length = (pipeline c).cycles
  cases pipeline c <;> rfl

theorem sourceFifo_initial (c : Config) (zero : α) (initial : List α) :
    sourceFifo (pipeline c) (scalarInitial (depth := depth) zero initial) =
      List.replicate (callbackDelay c.bus c.prim c.core) zero := by
  change sourceFifo (pipeline c) (scalarInitial (depth := depth) zero initial) =
    List.replicate (pipeline c).cycles zero
  cases pipeline c <;> rfl

theorem sourceFifo_one_enqueues (bus : Bus) (s : ScalarState α depth) (q : Request α depth) :
    sourceFifo .one (scalarStep bus .one s q) =
      [if bus = .wishbone then s.memory q.address
       else if q.write then q.data else s.memory q.address] := by
  simp [sourceFifo, scalarStep]

theorem sourceFifo_two_shift (bus : Bus) (s : ScalarState α depth) (q : Request α depth) :
    sourceFifo .two (scalarStep bus .two s q) =
      [if bus = .wishbone then s.memory q.address
       else if q.write then q.data else s.memory q.address, s.newest] := by
  simp [sourceFifo, scalarStep]

theorem sourceFifo_three_shift (bus : Bus) (s : ScalarState α depth) (q : Request α depth) :
    sourceFifo .three (scalarStep bus .three s q) =
      [if bus = .wishbone then s.memory q.address
       else if q.write then q.data else s.memory q.address, s.newest, s.middle] := by
  simp [sourceFifo, scalarStep]

/-- Outputs sees the last old physical slot, before the current Update. -/
theorem sourceFifo_output_before_update (bus : Bus) (latency : Latency)
    (s : ScalarState α depth) (q : Request α depth) :
    (scalarStep bus latency s q).output = (sourceFifo latency s).getLast? := by
  cases latency <;> rfl

/-- Every physical FIFO slot has an independent bus-specific read-history value
at every prefix, including all zero-filled startup positions. -/
theorem sourceFifo_history_contract (zero : α) (bus : Bus) (latency : Latency) (initial : List α)
    (h : List (Request α depth)) :
    sourceFifo latency (scalarRun zero bus latency initial h) =
      match latency with
      | .one => [sampleValue zero (readSpec zero initial bus h)]
      | .two => [sampleValue zero (readSpec zero initial bus h),
                 sampleValue zero (readSpec zero initial bus (h.drop 1))]
      | .three => [sampleValue zero (readSpec zero initial bus h),
                   sampleValue zero (readSpec zero initial bus (h.drop 1)),
                   sampleValue zero (readSpec zero initial bus (h.drop 2))] := by
  rcases scalar_complete_contract zero bus latency initial h with ⟨_, hn, hm, ho, _⟩
  cases latency <;> simp_all [sourceFifo]

end Casper.SharedBram
