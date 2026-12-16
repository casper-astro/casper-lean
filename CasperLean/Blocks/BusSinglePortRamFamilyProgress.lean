import CasperLean.Blocks.BusSinglePortRamFamilySemantics

/-!
# Service, exact event identity, and delivery

These theorems derive delivery from input-side enable histories. They do not
postulate an output contract, an implementation/specification equality, or a
fairness property of the output. For a general enable history, positive RAM
latency is measured in enabled memory events.

The 399af2db drawing ties no enable to its RAMs (`'en','off'`), so every
clock is an enabled memory event. `free_running_output` specializes the
general theorems to that pipeline: the output at clock `t` is exactly the
read of clock `t - latency`, and nothing before `latency` clocks.

The output is observed before applying the current clock's input. The
no-duplication statement is about distinct accepted read events and their
order, not an assertion that repeated samples of a held output are distinct
deliveries.
-/

namespace Casper.BusSinglePortRamFamily

theorem lookup_take_before_limit {A : Type} (xs : List A) (limit index : Nat)
    (h : index < limit) : (xs.take limit)[index]? = xs[index]? := by
  induction limit generalizing xs index with
  | zero => omega
  | succ limit ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      cases index with
      | zero => rfl
      | succ index =>
        simpa using ih xs index (by omega)

theorem lookup_none_padding {A : Type} (count index : Nat) :
    ((List.replicate count (none : Option A))[index]?).join = none := by
  induction count generalizing index with
  | zero => simp
  | succ count ih =>
    cases index with
    | zero => rfl
    | succ index =>
      simpa only [List.replicate_succ, List.getElem?_cons_succ] using ih index

theorem lookup_padded_some {A : Type} (xs : List A) (padding index : Nat) :
    ((xs.map some ++ List.replicate padding none)[index]?).join = xs[index]? := by
  induction xs generalizing index with
  | nil => exact lookup_none_padding padding index
  | cons x xs ih =>
    cases index with
    | zero => rfl
    | succ index => simpa using ih index

theorem lookup_exists_before_length {A : Type} (xs : List A) (index : Nat)
    (h : index < xs.length) : ∃ x, xs[index]? = some x := by
  induction xs generalizing index with
  | nil => simp at h
  | cons x xs ih =>
    cases index with
    | zero => exact ⟨x, rfl⟩
    | succ index =>
      obtain ⟨value, hv⟩ := ih index (by simpa using h)
      exact ⟨value, by simpa using hv⟩

theorem lookup_none_past_length {A : Type} (xs : List A) (index : Nat)
    (h : xs.length ≤ index) : xs[index]? = none := by
  induction xs generalizing index with
  | nil => simp
  | cons x xs ih =>
    cases index with
    | zero => simp at h
    | succ index => simpa using ih index (by simpa using h)

/-- Removing implementation-sized truncation and padding exposes the exact
L-th newest enabled read, including its original clock and stored-write origin. -/
theorem positive_output_readLog {Addr : Type} [DecidableEq Addr]
    (widths : List Nat) (latency : Nat) (hl : 0 < latency)
    (initial : Addr → BitWord widths.sum) (events : Nat → RamEvent Addr widths.sum)
    (time : Nat) :
    physicalOutput widths latency (physicalRun widths latency initial events time) (events time) =
      (readLog initial (eventHistory events time))[latency - 1]? := by
  rw [run_output_exact]
  simp only [specifiedOutput, Nat.ne_of_gt hl, ↓reduceIte, specifiedPipeline]
  rw [lookup_take_before_limit _ latency (latency - 1) (by omega)]
  exact lookup_padded_some _ latency (latency - 1)

def enabledPrefixCount {Addr : Type} {width : Nat}
    (events : Nat → RamEvent Addr width) (time : Nat) : Nat :=
  ((eventHistory events time).filter (fun event => event.enable)).length

/-- A useful response exists as soon as the input supplies L enabled memory
events. Values, writes, addresses, and gaps between those events are arbitrary. -/
theorem positive_latency_service_progress {Addr : Type} [DecidableEq Addr]
    (widths : List Nat) (latency : Nat) (hl : 0 < latency)
    (initial : Addr → BitWord widths.sum) (events : Nat → RamEvent Addr widths.sum)
    (time : Nat) (hservice : latency ≤ enabledPrefixCount events time) :
    ∃ response,
      physicalOutput widths latency (physicalRun widths latency initial events time) (events time) =
        some response := by
  rw [positive_output_readLog widths latency hl initial events time]
  apply lookup_exists_before_length
  rw [readLog_count]
  unfold enabledPrefixCount at hservice
  omega

/-- Startup absence is exactly an insufficient input service count, rather
than a restriction on how long the environment may stall. -/
theorem positive_latency_unfilled {Addr : Type} [DecidableEq Addr]
    (widths : List Nat) (latency : Nat) (hl : 0 < latency)
    (initial : Addr → BitWord widths.sum) (events : Nat → RamEvent Addr widths.sum)
    (time : Nat) (hservice : enabledPrefixCount events time < latency) :
    physicalOutput widths latency (physicalRun widths latency initial events time) (events time) =
      none := by
  rw [positive_output_readLog widths latency hl initial events time]
  apply lookup_none_past_length
  rw [readLog_count]
  unfold enabledPrefixCount at hservice
  omega

/-- Event IDs obey the exact same filtered-history selection as payloads.
Equal payloads cannot hide a wrong, duplicated, or reordered accepted event. -/
theorem selected_read_identity {Addr : Type} [DecidableEq Addr]
    (widths : List Nat) (latency : Nat) (hl : 0 < latency)
    (initial : Addr → BitWord widths.sum) (events : Nat → RamEvent Addr widths.sum)
    (time : Nat) :
    (physicalOutput widths latency (physicalRun widths latency initial events time)
      (events time)).map (fun response => response.clock) =
    (((eventHistory events time).filter (fun event => event.enable)).map
      (fun event => event.clock))[latency - 1]? := by
  rw [positive_output_readLog widths latency hl initial events time]
  rw [← List.getElem?_map, readLog_event_identity]

theorem history_clock_bound {Addr : Type} {width : Nat}
    (events : Nat → RamEvent Addr width) (hclock : ∀ t, (events t).clock = t)
    (time : Nat) : ∀ event ∈ eventHistory events time, event.clock < time := by
  induction time with
  | zero => simp [eventHistory]
  | succ time ih =>
    intro event he
    simp only [eventHistory, List.mem_cons] at he
    rcases he with rfl | he
    · rw [hclock]
      omega
    · have := ih event he
      omega

theorem history_clocks_strictly_descending {Addr : Type} {width : Nat}
    (events : Nat → RamEvent Addr width) (hclock : ∀ t, (events t).clock = t)
    (time : Nat) :
    ((eventHistory events time).map (fun event => event.clock)).Pairwise
      (fun newer older => older < newer) := by
  induction time with
  | zero => simp [eventHistory]
  | succ time ih =>
    simp only [eventHistory, List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih⟩
    intro clock hmem
    obtain ⟨event, he, hvalue⟩ := List.mem_map.mp hmem
    have hb := history_clock_bound events hclock time event he
    rw [hclock]
    omega

theorem readLog_clock_mem {Addr : Type} [DecidableEq Addr] {width : Nat}
    (initial : Addr → BitWord width) (history : List (RamEvent Addr width)) (clock : Nat)
    (h : clock ∈ (readLog initial history).map (fun response => response.clock)) :
    clock ∈ history.map (fun event => event.clock) := by
  rw [readLog_event_identity] at h
  obtain ⟨event, he, hclock⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨event, (List.mem_filter.mp he).1, hclock⟩

theorem readLog_preserves_strict_clock_order {Addr : Type} [DecidableEq Addr] {width : Nat}
    (initial : Addr → BitWord width) (history : List (RamEvent Addr width))
    (h : (history.map (fun event => event.clock)).Pairwise (fun newer older => older < newer)) :
    ((readLog initial history).map (fun response => response.clock)).Pairwise
      (fun newer older => older < newer) := by
  induction history with
  | nil => simp [readLog]
  | cons event older ih =>
    have hh := List.pairwise_cons.mp h
    cases hen : event.enable with
    | false => simpa [readLog, hen] using ih hh.2
    | true =>
      simp only [readLog, hen, ↓reduceIte, List.map_cons, specifiedRead, List.pairwise_cons]
      exact ⟨fun clock hclock => hh.1 clock (readLog_clock_mem initial older clock hclock), ih hh.2⟩

theorem strictly_descending_no_duplicates (clocks : List Nat)
    (h : clocks.Pairwise (fun newer older => older < newer)) : clocks.Nodup := by
  induction clocks with
  | nil => simp
  | cons clock older ih =>
    have hh := List.pairwise_cons.mp h
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      have := hh.1 clock hm
      omega
    · exact ih hh.2

theorem readLog_clock_strictly_descending {Addr : Type} [DecidableEq Addr]
    {width : Nat} (initial : Addr → BitWord width)
    (events : Nat → RamEvent Addr width) (hclock : ∀ t, (events t).clock = t)
    (time : Nat) :
    ((readLog initial (eventHistory events time)).map (fun response => response.clock)).Pairwise
      (fun newer older => older < newer) :=
  readLog_preserves_strict_clock_order initial _
    (history_clocks_strictly_descending events hclock time)

theorem readLog_clock_no_duplicates {Addr : Type} [DecidableEq Addr]
    {width : Nat} (initial : Addr → BitWord width)
    (events : Nat → RamEvent Addr width) (hclock : ∀ t, (events t).clock = t)
    (time : Nat) :
    ((readLog initial (eventHistory events time)).map (fun response => response.clock)).Nodup :=
  strictly_descending_no_duplicates _ (readLog_clock_strictly_descending initial events hclock time)

theorem lookup_some_is_member {A : Type} (xs : List A) (index : Nat) (value : A)
    (h : xs[index]? = some value) : value ∈ xs := by
  induction xs generalizing index with
  | nil => simp at h
  | cons first older ih =>
    cases index with
    | zero =>
      have hv : first = value := by simpa using h
      simp [hv]
    | succ index =>
      have hm := ih index (by simpa using h)
      exact List.mem_cons_of_mem first hm

theorem strictly_descending_lookup_order (clocks : List Nat)
    (h : clocks.Pairwise (fun newer older => older < newer))
    (firstIndex secondIndex firstClock secondClock : Nat)
    (hf : clocks[firstIndex]? = some firstClock)
    (hs : clocks[secondIndex]? = some secondClock)
    (hi : firstIndex < secondIndex) : secondClock < firstClock := by
  induction clocks generalizing firstIndex secondIndex with
  | nil => simp at hf
  | cons clock older ih =>
    have hh := List.pairwise_cons.mp h
    cases firstIndex with
    | zero =>
      have hv : clock = firstClock := by simpa using hf
      cases secondIndex with
      | zero => omega
      | succ secondIndex =>
        have hm := lookup_some_is_member older secondIndex secondClock (by simpa using hs)
        have hb := hh.1 secondClock hm
        omega
    | succ firstIndex =>
      cases secondIndex with
      | zero => omega
      | succ secondIndex =>
        exact ih hh.2 firstIndex secondIndex (by simpa using hf) (by simpa using hs) (by omega)

/-- Distinct accepted-read positions cannot name the same original clock.
This remains true when every payload and every memory address is identical. -/
theorem accepted_event_index_unique {Addr : Type} [DecidableEq Addr]
    {width : Nat} (initial : Addr → BitWord width)
    (events : Nat → RamEvent Addr width) (hclock : ∀ t, (events t).clock = t)
    (time firstIndex secondIndex origin : Nat)
    (hf : ((readLog initial (eventHistory events time)).map
      (fun response => response.clock))[firstIndex]? = some origin)
    (hs : ((readLog initial (eventHistory events time)).map
      (fun response => response.clock))[secondIndex]? = some origin) :
    firstIndex = secondIndex := by
  have hsorted := readLog_clock_strictly_descending initial events hclock time
  by_cases hlt : firstIndex < secondIndex
  · have := strictly_descending_lookup_order _ hsorted firstIndex secondIndex origin origin hf hs hlt
    omega
  · by_cases hgt : secondIndex < firstIndex
    · have := strictly_descending_lookup_order _ hsorted secondIndex firstIndex origin origin hs hf hgt
      omega
    · omega

theorem all_enabled_log_lookup {Addr : Type} [DecidableEq Addr] {width : Nat}
    (initial : Addr → BitWord width) (events : Nat → RamEvent Addr width)
    (henabled : ∀ time, (events time).enable = true) (sourceClock index : Nat) :
    (readLog initial (eventHistory events (sourceClock + index + 1)))[index]? =
      some (specifiedRead initial (eventHistory events sourceClock) (events sourceClock)) := by
  induction index with
  | zero =>
    simp only [eventHistory, readLog, henabled, ↓reduceIte, List.getElem?_cons_zero]
  | succ index ih =>
    have ht : sourceClock + (index + 1) + 1 = (sourceClock + index + 1) + 1 := by omega
    rw [ht, eventHistory]
    simp only [readLog, henabled, ↓reduceIte, List.getElem?_cons_succ]
    exact ih

/-- Unbounded exact clock latency under all-enabled input service. Every
source event, including writes, yields its old-memory response at s+L. -/
theorem all_enabled_exact_latency {Addr : Type} [DecidableEq Addr]
    (widths : List Nat) (latency : Nat) (hl : 0 < latency)
    (initial : Addr → BitWord widths.sum) (events : Nat → RamEvent Addr widths.sum)
    (henabled : ∀ time, (events time).enable = true) (sourceClock : Nat) :
    physicalOutput widths latency (physicalRun widths latency initial events (sourceClock + latency))
      (events (sourceClock + latency)) =
      some (specifiedRead initial (eventHistory events sourceClock) (events sourceClock)) := by
  rw [positive_output_readLog widths latency hl initial events (sourceClock + latency)]
  have ht : sourceClock + (latency - 1) + 1 = sourceClock + latency := by omega
  simpa only [ht] using all_enabled_log_lookup initial events henabled sourceClock (latency - 1)

/-- Splitting a full clock history uses only input indices. -/
theorem history_split_at {Addr : Type} {width : Nat}
    (events : Nat → RamEvent Addr width) (start elapsed : Nat) :
    eventHistory events (start + elapsed) =
      eventHistory (fun k => events (start + k)) elapsed ++ eventHistory events start := by
  induction elapsed with
  | zero => simp [eventHistory]
  | succ elapsed ih =>
    change events (start + elapsed) :: eventHistory events (start + elapsed) =
      events (start + elapsed) ::
        (eventHistory (fun k => events (start + k)) elapsed ++ eventHistory events start)
    exact congrArg (List.cons (events (start + elapsed))) ih

def newerEvents {Addr : Type} {width : Nat}
    (events : Nat → RamEvent Addr width) (sourceClock elapsed : Nat) :
    List (RamEvent Addr width) :=
  eventHistory (fun k => events (sourceClock + 1 + k)) elapsed

def enabledAfterCount {Addr : Type} {width : Nat}
    (events : Nat → RamEvent Addr width) (sourceClock elapsed : Nat) : Nat :=
  ((newerEvents events sourceClock elapsed).filter (fun event => event.enable)).length

theorem history_split_around_event {Addr : Type} {width : Nat}
    (events : Nat → RamEvent Addr width) (sourceClock elapsed : Nat) :
    eventHistory events (sourceClock + 1 + elapsed) =
      newerEvents events sourceClock elapsed ++ events sourceClock :: eventHistory events sourceClock := by
  rw [history_split_at]
  rfl

theorem accepted_read_after_newer_services {Addr : Type} [DecidableEq Addr] {width : Nat}
    (initial : Addr → BitWord width) (newer : List (RamEvent Addr width))
    (event : RamEvent Addr width) (older : List (RamEvent Addr width))
    (hen : event.enable = true) :
    (readLog initial (newer ++ event :: older))[(newer.filter (fun e => e.enable)).length]? =
      some (specifiedRead initial older event) := by
  induction newer with
  | nil => simp [readLog, hen]
  | cons next newer ih =>
    cases hnext : next.enable <;>
      simpa [readLog, hnext] using ih

/-- Arbitrary stalls are permitted. Once precisely L-1 later enabled reads
have occurred, the response to this accepted event is the physical output.
The premise counts input enables, not observed output behavior. -/
theorem event_delivery_after_service {Addr : Type} [DecidableEq Addr]
    (widths : List Nat) (latency : Nat) (hl : 0 < latency)
    (initial : Addr → BitWord widths.sum) (events : Nat → RamEvent Addr widths.sum)
    (sourceClock elapsed : Nat) (hen : (events sourceClock).enable = true)
    (hservice : enabledAfterCount events sourceClock elapsed = latency - 1) :
    physicalOutput widths latency
      (physicalRun widths latency initial events (sourceClock + 1 + elapsed))
      (events (sourceClock + 1 + elapsed)) =
      some (specifiedRead initial (eventHistory events sourceClock) (events sourceClock)) := by
  rw [positive_output_readLog widths latency hl initial events (sourceClock + 1 + elapsed)]
  rw [history_split_around_event]
  have hread := accepted_read_after_newer_services initial
    (newerEvents events sourceClock elapsed) (events sourceClock) (eventHistory events sourceClock) hen
  have hcount : ((newerEvents events sourceClock elapsed).filter
      (fun event => event.enable)).length = latency - 1 := hservice
  rw [hcount] at hread
  exact hread

/-- Eventual delivery follows from an explicit, satisfiable input-side
service premise. Continuous enabling is one witness; arbitrary intervening
disabled clocks are also allowed by event_delivery_after_service. -/
theorem eventual_delivery_under_input_service {Addr : Type} [DecidableEq Addr]
    (widths : List Nat) (latency : Nat) (hl : 0 < latency)
    (initial : Addr → BitWord widths.sum) (events : Nat → RamEvent Addr widths.sum)
    (sourceClock : Nat) (hen : (events sourceClock).enable = true)
    (hservice : ∃ elapsed, enabledAfterCount events sourceClock elapsed = latency - 1) :
    ∃ time, sourceClock < time ∧
      physicalOutput widths latency (physicalRun widths latency initial events time) (events time) =
        some (specifiedRead initial (eventHistory events sourceClock) (events sourceClock)) := by
  obtain ⟨elapsed, hcount⟩ := hservice
  exact ⟨sourceClock + 1 + elapsed, by omega,
    event_delivery_after_service widths latency hl initial events sourceClock elapsed hen hcount⟩

theorem eventHistory_length {Addr : Type} {width : Nat}
    (events : Nat → RamEvent Addr width) (time : Nat) :
    (eventHistory events time).length = time := by
  induction time with
  | zero => rfl
  | succ time ih => simpa [eventHistory] using congrArg Nat.succ ih

theorem all_enabled_filter_history {Addr : Type} {width : Nat}
    (events : Nat → RamEvent Addr width) (henabled : ∀ time, (events time).enable = true)
    (time : Nat) :
    (eventHistory events time).filter (fun event => event.enable) = eventHistory events time := by
  induction time with
  | zero => rfl
  | succ time ih => simp [eventHistory, henabled, ih]

/-- Constructive satisfaction of the per-event progress assumption at every
positive latency: the all-enabled history supplies the required service. -/
theorem all_enabled_service_witness {Addr : Type} {width : Nat}
    (events : Nat → RamEvent Addr width) (henabled : ∀ time, (events time).enable = true)
    (latency sourceClock : Nat) :
    enabledAfterCount events sourceClock (latency - 1) = latency - 1 := by
  unfold enabledAfterCount newerEvents
  rw [all_enabled_filter_history _ (fun k => henabled _), eventHistory_length]

/-- The free-running RAM of the 399af2db drawing: with every clock enabled,
the output is unfilled for exactly `latency` clocks and afterwards is the
read of the event exactly `latency` clocks earlier, against the memory before
that clock's write. -/
theorem free_running_output {Addr : Type} [DecidableEq Addr]
    (widths : List Nat) (latency : Nat)
    (initial : Addr → BitWord widths.sum) (events : Nat → RamEvent Addr widths.sum)
    (henabled : ∀ time, (events time).enable = true) (time : Nat) :
    physicalOutput widths latency (physicalRun widths latency initial events time) (events time) =
      if time < latency then none
      else some (specifiedRead initial (eventHistory events (time - latency))
        (events (time - latency))) := by
  by_cases hz : latency = 0
  · subst hz
    rw [run_output_exact]
    simp [specifiedOutput]
  · by_cases ht : time < latency
    · simp only [ht, ↓reduceIte]
      apply positive_latency_unfilled widths latency (by omega) initial events time
      unfold enabledPrefixCount
      rw [all_enabled_filter_history events henabled, eventHistory_length]
      exact ht
    · have h := all_enabled_exact_latency widths latency (by omega) initial events henabled
        (time - latency)
      have ht' : time - latency + latency = time := by omega
      rw [ht'] at h
      simp only [ht, ↓reduceIte]
      exact h

end Casper.BusSinglePortRamFamily
