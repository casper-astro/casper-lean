import CasperLean.Blocks.DblBufferContract

/-!
# Productive and distinguishing dbl_buffer histories

These are quantified witnesses, not hypotheses of the main refinement. They
exercise both bank modes, immediate mode changes, disabled writes, concurrent
opposite-bank writes, overwritten identities, and uninterrupted operation.
-/

namespace Casper.DblBuffer

universe u

variable {α : Type u} {depth : Nat}

/-- An input-side write/retention/read condition gives exact payload and identity. -/
theorem serviced_write_delivery (zero : α) (latency : Nat)
    (input : Nat → Input depth α) (event writer : Nat)
    (hbefore : writer < event)
    (hwrite : Writes input (!(input event).rwMode) (input event).rdAddr writer)
    (hretain : ∀ k, writer < k → k < event →
      ¬ Writes input (!(input event).rwMode) (input event).rdAddr k) :
    (run zero latency input (event + latency + 2)).map (fun o => o.cell) =
      some ⟨(input writer).din, some writer⟩ := by
  rw [run_delivery]
  exact congrArg some (readSpec_of_service zero input event writer hbefore hwrite hretain)

/-- Write at event zero; switch banks and disable writes from event one onward. -/
def writeThenRead (addr : Fin depth) (bank : Bool) (value idle : α) :
    Nat → Input depth α :=
  fun n => if n = 0 then ⟨bank, addr, addr, value, true⟩
    else ⟨!bank, addr, addr, idle, false⟩

theorem write_then_read_delivery (zero value idle : α) (latency : Nat)
    (addr : Fin depth) (bank : Bool) :
    (run zero latency (writeThenRead addr bank value idle) (1 + latency + 2)).map
      (fun o => o.cell) = some ⟨value, some 0⟩ := by
  have h := serviced_write_delivery zero latency (writeThenRead addr bank value idle) 1 0
    (by omega) (by simp [Writes, writeThenRead])
    (by intro k hk hki; omega)
  simpa [writeThenRead] using h

theorem write_then_read_payload (zero value idle : α) (latency : Nat)
    (addr : Fin depth) (bank : Bool) :
    output zero latency (writeThenRead addr bank value idle) (1 + latency + 2) =
      some value := by
  have h := write_then_read_delivery zero value idle latency addr bank
  have hv := congrArg (Option.map (fun c : Cell α => c.value)) h
  simpa [output, Option.map_map, Function.comp_def] using hv

/-- A legal useful history exists for every positive depth, both modes and every latency. -/
theorem positive_depth_productive_witness (zero value : α) (depth latency : Nat)
    (hdepth : 0 < depth) (bank : Bool) :
    ∃ input : Nat → Input depth α,
      (input 0).rwMode = bank ∧ (input 0).we = true ∧
      (input 1).rwMode = !bank ∧ (input 1).we = false ∧
      (run zero latency input (1 + latency + 2)).map (fun o => o.cell) =
        some ⟨value, some 0⟩ := by
  let addr : Fin depth := ⟨0, hdepth⟩
  refine ⟨writeThenRead addr bank value zero, ?_⟩
  refine ⟨by simp [writeThenRead], by simp [writeThenRead],
    by simp [writeThenRead], by simp [writeThenRead], ?_⟩
  exact write_then_read_delivery zero value zero latency addr bank

/-- After the first write, every later clock writes the opposite bank. -/
def readWhileWriting (addr : Fin depth) (bank : Bool) (first second : α) :
    Nat → Input depth α :=
  fun n => if n = 0 then ⟨bank, addr, addr, first, true⟩
    else ⟨!bank, addr, addr, second, true⟩

/-- Equal read/write addresses do not make the current opposite-bank write visible. -/
theorem simultaneous_read_write (zero first second : α) (latency : Nat)
    (addr : Fin depth) (bank : Bool) :
    (run zero latency (readWhileWriting addr bank first second) (1 + latency + 2)).map
      (fun o => o.cell) = some ⟨first, some 0⟩ := by
  have h := serviced_write_delivery zero latency (readWhileWriting addr bank first second) 1 0
    (by omega) (by simp [Writes, readWhileWriting])
    (by intro k hk hki; omega)
  simpa [readWhileWriting] using h

/-- Two equal-valued writes precede the bank switch; identity distinguishes them. -/
def overwriteThenRead (addr : Fin depth) (bank : Bool) (value : α) :
    Nat → Input depth α :=
  fun n => if n < 2 then ⟨bank, addr, addr, value, true⟩
    else ⟨!bank, addr, addr, value, false⟩

theorem equal_payload_latest_writer (zero value : α) (latency : Nat)
    (addr : Fin depth) (bank : Bool) :
    (run zero latency (overwriteThenRead addr bank value) (2 + latency + 2)).map
      (fun o => o.cell) = some ⟨value, some 1⟩ := by
  have h := serviced_write_delivery zero latency (overwriteThenRead addr bank value) 2 1
    (by omega) (by simp [Writes, overwriteThenRead])
    (by intro k hk hki; omega)
  simpa [overwriteThenRead] using h

/-- A legal history can keep reading the other bank forever. -/
def sameBankInput (addr : Fin depth) (bank : Bool) (payload : Nat → α)
    (enabled : Nat → Bool) : Nat → Input depth α :=
  fun n => ⟨bank, addr, addr, payload n, enabled n⟩

/-- This counterexample family rules out unconditional delivery of stored writes. -/
theorem same_bank_reads_initial (zero : α) (latency : Nat) (addr : Fin depth)
    (bank : Bool) (payload : Nat → α) (enabled : Nat → Bool) (event : Nat) :
    (run zero latency (sameBankInput addr bank payload enabled) (event + latency + 2)).map
      (fun o => o.cell) = some ⟨zero, none⟩ := by
  rw [run_delivery]
  change some (expectedCell zero (sameBankInput addr bank payload enabled)
    (!bank) addr event) = some ⟨zero, none⟩
  apply congrArg some
  apply expectedCell_of_no_write
  intro k _
  cases bank <;> simp [Writes, sameBankInput]

def alternatingMode (firstBank : Bool) : Nat → Bool
  | 0 => firstBank
  | n + 1 => !(alternatingMode firstBank n)

def alternatingInput (addr : Fin depth) (firstBank : Bool) (payload : Nat → α) :
    Nat → Input depth α :=
  fun n => ⟨alternatingMode firstBank n, addr, addr, payload n, true⟩

/-- An unbounded productive witness: each cycle reads the preceding cycle's write. -/
theorem alternating_delivers_predecessor (zero : α) (latency : Nat)
    (addr : Fin depth) (firstBank : Bool) (payload : Nat → α) (event : Nat) :
    (run zero latency (alternatingInput addr firstBank payload)
      ((event + 1) + latency + 2)).map (fun o => o.cell) =
        some ⟨payload event, some event⟩ := by
  have h := serviced_write_delivery zero latency (alternatingInput addr firstBank payload)
    (event + 1) event (by omega)
    (by simp [Writes, alternatingInput, alternatingMode])
    (by intro k hk hki; omega)
  simpa [alternatingInput] using h

/-- Smallest supported depth and positive RAM latency: event one appears at clock four. -/
theorem minimum_configuration_payload (zero value : α) (bank : Bool) :
    output zero 1 (writeThenRead (0 : Fin 1) bank value zero) 4 = some value := by
  simpa using write_then_read_payload zero value zero 1 (0 : Fin 1) bank

/-- One clock earlier is the initialized read of event zero, not the new word. -/
theorem minimum_configuration_previous_clock (zero value : α) (bank : Bool) :
    output zero 1 (writeThenRead (0 : Fin 1) bank value zero) 3 = some zero := by
  have h := output_delivery zero 1 (writeThenRead (0 : Fin 1) bank value zero) 0
  simpa [expectedCell_zero] using h

theorem minimum_latency_distinguishes (zero value : α) (bank : Bool)
    (h : value ≠ zero) :
    output zero 1 (writeThenRead (0 : Fin 1) bank value zero) 3 ≠ some value ∧
    output zero 1 (writeThenRead (0 : Fin 1) bank value zero) 4 = some value := by
  rw [minimum_configuration_previous_clock, minimum_configuration_payload]
  exact ⟨by intro he; exact h (Option.some.inj he).symm, rfl⟩

/-- A negative signed word survives unchanged; no unsigned recoding is introduced. -/
theorem signed_negative_witness :
    (output (0 : BitVec 8) 1
      (writeThenRead (0 : Fin 1) false (BitVec.ofInt 8 (-7)) 0) 4).map BitVec.toInt =
      some (-7 : Int) := by
  rw [minimum_configuration_payload]
  decide

/-- Example caller-selected packing: signed real byte above signed imaginary byte. -/
def packedComplexExample : BitVec 16 :=
  (BitVec.ofInt 8 (-3)).append (BitVec.ofInt 8 5)

def decodePackedComplexExample (word : BitVec 16) : Int × Int :=
  ((word.extractLsb' 8 8).toInt, (word.extractLsb' 0 8).toInt)

theorem packed_complex_witness :
    (output (0 : BitVec 16) 1
      (writeThenRead (0 : Fin 1) true packedComplexExample 0) 4).map
      decodePackedComplexExample = some ((-3 : Int), (5 : Int)) := by
  rw [minimum_configuration_payload]
  decide

end Casper.DblBuffer
