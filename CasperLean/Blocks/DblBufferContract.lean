import CasperLean.Blocks.DblBufferSpec

/-! Exact clock-level refinement of the composed primitive interpreter. -/

namespace Casper.DblBuffer

theorem run_startup (zero : α) (latency : Nat) (input : Nat → Input depth α)
    (clock : Nat) (h : clock < latency + 2) :
    run zero latency input clock = none := by
  by_cases h1 : clock < 1
  · simp [run, delay, h1]
  · have hm : clock - 1 < latency + 1 := by omega
    simp [run, delay, h1, delayedMode, hm]

/-- Every read, including reads on write-disabled clocks, is delivered exactly. -/
theorem run_delivery (zero : α) (latency : Nat) (input : Nat → Input depth α)
    (event : Nat) :
    run zero latency input (event + latency + 2) = some (readSpec zero input event) := by
  have h1 : ¬ event + latency + 2 < 1 := by omega
  have h2 : event + latency + 2 - 1 = event + latency + 1 := by omega
  have h3 : ¬ event + latency + 1 < latency + 1 := by omega
  have h4 : event + latency + 1 - (latency + 1) = event := by omega
  have h5 : ¬ event + latency + 1 < latency := by omega
  have h6 : event + latency + 1 - latency = event + 1 := by omega
  cases hm : (input event).rwMode <;>
    simp [run, delay, delayedMode, ramOut, h1, h2, h3, h4, h5, h6,
      ramRead, front_succ, memoryAt_succ, readSpec, bankAddress, mux, hm,
      eventState_eq_expectedCell]

/-- The executable circuit refines a history specification that never calls it. -/
theorem run_eq_contract (zero : α) (latency : Nat) (input : Nat → Input depth α)
    (clock : Nat) :
    run zero latency input clock = contract zero latency input clock := by
  unfold contract
  split_ifs with h
  · exact run_startup zero latency input clock h
  · have ht : clock = (clock - (latency + 2)) + latency + 2 := by omega
    calc
      run zero latency input clock =
          run zero latency input ((clock - (latency + 2)) + latency + 2) :=
        congrArg (run zero latency input) ht
      _ = some (readSpec zero input (clock - (latency + 2))) :=
        run_delivery zero latency input (clock - (latency + 2))

theorem output_delivery (zero : α) (latency : Nat) (input : Nat → Input depth α)
    (event : Nat) :
    output zero latency input (event + latency + 2) =
      some (expectedCell zero input (!(input event).rwMode) (input event).rdAddr event).value := by
  simp [output, run_delivery, readSpec]

theorem dout_delivery (zero : α) (latency : Nat) (input : Nat → Input depth α)
    (event : Nat) :
    dout zero latency input (event + latency + 2) =
      (expectedCell zero input (!(input event).rwMode) (input event).rdAddr event).value := by
  simp [dout, output_delivery]

theorem dout_startup (zero : α) (latency : Nat) (input : Nat → Input depth α)
    (clock : Nat) (h : clock < latency + 2) :
    dout zero latency input clock = zero := by
  simp [dout, output, run_startup zero latency input clock h]

/-- A payload decoder is arbitrary: the circuit introduces no rounding or overflow. -/
theorem decoded_delivery (zero : α) (decode : α → β) (latency : Nat)
    (input : Nat → Input depth α) (event : Nat) :
    decode (dout zero latency input (event + latency + 2)) =
      decode (expectedCell zero input (!(input event).rwMode) (input event).rdAddr event).value := by
  rw [dout_delivery]

/-- Request identity is observable in the instrumented semantics even for equal data. -/
theorem read_identity (zero : α) (latency : Nat) (input : Nat → Input depth α)
    (event : Nat) :
    (run zero latency input (event + latency + 2)).map (fun o => o.readEvent) = some event := by
  simp [run_delivery, readSpec]

theorem read_bank_address (zero : α) (latency : Nat) (input : Nat → Input depth α)
    (event : Nat) :
    (run zero latency input (event + latency + 2)).map (fun o => (o.bank, o.address)) =
      some (!(input event).rwMode, (input event).rdAddr) := by
  simp [run_delivery, readSpec]

theorem delivery_time_injective (latency i j : Nat) :
    i + latency + 2 = j + latency + 2 ↔ i = j := by omega

theorem delivery_order (latency i j : Nat) :
    i + latency + 2 < j + latency + 2 ↔ i < j := by omega

/-- No read requests are lost or duplicated; this is not a FIFO claim about writes. -/
theorem read_delivery_bijection (zero : α) (latency : Nat)
    (input : Nat → Input depth α) (clock event : Nat) :
    (run zero latency input clock).map (fun o => o.readEvent) = some event ↔
      clock = event + latency + 2 := by
  by_cases h : clock < latency + 2
  · simp [run_startup zero latency input clock h]
    omega
  · have ht : clock = (clock - (latency + 2)) + latency + 2 := by omega
    have hr := read_identity zero latency input (clock - (latency + 2))
    rw [← ht] at hr
    rw [hr]
    simp only [Option.some.injEq]
    omega

/-- Every legal infinite input history produces a read on every post-fill clock. -/
theorem productive (zero : α) (latency : Nat) (input : Nat → Input depth α)
    (clock : Nat) (h : latency + 2 ≤ clock) :
    ∃ o, run zero latency input clock = some o := by
  have ht : clock = (clock - (latency + 2)) + latency + 2 := by omega
  refine ⟨readSpec zero input (clock - (latency + 2)), ?_⟩
  calc
    run zero latency input clock =
        run zero latency input ((clock - (latency + 2)) + latency + 2) :=
      congrArg (run zero latency input) ht
    _ = some (readSpec zero input (clock - (latency + 2))) :=
      run_delivery zero latency input (clock - (latency + 2))

/-- Finite execution is a prefix of the same unbounded circuit, not a trace sample. -/
def trace (zero : α) (latency : Nat) (input : Nat → Input depth α) (clocks : Nat) :
    List (Option (Observation depth α)) :=
  (List.range clocks).map (run zero latency input)

theorem trace_length (zero : α) (latency : Nat) (input : Nat → Input depth α)
    (clocks : Nat) : (trace zero latency input clocks).length = clocks := by
  simp [trace]

theorem trace_contract (zero : α) (latency : Nat) (input : Nat → Input depth α)
    (clocks : Nat) :
    trace zero latency input clocks = (List.range clocks).map (contract zero latency input) := by
  apply List.map_congr_left
  intro i _
  exact run_eq_contract zero latency input i

end Casper.DblBuffer
