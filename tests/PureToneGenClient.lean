import CasperLean.Candidates

/- External client of the submitted-family import. These elaborated applications
pin useful expected statement types without adding a replacement theorem. -/
namespace CasperLean.PureToneGen.Client
open CasperLean.PureToneGen

section
variable {width : Nat} (circuit : Circuit width) (environment : Nat → ℝ)
  (timestamps first second : List Expr) (lane : Fin width)

#check (run_correct circuit environment timestamps :
  (run circuit timestamps).2.map (Event.denote environment) =
    specification circuit environment timestamps)

#check (run_state_correct circuit environment timestamps :
  StateInvariant circuit environment (run circuit timestamps).1)

#check (run_length circuit timestamps :
  (run circuit timestamps).2.length = timestamps.length)

#check (run_ids circuit timestamps :
  (run circuit timestamps).2.map Event.identity = eventIds 0 timestamps.length)

#check (run_no_duplicates circuit timestamps :
  ((run circuit timestamps).2.map Event.identity).Nodup)

#check (run_ordered circuit timestamps :
  ((run circuit timestamps).2.map Event.identity).Pairwise (· < ·))

#check (run_stamps circuit timestamps :
  (run circuit timestamps).2.map Event.timestamp = timestamps)

#check (run_append circuit first second :
  run circuit (first ++ second) =
    let pre := run circuit first
    let suffix := runFrom circuit pre.1 second
    (suffix.1, pre.2 ++ suffix.2))

#check (output_bound circuit environment 0 zero lane :
  |(specifiedEvent circuit environment 0 zero).payload lane| ≤ (9 / 10 : ℝ))

#check (startup_zero circuit environment lane :
  (specifiedEvent circuit environment 0 zero).payload lane = 0)

variable (period offset : Expr) (count : Nat)
#check (productive_periodic_witness circuit period offset count :
  (run circuit (periodicTimes period offset count)).2.length = count)

variable (event : Event width)
#check (run_output_shape event : event.payloadList.length = width)

variable (member : event ∈ (run circuit timestamps).2)
#check (run_output_bound circuit environment timestamps event member lane :
  |(event.payload lane).denote environment| ≤ (9 / 10 : ℝ))

variable (service : Service) (budget : Nat)
#check (scheduled_run_correct circuit environment service budget :
  (scheduledRun circuit service budget).2.map (Event.denote environment) =
    specification circuit environment (scheduledTimes circuit.clock service budget))

#check (scheduled_timing circuit service budget :
  (scheduledRun circuit service budget).2.map Event.timestamp =
    scheduledTimes circuit.clock service budget)

#check (clock_zero_budget circuit service :
  scheduledRun circuit service 0 = (initialState width, []))

variable (demux fftChannels : Expr) (tones : Fin width → Expr)
  (demuxPositive : 0 < demux.denote environment)
  (fftChannelsNonzero : fftChannels.denote environment ≠ 0)

#check (source_scheduled_run_correct environment demux fftChannels tones
    demuxPositive fftChannelsNonzero service count :
  (scheduledRun
    (buildVector demux fftChannels tones (.periodic (sourcePeriod demux) zero))
    service count).2.map (Event.denote environment) =
    (eventIds 0 count).map (sourceSample environment demux fftChannels tones))
end

#check (run_length defaultCircuit [zero, one] :
  (run defaultCircuit [zero, one]).2.length = 2)

#check (run_ids defaultCircuit [zero, zero] :
  (run defaultCircuit [zero, zero]).2.map Event.identity = [0, 1])

#check (literal_pi_witness :
  (9 / 10 : ℝ) * Real.sin (Real.pi * 1 * 1 / 2) = 9 / 10 ∧
  (9 / 10 : ℝ) * Real.sin ((2 * Real.pi) * 1 * 1 / 2) = 0)

#check generated_structure
#check clock_coverage
#check shape_coverage
#check source_scalar_partition
#check source_sample_contract
#check constant_dc
#check negative_frequency
#check nonzero_start_witness
#check held_output_correct
#check empty_vector_shape
#check represented_graph_composition
#check scheduled_count
#check source_scalar_scheduled_run_correct
#check productive_positive_witness
#check productive_resolved_clock_witness
#check periodic_time_strict
#check periodic_time_delta
#check constant_initial_only
#check constant_no_further_events
#check source_constant_run
#check resolved_vector_representation
#check actual_run_quarter_turn
#check actual_run_signed_vector

end CasperLean.PureToneGen.Client
