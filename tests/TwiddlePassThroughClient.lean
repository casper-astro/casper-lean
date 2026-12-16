/- Public downstream client for the sealed `twiddle_pass_through` contract. -/
import CasperLean.Candidates

open Casper.HW
open Casper.Blocks
open Casper.Blocks.TwiddlePassThrough

example (p : ResolvedParams) (ins : Array (Array (Option TV))) (T : Nat) :
    execute p ins T = spec p ins T :=
  execute_eq_spec p ins T

example (p : ResolvedParams) (fuel : Nat)
    (ins : Array (Array (Option TV))) (T : Nat) :
    Netlist.sem fuel (generate p) ins T = spec p ins T :=
  generator_semantics p fuel ins T

example (p : TwiddleP) :
    generate (ofInt p.nInputs (if p.async then "on" else "off")) =
      twiddlePassThrough p :=
  legacy_generator_agreement p

example (async : String) (ins : Array (Array (Option TV))) (T : Nat) :
    generate ⟨true, async⟩ = .ok ⟨[], [], twName⟩ ∧
      execute ⟨true, async⟩ ins T = #[] :=
  zero_priority async ins T

example (n : Int) (hn : n ≠ 0) (async : String) :
    portCount (ofInt n async) = if async = "on" then 4 else 3 :=
  nonzero_port_count n hn async

example (p : ResolvedParams) (ins : Array (Array (Option TV)))
    (T k t : Nat) (hk : k < portCount p) (ht : t ≤ T) (v : TV)
    (present : sample ins k t = some v) :
    sample (execute p ins T) k t = some v :=
  immediate_progress p ins T k t hk ht v present

example (p : ResolvedParams) (ins ins' : Array (Array (Option TV))) (T k t : Nat)
    (same_channel_sample : sample ins k t = sample ins' k t) :
    sample (execute p ins T) k t = sample (execute p ins' T) k t :=
  controls_do_not_gate p ins ins' T k t same_channel_sample

example (p : ResolvedParams) (k t : Nat) (hk : k < portCount p) :
    ∃! e : Nat × Nat, directOrigin (graph p) e.1 e.2 = some (k, t) :=
  event_no_loss_or_reordering p k t hk

example (async : String) (prior : Netlist TW) :
    initializeBlock false false ⟨true, async⟩ prior = .error "casper:MaskTypeMismatch" :=
  mask_error_before_zero async prior

example (p : ResolvedParams) (ins : Array (Array (Option TV)))
    (T k t : Nat) (hk : k < portCount p) (ht : t ≤ T) (v : TV)
    (present : sample ins k t = some v) :
    ∃! dst : Nat × Nat, Delivers p ins T (k, t) dst :=
  delivered_event_contract p ins T k t hk ht v present

example (p : ResolvedParams) (hz : p.countIsZero = false)
    (extraWidth : Nat) (arith : Arith) (bp : Int) (T t : Nat) (ht : t ≤ T) :
    let ins := fixedWitnessInputs extraWidth arith bp T
    let out := execute p ins T
    sample out 0 t = some { ty := fixedDataType extraWidth arith bp, bits := 1 + t % 2 } ∧
    sample out 1 t = some { ty := fixedDataType extraWidth arith bp, bits := 2 - t % 2 } ∧
    sample out 2 t = some trueBit ∧
    sample out 3 t = if validEnabled p then some falseBit else none :=
  fixed_format_all_modes p hz extraWidth arith bp T t ht

example (p : ResolvedParams) (history : Nat → Nat → Option TV)
    (T k t : Nat) (hk : k < portCount p) (ht : t ≤ T) :
    sample (execute p (historyInputs p history T) T) k t = history k t :=
  unbounded_history_contract p history T k t hk ht

#check parameter_space_exhaustive
#check integer_partition
#check rational_partition
#check output_shape
#check execute_sample
#check exact_typed_value
#check numerical_preservation
#check prefix_consistency
#check productive_witness
#check positive_size_productive
#check defaults_distinguish
#check negative_and_fractional_counts
#check initialization_contract
#check cached_priority
#check regeneration_contract
#check event_origin_sound
#check fixed_witness_legal
#check fixed_format_all_modes
#check fixed_format_productive
#check false_valid_witness
#check delivered_event_contract
#check delivered_event_order
