import CasperLean.Candidates

namespace FftBiplexReal4xClient
open Casper.Blocks.FftBiplexReal4x

example (c : Config) (environment : Environment c) (input : Inputs) :
    SourceContract c environment input (execute c environment input) :=
  complete_contract c environment input

example : compile maskDefaults = .empty := mask_default_empty

example (mode : NumericMode) (async : Bool) :
    isLive (compile (numericParameters mode async)) = true :=
  small_numeric_modes_live mode async

example (time : Nat) : ∃ bits,
    ((mismatchExecution.unscr.outputs time).data 2).value = .ok bits ∧
    (mismatchExecution.outputs time).data mismatchPort = .ok (some ⟨{ w := 64 }, bits⟩) :=
  (composed_output_width_exact time).2

example (p : Parameters) : generatedGraph p = requiredGraph p := generated_graph_complete p

example (c : Config) (port : OutputPort c) : fieldFits c (groupOf port) :=
  (field_layout c port).2

example (p : Parameters) (c : Config) (live : compile p = .live c) : Active p :=
  ((compile_live_iff p c).1 live).1

end FftBiplexReal4xClient
