import CasperLean.Candidates

namespace CasperLean.TapAsync.Client

open CasperLean.TapAsync

example (c : Config) (input : Nat → Input c) (t : Nat) :
    Specification c input t (runCircuit c input t) := complete_contract c input t

example (c : Config) (input : Nat → Input c) (n t : Nat) (h : (input n).dvin = true)
    (service : Memory.accepted (validStream input) t = Memory.accepted (validStream input) n + c.capacity) :
    (runCircuit c input (t + c.bramLatency)).dataEvent =
      some (n, (input n).din) := (data_delivery c input n t h service).1

example (c : Config) (input : Nat → Input c) (n : Nat) :
    (runCircuit c input (n + c.latency)).productEvent =
      some (n, Arithmetic.productPair c (input n).din (input n).coeffs) :=
  product_delivery c input n

example : sourceRejects (-1) 2 = true := by decide
example : Mask.validate (Mask.num 3) (Mask.scalar "logical" 1) = .ok 1 3 := by decide +kernel

open Mask in
example :
    let v := Value.array "double" [1,2] true [real 1,(.finite 3,.nan)]
    isequal v v = false ∧ isequaln v v = true :=
  complex_nan "double" [1,2] [real 1,(.finite 3,.nan)] (.finite 3,.nan)
    (by simp) (Or.inr rfl)

open Mask in
example : isEmpty (.array "single" [0,5] false []) = true ∧
    isEmpty (.cell [3,0,2] .nil) = true :=
  ⟨(empty_shapes "single" [0,5] false [] .nil).1.mpr (by simp),
   (empty_shapes "double" [3,0,2] false [] .nil).2.mpr (by simp)⟩

open Mask in
example (result : Option Value) :
    emptyOK (fun _ => ⟨"expr",true,true,result⟩) [("x",.array "single" [0,5] false [])] = true ↔
      ∃ v, result = some v ∧ isEmpty v = true := by
  rw [empty_recheck]
  simp [isEmpty,evalParam]

#check Mask.empty_recheck_examples
#check compiled_source_contract
#check resolution_partition
#check initialization_partition
#check Arithmetic.product_contract
#check Memory.accepted_read_contract
#check Memory.marked_no_duplication
#check marked_fill
#check marked_unique
#check sync_delivery
#check Sync.output_exact
#check Mask.positive_scalar
#check Mask.recursive_defaults
#check Mask.initialize_compiles
#check Mask.validation_before_cache
#check Mask.collision_redraw
#check Mask.stale_split_rejected
#check ignored_flags_preserve_topology
#check productive_witness

end CasperLean.TapAsync.Client
