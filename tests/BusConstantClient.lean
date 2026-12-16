import CasperLean.Candidates

/- A client of the public pending API. Imported theorems are kernel checked;
these commands exercise elaboration of their public statements and arguments. -/
open Casper.Blocks Casper.HW

#check busConstant_configuration_coverage
#check busConstant_full_complete
#check busConstant_complete
#check busConstant_bit_order
#check busConstant_interface

-- Arbitrarily long operation is available without an input/service premise.
#check busConstant_positive_witness 7 (by decide) 1000000 999999 (by decide)

-- The source default is an empty drawing, not the initializer's fallback.
#check busConstantPlan_empty_iff busConstantLibraryDefaults
#check busConstant_configuration_coverage busConstantLibraryDefaults
  (fun _ => ⟨1,0,1⟩) #[] 0 100

-- Signed saturation, ordering, and Boolean requested/effective metadata differ.
#check busConstant_saturation_witness
#check busConstant_sign_order_witness
#check busConstant_single_metadata_witness

-- A one-lane client with a negative binary point and a negative signed code.
#check busConstant_productive [⟨⟨"-4",8,-2,.signed⟩,⟨8,-2,-1⟩⟩]
  (by decide) #[] 1000 0 (by decide)

-- The main source-entry API, with its computed successful-plan premise.
#check busConstant_full_complete (⟨["-4"],[8],[-2],[1]⟩ : BusConstantP)
  (fun _ => ⟨8,-2,-1⟩) [⟨"-4",8,-2,.signed⟩] (by decide) #[] 0 1000


-- Optional faithful-format bridge: requested widths determine the word width.
#check busConstant_full_requested_width
#check busConstant_initializer_defaults_witness

-- Typed mask, redraw recovery and exact lane-to-primitive correspondence.
#check busConstantPlan_dimensionError_iff
#check busConstantPlan_lane
#check busConstant_inventory
#check busConstant_child_inventory
#check BusConstant.typed_hit_iff
#check BusConstant.child_count_identity
#check BusConstant.literal_delivery
#check BusConstant.restored_delivery
#check BusConstant.retry

example : busConstantPlan ⟨["a","b"], [8], [0], [1,9]⟩ = .arithError 2 := by decide
example : busConstantPlan ⟨["a","b"], [1,2,3], [0], [0]⟩ = .dimensionError := by decide
example (c : Char) (h : c.toNat < 65536) :
    BusConstant.equalN (BusConstant.chars (String.singleton c)) (BusConstant.double c.toNat) :=
  (BusConstant.char_scalar c c.toNat).mpr ⟨h,rfl⟩
example (p : BusConstant.Printer) :
    BusConstant.literal p .uint64 (BusConstant.integer 9007199254740993) =
    "bitor(bitshift(uint64(2097152),32),uint64(1))" := (BusConstant.edge_literals p).1

open Casper.Blocks.BusConstant

#check utf16_scalar
#check surrogate_pair
#check code_units
#check chars_injective
#check emoji
#check complex_identity
#check complex_equality
#check complex_zero_one
#check complex_version
#check nested_nan
#check dimensions_exact
#check empty_dimensions
#check empty_shapes
#check empty_cache
#check empty_build
#check defaults_entries
#check nested_defaults
#check resolve_fields
#check partial_overrides

example : equal (chars "😀") (.array .double [1,2] [integer 55357,integer 56832]) ∧
    ¬equalN (chars "😀") (double 128512) := ⟨emoji.2.1,emoji.2.2.2.1⟩

example (r : Rat) : equalN (scalar .double (.complex r 0)) (scalar .double (.finite r)) ∧
    ¬equal (scalar .double (.complex r 1)) (scalar .double (.finite r)) :=
  ⟨(complex_zero_one r).2.1,(complex_zero_one r).2.2.1⟩

example (hash : Hash) (p : Printer) :
    ¬sameState hash (save hash false (keyPairs p (emptyArgs [0,2]))) (keyPairs p (emptyArgs [2,0])) :=
  fun hit => (by decide : [0,2] ≠ [2,0]) ((empty_cache hash p _ _).mp hit)

example (p : Printer) (num : Nat → BusConstantNumeric) :
    build p (emptyArgs [7,0,9]) num = .ok busConstantEmpty :=
  (empty_build p num [7,0,9] (by decide)).2

example (w b : Field) (tail : Args) :
    (Args.defaults (.bind "n_bits" w (.bind "bin_pts" b .nil)) tail).entries =
      ("defaults", .cell [1,4] [chars "n_bits",w.value,chars "bin_pts",b.value]) :: tail.entries :=
  defaults_entries _ tail

example (w : Field) : (resolve (.bind "n_bits" w .nil)).nBits = w := by
  rw [(partial_overrides w library.binPts library.types).1]
