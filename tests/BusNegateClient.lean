import CasperLean.Candidates

namespace Casper.BusNegateFull.Client

#check Casper.BusNegateFull.resolve
#check Casper.BusNegateFull.validation_first
#check Casper.BusNegateFull.rebuild_graph
#check Casper.BusNegateFull.typed_clock_contract
#check Casper.BusNegateFull.generated_execution
#check Casper.BusNegateFull.collision_rebuild
#check Casper.BusNegateFull.count_rejection
#check Casper.BusNegateFull.resolution_partition
#check Casper.BusNegateFull.uniform_parameters_resolve
#check Casper.BusNegateFull.lane_correct
#check Casper.BusNegateFull.fixed_decoded
#check Casper.BusNegateFull.float_payload_preserved
#check Casper.BusNegateFull.bus_correct
#check Casper.BusNegateFull.bus_fields
#check Casper.BusNegateFull.complete_contract
#check Casper.BusNegateFull.resolved_contract
#check Casper.BusNegateFull.data_delivery
#check Casper.BusNegateFull.data_misc_alignment
#check Casper.BusNegateFull.no_duplication
#check Casper.BusNegateFull.trace_prefix
#check Casper.BusNegateFull.bus_correct_with_width
#check Casper.BusNegateFull.bus_correct_equal_width
#check Casper.BusNegateFull.complete_contract_with_width
#check Casper.BusNegateFull.resolved_contract_with_width
#check Casper.BusNegateFull.data_delivery_with_width

example : resolve libraryDefaults = .ok none := library_empty_witness.1

example : resolveArgs "" false [] = .ok (some
    ⟨List.replicate 3 ⟨8,8,.saturate⟩,.fixed,24,2,false⟩) := fallback_fixed

example : resolveArgs "" false [("floating_point",.cell [1,1] [text "on"])] =
    .ok (some ⟨[⟨32,0,.saturate⟩],.floating,24,2,false⟩) := scalar_cell_float

example : resolveArgs "" false [("floating_point",.cell [1,2] [text "on",text "on"])] =
    .error (.badParameter "floating_point") := cell_selector_checks.1

example (s : String) : strcmp (.cell [1,1] [text s]) s = true := by
  simp [strcmp_scalar_cell, sameValues]

example : let v := Value.array .double [1,1] [(.finite 0,.nan)]
          isequal v v = false ∧ isequaln v v = true := imaginary_nan (.finite 0)

example : isEmpty (.array .double [0,2] []) = true ∧ isEmpty (.cell [2,0] []) = true ∧
    isEmpty (.array .single [3,0,2] []) = true :=
  ⟨(empty_dimensions .double [0,2] [] []).1.mpr (by decide),
   (empty_dimensions .double [2,0] [] []).2.mpr (by decide),
   (empty_dimensions .single [3,0,2] [] []).1.mpr (by decide)⟩

example : zeroWidths (row [0,8]) = false := by
  rw [← Bool.not_eq_true]
  intro h
  have hz := (widths_all_zero .double [1,2] [realNumber 0,realNumber 8]).mp h
  exact (by decide : realNumber 8 ≠ realNumber 0) (hz _ (by simp))

example : resolveArgs "" false [("n_bits_in",vector .double true [realNumber 3,realNumber 5]),
    ("bin_pt_in",num 0),("cmplx",text "on")] = .ok (some
    ⟨[⟨3,0,.saturate⟩,⟨3,0,.saturate⟩,⟨5,0,.saturate⟩,⟨5,0,.saturate⟩],.fixed,24,2,false⟩) :=
  evaluated_column_order

example (d : Drawing) (c : Child) :
    (expandKey d (inheritedOutputNum (some c))).lookup "outputNum" = some c.outputNum :=
  (inherited_outputNum d c).2

example (env : Environment) (d : Drawing) (net : Net) (c : Child) :
    (childStep env true (expandKey d (inheritedOutputNum (some c))) net (some c)).outputNum =
      c.outputNum := expand_preserves_outputNum env d net c

example (env : Environment) (d : Drawing) (oldNet newNet : Net) :
    let old : Child := ⟨saveState env.hash false (expandKey d (num 3)),oldNet,num 3⟩
    childStep env true (expandKey d (inheritedOutputNum (some old))) newNet (some old) = old :=
  inherited_three_hit env d oldNet newNet

example : laneExec .fixed ⟨4, 3, .wrap⟩ 8 = .ok 8 := fixed_minimum_wrap

example : laneExec .fixed ⟨4, 3, .saturate⟩ 8 = .ok 7 := fixed_minimum_saturate

example : laneExec .fixed ⟨4, 3, .flagError⟩ 8 = .error .overflow := fixed_minimum_error

example (c : Circuit) (hc : c.Valid) (ty : Casper.HW.Ty) (input : Nat → Inputs)
    (t : Nat) : run c ty input t = specification c ty input t :=
  complete_contract c hc ty input t

example (c : Circuit) (hc : c.Valid) (ty : Casper.HW.Ty) (input : Nat → Inputs)
    (s x now : Nat) (hx : (input s).din = some x)
    (hn : (input (s + c.latency)).din = some now) :
    (run c ty input (s + c.latency)).data = some ⟨some s, busSpec c x⟩ :=
  data_delivery c hc ty input s x now hx hn

-- Inherited input width: Slices are taken from the MSB of the actual input
-- (bus_expand_init.m, bit1), for every inputWidth ≥ c.width.
example (w : Nat) (c : Circuit) (hc : c.Valid) (hw : c.width ≤ w) (bits : Nat) :
    busExecWithWidth w c bits = busSpec c (bits / 2 ^ (w - c.width)) :=
  bus_correct_with_width w c hc hw bits

-- Equal-width specialization only; no arbitrary-width slicing claim.
example (c : Circuit) (hc : c.Valid) (bits : Nat) :
    busExecWithWidth c.width c bits = busSpec c bits :=
  bus_correct_equal_width c hc bits

example (c : Circuit) (bits : Nat) : busExec c bits = busExecWithWidth c.width c bits :=
  busExec_eq_busExecWithWidth c bits

-- 8-bit 0x10 into one 4-bit fixed Wrap lane: upstream slices 0001 and outputs 1111.
example : busExecWithWidth 8 ⟨[⟨4, 0, .wrap⟩], .fixed, 0, 0, false⟩ 0x10 = .ok 15 :=
  wide_input_msb_witness

example (w : Nat) (c : Circuit) (hc : c.Valid) (hw : c.width ≤ w) (ty : Casper.HW.Ty)
    (input : Nat → Inputs) (t : Nat) :
    runWithWidth w c ty input t = specificationWithWidth w c ty input t :=
  complete_contract_with_width w c hc hw ty input t

end Casper.BusNegateFull.Client
