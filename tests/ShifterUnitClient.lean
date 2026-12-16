import CasperLean.Candidates

/- Public-import client: no implementation-only imports or private names. -/
open Casper.HW Casper.HW.Netlist
open Casper.Blocks.ShifterUnit

example (p : Params) (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (Casper.Blocks.shifterUnit p) ins T =
      if p.dataWidth < 0 then #[]
      else #[samplePrefix (historySpec (selectedSample p.dataWidth.toNat p.pinOffset ins)
        (raw ins 3)) (T+1)] := resolved_run p fuel T ins

example (width : ℕ) (offset : ℤ) (ins : Array (Array (Option TV))) (T t : ℕ)
    (ht : t+1 ≤ T) (h : ∀ j ≤ t, InputReady width offset ins j)
    (he : asserted (raw ins 3 t) = true) :
    (((drawing width offset).run ins T)[0]?.bind (·[t+1]?)).getD none =
      selectedSample width offset ins t := capture_delivery width offset ins T t ht h he

example (width offset : ℕ) (hw : 0 < width) :
    let ins := wordInputs width offset (fun _ => true) (fun t => t == 0)
      (fun _ => 0) (fun _ => 1) 1
    (((drawing width offset).run ins 1)[0]?.bind (·[1]?)).getD none =
      some (word width 1) := positive_width_nonzero_delivery width offset hw

example : sliceValue 1 7 (word 8 128) = some (word 1 1) := boundary_slice_one
example :
    selectValue (control false) ⟨{w:=4,arith:=.signed,bp:= -2},15⟩ (word 4 3) =
      some ⟨{w:=6,arith:=.signed},60⟩ := negative_binary_point

#check run_eq_contract
#check latest_capture
#check lastEnabled_monotone
#check selectValue_denotation
#check historySpec_poison

#check run_prefix_consistency
#check run_input_prefix
#check latest_numeric

#check latest_source
#check selectValue_bits
#check positive_width_unbounded_delivery
