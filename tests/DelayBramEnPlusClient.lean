import CasperLean.Candidates
open Casper.HW Casper.Blocks
open Casper.Blocks.DelayBramEnPlusComplete

#check (run_contract : ∀ (D L : Nat), 0 < D → ∀ (ins : Inputs) (T : Nat),
  (delayBramEnPlusDrawing D L).run ins T = outputSpec D L ins T)
#check (configuration_coverage : ∀ (p : Config),
  (p.delayLen ≤ 0 ∧ checked p = .error "delay_bram_en_plus: nonpositive resolved delay") ∨
  (0 < p.delayLen ∧ p.bramLatency < 0 ∧
    checked p = .error "delay_bram_en_plus: negative resolved latency") ∨
  (0 < p.delayLen ∧ 0 ≤ p.bramLatency ∧
    checked p = .ok (delayBramEnPlusDrawing p.delayLen.toNat p.bramLatency.toNat)))
#check (total_contract : ∀ (D L : Nat), 0 < D → ∀ (ins : Inputs) (T t : Nat)
  (ty : Ty) (x : Nat → Nat) (en : Nat → Bool), TotalInputs ins T ty x en → t ≤ T →
  sample ((delayBramEnPlusDrawing D L).run ins T) 0 t = some ⟨ty, dataSpec D L x en t⟩ ∧
  sample ((delayBramEnPlusDrawing D L).run ins T) 1 t =
    some ⟨{w := 1, bool := true}, if validSpec L en t then 1 else 0⟩)
#check (decoded_delivery)
#check (deliveryOrigin_iff)
#check (delivery_no_duplication)
#check (delivery_order)
#check (delivery_fair_progress)
#check (productive 3 5 (by omega) {w:=8} (fun n => n+1) 0)
#check (one_word_zero_latency)
#check (nonpower_large_latency)
#check (counter_value : ∀ (D : Nat), 0 < D → ∀ (ins : Inputs) (T s : Nat), s ≤ T →
  (bpeAt (bpeCount D ins T) T 0).getD s none =
    some ⟨{w := delayBramBitwidth D}, address D ins s⟩ ∧
  address D ins s < D ∧
  D - 1 < 2 ^ delayBramBitwidth D ∧
  2 ≤ delayBramBitwidth D)
#check (drawing_blocks_exact)
#check (drawing_wires_exact)
#check (drawing_names_exact)
#check (counter_parameters_exact)
#check (ram_parameters_exact)
#check (valid_delay_parameters_exact)
#check (bitwidth_minimal)
#check (bitwidth_power_of_two)
#check (bitwidth_above_power_of_two)
#check (bitwidth_casper346_boundary)
#check (bitwidth_casper415_boundary)
