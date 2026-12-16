import CasperLean.Candidates

/-
Downstream client of the pending public API. These examples use only the public
import, apply the principal arbitrary-history and arithmetic contracts, and
execute small distinguishing runner examples. This newly reconstructed client
is not a claimed recovery of the client in the unavailable original workspace.
-/
namespace ConvertOfPublicClient

open Casper.HW Casper.ConvertOfFamily

theorem arbitrary_optional_history (c : Config) (ins : Array (Array (Option TV))) (T : Nat) :
    (generated c).run ins T = Optional.specTrace c ins T :=
  Optional.generated_run_spec c ins T

theorem dense_history (c : Config) (hp : Productive c) (x : Nat → Nat) (T : Nat) :
    (generated c).run (denseInputs c x T) T = independentTrace c x T :=
  run_contract c hp _ x T (denseInputs_prefix c x T)

theorem empty_history (c : Config) (he : Empty c) (ins : Array (Array (Option TV))) (T : Nat) :
    (generated c).run ins T = #[] := generated_empty_run c he ins T

theorem delivered_input_event (c : Config) (hp : Productive c) (x : Nat → Nat)
    (T s : Nat) (hs : s + c.latency.toNat ≤ T) :
    sample ((generated c).run (denseInputs c x T) T) 0 (s + c.latency.toNat) =
        some ⟨outputTy c, word c (x s)⟩ ∧
    sample ((generated c).run (denseInputs c x T) T) 1 (s + c.latency.toNat) =
        some (flagWord (stockFlag c (x s))) :=
  progress_delivery c hp _ x T s (denseInputs_prefix c x T) hs

theorem decoded_word (c : Config) (hwo : 0 < c.wo) (raw : Nat) :
    decode c.wo.toNat (word c raw) = fitted c raw := word_decodes c hwo raw

theorem flag_characterization (c : Config) (h : Productive c) (raw : Nat)
    (hb : raw < 2^c.wi.toNat) :
    stockFlag c raw = true ↔ quantized c raw < lower c ∨ upper c < quantized c raw :=
  stockFlag_iff c h raw hb

theorem mode_coverage (q : Quantization) (o : Overflow) :
    (q,o) ∈ sourceModes ∧ normalQ q.sourceToken = q.vendor ∧ normalO o.sourceToken = o.vendor :=
  ⟨(modes_complete q o).1,(modes_complete q o).2.1,(modes_complete q o).2.2.1⟩

theorem equal_payloads_keep_event_identity (c : Config) (s t : Nat) :
    eventOrigin c t = some s ↔ t = s + c.latency.toNat := event_unique_delivery c s t

theorem unsigned_input_is_inherited :
    (generated { wi := 2, bi := 0, wo := 4, bo := 0, latency := 0 }).run
      #[#[some ⟨{ w := 2, arith := .unsigned }, 3⟩]] 0 =
      #[#[some ⟨{ w := 4, arith := .signed }, 3⟩], #[some (Optional.boolean false)]] :=
  Optional.inherited_unsigned_witness

theorem missing_current_is_not_a_stall :
    (generated { wi := 2, bi := 0, wo := 2, bo := 0, latency := 1 }).run
      #[#[some ⟨{ w := 2, arith := .signed }, 1⟩, none]] 1 =
      #[#[some ⟨{ w := 2, arith := .signed }, 0⟩, none],
        #[some (Optional.boolean false), some (Optional.boolean false)]] :=
  Optional.missing_current_witness

theorem inherited_optional_delivery (c : Config) (ins : Array (Array (Option TV)))
    (T t : Nat) (current origin : TV) (he : ¬ Empty c)
    (hL : c.latency.toNat ≤ t) (ht : t ≤ T)
    (hcurrent : Optional.inputAt ins t = some current)
    (horigin : Optional.inputAt ins (t-c.latency.toNat) = some origin) :
    (((generated c).run ins T)[0]?.bind (·[t]?)).getD none =
      some (Optional.dataValue c origin) :=
  Optional.generated_data_delivery c ins T t current origin he hL ht hcurrent horigin

section
open Casper.ConvertOfFamily.Mask

example (e : Env) (bad : e.badEmpty "width" = true) :
    guardFailed e [("width",.numeric .double [0,2] false [])] = true :=
  (numeric_guard e "width" .double [0,2] false []).mpr ⟨by decide,bad⟩

example (x y : Value) : isequal (.cell [1,1] [x]) (.cell [1,1] [y]) = isequal x y :=
  cell_isequal _ x y

example (base : String → String) :
    setMask base ["latency"] [("bogus","10")] "bogus" = base "bogus" :=
  unknown_override _ _ _ _ (by decide)

example : parseQ "unsupported" = none :=
  (unsupported_quantization _).mpr (by decide +kernel)

example (s : String) :
    isequal (.text s) (asChars s) = true ∧ isequaln (.text s) (asChars s) = true ∧
    sameValues (.text s) (asChars s) = true := chars_comparison s

example (k : String) (v : Value) (h : k ≠ "defaults") :
    getVar k (.cell [1,2] [asChars "defaults",.cell [1,4] [asChars k,v,.text k,missing]]) = v :=
  first_chars k v [.text k,missing] h

example (r : Raw) (q o : String) :
    resolved {r with q := asChars q,o := asChars o} 8 4 6 3 =
    resolved {r with q := .text q,o := .text o} 8 4 6 3 :=
  resolved_chars r q o 8 4 6 3

example (c : Config) (hp : Productive c) (e : Env) (s : Cache)
    (hm : e.mask = "convert_of") (hg : guardFailed e (key (callback (rawConfig c))) = false)
    (hd : e.deleteFails = false) (hr : e.redrawFails = false)
    (hc : (children e (generated c).nodes).any (fun x => decide (x.2.2 = .conflict)) = false) :
    (init e (expire s) (callback (rawChars c))).status =
    (init e (expire s) (callback (rawConfig c))).status :=
  (initialized_chars c hp e (expire s) hm hg (invalidate_before_delete e.hash s _).1
    (invalidate_before_delete e.hash s _).1 hd hr hc).1

#guard isequal (.cell [1,1] [num 3]) (.cell [1,1] [num 3])
#guard !isequal (.cell [1,1] [missing]) (.cell [1,1] [missing])
#guard rowText (.chars [1,3] [65,55348,56606]) = some "A𝄞"
#guard rowText (.chars [0,0] []) = some ""
#guard isequal (getVar "A𝄞" (.cell [1,2] [asChars "defaults",
  .cell [1,2] [.chars [1,3] [65,55348,56606],num 17]])) (num 17)
#guard (resolved {saved with q := asChars "tRUNCaTE",o := asChars "eRroR"} 8 4 6 3).map
  (fun c => (c.quantization,c.overflow)) = some (.truncate,.flagError)
#guard (resolved {saved with q := asChars "unsupported"} 8 4 6 3).isNone
end

end ConvertOfPublicClient

#check @Casper.ConvertOfFamily.configuration_partition
#check @Casper.ConvertOfFamily.Optional.generated_run_spec
#check @Casper.ConvertOfFamily.run_contract
#check @Casper.ConvertOfFamily.progress_delivery
#check @Casper.ConvertOfFamily.runner_event_contract
#check @Casper.ConvertOfFamily.runner_register_state
#check @Casper.ConvertOfFamily.delivered_overflow_iff
#check @Casper.ConvertOfFamily.structure_exact
#check @Casper.ConvertOfFamily.rounding_overflow_detected
#check @Casper.ConvertOfFamily.rounding_false_positive_excluded
#check @Casper.ConvertOfFamily.all_fractional

-- Execute the actual runner, not just the independent reference.
#guard (Casper.ConvertOfFamily.generated ({} : Casper.ConvertOfFamily.Config)).run #[] 2 = #[]
#guard (((Casper.ConvertOfFamily.generated
    { wi := 2, bi := 0, wo := 4, bo := 0, latency := 0 }).run
    #[#[some ⟨{ w := 2, arith := .unsigned }, 3⟩]] 0)[0]?.getD #[]).toList.map
    (Option.map Casper.HW.TV.bits) = [some 3]
#guard (((Casper.ConvertOfFamily.generated
    { wi := 2, bi := 0, wo := 2, bo := 0, latency := 1 }).run
    #[#[some ⟨{ w := 2, arith := .signed }, 1⟩, none]] 1)[0]?.getD #[]).toList.map
    (Option.map Casper.HW.TV.bits) = [some 0, none]

#check @Casper.ConvertOfFamily.Optional.generated_data_delivery
#check @Casper.ConvertOfFamily.Optional.generated_flag_delivery
#check @Casper.ConvertOfFamily.Mask.productive_redraw

#check @Casper.ConvertOfFamily.Mask.validation_before_cache
#check @Casper.ConvertOfFamily.Mask.default_parameters
#check @Casper.ConvertOfFamily.Mask.nested_classes
#guard Casper.ConvertOfFamily.stockFlag Casper.ConvertOfFamily.roundingCounterexample 7
#guard !(Casper.ConvertOfFamily.stockFlag {wi := 4,bi := 1,wo := 2,bo := 0,quantization := .nearestEven} 11)
#check @Casper.ConvertOfFamily.Mask.initialized_graph
#guard Casper.ConvertOfFamily.Mask.handles "a" [("a",8),("b",1),("a",2),("a",8),("a",4)] = [2,4,8]
