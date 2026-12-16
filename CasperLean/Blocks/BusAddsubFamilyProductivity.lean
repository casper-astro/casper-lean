import CasperLean.Blocks.BusAddsubFamilyComposition

/-!
Present-output progress for arbitrary lane counts. The extra condition below is
entirely a configuration condition: fixed lanes use wrap or saturation, while
floating lanes always return a word. Flag-as-error lanes retain their separate
exact partial-result contract; no desired-output assertion is assumed here.
-/
namespace Casper.BusAddsubFamily

/-- Every lane uses a total arithmetic policy. This inspects only the configured
primitive and overflow selector, never an input value or a machine output. -/
def NoFlagArithmetic (c : Circuit) : Prop :=
  ∀ lane ∈ c.lanes,
    match lane.arithmetic with
    | .fixed f => f.overflow ≠ .flag
    | .floating _ _ => True

/-- Wrap, saturation, and floating arithmetic produce a word for every pair of
input words, including overflow and all floating exceptional encodings. -/
theorem arithmeticEval_no_flag_present (cfg : ArithmeticConfig) (a b : Nat)
    (hconfig : match cfg with
      | .fixed f => f.overflow ≠ .flag
      | .floating _ _ => True) :
    ∃ word, arithmeticEval cfg a b = some word := by
  cases cfg with
  | fixed lane =>
      change lane.overflow ≠ .flag at hconfig
      cases hov : lane.overflow with
      | wrap =>
          simpa only [arithmeticEval, fixedEval, hov] using
            (wrap_produces lane.out
              (quantize lane.quantization (scaledNumerator lane a b) (scaleDenominator lane)))
      | saturate =>
          simpa only [arithmeticEval, fixedEval, hov] using
            (saturate_produces lane.out
              (quantize lane.quantization (scaledNumerator lane a b) (scaleDenominator lane)))
      | flag => simp [hov] at hconfig
  | floating format subtract => exact float_produces format subtract a b

/-- Collection preserves presence across an arbitrary finite lane list. The
induction constructs the complete sequence; no lane-count bound is imposed. -/
theorem collect_present (xs : List α) (f : α → Option Nat) :
    (∀ x ∈ xs, ∃ word, f x = some word) →
      ∃ words, Packing.collect (xs.map f) = some words := by
  induction xs with
  | nil =>
      intro _
      exact ⟨[], rfl⟩
  | cons x xs ih =>
      intro hall
      obtain ⟨word, hword⟩ := hall x (by simp)
      obtain ⟨words, hwords⟩ := ih (fun y hy => hall y (List.mem_cons_of_mem x hy))
      refine ⟨word :: words, ?_⟩
      simp only [List.map_cons, hword, Packing.collect, hwords, Option.map_some]

/-- Present operands produce a present packed bus for every circuit satisfying
the configuration-only total-arithmetic condition, with any number of lanes. -/
theorem evalBus_present (c : Circuit) (hconfig : NoFlagArithmetic c) (a b : Nat) :
    ∃ word, evalBus c (some a, some b) = some word := by
  have hlanes : ∀ lane ∈ c.lanes, ∃ word, evalLane c lane a b = some word := by
    intro lane hlane
    exact arithmeticEval_no_flag_present lane.arithmetic
      (fieldWord c.aWidths a lane.aSource) (fieldWord c.bWidths b lane.bSource)
      (hconfig lane hlane)
  obtain ⟨words, hwords⟩ := collect_present c.lanes (fun lane => evalLane c lane a b) hlanes
  refine ⟨Packing.pack c.outWidths words, ?_⟩
  simp [evalBus, hwords]

/-- A present source sample eventually produces a present numeric bus with its
exact source identity and independent numerical contract. The premises mention
only configuration, the admitted input sample, and input-side service; arbitrary
gaps and repeated payloads remain allowed. -/
theorem runCircuit_present_progress (c : Circuit) (i : Inputs) (s a b : Nat)
    (hn : c.lanes ≠ []) (hconfig : NoFlagArithmetic c)
    (ha : i.a s = some a) (hb : i.b s = some b)
    (hservice : (circuitEnable c i) s = true) :
    ∃ t word, dataOrigin c i t = some s ∧
      (runCircuit c i t).data = some word ∧
      BusNumericalContract c (some a, some b) (some word) := by
  obtain ⟨word, hword⟩ := evalBus_present c hconfig a b
  have hinput : circuitInput i s = (some a, some b) := by
    simp only [circuitInput, ha, hb]
  obtain ⟨t, horigin, hdata⟩ := runCircuit_eventual_delivery c i s hn hservice
  refine ⟨t, word, horigin, ?_, ?_⟩
  · simpa only [hinput, hword] using hdata
  · simpa only [hword] using evalBus_contract c (some a, some b)

end Casper.BusAddsubFamily
