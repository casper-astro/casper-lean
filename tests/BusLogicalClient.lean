import CasperLean.Candidates

/-!
Public client for the pending `bus_logical` family.  All declarations below are
obtained through the repository's normal candidate import, so an omitted family
import or a changed principal API makes this client fail to elaborate.
-/
namespace BusLogicalPublicClient

open Casper.HW Casper.BusLogical

/-- A caller may choose any of the six operations and any output format. -/
example (operation : LogicFn) (outputFormat : Ty) (a b : TV) :
    WordContract operation outputFormat a b (evalWord operation outputFormat a b) :=
  word_correct operation outputFormat a b

/-- The independent public relation characterizes one complete typed word. -/
example (operation : LogicFn) (outputFormat : Ty) (a b : TV) :
    ∃! output, WordContract operation outputFormat a b output :=
  word_exact operation outputFormat a b

/-- The public extension rule is usable without inspecting the implementation. -/
example (input : TV) (bit : Nat) (outside : input.ty.w ≤ bit) :
    sourceBit input bit =
      (input.ty.arith == .signed && !input.ty.bool &&
        input.bits.testBit (input.ty.w - 1)) :=
  sourceBit_extended input bit outside

/-- The raw frontend has successful positive-size configurations within the offset limit for every
operation, latency, signedness and port/control switch combination. -/
example (n latency : Nat) (hn : 0 < n) (operation : LogicFn)
    (signedA signedB signedOut complex enabled misc align : Bool)
    (bound : 2 * (complexFactor complex * n) ≤ 9007199254740992) :
    ∃ c, busLogicalResolve (productiveParameters n latency operation signedA signedB
      signedOut complex enabled misc align) = .ok (.configured c) :=
  ⟨productiveConfig n latency hn operation signedA signedB signedOut complex enabled misc align,
    productiveParameters_resolve n latency hn operation signedA signedB signedOut
      complex enabled misc align bound⟩

/-- The raw witness class produces nonzero data at its declared latency for
every fitting positive size, operation, sign choice and control/port mode. -/
example (n latency : Nat) (hn : 0 < n) (operation : LogicFn)
    (signedA signedB signedOut complex enabled misc align : Bool)
    (bound : 2 * (complexFactor complex * n) ≤ 9007199254740992) :
    ∃ outputs word,
      execute (productiveParameters n latency operation signedA signedB signedOut
        complex enabled misc align) (productiveInputs n operation signedA signedB complex)
        latency = .ok outputs ∧
      (outputs[0]?.getD #[])[latency]?.getD none = some word ∧ 0 < word.bits :=
  (productiveParameters_nonzero n latency hn operation signedA signedB signedOut
    complex enabled misc align bound).2

/-- A caller gets the full data and optional misc specification at any clock
in any finite execution prefix, including missing inputs and stalled enables. -/
example (c : BusLogicalChecked) (inputs : Inputs) (T t : Nat) (ht : t ≤ T) :
    DataContract c inputs t (((run c inputs T)[0]?.getD #[])[t]?.getD none) ∧
    (c.misc = true →
      MiscContract c.latency inputs.misc t (((run c inputs T)[1]?.getD #[])[t]?.getD none)) :=
  complete_contract c inputs T t ht

/-- Presence follows from legal public data; the caller assumes no output
behavior or refinement result. Enables may stall independently. -/
example (c : BusLogicalChecked) (inputs : Inputs) (T t : Nat)
    (ht : t ≤ T) (h : LegalData c inputs t) :
    ∃ y, ((run c inputs T)[0]?.getD #[])[t]?.getD none = some y :=
  productive c inputs T t ht h

/-- The public interpreter has a nonzero complete raw execution. -/
example :
    execute (productiveParameters 1 1 .or false false false false false false false)
      nonzeroInputs 1 =
      .ok #[#[some (witnessWord 2 0), some (witnessWord 2 1)]] :=
  raw_nonzero_execution

/-- The adjacent complex enable connection is observable through the normal
raw execution API, including the final bus concatenation. -/
example :
    execute (productiveParameters 2 1 .or false false false true true false false)
      complexEnableInputs 1 =
      .ok #[#[some (witnessWord 8 0), some (witnessWord 8 240)]] :=
  raw_complex_enable_execution

/-- Changes in shape or recursive type force a miss even for a constant hash. -/
example (s : Mask.Saved) (a : Mask.Args)
    (changed : ∀ v, s.snapshot = some v →
      Mask.canonical true v ≠ Mask.canonical true (Mask.pairs a)) :
    Mask.sameState (fun _ => 0) s a = false ∧ Mask.sameExact (fun _ => 0) s a = false :=
  Mask.collision_miss _ s a changed

example (c : Char) (z : Int) :
    Mask.equalN (Mask.text (String.singleton c)) (Mask.scalar z) = true ↔
      c.toNat < 65536 ∧ (c.toNat : Int) = z :=
  (Mask.character_numeric c z).1

example :
    Mask.defaultsHit (Mask.scalar 3) (Mask.text "😀") (Mask.row [55357,56832]) = true ∧
    Mask.defaultsHit (Mask.scalar 3) (Mask.text "😀") (Mask.scalar 128512) = false :=
  ⟨Mask.exact_supplementary.1, Mask.exact_supplementary.2.1⟩

example (r i j : Int) :
    Mask.defaultsHit (Mask.complexScalar 3 i) (Mask.complexScalar r j) (Mask.scalar r) = true ↔
      i = 0 ∧ j = 0 := Mask.exact_complex r i j

example (k : String) (a b : Mask.Args) (h : Mask.pairs a = Mask.pairs b) :
    Mask.getVar k a = Mask.getVar k b := Mask.serialized_lookup k a b h

example (d a : Mask.Args) :
    Mask.getVar "type_b" (Mask.withDefaults d a) =
      (a.lookup "type_b").getD (Mask.getVar "type_b" d) :=
  Mask.resolved_lookup _ _ _ (by decide)

example (p : BusLogicalP) (nonempty : early p = false) (negative : p.latency < 0) :
    ∃ msg, busLogicalResolve p = .error msg :=
  negative_latency_rejected p nonempty negative

example (p : BusLogicalP) (index : Nat) (w bp : Int)
    (ho : decodeOperation p.operation = .ok .and) (hn : p.latency < 0) :
    decodeOperationRow p [] [] index w bp 0 =
      .error "Logical child: latency must be nonnegative" :=
  negative_latency_row p [] [] index w bp 0 .unsigned .and rfl ho hn

example :
    busLogicalResolve {initializerDefaults with latency := -1, en := false} =
        .error "Logical child: latency must be nonnegative" ∧
    busLogicalResolve {initializerDefaults with latency := -1, en := true} =
        .error "Logical child: latency must be nonnegative" :=
  minus_one_both_modes

example (p : BusLogicalP) (e : Environment) (s : DrawingState)
    (h : early p = false) (v : validDescriptors p)
    (bad : p.conflictingSizes ∨ p.countOut > p.components) :
    (redraw e s p).2 = s := by
  rw [(unwired_drawing_execution p h v bad nonzeroInputs 0 e s).2.2]

example (p : BusLogicalP) (l : BusLogicalLayouts)
    (h : vectors p = true) (hl : vectors {p with layouts := l} = true) :
    busLogicalResolve {p with layouts := l} = busLogicalResolve p :=
  resolved_orientation p l h hl

end BusLogicalPublicClient
