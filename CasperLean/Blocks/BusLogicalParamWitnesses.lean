import CasperLean.Blocks.BusLogicalParams

/-!
Productive resolved-parameter witnesses for `bus_logical`.  These lemmas execute
the actual checked resolver: the supported domain contains bounded positive-size
configurations for every operation, latency, signedness and port/control mode.
-/
namespace Casper.BusLogical

open Casper.HW Casper.Blocks

def witnessTag (signed : Bool) : Int := if signed then 1 else 0

def witnessArith (signed : Bool) : Arith := if signed then .signed else .unsigned

def witnessLane (signed : Bool) : BusExpandCheckedLane :=
  ⟨⟨2, 0, if signed then .signed else .unsigned⟩, by
    cases signed <;> simp [BusExpandMixedLane.Valid]⟩

def witnessOutput (signed : Bool) : CheckedOutput :=
  ⟨⟨2, witnessArith signed, 0, false⟩, by simp [OutputValid]⟩

def repeatedField (n : Nat) (value : Int) : {xs : List Int // xs.length = n} :=
  ⟨List.replicate n value, by simp⟩

def repeatedLanes (n : Nat) (signed : Bool) :
    {xs : List BusExpandCheckedLane // xs.length = n} :=
  ⟨List.replicate n (witnessLane signed), by simp⟩

/-- All nine vectors have the requested logical component count.  Two-bit
signed and unsigned lanes are both productive, including negative signed data.
Every switch and every natural latency remains independently variable. -/
def productiveParameters (n latency : Nat) (operation : LogicFn)
    (signedA signedB signedOut complex enabled misc align : Bool) : BusLogicalP := {
  nBitsA := List.replicate n 2, binPtA := List.replicate n 0,
  typeA := List.replicate n (witnessTag signedA),
  nBitsB := List.replicate n 2, binPtB := List.replicate n 0,
  typeB := List.replicate n (witnessTag signedB),
  nBitsOut := List.replicate n 2, binPtOut := List.replicate n 0,
  typeOut := List.replicate n (witnessTag signedOut),
  latency := latency, operation := operation.str,
  en := enabled, cmplx := complex, misc := misc, alignBP := align }

theorem replicateField_repeated (n : Nat) (hn : 0 < n) (value : Int) :
    replicateField (List.replicate n value) n = .ok (repeatedField n value) := by
  simp [replicateField, repeatedField, Nat.ne_of_gt hn, Nat.div_self hn]

theorem duplicate_repeated (n : Nat) (value : Int) :
    dup (List.replicate n value) = List.replicate (2 * n) value := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [dup, List.replicate_succ, Nat.mul_succ, Nat.add_comm,
      List.replicate_add] using congrArg (fun xs => value :: value :: xs) ih

theorem expandField_repeated (complex : Bool) (n : Nat) (value : Int) :
    expandField complex n (repeatedField n value) =
      repeatedField (complexFactor complex * n) value := by
  apply Subtype.ext
  cases complex <;> simp [expandField, repeatedField, complexFactor, duplicate_repeated]

theorem normalizeField_repeated (input complex : Bool) (n : Nat) (hn : 0 < n)
    (value : Int) :
    normalizeField input complex .row (List.replicate n value) n =
      .ok (repeatedField (complexFactor complex * n) value) := by
  cases input <;>
    simp [normalizeField, replicateField_repeated n hn value,
      expandField_repeated, bind, Except.bind]

/-- A typed normalization equality keeps the computed count in its result
type, so it can rewrite underneath the resolver's dependent bind chain. -/
theorem normalizeField_repeated_count (input complex : Bool) (n count : Nat)
    (hn : 0 < n) (hc : count = n) (value : Int) :
    normalizeField input complex .row (List.replicate n value) count =
      .ok (repeatedField (complexFactor complex * count) value) := by
  subst count
  exact normalizeField_repeated input complex n hn value

theorem decodeLane_witness (signed : Bool) :
    busExpandDecodeLane 2 0 (witnessTag signed) = .ok (witnessLane signed) := by
  cases signed <;> rfl

theorem decodeVector_repeated (n used : Nat) (signed : Bool)
    (bound : used + 2*n ≤ 9007199254740992) :
    boundedVector used (List.replicate n 2) (List.replicate n 0)
      (List.replicate n (witnessTag signed)) =
      .ok (List.replicate n (witnessLane signed)) := by
  induction n generalizing used with
  | zero => rfl
  | succ n ih =>
    have h : ¬ used + 2 > 9007199254740992 := by omega
    simp [List.replicate_succ, boundedVector, h, decodeLane_witness,
      ih (used+2) (by omega), bind, pure, Except.bind, Except.pure]

theorem decodeInput_repeated (n : Nat) (signed : Bool)
    (bound : 2*n ≤ 9007199254740992) :
    decodeInput n (repeatedField n 2) (repeatedField n 0)
      (repeatedField n (witnessTag signed)) = .ok (repeatedLanes n signed) := by
  unfold decodeInput
  split
  · rename_i e h
    have h' := h
    simp only [repeatedField, decodeVector_repeated n 0 signed (by omega)] at h'
    contradiction
  · rename_i ls h
    have h' := h
    simp only [repeatedField, decodeVector_repeated n 0 signed (by omega), Except.ok.injEq] at h'
    subst ls
    rfl

@[simp] theorem witnessLane_kept (signed : Bool) :
    (witnessLane signed).val.kind ≠ .ignored := by
  cases signed <;> decide

theorem repeated_kept (n : Nat) (signed : Bool) :
    ∀ lane ∈ List.replicate n (witnessLane signed), lane.val.kind ≠ .ignored := by
  intro lane h
  have he := (List.mem_replicate.mp h).2
  subst lane
  cases signed <;> decide

theorem decodeOperationRow_witness (p : BusLogicalP) (operation : LogicFn)
    (latency n : Nat) (hn : 0 < n) (hop : p.operation = operation.str)
    (hlatency : p.latency = latency) (signedA signedB signedOut : Bool)
    (index : Nat) :
    decodeOperationRow p (List.replicate n (witnessLane signedA))
      (List.replicate n (witnessLane signedB)) index 2 0
      (witnessTag signedOut) = .ok (witnessOutput signedOut) := by
  have hlatency_nonneg : ¬ (latency : Int) < 0 := by omega
  cases signedA <;> cases signedB <;> cases signedOut <;>
    simp [decodeOperationRow, outputSign, witnessTag, witnessArith,
      witnessOutput, decodeOutput, hop, hlatency, hlatency_nonneg,
      Nat.mod_lt index hn, witnessLane,
      BusExpandMixedLane.ty, bind, pure, Except.bind, Except.pure]

theorem decodeOperations_repeated (p : BusLogicalP) (operation : LogicFn)
    (latency n : Nat) (hn : 0 < n) (hop : p.operation = operation.str)
    (hlatency : p.latency = latency) (signedA signedB signedOut : Bool)
    (count : Nat) (index : Nat) :
    decodeOperations p (List.replicate n (witnessLane signedA))
      (List.replicate n (witnessLane signedB)) index
      (List.replicate count 2) (List.replicate count 0)
      (List.replicate count (witnessTag signedOut)) =
      .ok (List.replicate count (witnessOutput signedOut)) := by
  induction count generalizing index with
  | zero => rfl
  | succ count ih =>
    simp [List.replicate_succ, decodeOperations,
      decodeOperationRow_witness p operation latency n hn hop hlatency,
      ih, bind, pure, Except.bind, Except.pure]

theorem productiveParameters_counts (n latency : Nat) (operation : LogicFn)
    (signedA signedB signedOut complex enabled misc align : Bool) :
    let p := productiveParameters n latency operation signedA signedB signedOut
      complex enabled misc align
    p.countA = n ∧ p.countB = n ∧ p.countOut = n ∧ p.components = n := by
  simp [productiveParameters, BusLogicalP.countA, BusLogicalP.countB,
    BusLogicalP.countOut, BusLogicalP.components, arrayLength]

theorem productiveParameters_shape (n latency : Nat) (operation : LogicFn)
    (signedA signedB signedOut complex enabled misc align : Bool) :
    ¬ (productiveParameters n latency operation signedA signedB signedOut
      complex enabled misc align).conflictingSizes := by
  simp [BusLogicalP.conflictingSizes, BusLogicalP.lengths, productiveParameters,
    arrayLength, List.eraseDups_cons]

def repeatedFields (aCount bCount outCount : Nat) (signedA signedB signedOut : Bool) :
    BusLogicalFields aCount bCount outCount :=
  ⟨repeatedField aCount 2, repeatedField aCount 0, repeatedField aCount (witnessTag signedA),
   repeatedField bCount 2, repeatedField bCount 0, repeatedField bCount (witnessTag signedB),
   repeatedField outCount 2, repeatedField outCount 0, repeatedField outCount (witnessTag signedOut)⟩

theorem productiveParameters_replicate (n latency : Nat) (hn : 0 < n)
    (operation : LogicFn) (signedA signedB signedOut complex enabled misc align : Bool) :
    let p := productiveParameters n latency operation signedA signedB signedOut
      complex enabled misc align
    replicateSourceFields p =
      .ok (repeatedFields p.countA p.countB p.components signedA signedB signedOut) := by
  dsimp only
  have hc := productiveParameters_counts n latency operation signedA signedB signedOut
    complex enabled misc align
  have ha (value : Int) :
      replicateField (List.replicate n value)
        (productiveParameters n latency operation signedA signedB signedOut
          complex enabled misc align).countA =
        .ok (repeatedField (productiveParameters n latency operation signedA signedB
          signedOut complex enabled misc align).countA value) := by
    rw [hc.1]
    exact replicateField_repeated n hn value
  have hb (value : Int) :
      replicateField (List.replicate n value)
        (productiveParameters n latency operation signedA signedB signedOut
          complex enabled misc align).countB =
        .ok (repeatedField (productiveParameters n latency operation signedA signedB
          signedOut complex enabled misc align).countB value) := by
    rw [hc.2.1]
    exact replicateField_repeated n hn value
  have ho (value : Int) :
      replicateField (List.replicate n value)
        (productiveParameters n latency operation signedA signedB signedOut
          complex enabled misc align).components =
        .ok (repeatedField (productiveParameters n latency operation signedA signedB
          signedOut complex enabled misc align).components value) := by
    rw [hc.2.2.2]
    exact replicateField_repeated n hn value
  simp only [productiveParameters] at ha hb ho
  simp [replicateSourceFields, productiveParameters, ha, hb, ho,
    repeatedFields, bind, pure, Except.bind, Except.pure]

theorem productiveParameters_complex (n latency : Nat) (operation : LogicFn)
    (signedA signedB signedOut complex enabled misc align : Bool) :
    let p := productiveParameters n latency operation signedA signedB signedOut
      complex enabled misc align
    complexSourceFields p (repeatedFields p.countA p.countB p.components
      signedA signedB signedOut) =
      .ok (repeatedFields (complexFactor p.cmplx * p.countA)
        (complexFactor p.cmplx * p.countB) (complexFactor p.cmplx * p.components)
        signedA signedB signedOut) := by
  simp [complexSourceFields, productiveParameters, repeatedFields, expandField_repeated,
    bind, pure, Except.bind, Except.pure]

theorem productiveParameters_normalize (n latency : Nat) (hn : 0 < n)
    (operation : LogicFn) (signedA signedB signedOut complex enabled misc align : Bool) :
    let p := productiveParameters n latency operation signedA signedB signedOut
      complex enabled misc align
    normalizeSourceFields p =
      .ok (repeatedFields (complexFactor p.cmplx * p.countA)
        (complexFactor p.cmplx * p.countB) (complexFactor p.cmplx * p.components)
        signedA signedB signedOut) := by
  exact normalizeSourceFields_eq _ _ _
    (productiveParameters_replicate n latency hn operation signedA signedB signedOut
      complex enabled misc align)
    (productiveParameters_complex n latency operation signedA signedB signedOut
      complex enabled misc align)

/-- The explicit checked configuration produced by `productiveParameters`. -/
def productiveConfig (n latency : Nat) (hn : 0 < n) (operation : LogicFn)
    (signedA signedB signedOut complex enabled misc align : Bool) : BusLogicalChecked := {
  a := List.replicate (complexFactor complex * n) (witnessLane signedA)
  b := List.replicate (complexFactor complex * n) (witnessLane signedB)
  output := List.replicate (complexFactor complex * n) (witnessOutput signedOut).val
  componentCount := n, latency := latency, operation := operation,
  cmplx := complex, enabled := enabled, misc := misc, alignBP := align,
  aNonempty := by simpa using Nat.mul_pos (complexFactor_positive complex) hn
  bNonempty := by simpa using Nat.mul_pos (complexFactor_positive complex) hn
  outputNonempty := by simpa using Nat.mul_pos (complexFactor_positive complex) hn
  aKept := repeated_kept _ signedA
  bKept := repeated_kept _ signedB
  outputValid := by
    intro ty h
    have he := (List.mem_replicate.mp h).2
    subst ty
    exact (witnessOutput signedOut).property
  componentPositive := hn
  outputCount := by simp }

theorem productive_valid (n latency : Nat) (hn : 0 < n)
    (operation : LogicFn) (sa sb so cx en misc align : Bool) :
    validate (productiveParameters n latency operation sa sb so cx en misc align) = .ok () := by
  have h : validDescriptors (productiveParameters n latency operation sa sb so cx en misc align) := by
    have allowed (s : Bool) : witnessTag s = 0 ∨ witnessTag s = 1 := by cases s <;> decide
    simp [validDescriptors,vectors,vectorShape,dimensions,productiveParameters,Nat.ne_of_gt hn]
    grind
  rw [sizes_checked _ h, ite_eq_right (productiveParameters_shape n latency operation sa sb so cx en misc align)]
  have hc := productiveParameters_counts n latency operation sa sb so cx en misc align
  simp [hc.2.2.1,hc.2.2.2]

/-- Two bits per physical input lane must fit in the expander's exact offset range. -/
theorem productiveParameters_resolve (n latency : Nat) (hn : 0 < n)
    (operation : LogicFn) (signedA signedB signedOut complex enabled misc align : Bool)
    (bound : 2 * (complexFactor complex * n) ≤ 9007199254740992) :
    busLogicalResolve (productiveParameters n latency operation signedA signedB
      signedOut complex enabled misc align) =
      .ok (.configured (productiveConfig n latency hn operation signedA signedB
        signedOut complex enabled misc align)) := by
  have hp := productive_valid n latency hn operation signedA signedB signedOut
    complex enabled misc align
  have hc := productiveParameters_counts n latency operation signedA signedB signedOut
    complex enabled misc align
  have hphysical : 0 < complexFactor complex * n :=
    Nat.mul_pos (complexFactor_positive complex) hn
  have hnorm := productiveParameters_normalize n latency hn operation signedA signedB
    signedOut complex enabled misc align
  have hd := decodeOperations_repeated
    (productiveParameters n latency operation signedA signedB signedOut
      complex enabled misc align) operation latency (complexFactor complex * n)
    hphysical rfl rfl signedA signedB signedOut (complexFactor complex * n) 0
  have hn' : ¬ n > 9007199254740992 := by
    have h := Nat.le_mul_of_pos_left n (complexFactor_positive complex)
    omega
  let p := productiveParameters n latency operation signedA signedB signedOut complex enabled misc align
  have da := decodeInput_repeated (complexFactor complex * p.countA) signedA
    (by rw [show p.countA = n from hc.1]; exact bound)
  have db := decodeInput_repeated (complexFactor complex * p.countB) signedB
    (by rw [show p.countB = n from hc.2.1]; exact bound)
  simp only [p,productiveParameters] at da db
  simp only [busLogicalResolve, hp, hc.2.2.2, hnorm]
  simp only [productiveParameters]
  simp only [productiveParameters] at hc hd
  simp [Nat.ne_of_gt hn, repeatedFields, hn', da, db,
    bind, pure, Except.bind, Except.pure]
  simp only [repeatedLanes, repeatedField]
  split
  · rename_i e h
    have h' := h
    simp only [hc.1, hc.2.1, hc.2.2.2, hd] at h'
    contradiction
  · rename_i outs h
    have h' := h
    simp only [hc.1, hc.2.1, hc.2.2.2, hd, Except.ok.injEq] at h'
    subst outs
    erw [dite_eq_left (repeated_kept _ signedA), dite_eq_left (repeated_kept _ signedB)]
    simp [hc.1, hc.2.1, productiveConfig]

end Casper.BusLogical
