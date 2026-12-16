import CasperLean.Core.Ports
import CasperLean.Blocks.BarrelSwitcherProofs

/-!
# `casper_library_reorder/barrel_switcher`: complete family contract

* configuration: the exhaustive redraw partition (`configuration_partition`),
  resolution, unbounded decimal mux-name injectivity, ports;
* values/state: every register and public output refines the independent
  specification over unbounded histories and explicit initial state;
* numerical: bit-level selector semantics and exact lane rotation;
* identity/order: each output frame is a bijective rotation of exactly one input
  frame, delivered in clock order;
* timing: exact `n`-clock latency of data, `sync_out` and `dvalid`, and the exact
  startup contents;
* controls: `en` gates nothing (no stall), `async` changes only the `dvalid`
  port, `sync` is a pure delay;
* progress and non-vacuity: every input frame is delivered, and kernel-evaluated
  witnesses for `n = 1, 2, 3`, both modes, stalls and startup.
-/

namespace Casper.Blocks.BarrelSwitcher

/-! ## Configuration -/

theorem outcome_cacheHit (maskMatches : Bool) (r : RawCall) :
    initializerOutcome true maskMatches r = Outcome.cacheHit := rfl

theorem outcome_maskTypeMismatch (r : RawCall) :
    initializerOutcome false false r = Outcome.maskTypeMismatch := rfl

theorem outcome_negative (r : RawCall) (h : resolvedN r < 0) :
    initializerOutcome false true r = Outcome.invalidInput := by
  unfold initializerOutcome
  rw [ite_eq_right Bool.false_ne_true, ite_eq_left (rfl : true = true), ite_eq_left h]

theorem outcome_storage (r : RawCall) (h : resolvedN r = 0) :
    initializerOutcome false true r = Outcome.storageEmpty := by
  have a : ¬ resolvedN r < 0 := by omega
  unfold initializerOutcome
  rw [ite_eq_right Bool.false_ne_true, ite_eq_left (rfl : true = true), ite_eq_right a, ite_eq_left h]

theorem outcome_drawn (r : RawCall) (h1 : 0 < resolvedN r) :
    initializerOutcome false true r = Outcome.drawn := by
  simp [initializerOutcome, show ¬ resolvedN r < 0 by omega, show resolvedN r ≠ 0 by omega]

/-- Exhaustive partition of every resolved initializer call. -/
theorem configuration_partition (cacheHit maskMatches : Bool) (r : RawCall) :
    (cacheHit = true ∧ initializerOutcome cacheHit maskMatches r = Outcome.cacheHit) ∨
    (cacheHit = false ∧ maskMatches = false ∧
      initializerOutcome cacheHit maskMatches r = Outcome.maskTypeMismatch) ∨
    (cacheHit = false ∧ maskMatches = true ∧ resolvedN r < 0 ∧
      initializerOutcome cacheHit maskMatches r = Outcome.invalidInput) ∨
    (cacheHit = false ∧ maskMatches = true ∧ resolvedN r = 0 ∧
      initializerOutcome cacheHit maskMatches r = Outcome.storageEmpty) ∨
    (cacheHit = false ∧ maskMatches = true ∧ 1 ≤ resolvedN r ∧
      initializerOutcome cacheHit maskMatches r = Outcome.drawn) := by
  cases cacheHit with
  | true => exact Or.inl ⟨rfl, outcome_cacheHit maskMatches r⟩
  | false =>
    cases maskMatches with
    | false => exact Or.inr (Or.inl ⟨rfl, rfl, outcome_maskTypeMismatch r⟩)
    | true =>
      by_cases h1 : resolvedN r < 0
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h1, outcome_negative r h1⟩))
      · by_cases h2 : resolvedN r = 0
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h2, outcome_storage r h2⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            ⟨rfl, rfl, by omega, outcome_drawn r (by omega)⟩)))

/-- Mask defaults (`0`, `off`) select the empty storage drawing; the initializer
    fallbacks (`1`, `off`) select a two-lane synchronous drawing. -/
theorem defaults_partition :
    initializerOutcome false true { nInputs := some 0, asyncOn := some false } =
      Outcome.storageEmpty ∧
    initializerOutcome false true { nInputs := none, asyncOn := none } = Outcome.drawn ∧
    resolve { nInputs := none, asyncOn := none } 1 =
      some { n := 1, async := false, selWidth := 1 } ∧
    resolve { nInputs := some 0, asyncOn := some false } 1 = none := by
  decide

theorem resolve_positive (r : RawCall) (w : Nat) (h : 0 < resolvedN r) :
    resolve r w = some { n := (resolvedN r).toNat, async := resolvedAsync r, selWidth := w } := by
  unfold resolve
  rw [ite_eq_left h]

theorem resolve_nonpositive (r : RawCall) (w : Nat) (h : ¬ 0 < resolvedN r) :
    resolve r w = none := by
  unfold resolve
  rw [ite_eq_right h]

/-- A drawn call resolves to a legal configuration whenever `sel` has at least
    `n_inputs` bits; `n` is exactly the resolved integer. -/
theorem resolve_legal (r : RawCall) (w : Nat) (h : 0 < resolvedN r)
    (hw : (resolvedN r).toNat ≤ w) :
    ∃ c, resolve r w = some c ∧ Legal c ∧ (c.n : Int) = resolvedN r ∧ c.async = resolvedAsync r := by
  refine ⟨{ n := (resolvedN r).toNat, async := resolvedAsync r, selWidth := w },
    resolve_positive r w h, ⟨?_, hw⟩, ?_, rfl⟩
  · show 1 ≤ (resolvedN r).toNat
    omega
  · show ((resolvedN r).toNat : Int) = resolvedN r
    omega

/-- Fresh-draw port inventory size: `sel`, `sync_in`, `2^n` data inputs, `en`. -/
theorem inputPorts_length (n : Nat) (a : Bool) :
    (inputPorts n a).length = 2 ^ n + 2 + (if a then 1 else 0) := by
  cases a <;> simp [inputPorts] <;> omega

theorem outputPorts_length (n : Nat) (a : Bool) :
    (outputPorts n a).length = 2 ^ n + 1 + (if a then 1 else 0) := by
  cases a <;> simp [outputPorts] <;> omega

/-- Concrete inventories: ports, child counts and literal line counts. -/
theorem source_inventory_witness :
    inputPorts 1 true = [(PortName.sel, 1), (PortName.syncIn, 2), (PortName.dataIn 0, 3),
      (PortName.dataIn 1, 4), (PortName.en, 5)] ∧
    outputPorts 1 true = [(PortName.syncOut, 1), (PortName.dataOut 0, 2),
      (PortName.dataOut 1, 3), (PortName.dvalid, 4)] ∧
    inputPorts 2 false = [(PortName.sel, 1), (PortName.syncIn, 2), (PortName.dataIn 0, 3),
      (PortName.dataIn 1, 4), (PortName.dataIn 2, 5), (PortName.dataIn 3, 6)] ∧
    muxCount 3 = 24 ∧ selectorDelayCount 3 = 2 ∧ sliceCount 3 = 3 ∧
    lineCount 1 false = 11 ∧ lineCount 1 true = 13 ∧ lineCount 2 false = 33 ∧
    lineCount 2 true = 35 ∧ lineCount 3 true = 89 ∧ lineCount 4 false = 217 ∧
    swRow 2 1 1 = 3 ∧ swRow 2 1 3 = 1 ∧ swRow 2 2 1 = 4 ∧ swRow 2 2 2 = 1 ∧
    muxIndex 1 11 = "Mux1_11" ∧ muxIndex 2 1 = "Mux2_1" ∧
    sliceCount 11 = 22 ∧ groupOf 1024 = 1 ∧ groupOf 1025 = 2 := by
  decide

/-- The literal `d1` wiring is the model's `d1Lane`: the line from row `i`
    reaches port `/3` of row `swRow n j i` at stage `j`, and that port reads
    0-based lane `i - 1` in the model. -/
theorem swRow_wiring {n j i : Nat} (_hj1 : 1 ≤ j) (hjn : j ≤ n) (hi1 : 1 ≤ i)
    (hiN : i ≤ 2 ^ n) :
    1 ≤ swRow n j i ∧ swRow n j i ≤ 2 ^ n ∧ d1Lane n j (swRow n j i - 1) = i - 1 := by
  have hs : 2 ^ n / 2 ^ j = 2 ^ (n - j) := stride_pow hjn
  have hd1 : 1 ≤ 2 ^ (n - j) := Nat.one_le_two_pow
  have hdN : 2 ^ (n - j) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le n j)
  unfold swRow d1Lane stride
  rw [hs]
  by_cases h : 2 ^ (n - j) < i
  · rw [ite_eq_left h]
    have e : i - 2 ^ (n - j) - 1 + 2 ^ (n - j) = i - 1 := by omega
    have hl : i - 1 < 2 ^ n := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [e, Nat.mod_eq_of_lt hl]
  · rw [ite_eq_right h]
    have e : i + 2 ^ n - 2 ^ (n - j) - 1 + 2 ^ (n - j) = i - 1 + 2 ^ n := by omega
    have hl : i - 1 < 2 ^ n := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hl]

/-- Every mux is instantiated and driven by the one Slice for its group.
The data route from each lane is connected to the model's inverse lane map. -/
theorem connected_stage (n i j : Nat) (a : Bool) (hi : 1 ≤ i) (hl : i ≤ 2 ^ n)
    (hj : 1 ≤ j) (hn : j ≤ n) :
    let g := groupOf i
    let src := if j = 1 then "In" ++ Nat.repr i else muxIndex i (j-1)
    muxNode i j ∈ generatedNodes n a ∧ sliceNode j g ∈ generatedNodes n a ∧
    (⟨selectSrc j,1,sliceName j g,1⟩ : Wire) ∈ generatedWires n a ∧
    (⟨sliceName j g,1,muxIndex i j,1⟩ : Wire) ∈ generatedWires n a ∧
    (⟨src,1,muxIndex i j,2⟩ : Wire) ∈ generatedWires n a ∧
    (⟨src,1,muxIndex (swRow n j i) j,3⟩ : Wire) ∈ generatedWires n a ∧
    (⟨muxIndex i n,1,"Out" ++ Nat.repr i,1⟩ : Wire) ∈ generatedWires n a ∧
    d1Lane n j (swRow n j i - 1) = i - 1 := by
  let g := groupOf i
  obtain ⟨hg,hc,hu,_⟩ := group_partition hi hl
  have bounds := (hu g hg).mpr rfl
  have nz : n ≠ 0 := by omega
  have lane (w : Wire) (h : w ∈ laneWires n i) : w ∈ generatedWires n a := by
    rw [wire_inventory, ite_eq_right nz]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (loop_member hi hl h)))
  have next (k : Nat) (hk : 1 ≤ k) (hk' : k ≤ n-1) (w : Wire)
      (h : w ∈ stageWires n i k) : w ∈ generatedWires n a := by
    rw [wire_inventory, ite_eq_right nz]
    exact List.mem_append_left _ (List.mem_append_right _ (loop_member hi hl
      (loop_member hk hk' h)))
  have select (w : Wire) (h : w ∈ groupWires n j g) : w ∈ generatedWires n a := by
    rw [wire_inventory, ite_eq_right nz]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (loop_member hj hn (loop_member hg hc h)))))
  refine ⟨?_, ?_, select _ (by simp [groupWires,g]), select _ ?_, ?_, ?_,
    lane _ (by simp [laneWires]), (swRow_wiring hj hn hi hl).2.2⟩
  · rw [node_inventory, ite_eq_right nz]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (loop_member hi hl (List.mem_append_right _
        (loop_member hj hn (by simp)))))))
  · rw [node_inventory, ite_eq_right nz]
    exact List.mem_append_left _ (List.mem_append_right _ (loop_member hj hn
      (loop_member hg hc (by simp))))
  · apply List.mem_append_right
    apply loop_member (i := i - firstLane g + 1) (by omega) (by omega)
    rw [show firstLane g + (i - firstLane g + 1) - 1 = i by omega]
    exact List.mem_singleton_self _
  · by_cases h : j = 1
    · subst j
      exact lane _ (by simp [laneWires])
    · rw [ite_eq_right h]
      apply next (j-1) (by omega) (by omega)
      simp [stageWires, Nat.sub_add_cancel hj]
  · by_cases h : j = 1
    · subst j
      exact lane _ (by simp [laneWires])
    · rw [ite_eq_right h]
      apply next (j-1) (by omega) (by omega)
      simp [stageWires, Nat.sub_add_cancel hj]

theorem typed_examples :
    isequal (textValue "😀") (.numeric .uint16 [1,2]
      [⟨.finite 55357,none⟩, ⟨.finite 56832,none⟩]) = true ∧
    isequal (scalar .double .nan) (scalar .double .nan) = false ∧
    isequaln (scalar .double .nan) (scalar .single .nan) = true ∧
    sameValues (cellRow [cellRow [number 1]]) (cellRow [cellRow [scalar .single (.finite 1)]]) = false ∧
    sameValues (number 1) (.numeric .double [1,1] [⟨.finite 1,some (.finite 0)⟩]) = true ∧
    isequaln (.numeric .int32 [0,2] []) (.chars [2,0] []) = false ∧
    sameValues (.cell [0,0] []) (.cell [0,2] []) = false ∧
    validatedN (.numeric .double [1,1] [⟨.finite 1,some (.finite 0)⟩]) = none ∧
    validatedN (scalar .double (.finite (1/2))) = none ∧
    validatedN (scalar .double .posInf) = none ∧
    validatedN (scalar .int32 (.finite (-1))) = none ∧
    validatedN (scalar .logical (.finite 1)) = some 1 ∧
    validatedN (scalar .uint64 (.finite 9007199254740993)) = some 9007199254740992 := by
  decide +kernel

theorem callback_examples :
    let hash : HashCell := fun _ => 0
    let args := [textValue "n_inputs", number 11, textValue "async", textValue "on"]
    let cached := saved hash false (cellRow (serialized args)) (serialized args)
    initializeMask hash {} .blank "barrel_switcher" [] = .redraw 1 false ∧
    initializeMask hash {} .blank "barrel_switcher" args = .redraw 11 true ∧
    initializeMask hash cached .blank "other" args = .stop .cacheHit ∧
    initializeMask hash cached .blank "barrel_switcher"
      [textValue "n_inputs", scalar .uint8 (.finite 11), textValue "async", textValue "on"] =
        .redraw 11 true ∧
    initializeMask hash {} .blank "barrel_switcher" [textValue "n_inputs", number 0] = .redraw 0 false ∧
    initializeMask hash {} .nonempty "other" [textValue "n_inputs", .numeric .single [2,0] []] =
      .stop .emptyError ∧
    initializeMask hash {} .blank "barrel_switcher" [textValue "n_inputs", textValue "9"] =
      .stop .invalidInput ∧
    sameValues (getVar "x" [textValue "defaults", cellRow [textValue "defaults",
      cellRow [textValue "z", textValue "x", textValue "x", number 4, textValue "x", number 5]]])
      (number 4) = true := by
  decide +kernel

/-! ## Values and state -/

theorem specData_congr {α : Type} (c : Config) (init : State α) (inputs inputs' : Nat → Input α)
    (h : ∀ k, (inputs k).sel = (inputs' k).sel ∧ (inputs k).data = (inputs' k).data)
    (t l : Nat) : specData c init inputs t l = specData c init inputs' t l := by
  unfold specData
  by_cases ht : c.n ≤ t
  · rw [ite_eq_left ht, ite_eq_left ht, (h (t - c.n)).1, (h (t - c.n)).2]
  · rw [ite_eq_right ht, ite_eq_right ht]

def ValuesStateClause : Prop :=
  ∀ (α : Type) (c : Config) (init : State α) (inputs : Nat → Input α) (t : Nat), Legal c →
    ((outputAt c init inputs t).syncOut = (spec c init inputs t).syncOut ∧
     (outputAt c init inputs t).dvalid = (spec c init inputs t).dvalid ∧
     ∀ l, l < 2 ^ c.n → (outputAt c init inputs t).data l = (spec c init inputs t).data l) ∧
    (∀ j l, 1 ≤ j → l < 2 ^ c.n →
      (run c init inputs t).mux j l = stageValue c init inputs j t l) ∧
    (∀ m, 1 ≤ m → (run c init inputs t).selDelay m =
      if m ≤ t then (inputs (t - m)).sel else init.selDelay (m - t)) ∧
    (∀ m, 1 ≤ m → (run c init inputs t).syncDelay m =
      if m ≤ t then (inputs (t - m)).sync else init.syncDelay (m - t))

theorem values_state_contract : ValuesStateClause :=
  fun _ c init inputs t hc =>
    ⟨outputAt_refines_spec c hc init inputs t,
     fun j l hj hl => mux_history c init inputs t j l hj hl,
     fun m hm => selDelay_history c init inputs t m hm,
     fun m hm => syncDelay_history c init inputs t m hm⟩

/-! ## Numerical and bit-level selector semantics -/

theorem selectorField_lt (c : Config) (hc : Legal c) (x : Nat) : selectorField c x < 2 ^ c.n :=
  topField_lt hc.2 x

theorem selectorField_exact (c : Config) (h : c.selWidth = c.n) (x : Nat) :
    selectorField c x = x % 2 ^ c.n := by
  unfold selectorField
  rw [h, topField_self]

theorem slice_bit_semantics (c : Config) (hc : Legal c) (x m : Nat) (h1 : 1 ≤ m)
    (hm : m ≤ c.n) :
    sliceBit c.selWidth m x = (selectorField c x).testBit (c.n - m) ∧
      stride c.n m = 2 ^ (c.n - m) :=
  ⟨testBit_eq_topField hc.2 h1 hm, stride_pow hm⟩

theorem offsets_total (c : Config) (hc : Legal c) (x : Nat) :
    offsetsUpTo c x 0 c.n = selectorField c x := by
  rw [offsets_full c x hc.2, Nat.mod_eq_of_lt (selectorField_lt c hc x)]

/-- Exactly `n` clocks after input clock `k`, output lane `l` is input lane
    `(l + s) mod 2^n` of clock `k`, `s` the selector field of `sel(k)`. -/
theorem latency_data {α : Type} (c : Config) (hc : Legal c) (init : State α)
    (inputs : Nat → Input α) (k l : Nat) (hl : l < 2 ^ c.n) :
    (outputAt c init inputs (k + c.n)).data l =
      (inputs k).data (rotateIndex (2 ^ c.n) (selectorField c (inputs k).sel) l) := by
  rw [outputAt_data c hc init inputs (k + c.n) l hl]
  unfold specData
  rw [ite_eq_left (Nat.le_add_left c.n k), Nat.add_sub_cancel]

def NumericalClause : Prop :=
  (∀ c : Config, Legal c → ∀ x, selectorField c x < 2 ^ c.n) ∧
  (∀ c : Config, c.selWidth = c.n → ∀ x, selectorField c x = x % 2 ^ c.n) ∧
  (∀ c : Config, Legal c → ∀ x m, 1 ≤ m → m ≤ c.n →
    sliceBit c.selWidth m x = (selectorField c x).testBit (c.n - m) ∧
      stride c.n m = 2 ^ (c.n - m)) ∧
  (∀ c : Config, Legal c → ∀ x m, 1 ≤ m → m ≤ c.n →
    selOffset (sliceBit c.selWidth m x) (stride c.n m) = bitOffset (c.n - m) (selectorField c x)) ∧
  (∀ c : Config, Legal c → ∀ x, offsetsUpTo c x 0 c.n = selectorField c x) ∧
  (∀ (α : Type) (c : Config) (init : State α) (inputs : Nat → Input α) (k l : Nat), Legal c →
    l < 2 ^ c.n →
    (outputAt c init inputs (k + c.n)).data l =
      (inputs k).data (rotateIndex (2 ^ c.n) (selectorField c (inputs k).sel) l))

theorem numerical_contract : NumericalClause :=
  ⟨fun c hc x => selectorField_lt c hc x,
   fun c h x => selectorField_exact c h x,
   fun c hc x m h1 hm => slice_bit_semantics c hc x m h1 hm,
   fun c hc x m h1 hm => selOffset_stage c x m hc.2 h1 hm,
   fun c hc x => offsets_total c hc x,
   fun _ c init inputs k l hc hl => latency_data c hc init inputs k l hl⟩

/-! ## Identity and order -/

/-- Every input lane of clock `k` is delivered at clock `k + n` on the output
    lane `unrotateIndex`, and no other output lane reads it. -/
theorem lane_delivered_once {α : Type} (c : Config) (hc : Legal c) (init : State α)
    (inputs : Nat → Input α) (k i : Nat) (hi : i < 2 ^ c.n) :
    (outputAt c init inputs (k + c.n)).data
        (unrotateIndex (2 ^ c.n) (selectorField c (inputs k).sel) i) = (inputs k).data i ∧
    (∀ l, l < 2 ^ c.n →
      (rotateIndex (2 ^ c.n) (selectorField c (inputs k).sel) l = i ↔
        l = unrotateIndex (2 ^ c.n) (selectorField c (inputs k).sel) i)) := by
  have hN : 0 < 2 ^ c.n := Nat.two_pow_pos c.n
  have hu := unrotateIndex_lt hN (selectorField c (inputs k).sel) i
  refine ⟨?_, ?_⟩
  · rw [latency_data c hc init inputs k _ hu, rotate_unrotate hi]
  · intro l hl
    constructor
    · intro h
      rw [← h, unrotate_rotate hl]
    · intro h
      rw [h, rotate_unrotate hi]

def IdentityOrderClause : Prop :=
  (∀ N s l, l < N → rotateIndex N s l < N ∧ unrotateIndex N s (rotateIndex N s l) = l) ∧
  (∀ N s i, i < N → unrotateIndex N s i < N ∧ rotateIndex N s (unrotateIndex N s i) = i) ∧
  (∀ N s a b, a < N → b < N → rotateIndex N s a = rotateIndex N s b → a = b) ∧
  (∀ (α : Type) (c : Config) (init : State α) (inputs : Nat → Input α) (k i : Nat), Legal c →
    i < 2 ^ c.n →
    (outputAt c init inputs (k + c.n)).data
        (unrotateIndex (2 ^ c.n) (selectorField c (inputs k).sel) i) = (inputs k).data i ∧
    (∀ l, l < 2 ^ c.n →
      (rotateIndex (2 ^ c.n) (selectorField c (inputs k).sel) l = i ↔
        l = unrotateIndex (2 ^ c.n) (selectorField c (inputs k).sel) i))) ∧
  (∀ c : Config, ∀ k k', k + c.n = k' + c.n → k = k') ∧
  (∀ c : Config, ∀ t, c.n ≤ t → (t - c.n) + c.n = t)

theorem identity_order_contract : IdentityOrderClause :=
  ⟨fun N s l hl => ⟨rotateIndex_lt (by omega) s l, unrotate_rotate hl⟩,
   fun N s i hi => ⟨unrotateIndex_lt (by omega) s i, rotate_unrotate hi⟩,
   fun _ _ _ _ ha hb h => rotateIndex_injective ha hb h,
   fun _ c init inputs k i hc hi => lane_delivered_once c hc init inputs k i hi,
   fun _ _ _ h => by omega,
   fun _ _ h => by omega⟩

/-! ## Timing -/

theorem latency_sync {α : Type} (c : Config) (hc : Legal c) (init : State α)
    (inputs : Nat → Input α) (k : Nat) :
    (outputAt c init inputs (k + c.n)).syncOut = (inputs k).sync := by
  rw [outputAt_sync c hc init inputs (k + c.n)]
  unfold specSync specLatched
  rw [ite_eq_left (Nat.le_add_left c.n k), Nat.add_sub_cancel]

theorem dvalidOf_true (v : Bool) : dvalidOf true v = some v := rfl

theorem dvalidOf_false (v : Bool) : dvalidOf false v = none := rfl

theorem latency_dvalid {α : Type} (c : Config) (hc : Legal c) (ha : c.async = true)
    (init : State α) (inputs : Nat → Input α) (k : Nat) :
    (outputAt c init inputs (k + c.n)).dvalid = some (inputs k).en := by
  rw [outputAt_dvalid c hc init inputs (k + c.n)]
  unfold specDvalid
  rw [ha, dvalidOf_true]
  unfold specLatched
  rw [ite_eq_left (Nat.le_add_left c.n k), Nat.add_sub_cancel]

theorem startup_sync {α : Type} (c : Config) (hc : Legal c) (init : State α)
    (inputs : Nat → Input α) (t : Nat) (ht : t < c.n) :
    (outputAt c init inputs t).syncOut = init.syncDelay (c.n - t) := by
  have h : ¬ c.n ≤ t := by omega
  rw [outputAt_sync c hc init inputs t]
  unfold specSync specLatched
  rw [ite_eq_right h]

theorem startup_data {α : Type} (c : Config) (hc : Legal c) (init : State α)
    (inputs : Nat → Input α) (t l : Nat) (ht : t < c.n) (hl : l < 2 ^ c.n) :
    (outputAt c init inputs t).data l =
      init.mux (c.n - t)
        (rotateIndex (2 ^ c.n) (selectorField c (init.selDelay (c.n - t)) % 2 ^ t) l) := by
  have h : ¬ c.n ≤ t := by omega
  rw [outputAt_data c hc init inputs t l hl]
  unfold specData
  rw [ite_eq_right h]

def TimingClause : Prop :=
  ∀ (α : Type) (c : Config) (init : State α) (inputs : Nat → Input α), Legal c →
    (∀ k, (outputAt c init inputs (k + c.n)).syncOut = (inputs k).sync) ∧
    (∀ k, c.async = true → (outputAt c init inputs (k + c.n)).dvalid = some (inputs k).en) ∧
    (∀ k l, l < 2 ^ c.n → (outputAt c init inputs (k + c.n)).data l =
      (inputs k).data (rotateIndex (2 ^ c.n) (selectorField c (inputs k).sel) l)) ∧
    (∀ t, t < c.n → (outputAt c init inputs t).syncOut = init.syncDelay (c.n - t)) ∧
    (∀ t l, t < c.n → l < 2 ^ c.n → (outputAt c init inputs t).data l =
      init.mux (c.n - t)
        (rotateIndex (2 ^ c.n) (selectorField c (init.selDelay (c.n - t)) % 2 ^ t) l))

theorem timing_contract : TimingClause :=
  fun _ c init inputs hc =>
    ⟨fun k => latency_sync c hc init inputs k,
     fun k ha => latency_dvalid c hc ha init inputs k,
     fun k l hl => latency_data c hc init inputs k l hl,
     fun t ht => startup_sync c hc init inputs t ht,
     fun t l ht hl => startup_data c hc init inputs t l ht hl⟩

/-! ## Controls: enable, async and sync -/

/-- Data outputs depend only on `sel` and the data lanes: arbitrary `en` and
    `sync_in` histories change nothing (no data stage has an enable). -/
theorem data_ignores_enable_and_sync {α : Type} (c : Config) (hc : Legal c) (init : State α)
    (inputs inputs' : Nat → Input α)
    (h : ∀ k, (inputs k).sel = (inputs' k).sel ∧ (inputs k).data = (inputs' k).data)
    (t l : Nat) (hl : l < 2 ^ c.n) :
    (outputAt c init inputs t).data l = (outputAt c init inputs' t).data l := by
  rw [outputAt_data c hc init inputs t l hl, outputAt_data c hc init inputs' t l hl]
  exact specData_congr c init inputs inputs' h t l

/-- `sync_out` depends only on the `sync_in` history: no restart of any register. -/
theorem sync_ignores_data {α : Type} (c : Config) (hc : Legal c) (init : State α)
    (inputs inputs' : Nat → Input α) (h : ∀ k, (inputs k).sync = (inputs' k).sync) (t : Nat) :
    (outputAt c init inputs t).syncOut = (outputAt c init inputs' t).syncOut := by
  rw [outputAt_sync c hc init inputs t, outputAt_sync c hc init inputs' t]
  unfold specSync specLatched
  by_cases ht : c.n ≤ t
  · rw [ite_eq_left ht, ite_eq_left ht]
    exact h (t - c.n)
  · rw [ite_eq_right ht, ite_eq_right ht]

/-- `async` changes no data value. -/
theorem async_does_not_change_data {α : Type} (c : Config) (hc : Legal c) (b : Bool)
    (init : State α) (inputs : Nat → Input α) (t l : Nat) (hl : l < 2 ^ c.n) :
    (outputAt { c with async := b } init inputs t).data l = (outputAt c init inputs t).data l := by
  have hc' : Legal { c with async := b } := hc
  rw [outputAt_data { c with async := b } hc' init inputs t l hl, outputAt_data c hc init inputs t l hl]
  rfl

/-- With `async` off there is no `dvalid` port (and no `en` port). -/
theorem sync_mode_no_dvalid {α : Type} (c : Config) (ha : c.async = false) (init : State α)
    (inputs : Nat → Input α) (t : Nat) : (outputAt c init inputs t).dvalid = none := by
  show dvalidOf c.async ((run c init inputs t).denDelay c.n) = none
  rw [ha, dvalidOf_false]

/-- A low `en` does not stall: the frame still emerges `n` clocks later, and
    `dvalid` reports the delayed low `en`. -/
theorem enable_low_does_not_stall {α : Type} (c : Config) (hc : Legal c) (ha : c.async = true)
    (init : State α) (inputs : Nat → Input α) (k : Nat) (hen : (inputs k).en = false)
    (l : Nat) (hl : l < 2 ^ c.n) :
    (outputAt c init inputs (k + c.n)).dvalid = some false ∧
    (outputAt c init inputs (k + c.n)).data l =
      (inputs k).data (rotateIndex (2 ^ c.n) (selectorField c (inputs k).sel) l) := by
  refine ⟨?_, latency_data c hc init inputs k l hl⟩
  rw [latency_dvalid c hc ha init inputs k, hen]

def ControlsRestartClause : Prop :=
  (∀ (α : Type) (c : Config) (init : State α) (inputs inputs' : Nat → Input α), Legal c →
    (∀ k, (inputs k).sel = (inputs' k).sel ∧ (inputs k).data = (inputs' k).data) →
    ∀ t l, l < 2 ^ c.n →
      (outputAt c init inputs t).data l = (outputAt c init inputs' t).data l) ∧
  (∀ (α : Type) (c : Config) (init : State α) (inputs inputs' : Nat → Input α), Legal c →
    (∀ k, (inputs k).sync = (inputs' k).sync) →
    ∀ t, (outputAt c init inputs t).syncOut = (outputAt c init inputs' t).syncOut) ∧
  (∀ (α : Type) (c : Config) (b : Bool) (init : State α) (inputs : Nat → Input α), Legal c →
    ∀ t l, l < 2 ^ c.n →
      (outputAt { c with async := b } init inputs t).data l = (outputAt c init inputs t).data l) ∧
  (∀ (α : Type) (c : Config) (init : State α) (inputs : Nat → Input α), c.async = false →
    ∀ t, (outputAt c init inputs t).dvalid = none) ∧
  (∀ (α : Type) (c : Config) (init : State α) (inputs : Nat → Input α), c.async = false →
    ∀ t, (run c init inputs t).denDelay = init.denDelay) ∧
  (∀ (α : Type) (c : Config) (init : State α) (inputs : Nat → Input α) (k : Nat), Legal c →
    c.async = true → (inputs k).en = false → ∀ l, l < 2 ^ c.n →
      (outputAt c init inputs (k + c.n)).dvalid = some false ∧
      (outputAt c init inputs (k + c.n)).data l =
        (inputs k).data (rotateIndex (2 ^ c.n) (selectorField c (inputs k).sel) l))

theorem controls_restart_contract : ControlsRestartClause :=
  ⟨fun _ c init inputs inputs' hc h t l hl =>
     data_ignores_enable_and_sync c hc init inputs inputs' h t l hl,
   fun _ c init inputs inputs' hc h t => sync_ignores_data c hc init inputs inputs' h t,
   fun _ c b init inputs hc t l hl => async_does_not_change_data c hc b init inputs t l hl,
   fun _ c init inputs ha t => sync_mode_no_dvalid c ha init inputs t,
   fun _ c init inputs ha t => denDelay_sync_mode c ha init inputs t,
   fun _ c init inputs k hc ha hen l hl => enable_low_does_not_stall c hc ha init inputs k hen l hl⟩

/-! ## Witnesses -/

/-- Inputs whose payload records its own clock and lane. -/
def tagged (selOf : Nat → Nat) (enOf : Nat → Bool) (k : Nat) : Input (Option (Nat × Nat)) :=
  { sel := selOf k, sync := k == 1, en := enOf k, data := fun l => some (k, l) }

def blank : State (Option (Nat × Nat)) := zeroState none

/-- Explicit nonzero initial registers: stage `j` holds `(100 + j, lane)`,
    `Delay<m>` holds `m + 2`. -/
def seeded : State (Option (Nat × Nat)) :=
  { selDelay := fun m => m + 2, mux := fun j l => some (100 + j, l),
    syncDelay := fun m => m == 1, denDelay := fun m => m == 2 }

def frame (c : Config) (init : State (Option (Nat × Nat)))
    (inputs : Nat → Input (Option (Nat × Nat))) (t : Nat) : List (Option (Nat × Nat)) :=
  (List.range (2 ^ c.n)).map (fun l => (outputAt c init inputs t).data l)

def cfg1 : Config := { n := 1, async := false, selWidth := 1 }

def cfg2 : Config := { n := 2, async := true, selWidth := 2 }

def cfg3 : Config := { n := 3, async := true, selWidth := 5 }

def sel1 (k : Nat) : Nat := k % 2

def sel2 (k : Nat) : Nat := (k + 1) % 4

def sel3 (k : Nat) : Nat := 7 * k + 5

def enAll (_ : Nat) : Bool := true

def en2 (k : Nat) : Bool := k % 3 != 1

/-- Two lanes, synchronous: one clock of latency, swap exactly when `sel` is 1. -/
theorem witness_two_lane_sync :
    frame cfg1 blank (tagged sel1 enAll) 0 = [none, none] ∧
    frame cfg1 blank (tagged sel1 enAll) 1 = [some (0, 0), some (0, 1)] ∧
    frame cfg1 blank (tagged sel1 enAll) 2 = [some (1, 1), some (1, 0)] ∧
    frame cfg1 blank (tagged sel1 enAll) 3 = [some (2, 0), some (2, 1)] ∧
    (outputAt cfg1 blank (tagged sel1 enAll) 2).syncOut = true ∧
    (outputAt cfg1 blank (tagged sel1 enAll) 2).dvalid = none := by
  decide

/-- Four lanes, async, with stalls at clocks 1 and 4: two clocks of latency,
    rotation by 1, 2, 3, 0, and `dvalid` is the delayed `en` only. -/
theorem witness_four_lane_async_stall :
    frame cfg2 blank (tagged sel2 en2) 1 = [none, none, none, none] ∧
    frame cfg2 blank (tagged sel2 en2) 2 = [some (0, 1), some (0, 2), some (0, 3), some (0, 0)] ∧
    frame cfg2 blank (tagged sel2 en2) 3 = [some (1, 2), some (1, 3), some (1, 0), some (1, 1)] ∧
    frame cfg2 blank (tagged sel2 en2) 4 = [some (2, 3), some (2, 0), some (2, 1), some (2, 2)] ∧
    frame cfg2 blank (tagged sel2 en2) 5 = [some (3, 0), some (3, 1), some (3, 2), some (3, 3)] ∧
    frame cfg2 blank (tagged sel2 en2) 6 = [some (4, 1), some (4, 2), some (4, 3), some (4, 0)] ∧
    (outputAt cfg2 blank (tagged sel2 en2) 2).dvalid = some true ∧
    (outputAt cfg2 blank (tagged sel2 en2) 3).dvalid = some false ∧
    (outputAt cfg2 blank (tagged sel2 en2) 6).dvalid = some false ∧
    (outputAt cfg2 blank (tagged sel2 en2) 3).syncOut = true ∧
    (outputAt cfg2 blank (tagged sel2 en2) 2).syncOut = false := by
  decide

/-- Eight lanes from a 5-bit `sel`: the rotation is the top three bits
    (`5 -> 1`, `12 -> 3`, `19 -> 4`, `26 -> 6`), after exactly three clocks. -/
theorem witness_eight_lane_msb_field :
    frame cfg3 blank (tagged sel3 en2) 2 = [none, none, none, none, none, none, none, none] ∧
    frame cfg3 blank (tagged sel3 en2) 3 = [some (0, 1), some (0, 2), some (0, 3), some (0, 4),
      some (0, 5), some (0, 6), some (0, 7), some (0, 0)] ∧
    frame cfg3 blank (tagged sel3 en2) 4 = [some (1, 3), some (1, 4), some (1, 5), some (1, 6),
      some (1, 7), some (1, 0), some (1, 1), some (1, 2)] ∧
    frame cfg3 blank (tagged sel3 en2) 5 = [some (2, 4), some (2, 5), some (2, 6), some (2, 7),
      some (2, 0), some (2, 1), some (2, 2), some (2, 3)] ∧
    frame cfg3 blank (tagged sel3 en2) 6 = [some (3, 6), some (3, 7), some (3, 0), some (3, 1),
      some (3, 2), some (3, 3), some (3, 4), some (3, 5)] ∧
    (outputAt cfg3 blank (tagged sel3 en2) 4).dvalid = some false ∧
    (outputAt cfg3 blank (tagged sel3 en2) 4).syncOut = true := by
  decide

/-- Startup from explicit nonzero registers: earlier stages drain with the
    remaining bits of the selector words held beside them. -/
theorem witness_seeded_startup :
    frame cfg2 seeded (tagged sel2 en2) 0 = [some (102, 0), some (102, 1), some (102, 2),
      some (102, 3)] ∧
    frame cfg2 seeded (tagged sel2 en2) 1 = [some (101, 1), some (101, 2), some (101, 3),
      some (101, 0)] ∧
    frame cfg2 seeded (tagged sel2 en2) 2 = [some (0, 1), some (0, 2), some (0, 3), some (0, 0)] ∧
    frame cfg3 seeded (tagged sel3 en2) 1 = [some (102, 1), some (102, 2), some (102, 3),
      some (102, 4), some (102, 5), some (102, 6), some (102, 7), some (102, 0)] ∧
    frame cfg3 seeded (tagged sel3 en2) 2 = [some (101, 0), some (101, 1), some (101, 2),
      some (101, 3), some (101, 4), some (101, 5), some (101, 6), some (101, 7)] ∧
    (outputAt cfg2 seeded (tagged sel2 en2) 0).dvalid = some true ∧
    (outputAt cfg2 seeded (tagged sel2 en2) 1).syncOut = true ∧
    (outputAt cfg3 seeded (tagged sel3 en2) 2).syncOut = true := by
  decide

theorem witness_configs_legal : Legal cfg1 ∧ Legal cfg2 ∧ Legal cfg3 :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-! ## Progress -/

def ProgressClause : Prop :=
  (∀ (α : Type) (c : Config) (init : State α) (inputs : Nat → Input α) (k : Nat), Legal c →
    ∀ i, i < 2 ^ c.n → ∃ l, l < 2 ^ c.n ∧
      (outputAt c init inputs (k + c.n)).data l = (inputs k).data i) ∧
  (frame cfg2 blank (tagged sel2 en2) 2 = [some (0, 1), some (0, 2), some (0, 3), some (0, 0)] ∧
   frame cfg2 blank (tagged sel2 en2) 5 = [some (3, 0), some (3, 1), some (3, 2), some (3, 3)] ∧
   frame cfg3 blank (tagged sel3 en2) 4 = [some (1, 3), some (1, 4), some (1, 5), some (1, 6),
      some (1, 7), some (1, 0), some (1, 1), some (1, 2)] ∧
   initializerOutcome false true { nInputs := some 0, asyncOn := some true } =
     Outcome.storageEmpty)

theorem progress_contract : ProgressClause := by
  refine ⟨?_, ?_⟩
  · intro _ c init inputs k hc i hi
    have hN : 0 < 2 ^ c.n := Nat.two_pow_pos c.n
    exact ⟨unrotateIndex (2 ^ c.n) (selectorField c (inputs k).sel) i,
      unrotateIndex_lt hN _ i, (lane_delivered_once c hc init inputs k i hi).1⟩
  · refine ⟨witness_four_lane_async_stall.2.1, witness_four_lane_async_stall.2.2.2.2.1,
      witness_eight_lane_msb_field.2.2.1, ?_⟩
    decide

/-! ## Complete contract -/

/-- The complete six-clause family contract. Every clause quantifies over all
    legal configurations, payload types, explicit initial states and unbounded
    input histories; the configuration partition is `configuration_partition`. -/
theorem full_contract :
    ValuesStateClause ∧ NumericalClause ∧ IdentityOrderClause ∧ TimingClause ∧
      ControlsRestartClause ∧ ProgressClause :=
  ⟨values_state_contract, numerical_contract, identity_order_contract, timing_contract,
    controls_restart_contract, progress_contract⟩

end Casper.Blocks.BarrelSwitcher

namespace Casper.Blocks.BarrelSwitcher
namespace Simulink
open Casper.Simulink

variable (c : Config) (ty : Casper.HW.Ty)

def outputs : Ports := join (bus (Fin (2 ^ c.n)) ty) (bus (Fin c.async.toNat) flagTy)
def inputs : Ports := join (single (unsignedTy c.selWidth)) (outputs c ty)

def encode (x : Stream (inputs c ty)) (t : Nat) : Input (BitVec ty.w) :=
  { sel := ((x t).data (.inl ())).toNat
    sync := (x t).sync
    en := if h : 0 < c.async.toNat then
      ((x t).data (.inr (.inr ⟨0, h⟩))).getLsbD 0 else true
    data := fun i => if h : i < 2 ^ c.n then (x t).data (.inr (.inl ⟨i, h⟩)) else 0 }

def decode (y : Output (BitVec ty.w)) : PortFrame (outputs c ty) :=
  ⟨Casper.Simulink.sumCase (fun i => y.data i.val) (fun _ => BitVec.ofBool (y.dvalid.getD false)), y.syncOut⟩

def block : SimulinkBlock (inputs c ty) (outputs c ty) :=
  ⟨fun x t => decode c ty (outputAt c (zeroState 0) (encode c ty x) t)⟩

theorem spec (hc : Legal c) : Spec (block c ty) (fun x t =>
    decode c ty (BarrelSwitcher.spec c (zeroState 0) (encode c ty x) t)) := by
  intro x
  funext t
  obtain ⟨hs, hv, hd⟩ := (full_contract.1 _ c (zeroState 0) (encode c ty x) t hc).1
  simp only [block, decode, hs, hv]
  congr 1
  funext i
  cases i with
  | inl i => exact hd i.val i.isLt
  | inr i => rfl

theorem sync (hc : Legal c) : SyncContract (block c ty) c.n := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec c ty hc x]
  rfl

end Simulink
end Casper.Blocks.BarrelSwitcher
