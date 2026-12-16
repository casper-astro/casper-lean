import CasperLean.Blocks.ComplexAddSubProperties
import CasperLean.Core.Ports

/-! Unbounded clock-history refinement for the finite-register interpreter.
Optional absence and startup are interpreter conventions, not hardware ports. -/
namespace Casper.ComplexAddSub

theorem delayState_history (L : Nat) (input : Nat → Option α) (t : Nat) (i : Fin L) :
    delayState L input t i = if i.val < t then input (t - 1 - i.val) else none := by
  induction t generalizing i with
  | zero => simp [delayState, emptyRegisters]
  | succ t ih =>
    simp only [delayState]
    by_cases hi : i.val = 0
    · simp [shiftRegisters, hi]
    · simp only [shiftRegisters, hi, ↓reduceDIte]
      rw [ih]
      by_cases ht : i.val < t + 1
      · have hs : i.val - 1 < t := by omega
        simp only [hs, ht, ↓reduceIte]
        congr 1
        omega
      · have hs : ¬ i.val - 1 < t := by omega
        simp only [hs, ht, ↓reduceIte]

/-- A zero-bank bypasses; a positive bank contains precisely the earlier input. -/
theorem delayStream_eq (L : Nat) (input : Nat → Option α) (t : Nat) :
    delayStream L input t = if L ≤ t then input (t - L) else none := by
  unfold delayStream emitRegisters
  by_cases hL : L = 0
  · subst L
    simp
  · simp only [hL, ↓reduceDIte]
    rw [delayState_history]
    by_cases ht : L ≤ t
    · have hs : L - 1 < t := by omega
      simp only [hs, ht, ↓reduceIte]
      congr 1
      omega
    · have hs : ¬ L - 1 < t := by omega
      simp only [hs, ht, ↓reduceIte]

theorem delayStream_zero (input : Nat → Option α) (t : Nat) :
    delayStream 0 input t = input t := by simp [delayStream_eq]

theorem delayStream_map (L : Nat) (input : Nat → Option α) (f : α → β) (t : Nat) :
    delayStream L (fun s => (input s).map f) t = (delayStream L input t).map f := by
  simp only [delayStream_eq]
  split_ifs <;> rfl

theorem delayStream_add (L₁ L₂ : Nat) (input : Nat → Option α) (t : Nat) :
    delayStream L₂ (delayStream L₁ input) t = delayStream (L₁ + L₂) input t := by
  simp only [delayStream_eq]
  by_cases h₂ : L₂ ≤ t
  · by_cases h₁ : L₁ ≤ t - L₂
    · have ht : L₁ + L₂ ≤ t := by omega
      simp only [h₂, h₁, ht, ↓reduceIte]
      congr 1
      omega
    · have ht : ¬ L₁ + L₂ ≤ t := by omega
      simp only [h₂, h₁, ht, ↓reduceIte]
  · have ht : ¬ L₁ + L₂ ≤ t := by omega
    simp only [h₂, ht, ↓reduceIte]

def arithmeticHistory (c : Config) (input : Nat → Sample c) (t : Nat) :
    Option (Tagged (Lanes Int)) := ingress c t (input t)

def conversionHistory (c : Config) (input : Nat → Sample c) (t : Nat) :
    Option (Tagged (Lanes Nat)) :=
  (delayStream c.latency (arithmeticHistory c input) t).map
    (mapTag (evalConversion (generate c)))

/-- The two finite state banks agree with separately evolved register histories. -/
theorem runState_banks (c : Config) (input : Nat → Sample c) (t : Nat) :
    (runState c input t).arithmetic = delayState c.latency (arithmeticHistory c input) t ∧
    (runState c input t).conversion = delayState c.latency (conversionHistory c input) t := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    rcases ih with ⟨ha, hb⟩
    constructor
    · change shiftRegisters (runState c input t).arithmetic (ingress c t (input t)) =
        shiftRegisters (delayState c.latency (arithmeticHistory c input) t)
          (arithmeticHistory c input t)
      rw [ha]
      rfl
    · change shiftRegisters (runState c input t).conversion
        ((emitRegisters c.latency (runState c input t).arithmetic
          (ingress c t (input t))).map (mapTag (evalConversion (generate c)))) =
        shiftRegisters (delayState c.latency (conversionHistory c input) t)
          (conversionHistory c input t)
      rw [ha, hb]
      rfl

theorem arithmetic_state_history (c : Config) (input : Nat → Sample c) (t : Nat)
    (i : Fin c.latency) :
    (runState c input t).arithmetic i =
      if i.val < t then ingress c (t - 1 - i.val) (input (t - 1 - i.val)) else none := by
  rw [(runState_banks c input t).1, delayState_history]
  rfl

theorem conversion_state_history (c : Config) (input : Nat → Sample c) (t : Nat)
    (i : Fin c.latency) :
    (runState c input t).conversion i =
      if c.latency + i.val < t then
        (ingress c (t - 1 - i.val - c.latency) (input (t - 1 - i.val - c.latency))).map
          (mapTag (evalConversion (generate c)))
      else none := by
  rw [(runState_banks c input t).2, delayState_history]
  by_cases hi : i.val < t
  · rw [ite_eq_left hi]
    unfold conversionHistory
    rw [delayStream_eq]
    by_cases hl : c.latency ≤ t - 1 - i.val
    · have ht : c.latency + i.val < t := by omega
      simp only [hl, ht, ↓reduceIte]
      rfl
    · have ht : ¬ c.latency + i.val < t := by omega
      simp only [hl, ht, ↓reduceIte, Option.map_none]
  · have ht : ¬ c.latency + i.val < t := by omega
    simp only [hi, ht, ↓reduceIte]

theorem runState_initial (c : Config) (input : Nat → Sample c) :
    runState c input 0 = initialState c := rfl

theorem run_composition (c : Config) (input : Nat → Sample c) (t : Nat) :
    run c input t = (delayStream c.latency (conversionHistory c input) t).map
      (mapTag (evalPacking (generate c))) := by
  change (emitRegisters c.latency (runState c input t).conversion
    ((emitRegisters c.latency (runState c input t).arithmetic
      (ingress c t (input t))).map (mapTag (evalConversion (generate c))))).map
        (mapTag (evalPacking (generate c))) = _
  rw [(runState_banks c input t).1, (runState_banks c input t).2]
  rfl

/-- Both register banks are necessary: their latencies add, and conversion and
    packing preserve the ghost identity of the originating input clock. -/
theorem run_delayed_ingress (c : Config) (input : Nat → Sample c) (t : Nat) :
    run c input t =
      ((delayStream (2 * c.latency) (arithmeticHistory c input) t).map
        (mapTag (evalConversion (generate c)))).map (mapTag (evalPacking (generate c))) := by
  rw [run_composition]
  unfold conversionHistory
  rw [delayStream_map, delayStream_add]
  simp only [two_mul]

/-- Principal contract: source-wired finite state refines an independent direct
    public formula for every clock of every optional input history. -/
theorem run_contract (c : Config) (input : Nat → Sample c) (t : Nat) :
    run c input t = specification c input t := by
  rw [run_delayed_ingress, delayStream_eq]
  unfold specification
  by_cases ht : 2 * c.latency ≤ t
  · simp only [ht, ↓reduceIte]
    exact ingress_contract c (t - 2 * c.latency) (input (t - 2 * c.latency))
  · simp only [ht, ↓reduceIte, Option.map_none]

theorem publicRun_contract (c : Config) (input : Nat → Sample c) (t : Nat) :
    publicRun c input t = (specification c input t).map Tagged.value := by
  rw [publicRun, run_contract]

theorem typedRun_contract (c : Config) (input : Nat → Sample c) (t : Nat) :
    typedRun c input t = ((specification c input t).map Tagged.value).map
      (fun value => (⟨⟨2 * c.width, false, 0⟩, value⟩ : PublicFrame)) := by
  simp only [typedRun, publicRun, run_contract, outputFormat]

theorem run_startup (c : Config) (input : Nat → Sample c) (t : Nat)
    (ht : t < 2 * c.latency) : run c input t = none := by
  rw [run_contract]
  simp [specification, not_le.mpr ht]

theorem run_zero_latency (c : Config) (input : Nat → Sample c) (t : Nat)
    (hL : c.latency = 0) : run c input t = contractAt c t (input t) := by
  rw [run_contract]
  simp [specification, hL]

/-- Input-side service is just simultaneous presence of the two input words.
    No enable, reset, backpressure, or fairness premise is needed. -/
theorem run_delivery (c : Config) (input : Nat → Sample c) (n : Nat)
    (a : Word c.inputWidthA) (b : Word c.inputWidthB)
    (ha : (input n).a = some a) (hb : (input n).b = some b) :
    run c input (n + 2 * c.latency) = some ⟨n, contractValue c a b⟩ := by
  rw [run_contract]
  have ht : 2 * c.latency ≤ n + 2 * c.latency := by omega
  simp [specification, ht, contractAt, ha, hb]

/-- Rounding the exact half is characterized before wrap by the doubled
error and tie parity. This predicate does not call the implementation. -/
def RoundedHalf (width : Nat) (numerator decoded : Int) : Prop :=
  ∃ r : Int, |2 * r - numerator| ≤ 1 ∧ (numerator % 2 = 1 → r % 2 = 0) ∧
    decoded = signedWrap width r

theorem roundedHalf_iff (w : Nat) (z y : Int) :
    RoundedHalf w z y ↔ y = signedWrap w (halfEven z) := by
  constructor
  · rintro ⟨r, herr, htie, hy⟩
    rw [hy, halfEven_unique z r herr htie]
  · exact fun hy => ⟨halfEven z, halfEven_error z, halfEven_tie_even z, hy⟩

/-- CASPER-383, both rows of the corrected Ports table and Usage. For
every simultaneous pair, the public frame after both delays has exactly
the graph's two packed words, with all four halves rounded then wrapped. -/
theorem documented_outputs (c : Config) (input : Nat → Sample c) (n : Nat)
    (a : Word c.inputWidthA) (b : Word c.inputWidthB)
    (ha : (input n).a = some a) (hb : (input n).b = some b) :
    let w := c.width
    let x := decodeInputs c a b
    ∃ o : Output, graphValue c a b = some o ∧
      typedRun c input (n + 2 * c.latency) = some ⟨⟨2 * w, false, 0⟩, o⟩ ∧
      o.plus < 2 ^ (2 * w) ∧ o.minus < 2 ^ (2 * w) ∧
      RoundedHalf w (x.ar + x.br) (Fixed.ofBits true w (unpackHi w o.plus)) ∧
      RoundedHalf w (x.ai - x.bi) (Fixed.ofBits true w (unpackLo w o.plus)) ∧
      RoundedHalf w (x.ai + x.bi) (Fixed.ofBits true w (unpackHi w o.minus)) ∧
      RoundedHalf w (x.br - x.ar) (Fixed.ofBits true w (unpackLo w o.minus)) := by
  dsimp only
  refine ⟨contractValue c a b, ?_, ?_, (output_width c a b).1, (output_width c a b).2, ?_⟩
  · rw [graph_evaluation, circuit_value]
  · rw [typedRun, publicRun, run_delivery c input n a b ha hb]
    rfl
  · simp only [roundedHalf_iff]
    exact output_decoded c a b

theorem run_missing (c : Config) (input : Nat → Sample c) (n : Nat)
    (h : (input n).a = none ∨ (input n).b = none) :
    run c input (n + 2 * c.latency) = none := by
  rw [run_contract]
  have ht : 2 * c.latency ≤ n + 2 * c.latency := by omega
  rcases h with ha | hb
  · simp [specification, ht, contractAt, ha]
  · simp only [specification, ht, ↓reduceIte, Nat.add_sub_cancel]
    cases ha : (input n).a <;> simp [contractAt, ha, hb]

theorem run_present_iff (c : Config) (input : Nat → Sample c) (t : Nat) :
    run c input t ≠ none ↔
      2 * c.latency ≤ t ∧
      (input (t - 2 * c.latency)).a ≠ none ∧
      (input (t - 2 * c.latency)).b ≠ none := by
  rw [run_contract]
  unfold specification
  by_cases ht : 2 * c.latency ≤ t
  · rw [ite_eq_left ht]
    cases ha : (input (t - 2 * c.latency)).a <;>
      cases hb : (input (t - 2 * c.latency)).b <;>
      simp [contractAt, ha, hb, ht]
  · simp [ht]

theorem run_origin (c : Config) (input : Nat → Sample c) (t : Nat) (y : Tagged Output)
    (hy : run c input t = some y) :
    2 * c.latency ≤ t ∧ y.origin = t - 2 * c.latency := by
  rw [run_contract] at hy
  unfold specification at hy
  by_cases ht : 2 * c.latency ≤ t
  · rw [ite_eq_left ht] at hy
    constructor
    · exact ht
    · cases ha : (input (t - 2 * c.latency)).a with
      | none => simp [contractAt, ha] at hy
      | some a =>
        cases hb : (input (t - 2 * c.latency)).b with
        | none => simp [contractAt, ha, hb] at hy
        | some b =>
          have he : (⟨t - 2 * c.latency, contractValue c a b⟩ : Tagged Output) = y := by
            simpa [contractAt, ha, hb] using hy
          exact (congrArg Tagged.origin he).symm
  · simp [ht] at hy

/-- Repeated equal payloads cannot hide duplication of an originating clock. -/
theorem no_duplicate_origins (c : Config) (input : Nat → Sample c)
    (t₁ t₂ : Nat) (y₁ y₂ : Tagged Output)
    (h₁ : run c input t₁ = some y₁) (h₂ : run c input t₂ = some y₂)
    (he : y₁.origin = y₂.origin) : t₁ = t₂ := by
  have ho₁ := run_origin c input t₁ y₁ h₁
  have ho₂ := run_origin c input t₂ y₂ h₂
  omega

theorem output_order (c : Config) (input : Nat → Sample c)
    (t₁ t₂ : Nat) (y₁ y₂ : Tagged Output)
    (h₁ : run c input t₁ = some y₁) (h₂ : run c input t₂ = some y₂)
    (ht : t₁ < t₂) : y₁.origin < y₂.origin := by
  have ho₁ := run_origin c input t₁ y₁ h₁
  have ho₂ := run_origin c input t₂ y₂ h₂
  omega

theorem exact_delivery_clock (c : Config) (input : Nat → Sample c)
    (t n : Nat) (y : Tagged Output) (hy : run c input t = some y) (hn : y.origin = n) :
    t = n + 2 * c.latency := by
  have ho := run_origin c input t y hy
  omega

theorem runPrefix_consistent (c : Config) (input : Nat → Sample c)
    (N M : Nat) (hNM : N ≤ M) (i : Fin N) :
    runPrefix c input M ⟨i.val, lt_of_lt_of_le i.isLt hNM⟩ = runPrefix c input N i := rfl

/-- Agreement on a finite input prefix suffices for agreement on that entire
    output prefix, independently of every later input. -/
theorem runPrefix_ext (c : Config) (input input' : Nat → Sample c) (N : Nat)
    (h : ∀ t, t < N → input t = input' t) :
    runPrefix c input N = runPrefix c input' N := by
  funext i
  simp only [runPrefix, run_contract, specification]
  by_cases ht : 2 * c.latency ≤ i.val
  · simp only [ht, ↓reduceIte]
    rw [h (i.val - 2 * c.latency) (by omega)]
  · simp only [ht, ↓reduceIte]

theorem run_drain (c : Config) (input : Nat → Sample c) (N t : Nat)
    (hstop : ∀ n, N ≤ n → (input n).a = none ∨ (input n).b = none)
    (ht : N + 2 * c.latency ≤ t) : run c input t = none := by
  have hn : N ≤ t - 2 * c.latency := by omega
  have he : (t - 2 * c.latency) + 2 * c.latency = t := by omega
  rw [← he]
  exact run_missing c input _ (hstop _ hn)

/-- Productive operation for every supported width, inherited input width and
    latency, with distinct event identity even though all payloads repeat. -/
theorem constant_productive (c : Config) (a : Word c.inputWidthA) (b : Word c.inputWidthB)
    (n : Nat) :
    run c (fun _ => ⟨some a, some b⟩) (n + 2 * c.latency) =
      some ⟨n, contractValue c a b⟩ := by
  apply run_delivery <;> rfl

/-- A single-bank latency claim fails for every positive latency, even under
    uninterrupted constant input service. -/
theorem two_stage_latency_witness (c : Config) (hL : 0 < c.latency)
    (a : Word c.inputWidthA) (b : Word c.inputWidthB) :
    run c (fun _ => ⟨some a, some b⟩) c.latency = none ∧
    run c (fun _ => ⟨some a, some b⟩) (2 * c.latency) =
      some ⟨0, contractValue c a b⟩ := by
  constructor
  · exact run_startup c _ c.latency (by omega)
  · simpa using constant_productive c a b 0

theorem productive_witness (c : Config) :
    ∃ input : Nat → Sample c, ∀ n, ∃ y : Tagged Output,
      run c input (n + 2 * c.latency) = some y ∧ y.origin = n := by
  let a : Word c.inputWidthA := ⟨0, by positivity⟩
  let b : Word c.inputWidthB := ⟨0, by positivity⟩
  refine ⟨fun _ => ⟨some a, some b⟩, ?_⟩
  intro n
  exact ⟨⟨n, contractValue c a b⟩, constant_productive c a b n, rfl⟩

theorem empty_history (c : Config) (t : Nat) :
    run c (fun _ => ⟨none, none⟩) t = none := by
  rw [run_contract]
  unfold specification
  split_ifs <;> simp [contractAt]

theorem one_input_absent (c : Config) (a : Word c.inputWidthA) (t : Nat) :
    run c (fun _ => ⟨some a, none⟩) t = none := by
  rw [run_contract]
  unfold specification
  split_ifs <;> simp [contractAt]

end Casper.ComplexAddSub

namespace Casper.ComplexAddSub.Simulink
open Casper.Simulink

def inputs (c : Config) : Ports :=
  join (single (packed c.inputWidthA)) (single (packed c.inputWidthB))

inductive Result | plus | minus

def outputs (c : Config) : Ports := bus Result (packed (2 * c.width))

def encode (c : Config) (x : Stream (inputs c)) (t : Nat) : Sample c :=
  ⟨some ((x t).data (.inl ())).toFin, some ((x t).data (.inr ())).toFin⟩

def decode (c : Config) (x : Stream (inputs c)) (y : Option (Tagged Output)) :
    PortFrame (outputs c) :=
  let v := (y.map Tagged.value).getD ⟨0, 0⟩
  ⟨fun i => BitVec.ofNat _ (match i with
    | .plus => v.plus
    | .minus => v.minus), (y.map fun e => (x e.origin).sync).getD false⟩

def block (c : Config) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => decode c x (run c (encode c x) t)⟩

theorem spec (c : Config) :
    Spec (block c) (fun x t => decode c x (specification c (encode c x) t)) := by
  intro x
  funext t
  exact congrArg (decode c x) (run_contract c (encode c x) t)

theorem sync (c : Config) : SyncContract (block c) (2 * c.latency) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec c x]
  funext t
  simp only [pulses, shift, specification]
  split <;> rfl

end Casper.ComplexAddSub.Simulink
