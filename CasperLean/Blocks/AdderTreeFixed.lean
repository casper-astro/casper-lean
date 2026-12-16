/-
  `casper_library_misc/adder_tree`: full-domain fixed-point and optional-data contracts on the
  actual `Netlist.run` / `Netlist.sem` of the historical (non-enabled) generator `adderTree`.

  * General `Prim.addFullEval` arithmetic for all signs, widths and integer binary points.
  * Pure type reduction of the drawn pairing tree (`treeFixedTy`, `maxBp`).
  * Exact optional-data (`Option TV`) semantics of the actual run, including presence.
  * General fixed-point contracts (unsigned, signed, mixed sign, unequal binary points).
-/
import CasperLean.Mathlib
import CasperLean.Core.FixedProofs
import CasperLean.Core.Netlist
import CasperLean.Blocks.AdderTreeRunCorrectness
import CasperLean.Blocks.AdderTreeRunNodeValues
import CasperLean.Blocks.AdderTreeRunOutput

namespace Casper.Blocks.AdderTreeFamily
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.Blocks

/-! ### General fixed-point validity and full-precision addition -/

/-- A typed value whose raw bits fit its declared width; a signed type is a non-Boolean word of
positive width. -/
structure FixedFitted (v : TV) : Prop where
  signed_ok : v.ty.arith = .signed → v.ty.bool = false ∧ 0 < v.ty.w
  bits_lt : v.bits < 2 ^ v.ty.w

/-- The output type `Prim.addFullEval` assigns to operands of types `tx` and `ty`. -/
def addFullTy (tx ty : Ty) : Ty :=
  let s := tx.arith = .signed ∨ ty.arith = .signed
  let b := max tx.bp ty.bp
  let ib (t : Ty) : ℤ := (t.w : ℤ) - t.bp + (if s ∧ t.arith = .unsigned then 1 else 0)
  { w := (max (ib tx) (ib ty) + 1 + b).toNat, arith := if s then .signed else .unsigned, bp := b }

theorem FixedFitted.val_eq_unsigned {v : TV} (hu : v.ty.arith = .unsigned) :
    v.val = v.bits := by
  simp [TV.val, ofBits, hu]

theorem FixedFitted.val_eq_signed {v : TV} (h : FixedFitted v) (hs : v.ty.arith = .signed) :
    v.val = ofBits true v.ty.w v.bits := by
  simp [TV.val, hs, (h.signed_ok hs).1]

theorem FixedFitted.val_bounds_unsigned {v : TV} (h : FixedFitted v)
    (hu : v.ty.arith = .unsigned) : 0 ≤ v.val ∧ v.val < (2 : ℤ) ^ v.ty.w := by
  rw [FixedFitted.val_eq_unsigned hu]
  exact ⟨by positivity, by exact_mod_cast h.bits_lt⟩

theorem FixedFitted.val_bounds_signed {v : TV} (h : FixedFitted v)
    (hs : v.ty.arith = .signed) :
    -(2 : ℤ) ^ (v.ty.w - 1) ≤ v.val ∧ v.val < (2 : ℤ) ^ (v.ty.w - 1) := by
  rw [h.val_eq_signed hs]
  exact ofBits_signed_bounds _ _ (h.signed_ok hs).2 h.bits_lt

theorem addFullEval_ty (x y : TV) : (Prim.addFullEval false x y).ty = addFullTy x.ty y.ty := rfl

theorem addFullTy_width_pos (tx ty : Ty) : 0 < (addFullTy tx ty).w := by
  simp only [addFullTy]
  split_ifs <;> omega

theorem addFullTy_arith (tx ty : Ty) :
    (addFullTy tx ty).arith =
      if tx.arith = .signed ∨ ty.arith = .signed then .signed else .unsigned := rfl

theorem addFullTy_bp (tx ty : Ty) : (addFullTy tx ty).bp = max tx.bp ty.bp := rfl

theorem addFullTy_bool (tx ty : Ty) : (addFullTy tx ty).bool = false := rfl

/-- Two operands of one arithmetic type and binary point: the wider width plus a carry bit. -/
theorem addFullTy_same_format (a : Arith) (w₁ w₂ : ℕ) (bp : ℤ) :
    addFullTy { w := w₁, arith := a, bp := bp } { w := w₂, arith := a, bp := bp } =
      { w := max w₁ w₂ + 1, arith := a, bp := bp } := by
  cases a <;> simp only [addFullTy, Ty.mk.injEq] <;> simp <;> omega

theorem addFullTy_uniform_unsigned (w : ℕ) (bp : ℤ) :
    addFullTy { w := w, arith := .unsigned, bp := bp } { w := w, arith := .unsigned, bp := bp } =
      { w := w + 1, arith := .unsigned, bp := bp } := by
  simpa using addFullTy_same_format .unsigned w w bp

theorem addFullTy_uniform_signed (w : ℕ) (bp : ℤ) :
    addFullTy { w := w, arith := .signed, bp := bp } { w := w, arith := .signed, bp := bp } =
      { w := w + 1, arith := .signed, bp := bp } := by
  simpa using addFullTy_same_format .signed w w bp

private theorem scaled_unsigned {v : TV} (h : FixedFitted v) (hu : v.ty.arith = .unsigned)
    (e n : ℕ) (hn : v.ty.w + e ≤ n) :
    0 ≤ v.val * 2 ^ e ∧ v.val * 2 ^ e < (2 : ℤ) ^ n := by
  obtain ⟨h0, h1⟩ := h.val_bounds_unsigned hu
  refine ⟨by positivity, ?_⟩
  calc v.val * 2 ^ e < (2 : ℤ) ^ v.ty.w * 2 ^ e :=
        mul_lt_mul_of_pos_right h1 (by positivity)
    _ = 2 ^ (v.ty.w + e) := (pow_add _ _ _).symm
    _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn

private theorem scaled_signed {v : TV} (h : FixedFitted v) (hs : v.ty.arith = .signed)
    (e n : ℕ) (hn : v.ty.w - 1 + e ≤ n) :
    -(2 : ℤ) ^ n ≤ v.val * 2 ^ e ∧ v.val * 2 ^ e < (2 : ℤ) ^ n := by
  obtain ⟨h0, h1⟩ := h.val_bounds_signed hs
  have hp : (0 : ℤ) < 2 ^ e := by positivity
  have hle : (2 : ℤ) ^ (v.ty.w - 1) * 2 ^ e ≤ 2 ^ n := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hn
  constructor
  · have := mul_le_mul_of_nonneg_right h0 hp.le
    linarith
  · have := mul_lt_mul_of_pos_right h1 hp
    linarith

private theorem scaled_unsigned_ctx {v : TV} (h : FixedFitted v) (hu : v.ty.arith = .unsigned)
    (e n : ℕ) (hn : v.ty.w + e ≤ n) :
    -(2 : ℤ) ^ n ≤ v.val * 2 ^ e ∧ v.val * 2 ^ e < (2 : ℤ) ^ n := by
  obtain ⟨h0, h1⟩ := scaled_unsigned h hu e n hn
  have : (0 : ℤ) ≤ 2 ^ n := by positivity
  exact ⟨by linarith, h1⟩

private theorem two_pow_pred (n : ℕ) (hn : 0 < n) : (2 : ℤ) ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
  rw [pow_width n hn]; ring

/-- The exact full-precision sum of two fitted operands fits the output type. -/
private theorem addFull_range (x y : TV) (hx : FixedFitted x) (hy : FixedFitted y) :
    let z := x.val * 2 ^ (max x.ty.bp y.ty.bp - x.ty.bp).toNat +
      y.val * 2 ^ (max x.ty.bp y.ty.bp - y.ty.bp).toNat
    let r := addFullTy x.ty y.ty
    (r.arith = .unsigned → 0 ≤ z ∧ z < (2 : ℤ) ^ r.w) ∧
    (r.arith = .signed → 0 < r.w ∧ -(2 : ℤ) ^ (r.w - 1) ≤ z ∧ z < (2 : ℤ) ^ (r.w - 1)) := by
  intro z r
  have hwx := hx.signed_ok
  have hwy := hy.signed_ok
  have hrw : 0 < r.w := addFullTy_width_pos _ _
  rcases hax : x.ty.arith with _ | _ <;> rcases hay : y.ty.arith with _ | _
  · -- unsigned + unsigned
    have hr : r.arith = .unsigned := by simp [r, addFullTy, hax, hay]
    have hw : r.w = (max ((x.ty.w : ℤ) - x.ty.bp) ((y.ty.w : ℤ) - y.ty.bp) + 1 +
        max x.ty.bp y.ty.bp).toNat := by simp [r, addFullTy, hax, hay]
    refine ⟨fun _ => ?_, fun h => (by rw [hr] at h; cases h)⟩
    obtain ⟨a0, a1⟩ := scaled_unsigned hx hax (max x.ty.bp y.ty.bp - x.ty.bp).toNat (r.w - 1) (by omega)
    obtain ⟨b0, b1⟩ := scaled_unsigned hy hay (max x.ty.bp y.ty.bp - y.ty.bp).toNat (r.w - 1) (by omega)
    rw [two_pow_pred _ hrw]
    exact ⟨by omega, by omega⟩
  · -- unsigned + signed
    have hr : r.arith = .signed := by simp [r, addFullTy, hax, hay]
    have hw : r.w = (max ((x.ty.w : ℤ) - x.ty.bp + 1) ((y.ty.w : ℤ) - y.ty.bp) + 1 +
        max x.ty.bp y.ty.bp).toNat := by simp [r, addFullTy, hax, hay]
    have hy1 := (hwy hay).2
    refine ⟨fun h => (by rw [hr] at h; cases h), fun _ => ⟨hrw, ?_⟩⟩
    obtain ⟨a0, a1⟩ := scaled_unsigned_ctx hx hax (max x.ty.bp y.ty.bp - x.ty.bp).toNat (r.w - 2) (by omega)
    obtain ⟨b0, b1⟩ := scaled_signed hy hay (max x.ty.bp y.ty.bp - y.ty.bp).toNat (r.w - 2) (by omega)
    rw [show r.w - 1 = (r.w - 2) + 1 by omega, pow_succ]
    constructor <;> linarith
  · -- signed + unsigned
    have hr : r.arith = .signed := by simp [r, addFullTy, hax, hay]
    have hw : r.w = (max ((x.ty.w : ℤ) - x.ty.bp) ((y.ty.w : ℤ) - y.ty.bp + 1) + 1 +
        max x.ty.bp y.ty.bp).toNat := by simp [r, addFullTy, hax, hay]
    have hx1 := (hwx hax).2
    refine ⟨fun h => (by rw [hr] at h; cases h), fun _ => ⟨hrw, ?_⟩⟩
    obtain ⟨a0, a1⟩ := scaled_signed hx hax (max x.ty.bp y.ty.bp - x.ty.bp).toNat (r.w - 2) (by omega)
    obtain ⟨b0, b1⟩ := scaled_unsigned_ctx hy hay (max x.ty.bp y.ty.bp - y.ty.bp).toNat (r.w - 2) (by omega)
    rw [show r.w - 1 = (r.w - 2) + 1 by omega, pow_succ]
    constructor <;> linarith
  · -- signed + signed
    have hr : r.arith = .signed := by simp [r, addFullTy, hax, hay]
    have hw : r.w = (max ((x.ty.w : ℤ) - x.ty.bp) ((y.ty.w : ℤ) - y.ty.bp) + 1 +
        max x.ty.bp y.ty.bp).toNat := by simp [r, addFullTy, hax, hay]
    have hx1 := (hwx hax).2
    have hy1 := (hwy hay).2
    refine ⟨fun h => (by rw [hr] at h; cases h), fun _ => ⟨hrw, ?_⟩⟩
    obtain ⟨a0, a1⟩ := scaled_signed hx hax (max x.ty.bp y.ty.bp - x.ty.bp).toNat (r.w - 2) (by omega)
    obtain ⟨b0, b1⟩ := scaled_signed hy hay (max x.ty.bp y.ty.bp - y.ty.bp).toNat (r.w - 2) (by omega)
    rw [show r.w - 1 = (r.w - 2) + 1 by omega, pow_succ]
    constructor <;> linarith

/-- Full-precision addition is exact for all signs, widths and integer binary points. -/
theorem addFullEval_val_exact (x y : TV) (hx : FixedFitted x) (hy : FixedFitted y) :
    (Prim.addFullEval false x y).val =
      x.val * 2 ^ (max x.ty.bp y.ty.bp - x.ty.bp).toNat +
        y.val * 2 ^ (max x.ty.bp y.ty.bp - y.ty.bp).toNat := by
  obtain ⟨hu, hs⟩ := addFull_range x y hx hy
  have hb : (Prim.addFullEval false x y).ty.bool = false := rfl
  have hty := addFullEval_ty x y
  rcases ha : (addFullTy x.ty y.ty).arith with _ | _
  · obtain ⟨h0, h1⟩ := hu ha
    have : (Prim.addFullEval false x y).ty.arith = .unsigned := by rw [hty, ha]
    simp only [TV.val, this, hb]
    simp only [reduceCtorEq, Bool.false_eq_true, not_false_eq_true, and_true, decide_false]
    rw [hty]
    exact ofBits_toBits_unsigned _ _ h0 h1
  · obtain ⟨hw, h0, h1⟩ := hs ha
    have : (Prim.addFullEval false x y).ty.arith = .signed := by rw [hty, ha]
    simp only [TV.val, this, hb]
    simp only [Bool.false_eq_true, not_false_eq_true, and_self, decide_true]
    rw [hty]
    exact ofBits_toBits_signed _ _ hw h0 h1

/-- The full-precision output word is always well formed (no operand assumption needed). -/
theorem addFullEval_fitted_any (x y : TV) : FixedFitted (Prim.addFullEval false x y) where
  signed_ok _ := ⟨rfl, addFullTy_width_pos _ _⟩
  bits_lt := toBits_lt _ _

theorem addFullEval_fitted (x y : TV) :
    FixedFitted x → FixedFitted y → FixedFitted (Prim.addFullEval false x y) :=
  fun _ _ => addFullEval_fitted_any x y

/-- The exact sum aligned to any common binary point at least as fine as both operands'. -/
theorem addFullEval_scaled_sum (x y : TV) (B : ℤ) (hB : max x.ty.bp y.ty.bp ≤ B)
    (hx : FixedFitted x) (hy : FixedFitted y) :
    (Prim.addFullEval false x y).val * 2 ^ (B - (Prim.addFullEval false x y).ty.bp).toNat =
      x.val * 2 ^ (B - x.ty.bp).toNat + y.val * 2 ^ (B - y.ty.bp).toNat := by
  rw [addFullEval_val_exact x y hx hy, addFullEval_ty, addFullTy_bp]
  have e1 : (B - x.ty.bp).toNat = (max x.ty.bp y.ty.bp - x.ty.bp).toNat +
      (B - max x.ty.bp y.ty.bp).toNat := by omega
  have e2 : (B - y.ty.bp).toNat = (max x.ty.bp y.ty.bp - y.ty.bp).toNat +
      (B - max x.ty.bp y.ty.bp).toNat := by omega
  rw [e1, e2, pow_add, pow_add]
  ring

theorem FixedFitted.zero_fitted {v : TV} (h : FixedFitted v) :
    FixedFitted { v with bits := 0 } ∧ ({ v with bits := 0 } : TV).val = 0 := by
  refine ⟨⟨h.signed_ok, by simp⟩, ?_⟩
  simp [TV.val, ofBits]

theorem FixedFitted.eq_toBits_val {v : TV} (h : FixedFitted v) :
    v = ⟨v.ty, toBits v.ty.w v.val⟩ := by
  obtain ⟨ty, b⟩ := v
  have hb : b < 2 ^ ty.w := h.bits_lt
  simp only [TV.val, toBits_ofBits, Nat.mod_eq_of_lt hb]

/-! ### The drawn pairing rule, as a pure list combinator -/

/-- One drawn stage: adjacent operands are paired by `f` (the stage `AddSub`); an odd last
operand passes through `g` (the stage's equal-latency `Delay`). -/
def pairMap {α : Type} (f : α → α → α) (g : α → α) : List α → List α
  | a :: b :: rest => f a b :: pairMap f g rest
  | [a] => [g a]
  | [] => []

theorem pairMap_length {α : Type} (f : α → α → α) (g : α → α) (xs : List α) :
    (pairMap f g xs).length = adderStageCount xs.length := by
  match xs with
  | _ :: _ :: rest =>
      simp only [pairMap, List.length_cons, pairMap_length f g rest, adderStageCount]
      omega
  | [_] => simp [pairMap, adderStageCount]
  | [] => simp [pairMap, adderStageCount]
termination_by xs.length

theorem pairMap_getD {α : Type} (f : α → α → α) (g : α → α) (d : α)
    (xs : List α) (q : ℕ) (hq : q < adderStageCount xs.length) :
    (pairMap f g xs).getD q d =
      if q < xs.length / 2 then f (xs.getD (2 * q) d) (xs.getD (2 * q + 1) d)
      else g (xs.getD (2 * q) d) := by
  match xs, q with
  | _ :: _ :: _, 0 => simp [pairMap]
  | _ :: _ :: rest, q + 1 =>
      have hq' : q < adderStageCount rest.length := by
        simp only [adderStageCount, List.length_cons] at hq ⊢
        omega
      have ih := pairMap_getD f g d rest q hq'
      have hc : (q + 1 < (rest.length + 1 + 1) / 2) ↔ q < rest.length / 2 := by omega
      rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, show 2 * q + 1 + 1 + 1 = 2 * q + 1 + 1 + 1 from rfl]
      simp only [pairMap, List.getD_cons_succ, List.length_cons, ih, hc]
  | [_], 0 => simp [pairMap]
  | [_], _ + 1 => simp [adderStageCount] at hq
  | [], _ => simp [adderStageCount] at hq
termination_by xs.length

theorem pairMap_map {α β : Type} (f : α → α → α) (g : α → α) (f' : β → β → β) (g' : β → β)
    (π : α → β) (hf : ∀ a b, π (f a b) = f' (π a) (π b)) (hg : ∀ a, π (g a) = g' (π a))
    (xs : List α) : (pairMap f g xs).map π = pairMap f' g' (xs.map π) := by
  match xs with
  | _ :: _ :: rest => simp [pairMap, hf, pairMap_map f g f' g' π hf hg rest]
  | [_] => simp [pairMap, hg]
  | [] => simp [pairMap]
termination_by xs.length

theorem pairMap_forall {α : Type} (f : α → α → α) (g : α → α) (P Q : α → Prop)
    (hf : ∀ a b, P a → P b → Q (f a b)) (hg : ∀ a, P a → Q (g a))
    (xs : List α) (h : ∀ x ∈ xs, P x) : ∀ y ∈ pairMap f g xs, Q y := by
  match xs with
  | a :: b :: rest =>
      simp only [pairMap, List.forall_mem_cons]
      exact ⟨hf a b (h a (by simp)) (h b (by simp)),
        pairMap_forall f g P Q hf hg rest (fun x hx => h x (by simp [hx]))⟩
  | [a] => simpa [pairMap] using hg a (h a (by simp))
  | [] => simp [pairMap]
termination_by xs.length

theorem pairMap_forall_iff {α : Type} (f : α → α → α) (g : α → α) (P Q : α → Prop)
    (hf : ∀ a b, Q (f a b) ↔ P a ∧ P b) (hg : ∀ a, Q (g a) ↔ P a)
    (xs : List α) : (∀ y ∈ pairMap f g xs, Q y) ↔ ∀ x ∈ xs, P x := by
  match xs with
  | a :: b :: rest =>
      simp only [pairMap, List.forall_mem_cons, hf, pairMap_forall_iff f g P Q hf hg rest, and_assoc]
  | [a] => simp [pairMap, hg]
  | [] => simp [pairMap]
termination_by xs.length

theorem pairMap_exists {α : Type} (f : α → α → α) (g : α → α) (R P : α → Prop)
    (hf : ∀ a b, R a → R b → P a ∨ P b → P (f a b)) (hg : ∀ a, R a → P a → P (g a))
    (xs : List α) (hR : ∀ x ∈ xs, R x) (hP : ∃ x ∈ xs, P x) : ∃ y ∈ pairMap f g xs, P y := by
  match xs with
  | a :: b :: rest =>
      obtain ⟨x, hx, hPx⟩ := hP
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact ⟨f x b, by simp [pairMap], hf _ b (hR _ (by simp)) (hR b (by simp)) (Or.inl hPx)⟩
      · exact ⟨f a x, by simp [pairMap], hf a _ (hR a (by simp)) (hR _ (by simp)) (Or.inr hPx)⟩
      · obtain ⟨y, hy, hPy⟩ := pairMap_exists f g R P hf hg rest
          (fun y hy => hR y (by simp [hy])) ⟨x, hx, hPx⟩
        exact ⟨y, by simp [pairMap, hy], hPy⟩
  | [a] =>
      obtain ⟨x, hx, hPx⟩ := hP
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨g x, by simp [pairMap], hg x (hR x (by simp)) hPx⟩
  | [] =>
      obtain ⟨_, hx, _⟩ := hP
      simp at hx
termination_by xs.length

theorem pairMap_sum {α M : Type} [AddCommMonoid M] (f : α → α → α) (g : α → α) (h : α → M)
    (hf : ∀ a b, h (f a b) = h a + h b) (hg : ∀ a, h (g a) = h a)
    (xs : List α) : ((pairMap f g xs).map h).sum = (xs.map h).sum := by
  match xs with
  | _ :: _ :: rest =>
      simp [pairMap, hf, pairMap_sum f g h hf hg rest, add_assoc]
  | [_] => simp [pairMap, hg]
  | [] => simp [pairMap]
termination_by xs.length

/-- The whole drawn tree: stages repeat while more than one operand remains. -/
def pairTree {α : Type} (f : α → α → α) (g : α → α) (d : α) (xs : List α) : α :=
  if _h : 1 < xs.length then pairTree f g d (pairMap f g xs) else xs.headD d
termination_by xs.length
decreasing_by
  rw [pairMap_length]
  exact adderStageCount_lt _ _h

theorem pairTree_step {α : Type} (f : α → α → α) (g : α → α) (d : α) (xs : List α)
    (h : 1 < xs.length) : pairTree f g d xs = pairTree f g d (pairMap f g xs) := by
  rw [pairTree]
  simp [h]

theorem pairTree_of_not {α : Type} (f : α → α → α) (g : α → α) (d : α) (xs : List α)
    (h : ¬ 1 < xs.length) : pairTree f g d xs = xs.headD d := by
  rw [pairTree]
  simp [h]

theorem pairTree_single {α : Type} (f : α → α → α) (g : α → α) (d a : α) :
    pairTree f g d [a] = a := by
  rw [pairTree]
  simp

theorem pairTree_map {α β : Type} (f : α → α → α) (g : α → α) (f' : β → β → β) (g' : β → β)
    (π : α → β) (hf : ∀ a b, π (f a b) = f' (π a) (π b)) (hg : ∀ a, π (g a) = g' (π a))
    (d : α) (d' : β) (hd : π d = d') (xs : List α) :
    π (pairTree f g d xs) = pairTree f' g' d' (xs.map π) := by
  by_cases h : 1 < xs.length
  · rw [pairTree_step f g d xs h, pairTree_step f' g' d' _ (by simpa using h),
      ← pairMap_map f g f' g' π hf hg xs]
    exact pairTree_map f g f' g' π hf hg d d' hd (pairMap f g xs)
  · rw [pairTree_of_not f g d xs h, pairTree_of_not f' g' d' _ (by simpa using h)]
    cases xs with
    | nil => simp [hd]
    | cons a rest => simp
termination_by xs.length
decreasing_by
  rw [pairMap_length]
  exact adderStageCount_lt _ h

theorem pairTree_forall {α : Type} (f : α → α → α) (g : α → α) (d : α) (P : α → Prop)
    (hf : ∀ a b, P a → P b → P (f a b)) (hg : ∀ a, P a → P (g a))
    (xs : List α) (hn : 0 < xs.length) (hP : ∀ x ∈ xs, P x) : P (pairTree f g d xs) := by
  by_cases h : 1 < xs.length
  · rw [pairTree_step f g d xs h]
    exact pairTree_forall f g d P hf hg (pairMap f g xs)
      (by rw [pairMap_length]; exact adderStageCount_pos _ hn)
      (pairMap_forall f g P P hf hg xs hP)
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by omega : xs.length = 1)
    rw [pairTree_single]
    exact hP a (by simp)
termination_by xs.length
decreasing_by
  rw [pairMap_length]
  exact adderStageCount_lt _ h

theorem pairTree_exists {α : Type} (f : α → α → α) (g : α → α) (d : α) (R P : α → Prop)
    (hRf : ∀ a b, R a → R b → R (f a b)) (hRg : ∀ a, R a → R (g a))
    (hf : ∀ a b, R a → R b → P a ∨ P b → P (f a b)) (hg : ∀ a, R a → P a → P (g a))
    (xs : List α) (hR : ∀ x ∈ xs, R x) (hP : ∃ x ∈ xs, P x) : P (pairTree f g d xs) := by
  by_cases h : 1 < xs.length
  · rw [pairTree_step f g d xs h]
    exact pairTree_exists f g d R P hRf hRg hf hg (pairMap f g xs)
      (pairMap_forall f g R R hRf hRg xs hR) (pairMap_exists f g R P hf hg xs hR hP)
  · obtain ⟨x, hx, hPx⟩ := hP
    have hn : xs.length = 1 := by
      have := List.length_pos_of_mem hx
      omega
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hn
    simp only [List.mem_singleton] at hx
    subst hx
    rw [pairTree_single]
    exact hPx
termination_by xs.length
decreasing_by
  rw [pairMap_length]
  exact adderStageCount_lt _ h

theorem pairTree_sum {α M : Type} [AddCommMonoid M] (f : α → α → α) (g : α → α) (d : α)
    (h : α → M) (hf : ∀ a b, h (f a b) = h a + h b) (hg : ∀ a, h (g a) = h a)
    (xs : List α) (hn : 0 < xs.length) : h (pairTree f g d xs) = (xs.map h).sum := by
  by_cases h1 : 1 < xs.length
  · rw [pairTree_step f g d xs h1, ← pairMap_sum f g h hf hg xs]
    exact pairTree_sum f g d h hf hg (pairMap f g xs)
      (by rw [pairMap_length]; exact adderStageCount_pos _ hn)
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by omega : xs.length = 1)
    simp [pairTree_single]
termination_by xs.length
decreasing_by
  rw [pairMap_length]
  exact adderStageCount_lt _ h1

/-! ### Pure tree-type reduction and the finest binary point -/

/-- Output types of one drawn stage (a delayed odd operand keeps its type). -/
def treeStageTy : List Ty → List Ty := pairMap addFullTy id

/-- Output type of the whole drawn tree. -/
def treeFixedTyList : List Ty → Ty := pairTree addFullTy id { w := 0 }

/-- Output type of the drawn tree on `N` input types (independent of the data values). -/
def treeFixedTy {N : ℕ} (tys : Fin N → Ty) : Ty := treeFixedTyList (List.ofFn tys)

/-- The finest (largest) binary point of a list of types. -/
def maxBpList : List Ty → ℤ
  | [] => 0
  | [t] => t.bp
  | t :: u :: ts => max t.bp (maxBpList (u :: ts))

def maxBp {N : ℕ} (tys : Fin N → Ty) : ℤ := maxBpList (List.ofFn tys)

theorem le_maxBpList (tys : List Ty) (t : Ty) (h : t ∈ tys) : t.bp ≤ maxBpList tys := by
  match tys with
  | [] => simp at h
  | [u] => simp only [List.mem_singleton] at h; subst h; simp [maxBpList]
  | u :: v :: ts =>
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · simp [maxBpList]
      · exact le_trans (le_maxBpList (v :: ts) t (by simpa using h)) (by simp [maxBpList])
termination_by tys.length

theorem maxBpList_attained (tys : List Ty) (h : 0 < tys.length) :
    ∃ t ∈ tys, t.bp = maxBpList tys := by
  match tys with
  | [] => simp at h
  | [u] => exact ⟨u, by simp, by simp [maxBpList]⟩
  | u :: v :: ts =>
      obtain ⟨t, ht, he⟩ := maxBpList_attained (v :: ts) (by simp)
      by_cases hle : u.bp ≤ maxBpList (v :: ts)
      · exact ⟨t, by simp_all, by simp [maxBpList, hle, he]⟩
      · exact ⟨u, by simp, by simp [maxBpList]; omega⟩
termination_by tys.length

theorem treeStageTy_length (tys : List Ty) :
    (treeStageTy tys).length = adderStageCount tys.length := pairMap_length _ _ _

theorem treeFixedTyList_bp (tys : List Ty) (hn : 0 < tys.length) :
    (treeFixedTyList tys).bp = maxBpList tys := by
  apply le_antisymm
  · exact pairTree_forall addFullTy id _ (fun t => t.bp ≤ maxBpList tys)
      (fun a b ha hb => by simp [addFullTy_bp, ha, hb]) (fun _ h => h) tys hn
      (le_maxBpList tys)
  · have := pairTree_exists addFullTy id { w := 0 } (fun t => t.bp ≤ maxBpList tys)
      (fun t => t.bp = maxBpList tys)
      (fun a b ha hb => by simp [addFullTy_bp, ha, hb]) (fun _ h => h)
      (fun a b (ha : a.bp ≤ maxBpList tys) (hb : b.bp ≤ maxBpList tys)
          (hab : a.bp = maxBpList tys ∨ b.bp = maxBpList tys) => by
        simp only [addFullTy_bp]
        omega)
      (fun _ _ h => h) tys (le_maxBpList tys) (maxBpList_attained tys hn)
    exact le_of_eq this.symm

private theorem arith_ne_signed (a : Arith) : a ≠ .signed ↔ a = .unsigned := by
  cases a <;> simp

theorem treeFixedTyList_signed_iff (tys : List Ty) (hn : 0 < tys.length) :
    (treeFixedTyList tys).arith = .signed ↔ ∃ t ∈ tys, t.arith = .signed := by
  constructor
  · intro h
    by_contra hc
    simp only [not_exists, not_and] at hc
    have hu := pairTree_forall addFullTy id { w := 0 } (fun t => t.arith = .unsigned)
      (fun a b (ha : a.arith = .unsigned) (hb : b.arith = .unsigned) => by
        simp [addFullTy_arith, ha, hb]) (fun _ h => h)
      tys hn (fun t ht => (arith_ne_signed _).mp (hc t ht))
    change (treeFixedTyList tys).arith = .unsigned at hu
    rw [hu] at h
    cases h
  · intro h
    exact pairTree_exists addFullTy id { w := 0 } (fun _ => True) (fun t => t.arith = .signed)
      (fun _ _ _ _ => trivial) (fun _ h => h)
      (fun a b _ _ (hab : a.arith = .signed ∨ b.arith = .signed) => by
        simp [addFullTy_arith, hab]) (fun _ _ h => h)
      tys (fun _ _ => trivial) h

/-- Same arithmetic type and binary point: the tree adds one bit per drawn stage to the first
(widest) operand. -/
theorem treeFixedTyList_same_format (A : Arith) (bp : ℤ) (W : ℕ) (tys : List Ty)
    (hn : 0 < tys.length)
    (hf : ∀ t ∈ tys, t.arith = A ∧ t.bp = bp ∧ t.bool = false ∧ t.w ≤ W)
    (hhead : (tys.headD { w := 0 }).w = W) :
    treeFixedTyList tys = { w := W + ceilLog2 tys.length, arith := A, bp := bp } := by
  have hpair (a b : Ty) (ha : a.arith = A ∧ a.bp = bp ∧ a.bool = false)
      (hb : b.arith = A ∧ b.bp = bp ∧ b.bool = false) :
      addFullTy a b = { w := max a.w b.w + 1, arith := A, bp := bp } := by
    obtain ⟨w₁, a₁, p₁, b₁⟩ := a
    obtain ⟨w₂, a₂, p₂, b₂⟩ := b
    simp only at ha hb
    obtain ⟨rfl, rfl, rfl⟩ := ha
    obtain ⟨rfl, rfl, rfl⟩ := hb
    exact addFullTy_same_format _ w₁ w₂ _
  by_cases h : 1 < tys.length
  · change pairTree addFullTy id _ tys = _
    rw [pairTree_step _ _ _ tys h]
    obtain ⟨a, b, rest, htys⟩ : ∃ a b rest, tys = a :: b :: rest := by
      match tys, h with
      | a :: b :: rest, _ => exact ⟨a, b, rest, rfl⟩
    have ha := hf a (by simp [htys])
    have hb := hf b (by simp [htys])
    have ih := treeFixedTyList_same_format A bp (W + 1) (pairMap addFullTy id tys)
      (by rw [pairMap_length]; exact adderStageCount_pos _ hn)
      (pairMap_forall addFullTy id _ _
        (fun x y hx hy => by
          rw [hpair x y ⟨hx.1, hx.2.1, hx.2.2.1⟩ ⟨hy.1, hy.2.1, hy.2.2.1⟩]
          simp only [true_and]
          omega)
        (fun x hx => by simp only [id]; exact ⟨hx.1, hx.2.1, hx.2.2.1, by omega⟩) _ hf)
      (by
        rw [htys]
        simp only [pairMap, List.headD_cons]
        rw [hpair a b ⟨ha.1, ha.2.1, ha.2.2.1⟩ ⟨hb.1, hb.2.1, hb.2.2.1⟩]
        rw [htys] at hhead
        simp only [List.headD_cons] at hhead
        have := hb.2.2.2
        show max a.w b.w + 1 = W + 1
        omega)
    change pairTree addFullTy id _ _ = _ at ih
    rw [ih, pairMap_length, ceilLog2_half _ h]
    simp only [adderStageCount, Ty.mk.injEq, and_true]
    omega
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by omega : tys.length = 1)
    change pairTree addFullTy id _ [a] = _
    rw [pairTree_single]
    obtain ⟨h1, h2, h3, _⟩ := hf a (by simp)
    simp only [List.headD_cons] at hhead
    obtain ⟨w, ar, b, bo⟩ := a
    simp only at h1 h2 h3 hhead
    subst h1 h2 h3 hhead
    simp [ceilLog2]
termination_by tys.length
decreasing_by
  rw [pairMap_length]
  exact adderStageCount_lt _ h

theorem length_ofFn_pos {α : Type} {N : ℕ} (f : Fin N → α) (hN : 0 < N) :
    0 < (List.ofFn f).length := by simpa using hN

theorem le_maxBp {N : ℕ} (tys : Fin N → Ty) : ∀ i : Fin N, (tys i).bp ≤ maxBp tys := fun i =>
  le_maxBpList _ _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

theorem treeFixedTy_bp {N : ℕ} (tys : Fin N → Ty) (hN : 0 < N) :
    (treeFixedTy tys).bp = maxBp tys :=
  treeFixedTyList_bp _ (length_ofFn_pos tys hN)

theorem treeFixedTy_arith_signed_iff {N : ℕ} (tys : Fin N → Ty) (hN : 0 < N) :
    (treeFixedTy tys).arith = .signed ↔ ∃ i : Fin N, (tys i).arith = .signed := by
  rw [treeFixedTy, treeFixedTyList_signed_iff _ (length_ofFn_pos tys hN)]
  constructor
  · rintro ⟨t, ht, hs⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact ⟨i, hs⟩
  · rintro ⟨i, hs⟩
    exact ⟨tys i, List.mem_ofFn.mpr ⟨i, rfl⟩, hs⟩

theorem treeFixedTy_arith_unsigned_iff {N : ℕ} (tys : Fin N → Ty) (hN : 0 < N) :
    (treeFixedTy tys).arith = .unsigned ↔ ∀ i : Fin N, (tys i).arith = .unsigned := by
  rw [← arith_ne_signed, Ne, treeFixedTy_arith_signed_iff tys hN, not_exists]
  exact forall_congr' fun i => arith_ne_signed _

theorem treeFixedTy_arith {N : ℕ} (tys : Fin N → Ty) (hN : 0 < N) :
    (treeFixedTy tys).arith = if ∃ i : Fin N, (tys i).arith = .signed then .signed else .unsigned := by
  split_ifs with h
  · exact (treeFixedTy_arith_signed_iff tys hN).mpr h
  · rw [← arith_ne_signed]
    exact fun h' => h ((treeFixedTy_arith_signed_iff tys hN).mp h')

private theorem treeFixedTy_uniform (A : Arith) {N : ℕ} (tys : Fin N → Ty) (w : ℕ) (bp : ℤ)
    (hN : 0 < N) (h : ∀ i, tys i = { w := w, arith := A, bp := bp }) :
    treeFixedTy tys = { w := w + ceilLog2 N, arith := A, bp := bp } := by
  have := treeFixedTyList_same_format A bp w (List.ofFn tys) (length_ofFn_pos tys hN)
    (fun t ht => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
      simp [h i])
    (by
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      simp [List.ofFn_succ, h 0])
  simpa [treeFixedTy] using this

theorem treeFixedTy_uniform_unsigned {N : ℕ} (tys : Fin N → Ty) (w : ℕ) (bp : ℤ) (hN : 0 < N)
    (h : ∀ i, tys i = { w := w, arith := .unsigned, bp := bp }) :
    treeFixedTy tys = { w := w + ceilLog2 N, arith := .unsigned, bp := bp } :=
  treeFixedTy_uniform .unsigned tys w bp hN h

theorem treeFixedTy_uniform_signed {N : ℕ} (tys : Fin N → Ty) (w : ℕ) (bp : ℤ) (hN : 0 < N)
    (h : ∀ i, tys i = { w := w, arith := .signed, bp := bp }) :
    treeFixedTy tys = { w := w + ceilLog2 N, arith := .signed, bp := bp } :=
  treeFixedTy_uniform .signed tys w bp hN h

theorem maxBp_uniform {N : ℕ} (tys : Fin N → Ty) (bp : ℤ) (hN : 0 < N)
    (h : ∀ i, (tys i).bp = bp) : maxBp tys = bp := by
  obtain ⟨t, ht, he⟩ := maxBpList_attained (List.ofFn tys) (length_ofFn_pos tys hN)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
  rw [maxBp, ← he, h i]

/-! ### Optional-data semantics of the drawn primitives -/

/-- The drawn `Delay` of `L` cycles on an optional stream (present only with a present current
sample; power-up value a present zero of the current type). -/
def optDelayStep (L : ℕ) (x : ℕ → Option TV) (t : ℕ) : Option TV := do
  let now ← x t
  if L ≤ t then x (t - L) else pure { now with bits := 0 }

/-- The drawn full-precision `AddSub` of latency `L` on optional streams. -/
def optAddStep (L : ℕ) (x y : ℕ → Option TV) (t : ℕ) : Option TV := do
  let vx ← x t
  let vy ← y t
  let now := Prim.addFullEval false vx vy
  if L = 0 then pure now
  else if L ≤ t then do
    let px ← x (t - L)
    let py ← y (t - L)
    pure (Prim.addFullEval false px py)
  else pure { now with bits := 0 }

/-- One drawn stage on optional streams. -/
def evalOptFixedStage (L : ℕ) : List (ℕ → Option TV) → List (ℕ → Option TV) :=
  pairMap (optAddStep L) (optDelayStep L)

/-- The whole drawn tree on optional streams. -/
def evalOptFixedTree (L : ℕ) : List (ℕ → Option TV) → ℕ → Option TV :=
  pairTree (optAddStep L) (optDelayStep L) (fun _ => none)

/-- The actual stage adder of the runner is `optAddStep` on its sampled source streams. -/
theorem runBlockStreams_addTree_opt (ins : Array (Array (Option TV))) (T L : ℕ) (beh : Bool)
    (hw : String) (a b : Array (Option TV)) (fa fb : ℕ → Option TV)
    (ha : ∀ u ≤ T, a[u]?.getD none = fa u) (hb : ∀ u ≤ T, b[u]?.getD none = fb u)
    (t : ℕ) (ht : t ≤ T) :
    ((runBlockStreams ins T (.addTree L beh hw) [a, b])[0]?.bind (·[t]?)).getD none =
      optAddStep L fa fb t := by
  have hev : ∀ x y, (Prim.addTree L beh hw).evalComb [x, y] =
      some (Prim.addFullEval false x y) := fun _ _ => rfl
  simp only [runBlockStreams, Prim.stateful, Bool.false_eq_true, ↓reduceIte, Option.pure_def,
    Option.bind_eq_bind, Prim.latency]
  simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, id]
  simp only [Array.getElem?_map, List.getElem?_toArray, List.getElem?_range,
    show t < T + 1 by omega, Option.map_some, List.getElem?_cons_zero, Option.bind_some,
    Option.getD_some]
  rw [ha t ht, hb t ht, ha (t - L) (by omega), hb (t - L) (by omega)]
  unfold optAddStep
  cases fa t <;> cases fb t <;> cases fa (t - L) <;> cases fb (t - L) <;> simp [hev]

/-- The actual odd-tail (and sync) `Delay` of the runner is `optDelayStep`. -/
theorem runBlockStreams_delay_opt (ins : Array (Array (Option TV))) (T L : ℕ) (reg : Bool)
    (a : Array (Option TV)) (fa : ℕ → Option TV) (ha : ∀ u ≤ T, a[u]?.getD none = fa u)
    (t : ℕ) (ht : t ≤ T) :
    ((runBlockStreams ins T (.delay L reg) [a])[0]?.bind (·[t]?)).getD none =
      optDelayStep L fa t := by
  simp [runBlockStreams, show t < T + 1 by omega, ha t ht, ha (t - L) (by omega), optDelayStep]

/-! ### Actual generated stages and loop on optional streams -/

/-- One actual generated stage computes `evalOptFixedStage` on arbitrary optional sources. -/
theorem adderTreeRun_stage_opt (nl : Netlist AddV) (ins : Array (Array (Option TV)))
    (T L : ℕ) (beh : Bool) (hw : String) (prev : List AddV) (cnt : ℕ)
    (node : AddV → Array (Option TV)) (hnode : AdderTreeNodeRunLaws nl ins T node)
    (fs : List (ℕ → Option TV)) (hlen : fs.length = prev.length)
    (hp : ∀ b p, (b, p) ∈ (adderStage L beh hw prev cnt).1 → nl.prim b = some p)
    (hd : ∀ w ∈ (adderStage L beh hw prev cnt).2.1, nl.driver w.dst w.dp = some (w.src, w.sp))
    (hx : ∀ i < prev.length, ∀ t ≤ T,
      (node prev[i]!)[t]?.getD none = fs.getD i (fun _ => none) t)
    (q t : ℕ) (hq : q < adderStageCount prev.length) (ht : t ≤ T) :
    (node (adderStageId prev cnt q))[t]?.getD none =
      (evalOptFixedStage L fs).getD q (fun _ => none) t := by
  have hpq : nl.prim (adderStageId prev cnt q) = some (adderStageBlock L beh hw prev cnt q).2 := by
    apply hp
    simp only [adderStage_eq, List.mem_map, List.mem_range]
    exact ⟨q, hq, rfl⟩
  have hdq (w : Wire AddV) (hw' : w ∈ adderStageWires prev cnt q) :
      nl.driver w.dst w.dp = some (w.src, w.sp) := by
    apply hd
    simp only [adderStage_eq, List.mem_flatMap, List.mem_range]
    exact ⟨q, hq, hw'⟩
  have hleft := adderStage_source_bound prev.length q hq
  have hst : (evalOptFixedStage L fs).getD q (fun _ => none) =
      if q < fs.length / 2 then
        optAddStep L (fs.getD (2 * q) (fun _ => none)) (fs.getD (2 * q + 1) (fun _ => none))
      else optDelayStep L (fs.getD (2 * q) (fun _ => none)) :=
    pairMap_getD _ _ _ fs q (by rw [hlen]; exact hq)
  rw [hst, hlen]
  by_cases ha : q < prev.length / 2
  · have hright := adderStage_second_source_bound prev.length q ha
    have hda := hdq ⟨prev[2*q]!, 1, .addr (cnt+q+1), 1⟩ (by simp [adderStageWires, ha])
    have hdb := hdq ⟨prev[2*q+1]!, 1, .addr (cnt+q+1), 2⟩ (by simp [adderStageWires, ha])
    simp only [adderStageBlock, adderStageId, ha, ↓reduceIte] at hpq ⊢
    rw [hnode.add _ _ _ _ _ _ hpq hda hdb t ht]
    exact runBlockStreams_addTree_opt ins T L beh hw _ _ _ _ (hx _ hleft) (hx _ hright) t ht
  · have hda := hdq ⟨prev[2*q]!, 1, .dly (cnt+q+1), 1⟩ (by simp [adderStageWires, ha])
    simp only [adderStageBlock, adderStageId, ha, ↓reduceIte] at hpq ⊢
    rw [hnode.delay _ _ _ _ hpq hda t ht]
    exact runBlockStreams_delay_opt ins T L true _ _ (hx _ hleft) t ht

/-- Induction over the very while-loop stages of the generated drawing, on optional data. -/
theorem adderTreeRun_loop_opt (nl : Netlist AddV) (ins : Array (Array (Option TV)))
    (T L : ℕ) (first beh : Bool) (hw : String) (s : AdderTreeState)
    (hs : 0 < s.2.2.1.length) (node : AddV → Array (Option TV))
    (hnode : AdderTreeNodeRunLaws nl ins T node)
    (fs : List (ℕ → Option TV)) (hlen : fs.length = s.2.2.1.length)
    (hp : ∀ b p, (b, p) ∈ (adderTreeLoop L first beh hw s).1 → nl.prim b = some p)
    (hd : ∀ w ∈ (adderTreeLoop L first beh hw s).2.1, nl.driver w.dst w.dp = some (w.src, w.sp))
    (hx : ∀ i < s.2.2.1.length, ∀ t ≤ T,
      (node s.2.2.1[i]!)[t]?.getD none = fs.getD i (fun _ => none) t)
    (t : ℕ) (ht : t ≤ T) :
    (node (adderTreeLoop L first beh hw s).2.2.1[0]!)[t]?.getD none = evalOptFixedTree L fs t := by
  by_cases hn : 1 < s.2.2.1.length
  · let next := adderTreeAdvance L first beh hw s
    have hloop : adderTreeLoop L first beh hw s = adderTreeLoop L first beh hw next := by
      rw [adderTreeLoop]
      simp only [hn, ↓reduceDIte]
      rfl
    have hnext : next.2.2.1.length = adderStageCount s.2.2.1.length :=
      adderTreeAdvance_length _ _ _ _ _
    have hpos : 0 < next.2.2.1.length := by rw [hnext]; exact adderStageCount_pos _ hs
    let ys := evalOptFixedStage L fs
    have hlen' : ys.length = next.2.2.1.length := by
      simp only [ys, evalOptFixedStage, pairMap_length, hlen, hnext]
    have hp' := hp
    have hd' := hd
    rw [hloop] at hp' hd'
    have hsource : ∀ i < next.2.2.1.length, ∀ t ≤ T,
        (node next.2.2.1[i]!)[t]?.getD none = ys.getD i (fun _ => none) t := by
      intro i hi t ht
      have hi' : i < adderStageCount s.2.2.1.length := by simpa [hnext] using hi
      have hbmem (b : AddV) (p : Prim)
          (hb : (b, p) ∈ (adderStage L (if s.2.2.2.2+1 = 1 then first else beh) hw
            s.2.2.1 s.2.2.2.1).1) :
          (b, p) ∈ (adderTreeLoop L first beh hw next).1 := by
        obtain ⟨extra, he⟩ := adderTreeLoop_blocks L first beh hw next
        rw [he]
        exact List.mem_append_left _ (List.mem_append_right _ hb)
      have hwmem (w : Wire AddV)
          (hw' : w ∈ (adderStage L (if s.2.2.2.2+1 = 1 then first else beh) hw
            s.2.2.1 s.2.2.2.1).2.1) :
          w ∈ (adderTreeLoop L first beh hw next).2.1 := by
        obtain ⟨extra, he⟩ := adderTreeLoop_wires L first beh hw next
        rw [he]
        exact List.mem_append_left _ (List.mem_append_right _ hw')
      have h := adderTreeRun_stage_opt nl ins T L (if s.2.2.2.2+1 = 1 then first else beh) hw
        s.2.2.1 s.2.2.2.1 node hnode fs hlen
        (fun b p hb => hp' b p (hbmem b p hb))
        (fun w hw' => hd' w (hwmem w hw')) hx i t hi' ht
      simpa [next, adderTreeAdvance, adderStage_eq, List.getElem?_range, hi'] using h
    have h := adderTreeRun_loop_opt nl ins T L first beh hw next hpos node hnode ys hlen'
      hp' hd' hsource t ht
    rw [hloop]
    have hfinish : evalOptFixedTree L fs = evalOptFixedTree L ys :=
      pairTree_step _ _ _ fs (by omega)
    rw [hfinish]
    exact h
  · have hone : s.2.2.1.length = 1 := by omega
    rw [adderTreeLoop]
    simp only [hn, ↓reduceDIte]
    rw [hx 0 (by omega) t ht]
    obtain ⟨f, hf⟩ := List.length_eq_one_iff.mp (hlen.trans hone)
    subst hf
    simp [evalOptFixedTree, pairTree_single]
termination_by s.2.2.1.length
decreasing_by
  rw [adderTreeAdvance_length]
  exact adderStageCount_lt _ hn

private theorem atf_inport_sample (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (ins : Array ATRStream) (T : ℕ) (b : AddV) (k t : ℕ)
    (hp : (adderTreeDrawing N L first impl).prim b = some (.inport k)) (ht : t ≤ T) :
    (adderTreeRunNodeStream N L first impl ins T b)[t]?.getD none =
      (ins[k-1]?.bind (·[t]?)).getD none := by
  have he := adderTreeRunNode_equation N L first impl hN ins T b (.inport k) hp []
    (by simp [Prim.arity]) (by simp)
  rw [adderTreeRunNodeStream_sample, he]
  simp [runBlockStreams, show t < T+1 by omega]

private theorem atf_outport_sample (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (ins : Array ATRStream) (T : ℕ) (b a : AddV) (k t : ℕ)
    (hp : (adderTreeDrawing N L first impl).prim b = some (.outport k))
    (hd : (adderTreeDrawing N L first impl).driver b 1 = some (a, 1)) :
    (adderTreeRunNodeStream N L first impl ins T b)[t]?.getD none =
      (adderTreeRunNodeStream N L first impl ins T a)[t]?.getD none := by
  have he := adderTreeRunNode_equation N L first impl hN ins T b (.outport k) hp [a]
    (by simp [Prim.arity]) (by
      intro j hj
      have hj' : j = 0 := by simp at hj; omega
      subst j
      simpa using hd)
  rw [adderTreeRunNodeStream_sample, he]
  simp [runBlockStreams]

/-- The actual final data node is the optional-data tree of the supplied lanes. -/
theorem adderTreeRunNode_data_opt (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (ins : Array ATRStream) (T t : ℕ) (ht : t ≤ T) :
    (adderTreeRunNodeStream N L first impl ins T .dout)[t]?.getD none =
      evalOptFixedTree L ((List.range N).map fun i => fun u => (ins[i+1]?.bind (·[u]?)).getD none)
        t := by
  let nl := adderTreeDrawing N L first impl
  let s := adderTreeInitial N L
  let first' := if impl = "on" then true else first
  let beh := decide (impl = "Behavioral")
  let hw := if impl = "Behavioral" then "Fabric" else impl
  let node := adderTreeRunNodeStream N L first impl ins T
  let fs : List (ℕ → Option TV) :=
    (List.range N).map fun i => fun u => (ins[i+1]?.bind (·[u]?)).getD none
  have hp (b : AddV) (p : Prim) (hb : (b, p) ∈ (adderTreeLoop L first' beh hw s).1) :
      nl.prim b = some p := adderTreeDrawing_prim N L first impl b p hb
  have hd (w : Wire AddV) (hw' : w ∈ (adderTreeLoop L first' beh hw s).2.1) :
      nl.driver w.dst w.dp = some (w.src, w.sp) :=
    adderTreeDrawing_driver N L first impl w (List.mem_append_left _ hw')
  have hin (i : ℕ) (hi : i < s.2.2.1.length) (u : ℕ) (hu : u ≤ T) :
      (node s.2.2.1[i]!)[u]?.getD none = fs.getD i (fun _ => none) u := by
    have hi' : i < N := by simpa [s, adderTreeInitial] using hi
    have he := adderTreeRunNode_input N L first impl hN ins T i u hi' hu
    simpa [s, adderTreeInitial, List.getElem?_range, hi', node, fs] using he
  have he := adderTreeRun_loop_opt nl ins T L first' beh hw s
    (by simpa [s, adderTreeInitial] using hN) node (adderTreeRunNode_laws N L first impl hN ins T)
    fs (by simp [fs, s, adderTreeInitial]) hp hd hin t ht
  have hpo : nl.prim .dout = some (.outport 2) :=
    adderTreeDrawing_prim N L first impl _ _
      (adderTreeDrawing_initial_block N L first impl _ (by simp [adderTreeInitial]))
  have hdo : nl.driver .dout 1 = some ((adderTreeLoop L first' beh hw s).2.2.1[0]!, 1) :=
    adderTreeDrawing_driver N L first impl
      ⟨(adderTreeLoop L first' beh hw s).2.2.1[0]!, 1, .dout, 1⟩
      (by simp [adderTreeDrawing, s, first', beh, hw])
  change (node .dout)[t]?.getD none = _
  rw [atf_outport_sample N L first impl hN ins T .dout
    (adderTreeLoop L first' beh hw s).2.2.1[0]! 2 t hpo hdo]
  exact he

/-- The actual sync output is the drawn `stages * latency` delay of the optional sync lane. -/
theorem adderTreeRunNode_sync_opt (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (ins : Array ATRStream) (T t : ℕ) (ht : t ≤ T) :
    (adderTreeRunNodeStream N L first impl ins T .syncOut)[t]?.getD none =
      optDelayStep (ceilLog2 N * L) (fun u => (ins[0]?.bind (·[u]?)).getD none) t := by
  let nl := adderTreeDrawing N L first impl
  let node := adderTreeRunNodeStream N L first impl ins T
  have hp (b : AddV) (p : Prim) (h : (b, p) ∈ (adderTreeInitial N L).1) : nl.prim b = some p :=
    adderTreeDrawing_prim N L first impl b p (adderTreeDrawing_initial_block N L first impl _ h)
  have hd (w : Wire AddV) (h : w ∈ (adderTreeInitial N L).2.1) :
      nl.driver w.dst w.dp = some (w.src, w.sp) :=
    adderTreeDrawing_driver N L first impl w (adderTreeDrawing_initial_wire N L first impl _ h)
  have hs (u : ℕ) (hu : u ≤ T) :
      (node .sync)[u]?.getD none = (ins[0]?.bind (·[u]?)).getD none := by
    simpa [node] using atf_inport_sample N L first impl hN ins T .sync 1 u
      (hp .sync (.inport 1) (by simp [adderTreeInitial])) hu
  have he := adderTreeRunNode_equation N L first impl hN ins T .syncDelay
    (.delay (ceilLog2 N * L) true) (hp .syncDelay _ (by simp [adderTreeInitial])) [.sync]
    (by simp [Prim.arity]) (by
      intro j hj
      have hj' : j = 0 := by simp at hj; omega
      subst j
      simpa using hd ⟨.sync, 1, .syncDelay, 1⟩ (by simp [adderTreeInitial]))
  have hdelay : (node .syncDelay)[t]?.getD none =
      optDelayStep (ceilLog2 N * L) (fun u => (ins[0]?.bind (·[u]?)).getD none) t := by
    rw [adderTreeRunNodeStream_sample, he]
    exact runBlockStreams_delay_opt ins T (ceilLog2 N * L) true (node .sync) _ hs t ht
  change (node .syncOut)[t]?.getD none = _
  rw [atf_outport_sample N L first impl hN ins T .syncOut .syncDelay 1 t
    (hp .syncOut _ (by simp [adderTreeInitial]))
    (hd ⟨.syncDelay, 1, .syncOut, 1⟩ (by simp [adderTreeInitial]))]
  exact hdelay

/-! ### Exact optional-data semantics of the actual `Netlist.sem` / `Netlist.run` -/

/-- **Arbitrary optional data.** For every input count, latency, implementation flags and every
finite optional input array, both physical outputs of the actual generated library semantics are
exactly the optional-data tree and the delayed optional sync lane. -/
theorem adderTree_sem_optional_exact (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (fuel : ℕ) (ins : Array ATRStream) (T t : ℕ) (ht : t ≤ T) :
    ((Netlist.sem fuel (adderTree (adderTreeParams N L first impl)) ins T)[1]?.bind
        (·[t]?)).getD none =
      evalOptFixedTree L
        ((List.range N).map fun i => fun u => (ins[i+1]?.bind (·[u]?)).getD none) t ∧
    ((Netlist.sem fuel (adderTree (adderTreeParams N L first impl)) ins T)[0]?.bind
        (·[t]?)).getD none =
      optDelayStep (ceilLog2 N * L) (fun u => (ins[0]?.bind (·[u]?)).getD none) t := by
  rw [adderTree_sem N L first impl hN fuel ins T]
  exact ⟨by simpa using adderTreeRunNode_data_opt N L first impl hN ins T t ht,
    by simpa using adderTreeRunNode_sync_opt N L first impl hN ins T t ht⟩

/-- The same exact optional-data semantics on `nl.run` of the returned netlist. -/
theorem adderTree_run_optional_exact (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (nl : Netlist AddV) (hg : adderTree (adderTreeParams N L first impl) = .ok nl)
    (ins : Array ATRStream) (T t : ℕ) (ht : t ≤ T) :
    ((nl.run ins T)[1]?.bind (·[t]?)).getD none =
      evalOptFixedTree L
        ((List.range N).map fun i => fun u => (ins[i+1]?.bind (·[u]?)).getD none) t ∧
    ((nl.run ins T)[0]?.bind (·[t]?)).getD none =
      optDelayStep (ceilLog2 N * L) (fun u => (ins[0]?.bind (·[u]?)).getD none) t := by
  rw [adderTree_run N L first impl hN nl hg ins T]
  exact ⟨by simpa using adderTreeRunNode_data_opt N L first impl hN ins T t ht,
    by simpa using adderTreeRunNode_sync_opt N L first impl hN ins T t ht⟩

/-! ### Exact presence -/

theorem optDelayStep_isSome (L : ℕ) (x : ℕ → Option TV) (t : ℕ) :
    (optDelayStep L x t).isSome ↔ (x t).isSome ∧ (L ≤ t → (x (t - L)).isSome) := by
  unfold optDelayStep
  cases x t <;> by_cases hL : L ≤ t <;> simp [hL]

theorem optAddStep_isSome (L : ℕ) (x y : ℕ → Option TV) (t : ℕ) :
    (optAddStep L x y t).isSome ↔
      ((x t).isSome ∧ (y t).isSome) ∧ (L ≤ t → (x (t - L)).isSome ∧ (y (t - L)).isSome) := by
  unfold optAddStep
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · cases x t <;> cases y t <;> simp
  · cases x t <;> cases y t <;> by_cases hL : L ≤ t <;>
      cases x (t - L) <;> cases y (t - L) <;> simp [hL, show L ≠ 0 by omega]

/-- Presence through `d` more drawn stages: all the samples `t - k*L` for `k ≤ d`. -/
private theorem pres_step (L d t : ℕ) (p q : ℕ → Prop)
    (hpq : ∀ u, p u ↔ q u ∧ (L ≤ u → q (u - L))) :
    (∀ k ≤ d, k * L ≤ t → p (t - k * L)) ↔ (∀ k ≤ d + 1, k * L ≤ t → q (t - k * L)) := by
  constructor
  · intro h k hk hkt
    rcases Nat.lt_or_ge k (d + 1) with hk' | hk'
    · exact ((hpq _).mp (h k (by omega) hkt)).1
    · have hkd : k = d + 1 := by omega
      subst hkd
      have e : (d + 1) * L = d * L + L := by ring
      rw [e] at hkt ⊢
      have := ((hpq _).mp (h d le_rfl (by omega))).2 (by omega)
      rwa [show t - d * L - L = t - (d * L + L) by omega] at this
  · intro h k hk hkt
    refine (hpq _).mpr ⟨h k (by omega) hkt, fun hl => ?_⟩
    have e : (k + 1) * L = k * L + L := by ring
    have := h (k + 1) (by omega) (by rw [e]; omega)
    rwa [e, show t - (k * L + L) = t - k * L - L by omega] at this

/-- Exact presence of the optional-data tree: every lane must be present at each of the
`ceilLog2 n + 1` sample times `t - k*L` that reach the output (current input included). -/
theorem evalOptFixedTree_pres (L : ℕ) (fs : List (ℕ → Option TV)) (hn : 0 < fs.length)
    (d t : ℕ) :
    (∀ k ≤ d, k * L ≤ t → (evalOptFixedTree L fs (t - k * L)).isSome) ↔
      ∀ f ∈ fs, ∀ k ≤ d + ceilLog2 fs.length, k * L ≤ t → (f (t - k * L)).isSome := by
  by_cases h : 1 < fs.length
  · have hst : evalOptFixedTree L fs = evalOptFixedTree L (evalOptFixedStage L fs) :=
      pairTree_step _ _ _ fs h
    rw [hst, evalOptFixedTree_pres L (evalOptFixedStage L fs)
      (by rw [evalOptFixedStage, pairMap_length]; exact adderStageCount_pos _ hn) d t]
    rw [evalOptFixedStage, pairMap_length, ceilLog2_half _ h]
    have := pairMap_forall_iff (optAddStep L) (optDelayStep L)
      (fun f => ∀ k ≤ d + ceilLog2 fs.length - 1 + 1, k * L ≤ t → (f (t - k * L)).isSome)
      (fun f => ∀ k ≤ d + ceilLog2 (adderStageCount fs.length), k * L ≤ t →
        (f (t - k * L)).isSome)
      (fun a b => by
        rw [ceilLog2_half _ h, show d + (ceilLog2 (fs.length / 2 + fs.length % 2) + 1) - 1 + 1 =
          d + ceilLog2 (adderStageCount fs.length) + 1 by simp [adderStageCount]]
        rw [pres_step L _ t _ _ (fun u => optAddStep_isSome L a b u)]
        constructor
        · intro hab
          exact ⟨fun k hk hkt => (hab k hk hkt).1, fun k hk hkt => (hab k hk hkt).2⟩
        · intro hab k hk hkt
          exact ⟨hab.1 k hk hkt, hab.2 k hk hkt⟩)
      (fun a => by
        rw [ceilLog2_half _ h, show d + (ceilLog2 (fs.length / 2 + fs.length % 2) + 1) - 1 + 1 =
          d + ceilLog2 (adderStageCount fs.length) + 1 by simp [adderStageCount]]
        exact pres_step L _ t _ _ (fun u => optDelayStep_isSome L a u)) fs
    rw [ceilLog2_half _ h] at this
    simpa [adderStageCount, Nat.add_assoc] using this
  · obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp (by omega : fs.length = 1)
    simp [evalOptFixedTree, pairTree_single, ceilLog2]
termination_by fs.length
decreasing_by
  rw [evalOptFixedStage, pairMap_length]
  exact adderStageCount_lt _ h

theorem evalOptFixedTree_isSome (L : ℕ) (fs : List (ℕ → Option TV)) (hn : 0 < fs.length)
    (t : ℕ) :
    (evalOptFixedTree L fs t).isSome ↔
      ∀ f ∈ fs, ∀ k ≤ ceilLog2 fs.length, k * L ≤ t → (f (t - k * L)).isSome := by
  have := evalOptFixedTree_pres L fs hn 0 t
  simp only [Nat.le_zero, forall_eq, zero_mul, Nat.sub_zero, zero_add, Nat.zero_le,
    forall_const] at this
  exact this

private theorem lanes_forall (N : ℕ) (F : ℕ → ℕ → Option TV) (P : (ℕ → Option TV) → Prop) :
    (∀ f ∈ (List.range N).map F, P f) ↔ ∀ i : Fin N, P (F i) := by
  simp only [List.forall_mem_map, List.mem_range]
  exact ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i, hi⟩⟩

/-- **Exact presence** on the actual returned netlist, for every latency (for `L = 0` the
condition is just presence of every current lane sample). -/
theorem adderTree_run_optional_presence_iff (N L : ℕ) (first : Bool) (impl : String)
    (hN : 0 < N) (nl : Netlist AddV) (hg : adderTree (adderTreeParams N L first impl) = .ok nl)
    (ins : Array ATRStream) (T t : ℕ) (ht : t ≤ T) :
    ((((nl.run ins T)[1]?.bind (·[t]?)).getD none).isSome ↔
      ∀ i : Fin N, ∀ k ≤ ceilLog2 N, k * L ≤ t →
        ((ins[i.val+1]?.bind (·[t - k * L]?)).getD none).isSome) ∧
    ((((nl.run ins T)[0]?.bind (·[t]?)).getD none).isSome ↔
      ((ins[0]?.bind (·[t]?)).getD none).isSome ∧
        (ceilLog2 N * L ≤ t → ((ins[0]?.bind (·[t - ceilLog2 N * L]?)).getD none).isSome)) := by
  obtain ⟨hd, hs⟩ := adderTree_run_optional_exact N L first impl hN nl hg ins T t ht
  rw [hd, hs, optDelayStep_isSome, evalOptFixedTree_isSome L _ (by simpa using hN),
    List.length_map, List.length_range]
  exact ⟨lanes_forall N (fun i u => (ins[i+1]?.bind (·[u]?)).getD none)
    (fun f => ∀ k ≤ ceilLog2 N, k * L ≤ t → (f (t - k * L)).isSome), Iff.rfl⟩

/-- Exact presence on the actual library semantics `Netlist.sem`. -/
theorem adderTree_sem_optional_presence_iff (N L : ℕ) (first : Bool) (impl : String)
    (hN : 0 < N) (fuel : ℕ) (ins : Array ATRStream) (T t : ℕ) (ht : t ≤ T) :
    ((((Netlist.sem fuel (adderTree (adderTreeParams N L first impl)) ins T)[1]?.bind
        (·[t]?)).getD none).isSome ↔
      ∀ i : Fin N, ∀ k ≤ ceilLog2 N, k * L ≤ t →
        ((ins[i.val+1]?.bind (·[t - k * L]?)).getD none).isSome) ∧
    ((((Netlist.sem fuel (adderTree (adderTreeParams N L first impl)) ins T)[0]?.bind
        (·[t]?)).getD none).isSome ↔
      ((ins[0]?.bind (·[t]?)).getD none).isSome ∧
        (ceilLog2 N * L ≤ t → ((ins[0]?.bind (·[t - ceilLog2 N * L]?)).getD none).isSome)) := by
  rw [adderTree_generate N L first impl hN]
  exact adderTree_run_optional_presence_iff N L first impl hN _
    (adderTree_generate N L first impl hN) ins T t ht

/-- An absent lane sample at any of the reaching times `t - k*L` (`k ≤ ceilLog2 N`) makes the
actual data output absent at `t`. -/
theorem adderTree_optional_none_poisons (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (nl : Netlist AddV) (hg : adderTree (adderTreeParams N L first impl) = .ok nl)
    (ins : Array ATRStream) (T t : ℕ) (ht : t ≤ T) (i : Fin N) (k : ℕ) (hk : k ≤ ceilLog2 N)
    (hkt : k * L ≤ t) (hnone : (ins[i.val+1]?.bind (·[t - k * L]?)).getD none = none) :
    ((nl.run ins T)[1]?.bind (·[t]?)).getD none = none := by
  have h := (adderTree_run_optional_presence_iff N L first impl hN nl hg ins T t ht).1
  rw [← Option.not_isSome_iff_eq_none]
  intro hs
  have := h.mp hs i k hk hkt
  rw [hnone] at this
  simp at this

/-- **Current-sample poisoning.** Even once the pipeline is full (`ceilLog2 N * L ≤ t`, any
`L`, in particular `0 < L`), an absent *current* sample on any lane makes the actual data output
absent: the drawn registered adders and odd-tail delays gate on their current inputs. -/
theorem adderTree_optional_current_none_poisons (N L : ℕ) (first : Bool) (impl : String)
    (hN : 0 < N) (nl : Netlist AddV) (hg : adderTree (adderTreeParams N L first impl) = .ok nl)
    (ins : Array ATRStream) (T t : ℕ) (ht : t ≤ T) (i : Fin N)
    (hnone : (ins[i.val+1]?.bind (·[t]?)).getD none = none) :
    ((nl.run ins T)[1]?.bind (·[t]?)).getD none = none :=
  adderTree_optional_none_poisons N L first impl hN nl hg ins T t ht i 0 (Nat.zero_le _)
    (by simp) (by simpa using hnone)

/-! ### General fixed-point full-domain contracts -/

/-- On cycles `0..T`, `f` carries fitted words of the fixed type `ty` whose values aligned to
binary point `B` are `g` delayed by `D` cycles (a present zero during startup). -/
def FixedRep (T : ℕ) (B : ℤ) (ty : Ty) (D : ℕ) (g : ℕ → ℤ) (f : ℕ → Option TV) : Prop :=
  ∀ t ≤ T, ∃ v, f t = some v ∧ v.ty = ty ∧ FixedFitted v ∧
    v.val * 2 ^ (B - ty.bp).toNat = if D ≤ t then g (t - D) else 0

theorem FixedRep.delay {T : ℕ} {B : ℤ} {ty : Ty} {D : ℕ} {g : ℕ → ℤ} {f : ℕ → Option TV}
    (h : FixedRep T B ty D g f) (L : ℕ) : FixedRep T B ty (D + L) g (optDelayStep L f) := by
  intro t ht
  obtain ⟨v, hv, hty, hfit, _⟩ := h t ht
  by_cases hL : L ≤ t
  · obtain ⟨v', hv', hty', hfit', hval'⟩ := h (t - L) (by omega)
    refine ⟨v', by simp [optDelayStep, hv, hL, hv'], hty', hfit', ?_⟩
    rw [hval']
    by_cases hD : D + L ≤ t
    · simp [show D ≤ t - L by omega, hD, show t - L - D = t - (D + L) by omega]
    · simp [show ¬ D ≤ t - L by omega, hD]
  · refine ⟨{ v with bits := 0 }, by simp [optDelayStep, hv, hL], hty, hfit.zero_fitted.1, ?_⟩
    rw [hfit.zero_fitted.2]
    simp [show ¬ D + L ≤ t by omega]

theorem FixedRep.add {T : ℕ} {B : ℤ} {tx ty : Ty} {D : ℕ} {gx gy : ℕ → ℤ}
    {fx fy : ℕ → Option TV} (hx : FixedRep T B tx D gx fx) (hy : FixedRep T B ty D gy fy)
    (hbx : tx.bp ≤ B) (hby : ty.bp ≤ B) (L : ℕ) :
    FixedRep T B (addFullTy tx ty) (D + L) (fun s => gx s + gy s) (optAddStep L fx fy) := by
  have key : ∀ u ≤ T, ∃ vx vy, fx u = some vx ∧ fy u = some vy ∧
      (Prim.addFullEval false vx vy).ty = addFullTy tx ty ∧
      FixedFitted (Prim.addFullEval false vx vy) ∧
      (Prim.addFullEval false vx vy).val * 2 ^ (B - (addFullTy tx ty).bp).toNat =
        (if D ≤ u then gx (u - D) else 0) + (if D ≤ u then gy (u - D) else 0) := by
    intro u hu
    obtain ⟨vx, hvx, htx, hfx, hgx⟩ := hx u hu
    obtain ⟨vy, hvy, hty, hfy, hgy⟩ := hy u hu
    refine ⟨vx, vy, hvx, hvy, by rw [addFullEval_ty, htx, hty], addFullEval_fitted_any _ _, ?_⟩
    have hs := addFullEval_scaled_sum vx vy B (by rw [htx, hty]; exact max_le hbx hby) hfx hfy
    rw [addFullEval_ty, htx, hty] at hs
    rw [hs, ← hgx, ← hgy]
  intro t ht
  obtain ⟨vx, vy, hvx, hvy, hty, hfit, hval⟩ := key t ht
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · refine ⟨Prim.addFullEval false vx vy, by simp [optAddStep, hvx, hvy], hty, hfit, ?_⟩
    rw [hval]
    by_cases hD : D ≤ t <;> simp [hD]
  · by_cases hL : L ≤ t
    · obtain ⟨px, py, hpx, hpy, hty', hfit', hval'⟩ := key (t - L) (by omega)
      refine ⟨Prim.addFullEval false px py,
        by simp [optAddStep, hvx, hvy, hpx, hpy, hL, show L ≠ 0 by omega], hty', hfit', ?_⟩
      rw [hval']
      by_cases hD : D + L ≤ t
      · simp [show D ≤ t - L by omega, hD, show t - L - D = t - (D + L) by omega]
      · simp [show ¬ D ≤ t - L by omega, hD]
    · refine ⟨{ Prim.addFullEval false vx vy with bits := 0 },
        by simp [optAddStep, hvx, hvy, hL, show L ≠ 0 by omega], hty, hfit.zero_fitted.1, ?_⟩
      rw [hfit.zero_fitted.2]
      simp [show ¬ D + L ≤ t by omega]

/-- A lane of the tree with its type, aligned integer signal, and optional stream. -/
abbrev FixedLane := Ty × (ℕ → ℤ) × (ℕ → Option TV)

def fixedLaneAdd (L : ℕ) (a b : FixedLane) : FixedLane :=
  (addFullTy a.1 b.1, fun s => a.2.1 s + b.2.1 s, optAddStep L a.2.2 b.2.2)

def fixedLaneDelay (L : ℕ) (a : FixedLane) : FixedLane := (a.1, a.2.1, optDelayStep L a.2.2)

def fixedLaneTree (L : ℕ) : List FixedLane → FixedLane :=
  pairTree (fixedLaneAdd L) (fixedLaneDelay L) ({ w := 0 }, fun _ => 0, fun _ => none)

def FixedLaneOk (T : ℕ) (B : ℤ) (D : ℕ) (z : FixedLane) : Prop :=
  z.1.bp ≤ B ∧ FixedRep T B z.1 D z.2.1 z.2.2

theorem fixedLaneTree_ok (T : ℕ) (B : ℤ) (L : ℕ) (zs : List FixedLane) (hn : 0 < zs.length)
    (D : ℕ) (h : ∀ z ∈ zs, FixedLaneOk T B D z) :
    FixedLaneOk T B (D + ceilLog2 zs.length * L) (fixedLaneTree L zs) := by
  by_cases h1 : 1 < zs.length
  · have hst : fixedLaneTree L zs = fixedLaneTree L (pairMap (fixedLaneAdd L) (fixedLaneDelay L) zs) :=
      pairTree_step _ _ _ zs h1
    have ih := fixedLaneTree_ok T B L (pairMap (fixedLaneAdd L) (fixedLaneDelay L) zs)
      (by rw [pairMap_length]; exact adderStageCount_pos _ hn) (D + L)
      (pairMap_forall _ _ _ _
        (fun a b ha hb => ⟨by simp only [fixedLaneAdd, addFullTy_bp]; exact max_le ha.1 hb.1,
          FixedRep.add ha.2 hb.2 ha.1 hb.1 L⟩)
        (fun a ha => ⟨ha.1, FixedRep.delay ha.2 L⟩) zs h)
    rw [hst, ceilLog2_half _ h1]
    rw [pairMap_length] at ih
    have e : D + (ceilLog2 (zs.length / 2 + zs.length % 2) + 1) * L =
        D + L + ceilLog2 (adderStageCount zs.length) * L := by
      simp only [adderStageCount]; ring
    rw [e]
    exact ih
  · obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp (by omega : zs.length = 1)
    simpa [fixedLaneTree, pairTree_single, ceilLog2] using h z (by simp)
termination_by zs.length
decreasing_by
  rw [pairMap_length]
  exact adderStageCount_lt _ h1

theorem fixedLaneTree_ty (L : ℕ) (zs : List FixedLane) :
    (fixedLaneTree L zs).1 = treeFixedTyList (zs.map (·.1)) :=
  pairTree_map (fixedLaneAdd L) (fixedLaneDelay L) addFullTy id (fun z : FixedLane => z.1)
    (fun _ _ => rfl) (fun _ => rfl) _ _ rfl zs

theorem fixedLaneTree_stream (L : ℕ) (zs : List FixedLane) :
    (fixedLaneTree L zs).2.2 = evalOptFixedTree L (zs.map (·.2.2)) :=
  pairTree_map (fixedLaneAdd L) (fixedLaneDelay L) (optAddStep L) (optDelayStep L)
    (fun z : FixedLane => z.2.2) (fun _ _ => rfl) (fun _ => rfl) _ _ rfl zs

theorem fixedLaneTree_signal (L : ℕ) (zs : List FixedLane) (hn : 0 < zs.length) (s : ℕ) :
    (fixedLaneTree L zs).2.1 s = (zs.map fun z => z.2.1 s).sum :=
  pairTree_sum (fixedLaneAdd L) (fixedLaneDelay L) _ (fun z : FixedLane => z.2.1 s)
    (fun _ _ => rfl) (fun _ => rfl) zs hn

/-- Exact aligned sum of one input frame at the finest binary point `maxBp tys`. -/
def generalFrameSum (N : ℕ) (tys : Fin N → Ty) (x : Fin N → ℕ → ℕ) (s : ℕ) : ℤ :=
  ∑ i : Fin N, (⟨tys i, x i s⟩ : TV).val * 2 ^ (maxBp tys - (tys i).bp).toNat

/-- The specified physical data word: the delayed exact frame sum in the tree type. -/
def generalFixedWord (N L : ℕ) (tys : Fin N → Ty) (x : Fin N → ℕ → ℕ) (t : ℕ) : TV :=
  ⟨treeFixedTy tys, toBits (treeFixedTy tys).w
    (if ceilLog2 N * L ≤ t then generalFrameSum N tys x (t - ceilLog2 N * L) else 0)⟩

theorem ofFn_val_eq_map_range {α : Type} (N : ℕ) (F : ℕ → α) :
    List.ofFn (fun i : Fin N => F i) = (List.range N).map F := by
  apply List.ext_getElem <;> simp

/-- Pure tree theorem: on present fitted lanes of arbitrary types, the optional-data tree is
present with the tree type, fitted, and decodes to the delayed exact aligned frame sum. -/
theorem evalOptFixedTree_general (N L : ℕ) (tys : Fin N → Ty) (x : Fin N → ℕ → ℕ) (T : ℕ)
    (hN : 0 < N) (hfit : ∀ i, ∀ t ≤ T, FixedFitted ⟨tys i, x i t⟩)
    (fs : Fin N → ℕ → Option TV) (hfs : ∀ i, ∀ t ≤ T, fs i t = some ⟨tys i, x i t⟩)
    (t : ℕ) (ht : t ≤ T) :
    ∃ v, evalOptFixedTree L (List.ofFn fs) t = some v ∧ v.ty = treeFixedTy tys ∧
      FixedFitted v ∧
      v.val = if ceilLog2 N * L ≤ t then generalFrameSum N tys x (t - ceilLog2 N * L) else 0 := by
  let B := maxBp tys
  let g : Fin N → ℕ → ℤ := fun i s => (⟨tys i, x i s⟩ : TV).val * 2 ^ (B - (tys i).bp).toNat
  let zs : List FixedLane := List.ofFn fun i => (tys i, g i, fs i)
  have hlen : zs.length = N := by simp [zs]
  have hok := fixedLaneTree_ok T B L zs (by omega) 0 (by
    intro z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    refine ⟨le_maxBp tys i, fun u hu => ⟨_, hfs i u hu, rfl, hfit i u hu, by simp [g]⟩⟩)
  have hty : (fixedLaneTree L zs).1 = treeFixedTy tys := by
    rw [fixedLaneTree_ty]
    simp [zs, treeFixedTy, List.map_ofFn, Function.comp_def]
  have hstr : (fixedLaneTree L zs).2.2 = evalOptFixedTree L (List.ofFn fs) := by
    rw [fixedLaneTree_stream]
    simp [zs, List.map_ofFn, Function.comp_def]
  have hsig (s : ℕ) : (fixedLaneTree L zs).2.1 s = generalFrameSum N tys x s := by
    rw [fixedLaneTree_signal L zs (by omega)]
    simp [zs, List.map_ofFn, Function.comp_def, List.sum_ofFn, generalFrameSum, g, B]
  obtain ⟨v, hv, hvty, hvfit, hval⟩ := hok.2 t ht
  rw [hlen, zero_add, hty, treeFixedTy_bp tys hN, hsig] at hval
  rw [hstr] at hv
  refine ⟨v, hv, hvty.trans hty, hvfit, ?_⟩
  simpa [B] using hval

/-- The specified word is fitted and decodes to the delayed exact aligned frame sum: the tree
type absorbs every carry and sign bit. -/
theorem general_fixed_decoded_sum (N L : ℕ) (tys : Fin N → Ty) (x : Fin N → ℕ → ℕ) (T : ℕ)
    (hN : 0 < N) (hfit : ∀ i, ∀ t ≤ T, FixedFitted ⟨tys i, x i t⟩) (t : ℕ) (ht : t ≤ T) :
    FixedFitted (generalFixedWord N L tys x t) ∧
    (generalFixedWord N L tys x t).val =
      if ceilLog2 N * L ≤ t then generalFrameSum N tys x (t - ceilLog2 N * L) else 0 := by
  obtain ⟨v, _, hty, hfv, hval⟩ := evalOptFixedTree_general N L tys x T hN hfit
    (fun i u => some ⟨tys i, x i u⟩) (fun _ _ _ => rfl) t ht
  have hv : v = generalFixedWord N L tys x t := by
    rw [hfv.eq_toBits_val, hval, hty]
    rfl
  rw [← hv]
  exact ⟨hfv, hval⟩

theorem general_fixed_out_arith (N L : ℕ) (tys : Fin N → Ty) (x : Fin N → ℕ → ℕ) (t : ℕ)
    (hN : 0 < N) :
    (generalFixedWord N L tys x t).ty.arith =
      if ∃ i : Fin N, (tys i).arith = .signed then .signed else .unsigned :=
  treeFixedTy_arith tys hN

theorem general_fixed_out_bp (N L : ℕ) (tys : Fin N → Ty) (x : Fin N → ℕ → ℕ) (t : ℕ)
    (hN : 0 < N) : (generalFixedWord N L tys x t).ty.bp = maxBp tys :=
  treeFixedTy_bp tys hN

/-- Physical general fixed-point contract of the generated tree on cycles `0..T`. -/
structure GeneralFixedContract (N L : ℕ) (tys : Fin N → Ty) (syncTy : Ty) (sync : ℕ → ℕ)
    (x : Fin N → ℕ → ℕ) (T : ℕ) (streams : Array (Array (Option TV))) : Prop where
  /-- `sync_out` is the supplied sync word delayed by the total latency (zero at power-up). -/
  sync_out : ∀ t ≤ T, (streams[0]?.bind (·[t]?)).getD none =
    some ⟨syncTy, delayed (ceilLog2 N * L) 0 sync t⟩
  /-- `dout` is the specified full-precision word. -/
  dout : ∀ t ≤ T, (streams[1]?.bind (·[t]?)).getD none = some (generalFixedWord N L tys x t)
  /-- The output word is well formed in its type. -/
  dout_fitted : ∀ t ≤ T, FixedFitted (generalFixedWord N L tys x t)
  /-- Decoding gives the delayed exact aligned sum (no overflow). -/
  dout_val : ∀ t ≤ T, (generalFixedWord N L tys x t).val =
    if ceilLog2 N * L ≤ t then generalFrameSum N tys x (t - ceilLog2 N * L) else 0
  /-- Output arithmetic type: signed exactly when some input is signed. -/
  dout_arith : ∀ t, (generalFixedWord N L tys x t).ty.arith =
    if ∃ i : Fin N, (tys i).arith = .signed then .signed else .unsigned
  /-- Output binary point: the finest input binary point. -/
  dout_bp : ∀ t, (generalFixedWord N L tys x t).ty.bp = maxBp tys

private theorem lanes_ofFn (N : ℕ) (ins : Array ATRStream) :
    (List.range N).map (fun i : ℕ => fun u : ℕ => (ins[i+1]?.bind (·[u]?)).getD none) =
      List.ofFn (fun i : Fin N => fun u : ℕ => (ins[i.val+1]?.bind (·[u]?)).getD none) :=
  (ofFn_val_eq_map_range N (fun i : ℕ => fun u : ℕ => (ins[i+1]?.bind (·[u]?)).getD none)).symm

/-- `dout` of the actual returned netlist, for arbitrary per-lane types (any sign, width, binary
point) with fitted present samples on `0..T`. -/
theorem general_fixed_run_dout (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (nl : Netlist AddV) (hg : adderTree (adderTreeParams N L first impl) = .ok nl)
    (tys : Fin N → Ty) (x : Fin N → ℕ → ℕ) (T : ℕ) (ins : Array ATRStream)
    (hfit : ∀ i, ∀ t ≤ T, FixedFitted ⟨tys i, x i t⟩)
    (hx : ∀ i : Fin N, ∀ t ≤ T, (ins[i.val+1]?.bind (·[t]?)).getD none = some ⟨tys i, x i t⟩)
    (t : ℕ) (ht : t ≤ T) :
    ((nl.run ins T)[1]?.bind (·[t]?)).getD none = some (generalFixedWord N L tys x t) := by
  rw [(adderTree_run_optional_exact N L first impl hN nl hg ins T t ht).1, lanes_ofFn]
  obtain ⟨v, hv, hty, hfv, hval⟩ := evalOptFixedTree_general N L tys x T hN hfit _ hx t ht
  rw [hv, hfv.eq_toBits_val, hval, hty]
  rfl

private theorem general_sync (N L : ℕ) (ins : Array ATRStream) (T : ℕ) (syncTy : Ty)
    (sync : ℕ → ℕ) (hsync : ∀ t ≤ T, (ins[0]?.bind (·[t]?)).getD none = some ⟨syncTy, sync t⟩)
    (t : ℕ) (ht : t ≤ T) :
    optDelayStep (ceilLog2 N * L) (fun u => (ins[0]?.bind (·[u]?)).getD none) t =
      some ⟨syncTy, delayed (ceilLog2 N * L) 0 sync t⟩ := by
  by_cases hD : ceilLog2 N * L ≤ t
  · simp [optDelayStep, hsync t ht, hsync _ (show t - ceilLog2 N * L ≤ T by omega), hD, delayed]
  · simp [optDelayStep, hsync t ht, hD, delayed]

/-- **General fixed-point contract on `nl.run`** of the actual generated netlist. -/
theorem general_fixed_run_contract (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (nl : Netlist AddV) (hg : adderTree (adderTreeParams N L first impl) = .ok nl)
    (tys : Fin N → Ty) (syncTy : Ty) (sync : ℕ → ℕ) (x : Fin N → ℕ → ℕ) (T : ℕ)
    (ins : Array ATRStream) (hfit : ∀ i, ∀ t ≤ T, FixedFitted ⟨tys i, x i t⟩)
    (hsync : ∀ t ≤ T, (ins[0]?.bind (·[t]?)).getD none = some ⟨syncTy, sync t⟩)
    (hx : ∀ i : Fin N, ∀ t ≤ T, (ins[i.val+1]?.bind (·[t]?)).getD none = some ⟨tys i, x i t⟩) :
    GeneralFixedContract N L tys syncTy sync x T (nl.run ins T) where
  sync_out t ht := by
    rw [(adderTree_run_optional_exact N L first impl hN nl hg ins T t ht).2]
    exact general_sync N L ins T syncTy sync hsync t ht
  dout t ht := general_fixed_run_dout N L first impl hN nl hg tys x T ins hfit hx t ht
  dout_fitted t ht := (general_fixed_decoded_sum N L tys x T hN hfit t ht).1
  dout_val t ht := (general_fixed_decoded_sum N L tys x T hN hfit t ht).2
  dout_arith t := general_fixed_out_arith N L tys x t hN
  dout_bp t := general_fixed_out_bp N L tys x t hN

/-- **General fixed-point contract on `Netlist.sem`** of the actual generator. -/
theorem general_fixed_sem_contract (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (fuel : ℕ) (tys : Fin N → Ty) (syncTy : Ty) (sync : ℕ → ℕ) (x : Fin N → ℕ → ℕ) (T : ℕ)
    (ins : Array ATRStream) (hfit : ∀ i, ∀ t ≤ T, FixedFitted ⟨tys i, x i t⟩)
    (hsync : ∀ t ≤ T, (ins[0]?.bind (·[t]?)).getD none = some ⟨syncTy, sync t⟩)
    (hx : ∀ i : Fin N, ∀ t ≤ T, (ins[i.val+1]?.bind (·[t]?)).getD none = some ⟨tys i, x i t⟩) :
    GeneralFixedContract N L tys syncTy sync x T
      (Netlist.sem fuel (adderTree (adderTreeParams N L first impl)) ins T) := by
  rw [adderTree_generate N L first impl hN]
  exact general_fixed_run_contract N L first impl hN _ (adderTree_generate N L first impl hN)
    tys syncTy sync x T ins hfit hsync hx

/-! ### Uniform unsigned inputs, productivity, and a concrete mixed-format witness -/

/-- **Unsigned contract.** Uniform `UFix_w_bp` inputs give exactly `UFix_(w + ceilLog2 N)_bp`
holding the delayed exact sum of the input words, on the actual returned netlist. -/
theorem unsigned_run_contract (N L w : ℕ) (bp : ℤ) (first : Bool) (impl : String) (hN : 0 < N)
    (nl : Netlist AddV) (hg : adderTree (adderTreeParams N L first impl) = .ok nl)
    (ins : Array ATRStream) (T : ℕ) (x : Fin N → ℕ → ℕ) (hfit : ∀ i, ∀ t ≤ T, x i t < 2 ^ w)
    (hx : ∀ i : Fin N, ∀ t ≤ T, (ins[i.val+1]?.bind (·[t]?)).getD none =
      some ⟨{ w := w, arith := .unsigned, bp := bp }, x i t⟩)
    (t : ℕ) (ht : t ≤ T) :
    ((nl.run ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨{ w := w + ceilLog2 N, arith := .unsigned, bp := bp },
        toBits (w + ceilLog2 N)
          (delayed (ceilLog2 N * L) 0 (fun s => ∑ i : Fin N, (x i s : ℤ)) t)⟩ ∧
    (((nl.run ins T)[1]?.bind (·[t]?)).getD none).map TV.val =
      some (delayed (ceilLog2 N * L) 0 (fun s => ∑ i : Fin N, (x i s : ℤ)) t) := by
  let tys : Fin N → Ty := fun _ => { w := w, arith := .unsigned, bp := bp }
  have hf : ∀ i, ∀ t ≤ T, FixedFitted ⟨tys i, x i t⟩ :=
    fun i t ht => ⟨fun h => (by cases h), hfit i t ht⟩
  have hd := general_fixed_run_dout N L first impl hN nl hg tys x T ins hf hx t ht
  have hsum (s : ℕ) : generalFrameSum N tys x s = ∑ i, (x i s : ℤ) := by
    simp [generalFrameSum, tys, maxBp_uniform tys bp hN (fun _ => rfl), TV.val, ofBits]
  have hval := (general_fixed_decoded_sum N L tys x T hN hf t ht).2
  rw [hd]
  refine ⟨?_, ?_⟩
  · simp only [generalFixedWord, treeFixedTy_uniform_unsigned tys w bp hN (fun _ => rfl), hsum,
      delayed]
  · simp only [Option.map_some, hval, hsum, delayed]

/-- Physical input array with sync lane `sy` and every data lane the constant word `d`. -/
def constInputs (N T : ℕ) (sy d : TV) : Array ATRStream :=
  adderTreeOutInputs N (fun k _ => some (if k = 1 then sy else d)) T

private theorem toBits_of_lt (n : ℕ) (m : ℕ) (h : m < 2 ^ n) : toBits n (m : ℤ) = m := by
  have h' : (m : ℤ) < 2 ^ n := by exact_mod_cast h
  simp [toBits, Int.emod_eq_of_lt (by positivity) h']

/-- **Productive for every size and format.** For every `N > 0`, latency `L`, width `w > 0` and
binary point `bp`, constant unit `UFix_w_bp` inputs produce, at the first full-pipeline cycle,
the present nonzero word `N` in `UFix_(w + ceilLog2 N)_bp` on the actual netlist. -/
theorem unsigned_productive_all_widths (N L w : ℕ) (bp : ℤ) (first : Bool) (impl : String)
    (hN : 0 < N) (hw : 0 < w) (nl : Netlist AddV)
    (hg : adderTree (adderTreeParams N L first impl) = .ok nl) :
    let t := ceilLog2 N * L
    let v : TV := ⟨{ w := w + ceilLog2 N, arith := .unsigned, bp := bp }, N⟩
    ((nl.run (constInputs N t ⟨{ w := 1 }, 0⟩ ⟨{ w := w, arith := .unsigned, bp := bp }, 1⟩)
        t)[1]?.bind (·[t]?)).getD none = some v ∧ v.val = N ∧ v.val ≠ 0 := by
  intro t v
  have h := (unsigned_run_contract N L w bp first impl hN nl hg
    (constInputs N t ⟨{ w := 1 }, 0⟩ ⟨{ w := w, arith := .unsigned, bp := bp }, 1⟩) t
    (fun _ _ => 1) (fun _ _ _ => Nat.one_lt_two_pow hw.ne') (by
      intro i u hu
      rw [constInputs, adderTreeOutInputs_sample N _ t (i.val + 1) u (by omega) hu]
      simp) t le_rfl).1
  have hNlt : N < 2 ^ (w + ceilLog2 N) := by
    have h1 : N ≤ 2 ^ ceilLog2 N := (ceilLog2_le_iff N (ceilLog2 N)).mp le_rfl
    have h2 : 2 ^ ceilLog2 N < 2 ^ (w + ceilLog2 N) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hvval : v.val = N := by simp [v, TV.val, ofBits]
  refine ⟨?_, hvval, by rw [hvval]; exact_mod_cast hN.ne'⟩
  rw [h]
  simp [delayed, t, toBits_of_lt _ _ hNlt, v]

/-- Mixed formats: `UFix_4_0`, `Fix_3_2` (signed) and `UFix_2_1`. -/
def mixedTys : Fin 3 → Ty :=
  ![{ w := 4, arith := .unsigned, bp := 0 }, { w := 3, arith := .signed, bp := 2 },
    { w := 2, arith := .unsigned, bp := 1 }]

/-- Raw input words: `5` (= 5), `6` (= -2/4 = -0.5) and `3` (= 3/2 = 1.5). -/
def mixedBits : Fin 3 → ℕ → ℕ := fun i _ => ![5, 6, 3] i

def mixedLane : ℕ → Option TV
  | 1 => some ⟨{ w := 1 }, 0⟩
  | 2 => some ⟨mixedTys 0, 5⟩
  | 3 => some ⟨mixedTys 1, 6⟩
  | 4 => some ⟨mixedTys 2, 3⟩
  | _ => none

def mixedInputs (T : ℕ) : Array ATRStream := adderTreeOutInputs 3 (fun k _ => mixedLane k) T

/-- **Concrete mixed-sign, unequal-binary-point witness** on the actual `Netlist.run` of the
3-input tree (any latency and implementation flags): `5 + (-0.5) + 1.5 = 6` arrives after the
two drawn stages as the signed `Fix_9_2` word `24` (= 6 · 2²). -/
theorem mixed_sign_unequal_bp_witness (L : ℕ) (first : Bool) (impl : String) (nl : Netlist AddV)
    (hg : adderTree (adderTreeParams 3 L first impl) = .ok nl) :
    ((nl.run (mixedInputs (2 * L)) (2 * L))[1]?.bind (·[2 * L]?)).getD none =
      some ⟨{ w := 9, arith := .signed, bp := 2 }, 24⟩ ∧
    (⟨mixedTys 0, 5⟩ : TV).val = 5 ∧ (⟨mixedTys 1, 6⟩ : TV).val = -2 ∧
    (⟨mixedTys 2, 3⟩ : TV).val = 3 ∧
    (⟨{ w := 9, arith := .signed, bp := 2 }, 24⟩ : TV).val = 24 ∧
    treeFixedTy mixedTys = { w := 9, arith := .signed, bp := 2 } ∧ maxBp mixedTys = 2 ∧
    ceilLog2 3 = 2 := by
  have hc : ceilLog2 3 = 2 := by
    have h1 := (ceilLog2_le_iff 3 2).mpr (by norm_num)
    have h2 : ¬ ceilLog2 3 ≤ 1 := fun h => absurd ((ceilLog2_le_iff 3 1).mp h) (by norm_num)
    omega
  have hlist : List.ofFn mixedTys = [mixedTys 0, mixedTys 1, mixedTys 2] := by
    simp [List.ofFn_succ]
  have hty : treeFixedTy mixedTys = { w := 9, arith := .signed, bp := 2 } := by
    rw [treeFixedTy, hlist]
    change pairTree addFullTy id _ _ = _
    rw [pairTree_step _ _ _ _ (by simp)]
    simp only [pairMap]
    rw [pairTree_step _ _ _ _ (by simp)]
    simp only [pairMap, pairTree_single, id]
    decide
  have hbp : maxBp mixedTys = 2 := by
    rw [maxBp, hlist]
    decide
  have hfit : ∀ i, ∀ t ≤ 2 * L, FixedFitted ⟨mixedTys i, mixedBits i t⟩ := by
    intro i t _
    show FixedFitted ⟨mixedTys i, ![5, 6, 3] i⟩
    fin_cases i <;> exact ⟨by decide, by decide⟩
  have hd := general_fixed_run_dout 3 L first impl (by norm_num) nl hg mixedTys mixedBits
    (2 * L) (mixedInputs (2 * L)) hfit (by
      intro i u hu
      rw [mixedInputs, adderTreeOutInputs_sample 3 _ (2 * L) (i.val + 1) u (by omega) hu]
      fin_cases i <;> rfl) (2 * L) le_rfl
  have hsum : generalFrameSum 3 mixedTys mixedBits 0 = 24 := by
    rw [generalFrameSum, hbp, Fin.sum_univ_three]
    decide
  refine ⟨?_, by decide, by decide, by decide, by decide, hty, hbp, hc⟩
  rw [hd, generalFixedWord, hty, hc]
  simp [hsum]
  decide

end Casper.Blocks.AdderTreeFamily
