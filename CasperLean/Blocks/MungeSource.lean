/- Resolved m2025a munge_init.m at 6989d899ee09873333fdad1b6c182869bcfa027f. -/
module

public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Range
public import Mathlib.Data.List.Monad
import all Mathlib.Data.List.Monad
public import Mathlib.Data.List.Induction
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Rat.Defs
public meta import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Casper.Munge.Source

/-- The three choices in the pinned SLX mask, including its floating-point choice. -/
inductive Arithmetic | unsigned | signed | floating
  deriving DecidableEq, Repr

/-- Resolved scalar integers and finite vectors in MATLAB linear-index order.
    Both row and column vectors use this representation: the source uses linear
    selection, including for order matrices.
    No positive-natural coercion discards negative or empty-configuration cases. -/
structure Params where
  divisions : Int
  divSize : List Int
  order : List Int
  arithmetic : Arithmetic := .unsigned
  binPt : Int := 0
  deriving DecidableEq, Repr

inductive Error
  | widthLength | orderRange | negativeWidth | noPositiveWidth | splitLimit
  | inputOverflow | noSelection | joinLimit | outputOverflow | binaryPoint
  deriving DecidableEq, Repr

structure Layout where
  widths : List Nat
  order : List Nat
  joinInputs : Nat
  annotationWidth : Int
  equalMode : Bool
  deriving DecidableEq, Repr
inductive Plan
  | empty
  | bypass (annotationWidth : Int)
  | split (layout : Layout)
  deriving DecidableEq, Repr

def maskDefaults : Params := ⟨0, [1], [0], .unsigned, 0⟩
def initializerDefaults : Params := ⟨4, [32, 0, 16, 16], [3, 0, 1, 2], .unsigned, 0⟩

/-- Pin the raw mask and fallback tuples before empty-plan normalization. -/
theorem exact_defaults :
    maskDefaults = ⟨0, [1], [0], .unsigned, 0⟩ ∧
    initializerDefaults = ⟨4, [32, 0, 16, 16], [3, 0, 1, 2], .unsigned, 0⟩ :=
  ⟨rfl, rfl⟩

/-- Count before repmat, so even an enormous rejected broadcast is cheap. -/
def countLive (d : Nat) : List Nat → Nat
  | [w] => if w > 0 then d else 0
  | ws => (ws.filter (· != 0)).length

def expand (d : Nat) : List Nat → List Nat
  | [w] => List.replicate d w
  | ws => ws

def within : Nat → List Nat → Bool
  | _, [] => true
  | left, w :: ws => if w > left then false else within (left-w) ws

/-- One-based splitter port (cumulative count through the original index). -/
def port : List Nat → Nat → Nat
  | [], _ => 0
  | w::ws, i => (if w = 0 then 0 else 1) + match i with
    | 0 => 0
    | j+1 => port ws j

def selected (ws order : List Nat) : List Nat :=
  order.filter fun i => ws.getD i 0 != 0

def resolve (p : Params) : Except Error Plan :=
  if p.divisions < 1 then .ok .empty
  else if p.divSize.length ≠ 1 ∧ (p.divSize.length : Int) ≠ p.divisions then .error .widthLength
  else if p.order.any (fun i => i < 0 ∨ i ≥ p.divisions) then .error .orderRange
  else if p.divSize.any (· < 0) then .error .negativeWidth
  else
    let sizes := p.divSize.map Int.toNat
    let n := countLive p.divisions.toNat sizes
    if n = 0 then .error .noPositiveWidth
    else if n > 1024 then .error .splitLimit
    else
      let ws := expand p.divisions.toNat sizes
      if !within (2^53) ws then .error .inputOverflow
      else
        let sel := selected ws (p.order.map Int.toNat)
        if sel.isEmpty then .error .noSelection
        else if sel.length > 1024 then .error .joinLimit
        else
          let widths := sel.map (fun i => ws.getD i 0)
          if !within (2^53) widths then .error .outputOverflow
          else if (widths.sum : Int) < p.binPt then .error .binaryPoint
          else if p.divisions = 1 ∧ sel.length = 1 then .ok (.bypass widths.sum)
          else .ok (.split ⟨ws.filter (· != 0), sel.map (fun i => port ws i - 1),
            sel.length, widths.sum, false⟩)

/- Independent indexing by the number of live predecessors, with the
   selected width measured on the compact bus. -/
def live (ws : List Nat) := ws.filter (· > 0)
def rank (ws : List Nat) (i : Nat) := (live (ws.take i)).length
def route (ws order : List Nat) :=
  order.filterMap fun i => if ws.getD i 0 > 0 then some (rank ws i) else none

def layout (ws order : List Nat) : Layout :=
  let qs := route ws order
  ⟨live ws, qs, qs.length, (qs.map (fun i => (live ws).getD i 0)).sum, false⟩

theorem live_eq (ws : List Nat) : ws.filter (· != 0) = live ws := by
  have h : (fun n : Nat => n != 0) = (fun n => decide (n > 0)) := by
    funext n
    cases n <;> simp
  rw [h]
  rfl

theorem countLive_eq (d : Nat) (ws : List Nat) :
    countLive d ws = (live (expand d ws)).length := by
  cases ws with
  | nil => rfl
  | cons w ws =>
    cases ws with
    | nil => simp [countLive, expand, live, List.filter_replicate]; split <;> simp
    | cons x xs => simp [countLive, expand, live_eq]

theorem within_iff (left : Nat) (ws : List Nat) :
    within left ws = true ↔ ws.sum ≤ left := by
  induction ws generalizing left with
  | nil => simp [within]
  | cons w ws ih =>
    rw [within, List.sum_cons]
    split
    · simp; omega
    · rw [ih]; omega

theorem port_rank (ws : List Nat) (i : Nat) (h : 0 < ws.getD i 0) :
    port ws i = rank ws i + 1 ∧ rank ws i < (live ws).length ∧
    (live ws).getD (rank ws i) 0 = ws.getD i 0 := by
  induction ws generalizing i with
  | nil => simp at h
  | cons w ws ih =>
    cases i with
    | zero =>
      simp only [List.getD_cons_zero] at h
      simp [port, rank, live, h, Nat.ne_of_gt h]
    | succ i =>
      rw [List.getD_cons_succ] at h
      have hi := ih i h
      cases w with
      | zero => simpa [port, rank, live] using hi
      | succ n =>
        simp [port, rank, live, Nat.add_comm 1] at hi ⊢
        exact hi

theorem route_specification (ws os : List Nat) :
    (selected ws os).map (fun i => port ws i - 1) = route ws os ∧
    (selected ws os).length = (route ws os).length ∧
    (selected ws os).map (fun i => ws.getD i 0) =
      (route ws os).map (fun i => (live ws).getD i 0) ∧
    ∀ q ∈ route ws os, q < (live ws).length := by
  induction os with
  | nil => simp [selected, route]
  | cons i os ih =>
    by_cases h : 0 < ws.getD i 0
    · obtain ⟨a,b,c⟩ := port_rank ws i h
      simp only [selected, route] at ih ⊢
      simp only [List.filter_cons, List.filterMap_cons, h, show (ws.getD i 0 != 0) = true from bne_iff_ne.mpr (Nat.ne_of_gt h),
        ↓reduceIte, List.map_cons, List.length_cons, a, Nat.add_sub_cancel, c, ih.1, ih.2.1,
        ih.2.2.1]
      exact ⟨trivial, trivial, trivial, fun q hq => (List.mem_cons.mp hq).elim (fun e => e.symm ▸ b) (ih.2.2.2 q)⟩
    · have hz : ws.getD i 0 = 0 := by omega
      simpa only [selected, route, List.filter_cons, List.filterMap_cons, hz, bne_self_eq_false,
        Nat.lt_irrefl, Bool.false_eq_true, ↓reduceIte] using ih

def original (p : Params) : List Nat :=
  if p.divSize.length = 1 then List.replicate p.divisions.toNat (p.divSize.getD 0 0).toNat
  else p.divSize.map Int.toNat

theorem expand_eq (p : Params) :
    expand p.divisions.toNat (p.divSize.map Int.toNat) = original p := by
  unfold original
  cases p.divSize with
  | nil => rfl
  | cons w ws => cases ws <;> rfl

def expected (p : Params) := layout (original p) (p.order.map Int.toNat)

def specification (p : Params) : Except Error Plan :=
  let l := expected p
  if p.divisions ≤ 0 then .ok .empty
  else if ¬(p.divSize.length = 1 ∨ (p.divSize.length : Int) = p.divisions) then .error .widthLength
  else if ¬(∀ i ∈ p.order, 0 ≤ i ∧ i < p.divisions) then .error .orderRange
  else if ¬(∀ w ∈ p.divSize, 0 ≤ w) then .error .negativeWidth
  else if l.widths.length = 0 then .error .noPositiveWidth
  else if 1024 < l.widths.length then .error .splitLimit
  else if 9007199254740992 < (original p).sum then .error .inputOverflow
  else if l.order.length = 0 then .error .noSelection
  else if 1024 < l.order.length then .error .joinLimit
  else if 9007199254740992 < l.annotationWidth then .error .outputOverflow
  else if l.annotationWidth < p.binPt then .error .binaryPoint
  else if p.divisions = 1 ∧ l.order.length = 1 then .ok (.bypass l.annotationWidth)
  else .ok (.split l)

theorem resolve_specification (p : Params) : resolve p = specification p := by
  have h := route_specification (original p) (p.order.map Int.toNat)
  have e : p.divisions < 1 ↔ p.divisions ≤ 0 := by omega
  have w (ws : List Nat) : (!within (2^53) ws) = true ↔ 9007199254740992 < ws.sum := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, within_iff, Nat.not_le]
    rfl
  have r : p.order.any (fun i => i < 0 ∨ i ≥ p.divisions) = true ↔
      ¬(∀ i ∈ p.order, 0 ≤ i ∧ i < p.divisions) := by
    rw [← not_iff_not]
    simp [not_or]
  have n : p.divSize.any (· < 0) = true ↔ ¬(∀ i ∈ p.divSize, 0 ≤ i) := by
    rw [← not_iff_not]
    simp
  have z (xs : List Nat) : xs.isEmpty = true ↔ xs.length = 0 := by simp
  simp only [resolve, specification, expected, layout, e, not_or, r, n, countLive_eq,
    expand_eq, w, z, h.1, h.2.1, h.2.2.1, live_eq, gt_iff_lt]
  have bound (x : Nat) : (9007199254740992 : Int) < x ↔ 9007199254740992 < x := by omega
  simp [bound]


def Legal (p : Params) (l : Layout) : Prop :=
  0 < p.divisions ∧ (p.divSize.length = 1 ∨ (p.divSize.length : Int) = p.divisions) ∧
  (∀ i ∈ p.order, 0 ≤ i ∧ i < p.divisions) ∧ (∀ w ∈ p.divSize, 0 ≤ w) ∧
  0 < l.widths.length ∧ l.widths.length ≤ 1024 ∧ (original p).sum ≤ 9007199254740992 ∧
  0 < l.order.length ∧ l.order.length ≤ 1024 ∧ l.annotationWidth ≤ 9007199254740992 ∧
  p.binPt ≤ l.annotationWidth

theorem resolve_split_iff (p : Params) (l : Layout) :
    resolve p = .ok (.split l) ↔ Legal p (expected p) ∧
      ¬(p.divisions = 1 ∧ (expected p).order.length = 1) ∧ expected p = l := by
  rw [resolve_specification]
  simp only [specification, Legal, ite_eq_iff, reduceCtorEq, and_false, false_or,
    not_not, not_lt, Int.not_le, Int.not_lt, Nat.pos_iff_ne_zero, Except.ok.injEq, Plan.split.injEq, and_assoc]

theorem resolve_layout_invariants (p : Params) (l : Layout)
    (h : resolve p = .ok (.split l)) :
    (∀ w ∈ l.widths, 0 < w) ∧ (∀ i ∈ l.order, i < l.widths.length) ∧
    l.order.length ≤ l.joinInputs ∧ l.equalMode = false ∧ l.joinInputs = l.order.length := by
  obtain ⟨_, _, rfl⟩ := (resolve_split_iff p l).mp h
  exact ⟨fun _ hw => of_decide_eq_true (List.mem_filter.mp hw).2,
    (route_specification _ _).2.2.2, Nat.le_refl _, rfl, rfl⟩

theorem resolve_split_dimensions (p : Params) (l : Layout)
    (h : resolve p = .ok (.split l)) :
    l.widths ≠ [] ∧ l.order ≠ [] ∧ 0 < l.joinInputs ∧
    l.widths.length ≤ 1024 ∧ l.joinInputs ≤ 1024 := by
  obtain ⟨⟨_,_,_,_,hw,sw,_,ho,so,_,_⟩, _, rfl⟩ := (resolve_split_iff p l).mp h
  exact ⟨List.length_pos_iff.mp hw, List.length_pos_iff.mp ho, ho, sw, so⟩

theorem resolve_split_routed (p : Params) (l : Layout)
    (h : resolve p = .ok (.split l)) : ∀ q ∈ l.order, q < l.widths.length :=
  (resolve_layout_invariants p l h).2.1

theorem selected_width (p : Params) (l : Layout) (h : resolve p = .ok (.split l)) :
    l.annotationWidth = ((l.order.map (fun q => l.widths.getD q 0)).sum : Int) ∧
    l.annotationWidth = (((selected (original p) (p.order.map Int.toNat)).map
      (fun i => (original p).getD i 0)).sum : Int) ∧
    p.binPt ≤ l.annotationWidth ∧ l.annotationWidth ≤ 9007199254740992 := by
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,hb,hl⟩,_,rfl⟩ := (resolve_split_iff p l).mp h
  rw [(route_specification _ _).2.2.1]
  exact ⟨rfl,rfl,hl,hb⟩

theorem resolve_partition (p : Params) :
    resolve p = .ok .empty ∨ (∃ b, resolve p = .ok (.bypass b)) ∨
      (∃ l, resolve p = .ok (.split l)) ∨ (∃ e, resolve p = .error e) := by
  cases h : resolve p with
  | error e => exact Or.inr (Or.inr (Or.inr ⟨e, rfl⟩))
  | ok plan =>
    cases plan with
    | empty => exact Or.inl rfl
    | bypass b => exact Or.inr (Or.inl ⟨b, rfl⟩)
    | split l => exact Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))

/-- Negative and zero division counts are successful empty configurations,
    regardless of all other parameter values. -/
theorem resolve_empty (p : Params) (h : p.divisions < 1) :
    resolve p = .ok .empty := by simp [resolve, h]
/-- Arithmetic mode does not change bit layout or configuration rejection. -/
theorem resolve_arithmetic (p : Params) (a : Arithmetic) :
    resolve {p with arithmetic := a} = resolve p := by
  rfl

/-- The mask default really is an empty family instance. -/
theorem maskDefaults_empty : resolve maskDefaults = .ok .empty := by rfl

/-- The initializer fallback is productive and selects lanes 2, 0, 1. -/
theorem initializerDefaults_layout :
    resolve initializerDefaults =
      .ok (.split ⟨[32, 16, 16], [2, 0, 1], 3, 64, false⟩) := by rfl

theorem positive_layout (ws os : List Nat) (hw : ∀ w ∈ ws, 0 < w)
    (ho : ∀ q ∈ os, q < ws.length) :
    layout ws os = ⟨ws, os, os.length, (os.map (fun q => ws.getD q 0)).sum, false⟩ := by
  have hl : live ws = ws := List.filter_eq_self.mpr (fun w h => decide_eq_true (hw w h))
  have hr : route ws os = os := by
    induction os with
    | nil => rfl
    | cons q os ih =>
      have hq := ho q List.mem_cons_self
      have hpos : 0 < ws.getD q 0 := by
        rw [List.getD_eq_getElem _ _ hq]
        exact hw _ (List.getElem_mem _)
      have he : rank ws q = q := by
        have ht : live (ws.take q) = ws.take q :=
          List.filter_eq_self.mpr fun w h => decide_eq_true (hw w (List.mem_of_mem_take h))
        rw [rank, ht, List.length_take_of_le (Nat.le_of_lt hq)]
      specialize ih fun x h => ho x (List.mem_cons_of_mem _ h)
      simp only [route, List.filterMap_cons, hpos, ↓reduceIte, he] at ih ⊢
      rw [ih]
  rw [layout, hr, hl]

theorem positive_productive (widths order : List Nat) (a : Arithmetic) (bp : Int)
    (hn : 1 < widths.length) (hw : ∀ w ∈ widths, 0 < w)
    (ho : ∀ q ∈ order, q < widths.length) (hne : order ≠ [])
    (hb : bp ≤ ((order.map fun q => widths.getD q 0).sum : Int))
    (hs : widths.length ≤ 1024) (hj : order.length ≤ 1024)
    (hi : widths.sum ≤ 9007199254740992)
    (hu : (order.map fun q => widths.getD q 0).sum ≤ 9007199254740992) :
    resolve ⟨widths.length, widths.map Int.ofNat, order.map Int.ofNat, a, bp⟩ =
      .ok (.split ⟨widths, order, order.length,
        (order.map (fun q => widths.getD q 0)).sum, false⟩) := by
  apply (resolve_split_iff _ _).mpr
  have ne : widths.length ≠ 1 := by omega
  simp only [expected, original, List.length_map, ne, ↓reduceIte, List.map_map,
    show Int.toNat ∘ Int.ofNat = id from rfl, List.map_id, positive_layout _ _ hw ho, Legal]
  refine ⟨⟨by omega, .inr trivial, ?_, ?_, by omega, hs, hi, List.length_pos_iff.mpr hne,
    hj, by omega, hb⟩, by omega, trivial⟩
  · intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    have := ho q hq
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr this⟩
  · intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    exact Int.natCast_nonneg _

theorem sum_repeat (n w : Nat) : (List.replicate n w).sum = n * w := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

/-- Includes repeated selections from a single field. -/
theorem scalar_productive (d w : Nat) (os : List Nat) (a : Arithmetic) (bp : Int)
    (hd : 0 < d) (hw : 0 < w) (ho : ∀ i ∈ os, i < d) (hne : 0 < os.length)
    (hs : d ≤ 1024) (hj : os.length ≤ 1024)
    (hi : d*w ≤ 9007199254740992) (hu : os.length*w ≤ 9007199254740992)
    (hb : bp ≤ (os.length*w : Nat)) (split : d ≠ 1 ∨ os.length ≠ 1) :
    resolve ⟨d,[w],os.map Int.ofNat,a,bp⟩ =
      .ok (.split ⟨List.replicate d w, os, os.length, (os.length*w : Nat), false⟩) := by
  have hp : ∀ x ∈ List.replicate d w, 0 < x := by
    intro x hx
    rw [(List.mem_replicate.mp hx).2]
    exact hw
  have hq : ∀ i ∈ os, i < (List.replicate d w).length := by simpa
  have hm : (os.map fun i => (List.replicate d w).getD i 0).sum = os.length*w := by
    have e : (os.map fun i => (List.replicate d w).getD i 0) = os.map fun _ => w :=
      List.map_congr_left fun i h => List.getD_replicate w (ho i h)
    rw [e, List.map_const', sum_repeat]
  apply (resolve_split_iff _ _).mpr
  simp only [expected, original, List.length_cons, List.length_nil, ↓reduceIte,
    List.getD_cons_zero, Int.toNat_natCast, List.map_map, show Int.toNat ∘ Int.ofNat = id from rfl,
    List.map_id, positive_layout _ _ hp hq, Legal, List.length_replicate, sum_repeat, hm]
  refine ⟨⟨by omega, .inl trivial, ?_, ?_, hd, hs, hi, hne, hj, by omega, hb⟩, by omega, trivial⟩
  · intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    have := ho q hq
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr this⟩
  · simp

theorem repeated_single (n w : Nat) (a : Arithmetic) (bp : Int)
    (hw : 0 < w) (hn : 1 < n) (hj : n ≤ 1024) (hu : n*w ≤ 9007199254740992)
    (hb : bp ≤ (n*w : Nat)) :
    resolve ⟨1,[w],List.replicate n 0,a,bp⟩ =
      .ok (.split ⟨[w],List.replicate n 0,n,(n*w : Nat),false⟩) := by
  have ho : ∀ i ∈ List.replicate n 0, i < 1 := by simp
  have hi : w ≤ n*w := by simpa using Nat.mul_le_mul_right w (show 1 ≤ n by omega)
  simpa using scalar_productive 1 w (List.replicate n 0) a bp (by decide) hw ho
    (by simp; omega) (by decide) (by simpa) (by omega) (by simpa) (by simpa) (by simp; omega)

theorem singleton_classification (w : Nat) (bp : Int) (a : Arithmetic) (hw : 0 < w)
    (hi : w ≤ 9007199254740992) (hb : bp ≤ w) :
    resolve ⟨1,[w],[0],a,bp⟩ = .ok (.bypass w) := by
  rw [resolve_specification]
  simp [specification, expected, original, layout, live, route, rank, hw,
    Nat.not_lt.mpr hi, Int.not_lt.mpr hb, show (w : Int) ≤ 9007199254740992 by omega]

theorem binary_point_priority :
    resolve ⟨3,[8],[2],.unsigned,9⟩ = .error .binaryPoint := by rfl

theorem zero_filter_recovery :
    resolve ⟨3,[0,0,8],[0,2,1],.unsigned,0⟩ =
      .ok (.split ⟨[8],[0],1,8,false⟩) := by rfl

end Casper.Munge.Source

namespace Casper.Munge.Mask
open Source

/-- Entries denote evaluated values. Real and complex numbers share a pair
    representation, so a zero imaginary component has just one encoding. -/
inductive Part where
  | finite (x : Rat)
  | nan | posInf | negInf
  deriving DecidableEq, Repr

abbrev Number := Part × Part
def real (x : Int) : Number := (.finite x, .finite 0)

inductive Class where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64
  | logical | char
  deriving DecidableEq, Repr

/- Dimensions are MATLAB size vectors, including the first two dimensions.
    Cell contents are in MATLAB linear order and can nest to any depth. -/
mutual
inductive Value where
  | array (cls : Class) (dims : List Nat) (data : List Number)
  | cell (dims : List Nat) (items : Cells)
  deriving DecidableEq, Repr
inductive Cells where
  | nil
  | cons (x : Value) (xs : Cells)
  deriving DecidableEq, Repr
end

def scalar (c : Class) (x : Number) := Value.array c [1,1] [x]
def num (i : Int) := scalar .double (real i)
def vector (c : Class) (column : Bool) (xs : List Number) :=
  Value.array c (if column then [xs.length,1] else [1,xs.length]) xs
def row (xs : List Int) := vector .double false (xs.map real)

def units (ch : Char) : List Nat :=
  let n := ch.toNat
  if n < 65536 then [n]
  else [55296 + (n-65536)/1024, 56320 + (n-65536)%1024]

def text (s : String) :=
  let u := s.toList.flatMap units
  Value.array .char [if u.isEmpty then 0 else 1,u.length] (u.map fun n => real n)

theorem utf16 (c : Char) :
    (c.toNat < 65536 → units c = [c.toNat]) ∧
    (65536 ≤ c.toNat → ∃ hi lo, units c = [hi,lo] ∧ 55296 ≤ hi ∧ hi < 56320 ∧
      56320 ≤ lo ∧ lo < 57344 ∧ 65536 + (hi-55296)*1024 + (lo-56320) = c.toNat) := by
  have hv : c.toNat < 55296 ∨ 57343 < c.toNat ∧ c.toNat < 1114112 := c.valid
  constructor
  · intro h; simp [units,h]
  · intro h
    refine ⟨55296 + (c.toNat-65536)/1024, 56320 + (c.toNat-65536)%1024, ?_, ?_⟩
    · simp [units,Nat.not_lt.mpr h]
    · omega

theorem text_contents (s : String) :
    text s = .array .char [if s.isEmpty then 0 else 1, (s.toList.flatMap units).length]
      ((s.toList.flatMap units).map (fun n => real n)) := by
  unfold text
  cases h : s.toList with
  | nil => simp_all
  | cons c cs =>
    have hn : s.isEmpty = false := by simp; rintro rfl; simp at h
    simp only [hn, List.flatMap_cons]
    by_cases hc : c.toNat < 65536 <;> simp [units,hc]

def top : Value → Option Class
  | .array c _ _ => some c
  | .cell .. => none

/- isequaln drops numeric/char classes *inside* a cell. same_values never
    does this. NaNs have a unique representation for each component. -/
mutual
def eraseClass : Value → Value
  | .array _ dims xs => .array .double dims xs
  | .cell dims xs => .cell dims (eraseCells xs)
def eraseCells : Cells → Cells
  | .nil => .nil
  | .cons v vs => .cons (eraseClass v) (eraseCells vs)
end

def isequaln (x y : Value) := decide (eraseClass x = eraseClass y)
def parameterEq (x y : Value) := decide (top x = top y) && isequaln x y
def versionOK (v : Option Value) :=
  v.any (fun x => isequaln x (num 3))

theorem numeric_equality (a b : Class) (r s : List Nat) (x y : List Number) :
    (isequaln (.array a r x) (.array b s y) = true ↔ r = s ∧ x = y) ∧
    (parameterEq (.array a r x) (.array b s y) = true ↔ a = b ∧ r = s ∧ x = y) := by
  simp [parameterEq, top, isequaln, eraseClass]

theorem cell_equality (d e : List Nat) (x y : Value) (xs ys : Cells) :
    parameterEq (.cell d (.cons x xs)) (.cell e (.cons y ys)) = true ↔
      d = e ∧ isequaln x y = true ∧ isequaln (.cell d xs) (.cell d ys) = true := by
  simp [parameterEq, top, isequaln, eraseClass, eraseCells]

theorem scalar_equality (c : Class) (r : Rat) :
    vector c true [(.finite r,.finite 0)] = scalar c (.finite r,.finite 0) ∧
    vector c false [(.finite r,.finite 0)] = scalar c (.finite r,.finite 0) ∧
    versionOK (some (scalar c (.finite r,.finite 0))) = true ↔ r = 3 := by
  simp [versionOK, isequaln, eraseClass, scalar, num, real, vector]

theorem char_equality (c : Class) :
    isequaln (text "𝄞") (.array c [1,2] [real 55348,real 56606]) = true ∧
    isequaln (text "off") (.array c [1,3] [real 111,real 102,real 102]) = true ∧
    isequaln (text "") (.array c [0,0] []) = true := by
  exact ⟨rfl,rfl,rfl⟩

abbrev Args := List (String × Value)

def entries : Args → Cells
  | [] => .nil
  | (k,v)::xs => .cons (text k) (.cons v (entries xs))

def key (a : Args) := Value.cell [1,2*a.length] (entries a)

def findKey (k : String) : Cells → Option Value
  | .cons name (.cons v xs) => if name = text k then some v else findKey k xs
  | _ => none

theorem find_smaller (k : String) (xs : Cells) (v : Value) (h : findKey k xs = some v) :
    sizeOf v < sizeOf xs := by
  induction xs using findKey.induct k with
  | case1 => simp_all [findKey]; omega
  | case2 name x tail hn ih =>
    rw [findKey, ite_eq_right hn] at h
    have := ih h
    simp
    omega
  | case3 xs h => cases xs with
    | nil => contradiction
    | cons n vs => cases vs <;> simp_all [findKey]

def missing := scalar .double (.nan,.finite 0)

/-- Well-formed alternating inputs. Only names participate. The first
    defaults cell is traversed only after a full miss at the current level. -/
def getVar (k : String) (xs : Cells) : Value :=
  match findKey k xs with
  | some v => v
  | none =>
    match _h : findKey "defaults" xs with
    | some (.cell _ nested) => getVar k nested
    | _ => missing
termination_by sizeOf xs
decreasing_by
  have hi := find_smaller _ _ _ _h
  simp at hi
  omega

theorem lookup_pair (k : String) (n v : Value) (xs : Cells) :
    findKey k (.cons n (.cons v xs)) =
      if n = text k then some v else findKey k xs := by rw [findKey]

theorem lookup_full (k : String) (xs : Cells) :
    getVar k xs =
      match findKey k xs with
      | some v => v
      | none => match findKey "defaults" xs with
        | some (.cell _ ys) => getVar k ys
        | _ => scalar .double (.nan,.finite 0) := by
  rw [getVar]
  split
  · rfl
  · split <;> simp_all [missing]

theorem fallback (k : String) (xs ys : Cells) (d : List Nat)
    (miss : findKey k xs = none) (first : findKey "defaults" xs = some (.cell d ys)) :
    getVar k xs = getVar k ys := by
  rw [lookup_full, miss, first]

theorem lookup_priority (k : String) (v : Value) (xs : Cells) (h : findKey k xs = some v) :
    getVar k xs = v := by rw [lookup_full,h]

def fields : Args → Args
  | [] => []
  | (k,v)::xs =>
    if k ∈ xs.map Prod.fst then fields xs else (k,v)::fields xs

theorem unique_fields (a : Args) (h : (a.map Prod.fst).Nodup) : fields a = a := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    simp only [List.map_cons,List.nodup_cons] at h
    simp [fields,h.1,ih h.2]

theorem last_write (a : Args) (k : String) (v : Value) :
    (fields (a ++ [(k,v)])).lookup k = some v := by
  induction a with
  | nil => simp [fields]
  | cons p a ih =>
    rw [List.cons_append, fields]
    split
    · exact ih
    · rename_i h
      have hn : k ≠ p.1 := by intro he; simp [he] at h
      simp [List.lookup,beq_eq_false_iff_ne.mpr hn,ih]

abbrev Hash := Value → Nat

structure Cache where
  version : Option Value
  state : Option Nat
  snapshot : Option Value
  parameters : Option Args
  persistent : Bool
  deriving DecidableEq, Repr

def save (hash : Hash) (lib : Bool) (a : Args) : Cache :=
  if lib then ⟨none,none,none,some (fields a),true⟩
  else ⟨some (num 3),some (hash (key a)),some (key a),some (fields a),true⟩

def expire (old : Cache) :=
  if old.parameters.isSome then {old with state := none} else old

def sameState (hash : Hash) (old : Cache) (a : Args) :=
  versionOK old.version && decide (old.state = some (hash (key a))) &&
    decide (old.snapshot = some (key a))

def sameExact (hash : Hash) (old : Cache) (a : Args) :=
  sameState hash old a && old.parameters.any fun ps =>
    decide (ps.length = a.length) &&
      a.all fun p => (ps.lookup p.1).any fun v => parameterEq v p.2

theorem key_contents (a : Args) (k : String) (v : Value) :
    key [] = .cell [1,0] .nil ∧
    key ((k,v)::a) = .cell [1,2*(a.length+1)] (.cons (text k) (.cons v (entries a))) :=
  ⟨rfl,rfl⟩

theorem cache_writes (hash : Hash) (old : Cache) (a : Args) :
    save hash true a = ⟨none,none,none,some (fields a),true⟩ ∧
    save hash false a = ⟨some (num 3),some (hash (key a)),some (key a),some (fields a),true⟩ ∧
    expire old = (if old.parameters.isSome then {old with state := none} else old) :=
  ⟨rfl,rfl,rfl⟩

theorem version_iff (v : Option Value) :
    versionOK v = true ↔ ∃ c, v = some (.array c [1,1] [(.finite 3,.finite 0)]) := by
  cases v with
  | none => simp [versionOK]
  | some x => cases x <;> simp [versionOK, isequaln, eraseClass, num, scalar, real]

theorem snapshot_iff (hash : Hash) (old : Cache) (a : Args) :
    sameState hash old a = true ↔
    (∃ c, old.version = some (.array c [1,1] [(.finite 3,.finite 0)])) ∧
    old.state = some (hash (key a)) ∧ old.snapshot = some (key a) := by
  simp only [sameState, Bool.and_eq_true, version_iff, decide_eq_true_eq, and_assoc]

theorem exact_iff (hash : Hash) (old : Cache) (a : Args) :
    sameExact hash old a = true ↔ sameState hash old a = true ∧
      ∃ ps, old.parameters = some ps ∧ ps.length = a.length ∧
      ∀ p ∈ a, ∃ v, ps.lookup p.1 = some v ∧ top v = top p.2 ∧ eraseClass v = eraseClass p.2 := by
  simp [sameExact, Option.any_eq_true, List.all_eq_true, parameterEq, isequaln]

theorem collision_miss (hash : Hash) (old : Cache) (a : Args)
    (diff : old.snapshot ≠ some (key a)) :
    sameState hash old a = false ∧ sameExact hash old a = false := by
  simp [sameExact,sameState,diff]

theorem nested_class_miss (hash : Hash) (a : Args) (d r : List Nat)
    (x y : Class) (xs : List Number) (rest : Cells) (h : x ≠ y) :
    sameExact hash (save hash false
      (("defaults",.cell d (.cons (.array x r xs) rest))::a))
      (("defaults",.cell d (.cons (.array y r xs) rest))::a) = false := by
  apply (collision_miss _ _ _ _).2
  simp [save,key,entries,h]

theorem saved_hit (hash : Hash) (a : Args) (h : (a.map Prod.fst).Nodup) :
    sameExact hash (save hash false a) a = true := by
  rw [exact_iff]
  refine ⟨by simp [sameState,save]; rfl, a, by simp [save,unique_fields _ h], rfl, ?_⟩
  intro p hp
  refine ⟨p.2, ?_,rfl,rfl⟩
  induction a with
  | nil => contradiction
  | cons q a ih =>
    simp only [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp hp with rfl|hm
    · simp [List.lookup]
    have hn : p.1 ≠ q.1 := by
      intro e
      exact h.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) hm)
    simp [List.lookup,beq_eq_false_iff_ne.mpr hn,ih h.2 hm]

def defaults : Args := [("divisions",num 4),("div_size",row [32,0,16,16]),
  ("order",row [3,0,1,2]),("arith_type_out",text "Unsigned"),("bin_pt_out",num 0),
  ("draw_version",num 3)]

def splitDefaults : Args := [("mode",text "divisions of equal size"),("outputNum",num 2),
  ("outputWidth",num 8),("outputBinaryPt",num 7),("outputArithmeticType",num 1),
  ("outputToWorkspace",text "off"),("variablePrefix",text "out"),("outputToModelAsWell",text "off"),
  ("block_version",num 1),("draw_version",num 3)]

def joinDefaults : Args := [("inputNum",num 2)]

def callback (d w o a b : Value) : Args :=
  [("divisions",d),("div_size",w),("order",o),("arith_type_out",a),("bin_pt_out",b)]

def maskArgs := callback (num 0) (num 1) (num 0) (text "Unsigned") (num 0)

def parent (a : Args) : Args := ("defaults",key defaults)::a

def splitArgs (ws : List Nat) : Args :=
  [("defaults",key splitDefaults),("mode",text "divisions of arbitrary size"),
   ("outputNum",num ws.length),("outputWidth",row (ws.map Int.ofNat)),
   ("outputBinaryPt",row (List.replicate ws.length 0)),
   ("outputArithmeticType",row (List.replicate ws.length 0)),
   ("show_format",text "off"),("outputToWorkspace",text "off"),
   ("variablePrefix",text "out"),("outputToModelAsWell",text "on")]

def joinArgs (n : Nat) : Args := [("defaults",key joinDefaults),("inputNum",num n)]

theorem parent_arguments (a : Args) (d w o ar b : Value) :
    parent a = ("defaults",key [("divisions",num 4),("div_size",row [32,0,16,16]),
      ("order",row [3,0,1,2]),("arith_type_out",text "Unsigned"),("bin_pt_out",num 0),
      ("draw_version",num 3)])::a ∧
    callback d w o ar b =
      [("divisions",d),("div_size",w),("order",o),("arith_type_out",ar),("bin_pt_out",b)] ∧
    maskArgs = callback (num 0) (num 1) (num 0) (text "Unsigned") (num 0) := ⟨rfl,rfl,rfl⟩

theorem child_arguments (ws : List Nat) (n : Nat) :
    splitArgs ws =
      [("defaults",key [("mode",text "divisions of equal size"),("outputNum",num 2),
        ("outputWidth",num 8),("outputBinaryPt",num 7),("outputArithmeticType",num 1),
        ("outputToWorkspace",text "off"),("variablePrefix",text "out"),("outputToModelAsWell",text "off"),
        ("block_version",num 1),("draw_version",num 3)]),
       ("mode",text "divisions of arbitrary size"),("outputNum",scalar .double (real ws.length)),
       ("outputWidth",.array .double [1,ws.length] (ws.map fun w : Nat => real w)),
       ("outputBinaryPt",.array .double [1,ws.length] (List.replicate ws.length (real 0))),
       ("outputArithmeticType",.array .double [1,ws.length] (List.replicate ws.length (real 0))),
       ("show_format",text "off"),("outputToWorkspace",text "off"),
       ("variablePrefix",text "out"),("outputToModelAsWell",text "on")] ∧
    joinArgs n = [("defaults",key [("inputNum",num 2)]),("inputNum",scalar .double (real n))] := by
  constructor
  · simp only [splitArgs, row, vector, List.length_map, List.map_map, List.map_replicate,
      List.length_replicate]
    rfl
  · rfl

theorem entries_contract (k : String) (v : Value) (xs : Args) :
    entries [] = .nil ∧ entries ((k,v)::xs) = .cons (text k) (.cons v (entries xs)) :=
  ⟨rfl,rfl⟩

theorem strict_snapshot (hash : Hash) (old : Cache) (a : Args) (d e : List Nat)
    (x y : Value) (xs ys : Cells)
    (before : old.snapshot = some (.cell d (.cons x xs)))
    (after : key a = .cell e (.cons y ys))
    (diff : d ≠ e ∨ x ≠ y ∨ xs ≠ ys) :
    sameState hash old a = false ∧ sameExact hash old a = false := by
  apply collision_miss
  rw [before,after]
  simp only [ne_eq, Option.some.injEq, Value.cell.injEq, Cells.cons.injEq]
  rintro ⟨rfl,rfl,rfl⟩
  simp at diff

theorem library_miss (hash : Hash) (a b : Args) :
    sameState hash (save hash true a) b = false ∧ sameExact hash (save hash true a) b = false :=
  collision_miss _ _ _ (by simp [save])

theorem duplicate_miss (hash : Hash) (k : String) (x y : Value) :
    sameExact hash (save hash false [(k,x),(k,y)]) [(k,x),(k,y)] = false := by
  simp [sameExact,save,fields]

theorem callback_hit (hash : Hash) (d w o ar b : Value) (ws : List Nat) (n : Nat) :
    let a := parent (callback d w o ar b)
    sameExact hash (save hash false a) a = true ∧
    sameExact hash (save hash false (splitArgs ws)) (splitArgs ws) = true ∧
    sameState hash (save hash false (joinArgs n)) (joinArgs n) = true := by
  refine ⟨saved_hit _ _ ?_,saved_hit _ _ ?_,?_⟩
  · change (["defaults","divisions","div_size","order","arith_type_out","bin_pt_out"] : List String).Nodup
    decide
  · change (["defaults","mode","outputNum","outputWidth","outputBinaryPt","outputArithmeticType",
      "show_format","outputToWorkspace","variablePrefix","outputToModelAsWell"] : List String).Nodup
    decide
  · simp [sameState,save]; rfl

def label : Arithmetic → String
  | .unsigned => "Unsigned"
  | .signed => "Signed  (2's comp)"
  | .floating => "Floating-point"

theorem labels : label .unsigned = "Unsigned" ∧ label .signed = "Signed  (2's comp)" ∧
    label .floating = "Floating-point" := ⟨rfl,rfl,rfl⟩

/-- Raw evaluated reads, before integer conversion. -/
def reads (a : Args) :=
  let xs := entries (parent a)
  (getVar "divisions" xs, getVar "div_size" xs, getVar "order" xs,
   getVar "arith_type_out" xs, getVar "bin_pt_out" xs)

theorem callback_reads (d w o ar b : Value) : reads (callback d w o ar b) = (d,w,o,ar,b) := by
  exact Prod.ext (lookup_priority _ _ _ rfl) (Prod.ext (lookup_priority _ _ _ rfl)
    (Prod.ext (lookup_priority _ _ _ rfl) (Prod.ext (lookup_priority _ _ _ rfl)
      (lookup_priority _ _ _ rfl))))

theorem default_reads :
    reads [] = (num 4,row [32,0,16,16],row [3,0,1,2],text "Unsigned",num 0) ∧
    reads maskArgs = (num 0,num 1,num 0,text "Unsigned",num 0) := by
  refine ⟨?_,callback_reads ..⟩
  have read (k : String) (v : Value) (hne : text k ≠ text "defaults")
      (he : findKey k (entries defaults) = some v) : getVar k (entries (parent [])) = v := by
    apply Eq.trans (fallback k _ (entries defaults) [1,2*defaults.length] _ rfl)
    · exact lookup_priority _ _ _ he
    · simp [parent,entries,findKey,Ne.symm hne]
  exact Prod.ext (read "divisions" _ (by decide) rfl)
    (Prod.ext (read "div_size" _ (by decide) rfl)
      (Prod.ext (read "order" _ (by decide) rfl)
        (Prod.ext (read "arith_type_out" _ (by decide) rfl) (read "bin_pt_out" _ (by decide) rfl))))

end Casper.Munge.Mask
