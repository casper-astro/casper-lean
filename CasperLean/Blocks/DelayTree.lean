import CasperLean.Core.EvalLemmas
import CasperLean.Core.StructureLemmas

/-!
# Exact-arithmetic specialization of `casper_library_delays/delay_tree`

The fixed callback in DelayTreeResolvedCorrespondence validates both inputs
before invoking the integer specialization. This lower layer also admits
synthetic rational plans for exercising construction and execution independently.
Only the validated integer path corresponds to delay_tree_columns.m.
-/
namespace Casper.Blocks.DelayTree
open Casper.HW

/-- Mask defaults; the initializer fallback is separately named below. -/
structure Params where
  fanout : ℚ := 2
  bfac : ℚ := 2
  deriving DecidableEq, Repr

def maskDefaults : Params := ⟨2, 2⟩
def initializerDefaults : Params := ⟨4, 2⟩

inductive Error
  | fanoutBelowOne
  | branchingBelowTwo
  | branchingExceedsFanout
  | fractionalDestination
  deriving DecidableEq, Repr

/-- A resolved complete tree, including final terminated leaves. -/
structure Shape where
  fanout : ℕ
  bfac : ℕ
  columns : ℕ
  deriving DecidableEq, Repr

def Shape.latency (s : Shape) : ℕ := s.columns + 1
/- Realize `Shape.latency.eq_1` here rather than in two unrelated downstream
modules (see `Resolved.isSource_fits_equations`). -/
theorem Shape.latency_equation : True := by
  have := @Shape.latency.eq_1
  trivial
def Shape.leaves (s : Shape) : ℕ := s.bfac ^ s.columns
def Shape.Valid (s : Shape) : Prop :=
  2 ≤ s.bfac ∧ 2 ≤ s.fanout ∧ 1 ≤ s.columns ∧ s.fanout ≤ s.leaves

/-- Ordered validation, then exact resolved loop geometry. Fractional fanout
is retained: it affects depth before the output loop floors the leaf count.
Fractional branching is a successful one-level tree when fanout equals bfac.
Otherwise the second parent requests a nonintegral child name. -/
def resolve (p : Params) : Except Error Shape :=
  if p.fanout < 1 then .error .fanoutBelowOne
  else if p.bfac < 2 then .error .branchingBelowTwo
  else if p.fanout < p.bfac then .error .branchingExceedsFanout
  else if p.bfac = (⌊p.bfac⌋₊ : ℚ) then
    .ok ⟨⌊p.fanout⌋₊, ⌊p.bfac⌋₊, Nat.clog ⌊p.bfac⌋₊ ⌈p.fanout⌉₊⟩
  else if p.fanout = p.bfac then
    .ok ⟨⌊p.fanout⌋₊, ⌊p.bfac⌋₊, 1⟩
  else .error .fractionalDestination

/-- Independent, exhaustive classification of the exact-name specialization.
The first three branches are the source's ordered early returns. -/
inductive Resolution : Params → Except Error Shape → Prop
  | fanout (p) (h : p.fanout < 1) : Resolution p (.error .fanoutBelowOne)
  | branching (p) (hf : 1 ≤ p.fanout) (hb : p.bfac < 2) :
      Resolution p (.error .branchingBelowTwo)
  | exceeds (p) (hf : 1 ≤ p.fanout) (hb : 2 ≤ p.bfac) (h : p.fanout < p.bfac) :
      Resolution p (.error .branchingExceedsFanout)
  | integral (p) (hb : 2 ≤ p.bfac) (hf : p.bfac ≤ p.fanout)
      (hi : p.bfac = (⌊p.bfac⌋₊ : ℚ)) :
      Resolution p (.ok ⟨⌊p.fanout⌋₊, ⌊p.bfac⌋₊, Nat.clog ⌊p.bfac⌋₊ ⌈p.fanout⌉₊⟩)
  | fractionalSingle (p) (hb : 2 ≤ p.bfac) (hf : p.fanout = p.bfac)
      (hi : p.bfac ≠ (⌊p.bfac⌋₊ : ℚ)) :
      Resolution p (.ok ⟨⌊p.fanout⌋₊, ⌊p.bfac⌋₊, 1⟩)
  | fractionalBroken (p) (hb : 2 ≤ p.bfac) (hf : p.bfac < p.fanout)
      (hi : p.bfac ≠ (⌊p.bfac⌋₊ : ℚ)) :
      Resolution p (.error .fractionalDestination)

theorem resolve_partition (p : Params) : Resolution p (resolve p) := by
  unfold resolve
  split_ifs with hf hb he hi hsame
  · exact .fanout p hf
  · exact .branching p (by linarith) hb
  · exact .exceeds p (by linarith) (by linarith) he
  · exact .integral p (by linarith) (by linarith) hi
  · exact .fractionalSingle p (by linarith) hsame hi
  · exact .fractionalBroken p (by linarith) (by rcases lt_or_eq_of_le (le_of_not_gt he) with h | h; exact h; exact False.elim (hsame h.symm)) hi

theorem resolution_exact {p : Params} {r : Except Error Shape} (h : Resolution p r) :
    resolve p = r := by
  cases h with
  | fanout hf =>
      rw [resolve, ite_eq_left hf]
  | branching hf hb =>
      rw [resolve, ite_eq_right (not_lt.mpr hf), ite_eq_left hb]
  | exceeds hf hb he =>
      rw [resolve, ite_eq_right (not_lt.mpr hf), ite_eq_right (not_lt.mpr hb), ite_eq_left he]
  | integral hb hf hi =>
      have hf1 : ¬ p.fanout < 1 := by linarith
      rw [resolve, ite_eq_right hf1, ite_eq_right (not_lt.mpr hb), ite_eq_right (not_lt.mpr hf), ite_eq_left hi]
  | fractionalSingle hb hf hi =>
      have hf1 : ¬ p.fanout < 1 := by linarith
      have hfb : ¬ p.fanout < p.bfac := by linarith
      rw [resolve, ite_eq_right hf1, ite_eq_right (not_lt.mpr hb), ite_eq_right hfb, ite_eq_right hi, ite_eq_left hf]
  | fractionalBroken hb hf hi =>
      have hf1 : ¬ p.fanout < 1 := by linarith
      have hfb : ¬ p.fanout < p.bfac := by linarith
      have hne : p.fanout ≠ p.bfac := by linarith
      rw [resolve, ite_eq_right hf1, ite_eq_right (not_lt.mpr hb), ite_eq_right hfb, ite_eq_right hi, ite_eq_right hne]

theorem resolve_iff (p : Params) (r : Except Error Shape) :
    resolve p = r ↔ Resolution p r := by
  constructor
  · rintro rfl; exact resolve_partition p
  · exact resolution_exact

theorem resolve_valid {p : Params} {s : Shape} (h : resolve p = .ok s) : s.Valid := by
  have hr := (resolve_iff p (.ok s)).mp h
  cases hr with
  | integral hb hf hi =>
      have hb' : 2 ≤ ⌊p.bfac⌋₊ := Nat.le_floor (by exact_mod_cast hb)
      have hf' : 2 ≤ ⌊p.fanout⌋₊ := Nat.le_floor (by exact_mod_cast hb.trans hf)
      have hc : 2 ≤ ⌈p.fanout⌉₊ := hf'.trans (Nat.floor_le_ceil _)
      have hcover : ⌈p.fanout⌉₊ ≤ ⌊p.bfac⌋₊ ^ Nat.clog ⌊p.bfac⌋₊ ⌈p.fanout⌉₊ :=
        Nat.le_pow_clog (by omega) _
      exact ⟨hb', hf', Nat.clog_pos (by omega) (by omega),
        (Nat.floor_le_ceil _).trans hcover⟩
  | fractionalSingle hb hf hi =>
      have hb' : 2 ≤ ⌊p.bfac⌋₊ := Nat.le_floor (by exact_mod_cast hb)
      simpa [Shape.Valid, Shape.leaves, hf] using
        (show 2 ≤ ⌊p.bfac⌋₊ ∧ 2 ≤ ⌊p.bfac⌋₊ ∧ 1 ≤ 1 ∧ ⌊p.bfac⌋₊ ≤ ⌊p.bfac⌋₊ from
          ⟨hb', hb', by omega, le_rfl⟩)

/-- Every integer configuration, with no negative inputs erased by a cast. -/
theorem integer_partition (f b : ℤ) :
    resolve ⟨f, b⟩ =
      if f < 1 then .error .fanoutBelowOne
      else if b < 2 then .error .branchingBelowTwo
      else if f < b then .error .branchingExceedsFanout
      else .ok ⟨f.toNat, b.toNat, Nat.clog b.toNat f.toNat⟩ := by
  by_cases hf : f < 1
  · simp [resolve, hf, show (f : ℚ) < 1 by exact_mod_cast hf]
  by_cases hb : b < 2
  · simp [resolve, hf, hb, show ¬ (f : ℚ) < 1 by exact_mod_cast hf,
      show (b : ℚ) < 2 by exact_mod_cast hb]
  by_cases he : f < b
  · simp [resolve, hf, hb, he, show ¬ (f : ℚ) < 1 by exact_mod_cast hf,
      show ¬ (b : ℚ) < 2 by exact_mod_cast hb, show (f : ℚ) < b by exact_mod_cast he]
  have hfn : (f.toNat : ℤ) = f := Int.toNat_of_nonneg (by omega)
  have hbn : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
  have hfq : (f : ℚ) = (f.toNat : ℚ) := by exact_mod_cast hfn.symm
  have hbq : (b : ℚ) = (b.toNat : ℚ) := by exact_mod_cast hbn.symm
  simp [resolve, hf, hb, he, hfq, hbq,
    show ¬ (f.toNat : ℚ) < 1 by rw [← hfq]; exact_mod_cast hf,
    show ¬ (b.toNat : ℚ) < 2 by rw [← hbq]; exact_mod_cast hb,
    show ¬ (f.toNat : ℚ) < b.toNat by rw [← hfq, ← hbq]; exact_mod_cast he]

/-- For integral branching the depth is exactly the least exponent covering
the unfloored fanout, including fractional fanout above a power boundary. -/
theorem integral_depth (f : ℚ) (b : ℕ) (hb : 2 ≤ b) (k : ℕ) :
    Nat.clog b ⌈f⌉₊ ≤ k ↔ f ≤ (b : ℚ) ^ k := by
  rw [Nat.clog_le_iff_le_pow (by omega), Nat.ceil_le]
  norm_cast


/-- All rational fanouts with integral legal branching resolve constructively. -/
theorem integral_resolution (f : ℚ) (b : ℕ) (hb : 2 ≤ b) (hf : (b : ℚ) ≤ f) :
    resolve ⟨f, b⟩ = .ok ⟨⌊f⌋₊, b, Nat.clog b ⌈f⌉₊⟩ := by
  have hbq : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
  have h := resolution_exact (Resolution.integral ⟨f, b⟩ hbq hf (by simp))
  simpa using h

theorem integral_shape_valid (f : ℚ) (b : ℕ) (hb : 2 ≤ b) (hf : (b : ℚ) ≤ f) :
    (Shape.mk ⌊f⌋₊ b (Nat.clog b ⌈f⌉₊)).Valid :=
  resolve_valid (integral_resolution f b hb hf)

/-- Every legal natural-parameter configuration resolves to a useful shape. -/
theorem natural_resolution (f b : ℕ) (hb : 2 ≤ b) (hf : b ≤ f) :
    resolve ⟨f, b⟩ = .ok ⟨f, b, Nat.clog b f⟩ := by
  simpa using integral_resolution (f : ℚ) b hb (by exact_mod_cast hf)

theorem natural_shape_valid (f b : ℕ) (hb : 2 ≤ b) (hf : b ≤ f) :
    (Shape.mk f b (Nat.clog b f)).Valid :=
  resolve_valid (natural_resolution f b hb hf)

/-- Full trees at every positive depth are legal; no useful-operation
assumption is hidden in `Shape.Valid`. -/
theorem full_tree_resolution (b k : ℕ) (hb : 2 ≤ b) (hk : 1 ≤ k) :
    resolve ⟨b ^ k, b⟩ = .ok ⟨b ^ k, b, k⟩ := by
  have hbf : b ≤ b ^ k := by
    calc
      b = b ^ 1 := by simp
      _ ≤ b ^ k := Nat.pow_le_pow_right (by omega) hk
  simpa [Nat.clog_pow b k (by omega)] using natural_resolution (b ^ k) b hb hbf

theorem full_tree_valid (b k : ℕ) (hb : 2 ≤ b) (hk : 1 ≤ k) :
    (Shape.mk (b ^ k) b k).Valid :=
  resolve_valid (full_tree_resolution b k hb hk)

/-- The successful fractional-branching class of the exact-name specialization
also has legal shapes. Other formatted-name successes use the resolved builder. -/
theorem fractional_single_resolution (b : ℚ) (hb : 2 ≤ b)
    (hi : b ≠ (⌊b⌋₊ : ℚ)) :
    resolve ⟨b, b⟩ = .ok ⟨⌊b⌋₊, ⌊b⌋₊, 1⟩ :=
  resolution_exact (.fractionalSingle ⟨b, b⟩ hb rfl hi)

theorem fractional_single_valid (b : ℚ) (hb : 2 ≤ b)
    (hi : b ≠ (⌊b⌋₊ : ℚ)) : (Shape.mk ⌊b⌋₊ ⌊b⌋₊ 1).Valid :=
  resolve_valid (fractional_single_resolution b hb hi)

/-- Source column 2, parent row 2, child group 1 requests row `1 + b`.
For nonintegral branching this cannot name any natural-numbered register. -/
theorem fractional_destination_absent (b : ℚ) (hb : 2 ≤ b)
    (hi : b ≠ (⌊b⌋₊ : ℚ)) : ¬ ∃ r : ℕ, 1 + b = (r : ℚ) := by
  rintro ⟨r, hr⟩
  have hr1 : 1 ≤ r := by
    have hrq : (1 : ℚ) ≤ r := by linarith
    exact_mod_cast hrq
  have he : b = ((r - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hr1]
    norm_num
    linarith
  apply hi
  rw [he]
  simp

theorem mask_defaults_resolve : resolve maskDefaults = .ok ⟨2, 2, 1⟩ := by
  decide

theorem initializer_defaults_resolve : resolve initializerDefaults = .ok ⟨4, 2, 2⟩ := by
  decide

/-- A fractional fanout retains its depth effect before output-count flooring. -/
theorem fractional_fanout_witness : resolve ⟨5/2, 2⟩ = .ok ⟨2, 2, 2⟩ := by
  have hf : ⌊(5/2 : ℚ)⌋₊ = 2 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  have hc : ⌈(5/2 : ℚ)⌉₊ = 3 := (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)
  norm_num [resolve, hf, hc, show Nat.clog 2 3 = 2 by decide]

/-- Fractional branching is legal in the equal-parameter one-level case. -/
theorem fractional_equal_witness : resolve ⟨5/2, 5/2⟩ = .ok ⟨2, 2, 1⟩ := by
  have hf : ⌊(5/2 : ℚ)⌋₊ = 2 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  norm_num [resolve, hf]

/-- With a second level, fractional branching reaches an absent exact node name. -/
theorem fractional_destination_witness :
    resolve ⟨3, 5/2⟩ = .error .fractionalDestination := by
  have hf : ⌊(5/2 : ℚ)⌋₊ = 2 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  norm_num [resolve, hf]

/-- Validation checks fanout first, even when both parameters are invalid. -/
theorem negative_fanout_priority (b : ℚ) :
    resolve ⟨-1, b⟩ = .error .fanoutBelowOne := by
  norm_num [resolve]

theorem zero_fanout_priority (b : ℚ) :
    resolve ⟨0, b⟩ = .error .fanoutBelowOne := by
  norm_num [resolve]

theorem one_fanout_no_success (b : ℚ) :
    resolve ⟨1, b⟩ =
      if b < 2 then .error .branchingBelowTwo else .error .branchingExceedsFanout := by
  by_cases hb : b < 2
  · simp [resolve, hb]
  · have he : (1 : ℚ) < b := by linarith
    simp [resolve, hb, he]

theorem negative_branching_priority (f : ℚ) (hf : 1 ≤ f) :
    resolve ⟨f, -1⟩ = .error .branchingBelowTwo := by
  norm_num [resolve, not_lt.mpr hf]

theorem branching_exceeds_witness :
    resolve ⟨2, 3⟩ = .error .branchingExceedsFanout := by
  decide

/-- Zero-based identities are rendered with the source's one-based names. -/
inductive Vertex | input | reg (column row : ℕ) | output (row : ℕ) | terminator (row : ℕ)
  deriving DecidableEq, Repr

def vertexName : Vertex → String
  | .input => "in"
  | .reg c r => s!"delay_c{c+1}_r{r+1}"
  | .output r => s!"out{r+1}"
  | .terminator r => s!"term{r+1}"

def terminal (s : Shape) (r : ℕ) : Vertex :=
  if r < s.fanout then .output r else .terminator r

def terminalPrim (s : Shape) (r : ℕ) : Prim :=
  if r < s.fanout then .outport (r+1) else .sink "built-in/terminator" []

def parent (s : Shape) (c r : ℕ) : Vertex :=
  if c = 0 then .input else .reg (c-1) (r / s.bfac)

/-- One root register, every complete branching stage, then one output or
terminator per final leaf. No terminated register is pruned. Retiming is true
for a redraw and false for the separately inspected saved library default. -/
def drawing (s : Shape) (retiming : Bool := true) : Netlist Vertex :=
  { blocks := [(.input, .inport 1)] ++
      (List.range (s.columns+1)).flatMap (fun c =>
        (List.range (s.bfac^c)).map fun r => (.reg c r, .delay 1 retiming)) ++
      (List.range s.leaves).map (fun r => (terminal s r, terminalPrim s r))
    wires := (List.range (s.columns+1)).flatMap (fun c =>
        (List.range (s.bfac^c)).map fun r => ⟨parent s c r, 1, .reg c r, 1⟩) ++
      (List.range s.leaves).map (fun r => ⟨.reg s.columns r, 1, terminal s r, 1⟩)
    name := vertexName }

def generate (p : Params) : Except Error (Netlist Vertex) :=
  (resolve p).map fun s => drawing s true

/-- The three early validation returns retain the old graph. A fractional-name
failure happens after deletion/rebuilding has begun: `none` expressly does not
promise any retained usable graph. Other frontend lifecycle effects are external. -/
def redraw (old : Netlist Vertex) (p : Params) : Option (Netlist Vertex) :=
  match generate p with
  | .error .fractionalDestination => none
  | .error _ => some old
  | .ok nl => some nl

theorem redraw_rejected (old : Netlist Vertex) (p : Params) (e : Error)
    (he : e ≠ .fractionalDestination)
    (h : resolve p = .error e) : redraw old p = some old := by
  cases e <;> simp_all [redraw, generate, Except.map]

theorem redraw_partial_failure (old : Netlist Vertex) (p : Params)
    (h : resolve p = .error .fractionalDestination) : redraw old p = none := by
  simp [redraw, generate, h, Except.map]

end Casper.Blocks.DelayTree
