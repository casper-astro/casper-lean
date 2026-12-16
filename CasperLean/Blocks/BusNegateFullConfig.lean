import CasperLean.Blocks.BusNegateFullTypes
import Mathlib.Data.List.Dedup

/-! The parent validates and normalizes before looking up the drawing.
The delegated Slice checks occur during redraw. The integer adapter and
the evaluated name/value adapter share the same layout and circuit builder. -/

namespace Casper.BusNegateFull

instance circuitValidDecidable (c : Circuit) : Decidable c.Valid :=
  inferInstanceAs (Decidable (c.lanes ≠ [] ∧
    ∀ l ∈ c.lanes, 0 < l.width ∧ l.bp ≤ (l.width : Int)))

structure ParamVector where
  values : List Int
  column : Bool := false
  deriving DecidableEq, Repr

structure RawConfig where
  widths : ParamVector := ⟨[0], false⟩
  points : ParamVector := ⟨[8], false⟩
  overflow : ParamVector := ⟨[1], false⟩
  complex : Bool := false
  misc : Bool := false
  floating : Int := 1
  floatType : Int := 1
  expWidth : Int := 8
  fracWidth : Int := 24
  nVectors : Int := 1
  latency : Int := 2
  canonicalLibrary : Bool := false
  deriving DecidableEq, Repr

/-- Numeric interpretation of the evaluated library mask, not the char-valued
initializer fallbacks. -/
def libraryDefaults : RawConfig := { canonicalLibrary := true }

inductive ConfigError where
  | inputLengthConflict (widthCount pointCount : Nat)
  | inputReplication
  | badParameter (name : String)
  | invalidPolicy (index : Nat) (code : Int)
  | offsetLimit (index : Nat)
  | notVector
  | maskMismatch
  | maskEvaluation (name : String)
  | overflowReplication (count overflowCount : Nat)
  | nonpositiveWidth (lane : Nat) (width : Int)
  | binaryPoint (lane : Nat) (point width : Int)
  | undefinedOverflow (code : Int)
  | negativeLatency (latency : Int)
  | invalidResolvedShape
  deriving DecidableEq, Repr

/-- MATLAB repmat flattened in column-major order for a row or column vector. -/
def tile {α : Type} : Nat → List α → List α
  | 0, _ => []
  | n + 1, xs => xs ++ tile n xs

/-- Row-vector complex expansion doubles each adjacent component. -/
def adjacentDouble {α : Type} : List α → List α
  | [] => []
  | a :: xs => a :: a :: adjacentDouble xs

/-- Reshape to a row before replication, irrespective of initial orientation. -/
def expandVector (v : ParamVector) (count : Nat) (complex : Bool) : List Int :=
  let xs := tile (count / v.values.length) v.values
  if complex then adjacentDouble xs else xs

def allZeroWidths (v : ParamVector) : Bool := v.values.all (· == 0)

def effectivePoints (r : RawConfig) : ParamVector :=
  if r.floating = 1 then ⟨[0], false⟩ else r.points

def componentCount (r : RawConfig) : Nat :=
  max r.widths.values.length (effectivePoints r).values.length

def sourceOutputLengthConflict (count policies : Nat) : Bool :=
  policies == 0 || count % policies != 0

def decodeOverflow (code : Int) : Option Overflow :=
  if code = 0 then some .wrap
  else if code = 1 then some .saturate
  else if code = 2 then some .flagError
  else none

def resolveOverflow : List Int → Except ConfigError (List Overflow)
  | [] => .ok []
  | code :: rest =>
    match decodeOverflow code with
    | none => .error (.undefinedOverflow code)
    | some selected => (resolveOverflow rest).map (selected :: ·)

def checkPolicies : List Int → Nat → Option ConfigError
  | [], _ => none
  | code :: rest, i =>
    if (decodeOverflow code).isNone then some (.invalidPolicy i code)
    else checkPolicies rest (i+1)

def flintmax : Nat := 9007199254740992

/-- bus_expand checks each lane's width before its binary point. -/
def firstFormatError : List Int → List Int → Nat → Nat → Option ConfigError
  | [], [], _, _ => none
  | w :: ws, b :: bs, i, used =>
    if w ≤ 0 then some (.nonpositiveWidth i w)
    else if flintmax < used + w.toNat then some (.offsetLimit i)
    else if w < b then some (.binaryPoint i b w)
    else firstFormatError ws bs (i + 1) (used + w.toNat)
  | _, _, _, _ => some .invalidResolvedShape

def attachModes : List Int → List Int → List Overflow → List Lane
  | w :: ws, b :: bs, mode :: modes =>
    ⟨w.toNat, b, mode⟩ :: attachModes ws bs modes
  | _, _, _ => []

/-- Run the resolved signal-format and overflow clauses in source order. The
nonnegative-latency check belongs to the explicit vendor-domain adapter. -/
def resolveExpanded (r : RawConfig) (ws bs : List Int) (codes : List Int) :
    Except ConfigError Circuit :=
  match firstFormatError ws bs 0 0 with
  | some error => .error error
  | none =>
    match resolveOverflow codes with
    | .error error => .error error
    | .ok modes =>
      if r.latency < 0 then .error (.negativeLatency r.latency)
      else
        let c : Circuit := {
          lanes := attachModes ws bs modes
          mode := if r.floating = 1 then .floating else .fixed
          fracWidth := r.fracWidth
          latency := r.latency.toNat
          misc := r.misc }
        if c.Valid then .ok c else .error .invalidResolvedShape

structure Layout where
  config : RawConfig
  widths : List Int
  points : List Int
  policies : List Int

def normalize (r : RawConfig) : Except ConfigError Layout :=
  match checkPolicies r.overflow.values 1 with
  | some e => .error e
  | none =>
    let ps := effectivePoints r
    let nw := r.widths.values.length
    let nb := ps.values.length
    if nw ≠ nb ∧ min nw nb ≠ 1 then .error (.inputLengthConflict nw nb)
    else if nw = 0 ∨ nb = 0 then .error .inputReplication
    else
      let n := max nw nb
      let no := r.overflow.values.length
      if sourceOutputLengthConflict n no then .error (.overflowReplication n no)
      else .ok ⟨r, expandVector r.widths n r.complex, expandVector ps n r.complex,
        expandVector r.overflow n r.complex⟩

def floatConfig (r : RawConfig) : RawConfig :=
  let e := if r.floatType = 2 then r.expWidth else 8
  let f := if r.floatType = 2 then r.fracWidth else 24
  {r with
    widths := ⟨List.replicate r.nVectors.toNat (e + f), false⟩,
    points := ⟨[0], false⟩, fracWidth := f, expWidth := e}

def prepare (r : RawConfig) : Except ConfigError (Option Layout) :=
  if r.floating = 1 ∧ ¬(r.canonicalLibrary = true ∧ allZeroWidths r.widths = true) then
    if r.nVectors ≤ 0 then .error (.badParameter "n_vectors")
    else if r.floatType = 2 ∧ r.expWidth ≤ 0 then .error (.badParameter "exp_width")
    else if r.floatType = 2 ∧ r.fracWidth ≤ 0 then .error (.badParameter "frac_width")
    else (normalize (floatConfig r)).map some
  else if allZeroWidths r.widths then .ok none
  else (normalize r).map some

def finish : Option Layout → Except ConfigError (Option Circuit)
  | none => .ok none
  | some l => (resolveExpanded l.config l.widths l.points l.policies).map some

def resolve (r : RawConfig) : Except ConfigError (Option Circuit) :=
  (prepare r).bind finish

@[simp] theorem tile_zero {α : Type} (xs : List α) : tile 0 xs = [] := rfl
@[simp] theorem tile_succ {α : Type} (n : Nat) (xs : List α) :
    tile (n + 1) xs = xs ++ tile n xs := rfl

@[simp] theorem tile_length {α : Type} (n : Nat) (xs : List α) :
    (tile n xs).length = n * xs.length := by
  induction n with
  | zero => simp [tile]
  | succ n ih => simp [tile, ih, Nat.succ_mul, Nat.add_comm]

@[simp] theorem adjacentDouble_length {α : Type} (xs : List α) :
    (adjacentDouble xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [adjacentDouble, ih]; omega

theorem expandVector_length (v : ParamVector) (n : Nat) (complex : Bool)
    (h : v.values.length ∣ n) :
    (expandVector v n complex).length = (if complex then 2 else 1) * n := by
  have hm := Nat.div_mul_cancel h
  cases complex <;> simp [expandVector, hm]

theorem input_count_divisibility (nw nb : Nat) (hw : 0 < nw) (hb : 0 < nb)
    (h : ¬(nw ≠ nb ∧ min nw nb ≠ 1)) :
    nw ∣ max nw nb ∧ nb ∣ max nw nb := by
  have cases' : nw = nb ∨ nw = 1 ∨ nb = 1 := by omega
  rcases cases' with heq | heq | heq
  · subst nb
    simp
  · subst nw
    simp [Nat.max_eq_right hb]
  · subst nb
    simp [Nat.max_eq_left hw]

/-- Every source-normalized vector has the identical positive lane count,
including independent row/column orientations and proper overflow divisors. -/
theorem normalized_shapes (r : RawConfig)
    (hw : 0 < r.widths.values.length)
    (hb : 0 < (effectivePoints r).values.length)
    (hi : ¬(r.widths.values.length ≠ (effectivePoints r).values.length ∧
      min r.widths.values.length (effectivePoints r).values.length ≠ 1))
    (ho : r.overflow.values.length ∣ componentCount r) :
    let n := componentCount r
    let ws := expandVector r.widths n r.complex
    let bs := expandVector (effectivePoints r) n r.complex
    let codes := expandVector r.overflow n r.complex
    ws ≠ [] ∧ ws.length = bs.length ∧ codes.length = ws.length := by
  dsimp only
  obtain ⟨hwd, hbd⟩ := input_count_divisibility _ _ hw hb hi
  have hwl := expandVector_length r.widths (componentCount r) r.complex hwd
  have hbl := expandVector_length (effectivePoints r) (componentCount r) r.complex hbd
  have hol := expandVector_length r.overflow (componentCount r) r.complex ho
  have hn : 0 < componentCount r := lt_of_lt_of_le hw (Nat.le_max_left _ _)
  have hf : 0 < (if r.complex then 2 else 1 : Nat) := by cases r.complex <;> decide
  constructor
  · intro hz
    have hzlen := congrArg List.length hz
    rw [hwl] at hzlen
    have := Nat.mul_pos hf hn
    simp only [List.length_nil] at hzlen
    omega
  · exact ⟨hwl.trans hbl.symm, hol.trans hwl.symm⟩

theorem resolveOverflow_length (xs : List Int) (modes : List Overflow)
    (h : resolveOverflow xs = .ok modes) : modes.length = xs.length := by
  induction xs generalizing modes with
  | nil => simp_all [resolveOverflow]
  | cons x xs ih =>
    cases hx : decodeOverflow x <;> cases hr : resolveOverflow xs <;>
      simp [resolveOverflow,hx,hr,Except.map] at h
    subst modes
    simp [ih _ hr]

theorem policy_count_exact (n k : Nat) :
    sourceOutputLengthConflict n k = false ↔ k ≠ 0 ∧ k ∣ n := by
  simp [sourceOutputLengthConflict, Nat.dvd_iff_mod_eq_zero]

theorem all_zero_clears (r : RawConfig) (h : allZeroWidths r.widths = true)
    (hf : r.floating ≠ 1 ∨ r.canonicalLibrary = true) :
    resolve r = .ok none := by
  rcases hf with hf|hf <;> simp [resolve,prepare,h,hf,Except.bind,finish]

/-- Child format validity, stated without calling the frontend. -/
def FormatsValid : List Int → List Int → Prop
  | [], [] => True
  | w :: ws, b :: bs => 0 < w ∧ b ≤ w ∧ FormatsValid ws bs
  | _, _ => False

theorem checked_formats (ws bs : List Int) (i used : Nat)
    (h : firstFormatError ws bs i used = none) : FormatsValid ws bs := by
  induction ws generalizing bs i used with
  | nil =>
    cases bs with
    | nil => trivial
    | cons b bs => cases h
  | cons w ws ih =>
    cases bs with
    | nil => cases h
    | cons b bs =>
      simp only [firstFormatError] at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · exact ⟨by omega, by omega, ih bs _ _ h⟩

theorem formats_length (ws bs : List Int) (h : FormatsValid ws bs) :
    ws.length = bs.length := by
  induction ws generalizing bs with
  | nil => cases bs <;> simp_all [FormatsValid]
  | cons w ws ih =>
    cases bs with
    | nil => contradiction
    | cons b bs => simpa using congrArg Nat.succ (ih bs h.2.2)

theorem attachModes_formats (ws bs : List Int) (modes : List Overflow)
    (h : FormatsValid ws bs) :
    ∀ l ∈ attachModes ws bs modes, 0 < l.width ∧ l.bp ≤ (l.width : Int) := by
  induction ws generalizing bs modes with
  | nil => simp [attachModes]
  | cons w ws ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      cases modes with
      | nil => simp [attachModes]
      | cons mode modes =>
        rcases h with ⟨hw, hb, hf⟩
        intro l hl
        change l ∈ ⟨w.toNat, b, mode⟩ :: attachModes ws bs modes at hl
        rcases List.mem_cons.mp hl with hhead | htail
        · subst l
          have hc : (w.toNat : Int) = w := Int.toNat_of_nonneg (by omega)
          exact ⟨Int.pos_iff_toNat_pos.mp hw, by simpa only [hc] using hb⟩
        · exact ih bs modes hf l htail

theorem attachModes_length (ws bs : List Int) (modes : List Overflow)
    (hwb : ws.length = bs.length) (hwm : ws.length = modes.length) :
    (attachModes ws bs modes).length = ws.length := by
  induction ws generalizing bs modes with
  | nil => simp [attachModes]
  | cons w ws ih =>
    cases bs with
    | nil => simp at hwb
    | cons b bs =>
      cases modes with
      | nil => simp at hwm
      | cons mode modes =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hwb hwm
        simpa [attachModes] using congrArg Nat.succ (ih bs modes hwb hwm)

/-- The final defensive validity guard accepts every nonempty format-checked
array with one parsed overflow mode per lane. These are input-side conditions;
no signal conclusion is a premise. -/
theorem expanded_success (r : RawConfig) (ws bs codes : List Int)
    (modes : List Overflow) (hne : ws ≠ [])
    (hformat : firstFormatError ws bs 0 0 = none)
    (hmodes : resolveOverflow codes = .ok modes)
    (hsize : codes.length = ws.length) (hlat : 0 ≤ r.latency) :
    resolveExpanded r ws bs codes = .ok {
      lanes := attachModes ws bs modes
      mode := if r.floating = 1 then .floating else .fixed
      fracWidth := r.fracWidth, latency := r.latency.toNat, misc := r.misc } := by
  have hf := checked_formats ws bs 0 0 hformat
  have hlb := formats_length ws bs hf
  have hlm : ws.length = modes.length := by
    rw [resolveOverflow_length codes modes hmodes, hsize]
  have hn : attachModes ws bs modes ≠ [] := by
    intro hz
    have hzlen := congrArg List.length hz
    rw [attachModes_length ws bs modes hlb hlm] at hzlen
    exact hne (List.length_eq_zero_iff.mp hzlen)
  have hv : Circuit.Valid {
      lanes := attachModes ws bs modes
      mode := if r.floating = 1 then .floating else .fixed
      fracWidth := r.fracWidth, latency := r.latency.toNat, misc := r.misc } :=
    ⟨hn, attachModes_formats ws bs modes hf⟩
  simp only [resolveExpanded, hformat, hmodes, not_lt_of_ge hlat, ↓reduceIte]
  exact ite_eq_left hv

private theorem guarded_ok_valid {c c' : Circuit} {e : ConfigError}
    (h : (if c'.Valid then Except.ok c' else Except.error e) = Except.ok c) : c.Valid := by
  by_cases hv : c'.Valid
  · rw [ite_eq_left hv] at h
    cases h
    exact hv
  · rw [ite_eq_right hv] at h
    cases h

theorem resolveExpanded_valid (r : RawConfig) (ws bs codes : List Int) (c : Circuit)
    (h : resolveExpanded r ws bs codes = .ok c) : c.Valid := by
  unfold resolveExpanded at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · exact guarded_ok_valid h

theorem finish_valid (l : Option Layout) (c : Circuit)
    (h : finish l = .ok (some c)) : c.Valid := by
  cases l with
  | none => cases h
  | some l =>
    cases he : resolveExpanded l.config l.widths l.points l.policies <;>
      simp [finish, he, Except.map] at h
    subst c
    exact resolveExpanded_valid _ _ _ _ _ he

theorem resolve_valid (r : RawConfig) (c : Circuit)
    (h : resolve r = .ok (some c)) : c.Valid := by
  cases he : prepare r <;> simp [resolve, he, Except.bind] at h
  exact finish_valid _ _ h

/-- Every total resolution is classified: rejection, successful cleanup, or a
valid active circuit. This theorem assumes no desired output behavior. -/
theorem resolution_partition (r : RawConfig) :
    (∃ e, resolve r = .error e) ∨ resolve r = .ok none ∨
      ∃ c, resolve r = .ok (some c) ∧ c.Valid := by
  cases h : resolve r with
  | error e => exact Or.inl ⟨e, rfl⟩
  | ok result =>
    cases result with
    | none => exact Or.inr (Or.inl rfl)
    | some c => exact Or.inr (Or.inr ⟨c, rfl, resolve_valid r c h⟩)

theorem ignored_parameters (r : RawConfig) (ft ew nv : Int) (hf : r.floating ≠ 1) :
    resolve { r with floatType := ft, expWidth := ew, nVectors := nv } = resolve r := by
  simp only [resolve, prepare, hf, false_and, ↓reduceIte]
  unfold normalize
  simp only [effectivePoints, hf, ↓reduceIte]
  cases checkPolicies r.overflow.values 1 <;> simp only
  repeat' first | rfl | split

theorem invalid_policy_at (pre post : List Int) (i : Nat) (x : Int)
    (hp : ∀ v ∈ pre, (decodeOverflow v).isSome) (hx : decodeOverflow x = none) :
    checkPolicies (pre ++ x :: post) i = some (.invalidPolicy (i + pre.length) x) := by
  induction pre generalizing i with
  | nil => simp [checkPolicies,hx]
  | cons v vs ih =>
    obtain ⟨h,hs⟩ := List.forall_mem_cons.mp hp
    cases he : decodeOverflow v <;> simp [he] at h
    simp [checkPolicies,he,ih _ hs]; omega

def overflowCode : Overflow → Int
  | .wrap => 0
  | .saturate => 1
  | .flagError => 2

@[simp] theorem decodeOverflow_code (mode : Overflow) :
    decodeOverflow (overflowCode mode) = some mode := by cases mode <;> decide

theorem resolveOverflow_replicate (mode : Overflow) (n : Nat) :
    resolveOverflow (List.replicate n (overflowCode mode)) = .ok (List.replicate n mode) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, resolveOverflow, ih, Except.map]

theorem tile_replicate {α : Type} (a : α) (r n : Nat) :
    tile r (List.replicate n a) = List.replicate (r * n) a := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [tile_succ, ih, Nat.succ_mul, Nat.add_comm (r * n) n, List.replicate_add]

theorem tile_singleton {α : Type} (a : α) (n : Nat) :
    tile n [a] = List.replicate n a := by
  simpa using tile_replicate a n 1

theorem adjacentDouble_replicate {α : Type} (a : α) (n : Nat) :
    adjacentDouble (List.replicate n a) = List.replicate (2 * n) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, adjacentDouble, ih]
    have heq : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    rw [heq, List.replicate_succ, List.replicate_succ]

theorem expandVector_repeated (a : Int) (n : Nat) (hn : 0 < n) (complex : Bool) :
    expandVector ⟨List.replicate n a, false⟩ n complex =
      List.replicate ((if complex then 2 else 1) * n) a := by
  cases complex <;>
    simp [expandVector, Nat.div_self hn, tile,
      adjacentDouble_replicate]

theorem expandVector_scalar (a : Int) (n : Nat) (complex : Bool) :
    expandVector ⟨[a], false⟩ n complex =
      List.replicate ((if complex then 2 else 1) * n) a := by
  cases complex <;> simp [expandVector, tile_singleton, adjacentDouble_replicate]

theorem firstFormatError_replicate (w b : Int) (n i used : Nat) (hw : 0 < w) (hb : b ≤ w)
    (hmax : used + n * w.toNat ≤ flintmax) :
    firstFormatError (List.replicate n w) (List.replicate n b) i used = none := by
  induction n generalizing i used with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul] at hmax
    have h : ¬flintmax < used + w.toNat := by omega
    simp [List.replicate_succ, firstFormatError, not_le_of_gt hw, h, not_lt_of_ge hb,
      ih (i+1) (used+w.toNat) (by omega)]

theorem attachModes_replicate (w b : Int) (mode : Overflow) (n : Nat) :
    attachModes (List.replicate n w) (List.replicate n b) (List.replicate n mode) =
      List.replicate n ⟨w.toNat, b, mode⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, attachModes, ih]

def uniformParameters (n : Nat) (w b latency : Int)
    (floating complex misc : Bool) (mode : Overflow) : RawConfig := {
  widths := ⟨List.replicate n w, false⟩
  points := ⟨[b], false⟩
  overflow := ⟨[overflowCode mode], false⟩
  floating := if floating then 1 else 0
  nVectors := n
  complex := complex, misc := misc, latency := latency }

def uniformCircuit (n : Nat) (w b latency : Int)
    (floating complex misc : Bool) (mode : Overflow) : Circuit := {
  lanes := List.replicate ((if complex then 2 else 1) * n)
    ⟨if floating then 32 else w.toNat, if floating then 0 else b, mode⟩
  mode := if floating then .floating else .fixed
  fracWidth := 24, latency := latency.toNat, misc := misc }

theorem normalization_success (r : RawConfig) (n : Nat) (w b : Int) (mode : Overflow)
    (hn : 0 < n) (hw : r.widths = ⟨List.replicate n w, false⟩)
    (hb : effectivePoints r = ⟨[b],false⟩) (ho : r.overflow = ⟨[overflowCode mode],false⟩) :
    let m := (if r.complex then 2 else 1) * n
    normalize r = .ok ⟨r, List.replicate m w, List.replicate m b,
      List.replicate m (overflowCode mode)⟩ := by
  simp [normalize, hw, hb, ho, checkPolicies, sourceOutputLengthConflict,Nat.mod_one,
    Nat.ne_of_gt hn, Nat.max_eq_left hn, Nat.min_eq_right hn, expandVector_repeated _ _ hn,
    expandVector_scalar]

theorem uniform_parameters_resolve (n : Nat) (w b latency : Int)
    (floating complex misc : Bool) (mode : Overflow)
    (hn : 0 < n) (hw : 0 < w) (hb : b ≤ w) (hlat : 0 ≤ latency)
    (fit : ((if complex then 2 else 1) * n) * (if floating then 32 else w.toNat) ≤ flintmax) :
    resolve (uniformParameters n w b latency floating complex misc mode) =
      .ok (some (uniformCircuit n w b latency floating complex misc mode)) := by
  let r := uniformParameters n w b latency floating complex misc mode
  let q := if floating then floatConfig r else r
  let m := (if complex then 2 else 1) * n
  let width := if floating then (32 : Int) else w
  let point := if floating then 0 else b
  have hm : 0 < m := Nat.mul_pos (by cases complex <;> decide) hn
  have hwidth : 0 < width := by unfold width; split <;> omega
  have hpoint : point ≤ width := by cases floating <;> simp_all [point,width]
  have hfit : 0 + m * width.toNat ≤ flintmax := by
    cases floating <;> simpa [m,width] using fit
  have hzero : allZeroWidths r.widths = false := by
    cases n with
    | zero => omega
    | succ k => simp [r, uniformParameters, allZeroWidths, List.replicate_succ, ne_of_gt hw]
  have hp : prepare r = (normalize q).map some := by
    unfold prepare
    rw [hzero]
    cases floating <;> simp [q,r,uniformParameters,hn.ne']
  have hws : q.widths = ⟨List.replicate n width,false⟩ := by
    cases floating <;> simp [q,r,uniformParameters,floatConfig,width]
  have hbs : effectivePoints q = ⟨[point],false⟩ := by cases floating <;> rfl
  have ho : q.overflow = ⟨[overflowCode mode],false⟩ := by cases floating <;> rfl
  have hq : q.complex = complex := by cases floating <;> rfl
  have hl : q.latency = latency := by cases floating <;> rfl
  have hnorm := normalization_success q n width point mode hn hws hbs ho
  simp only [hq] at hnorm
  have hexp := expanded_success q (List.replicate m width) (List.replicate m point)
    (List.replicate m (overflowCode mode)) (List.replicate m mode)
    (by intro h; have := List.length_eq_zero_iff.mpr h; simp [hm.ne'] at this)
    (firstFormatError_replicate width point m 0 0 hwidth hpoint hfit)
    (resolveOverflow_replicate mode m) (by simp) (by omega)
  change resolve r = _
  rw [resolve,hp,hnorm]
  change (resolveExpanded q (List.replicate m width) (List.replicate m point)
    (List.replicate m (overflowCode mode))).map some = _
  rw [hexp,attachModes_replicate]
  cases floating <;> rfl

theorem uniform_parameters_valid (n : Nat) (w b latency : Int)
    (floating complex misc : Bool) (mode : Overflow)
    (hn : 0 < n) (hw : 0 < w) (hb : b ≤ w) (hlat : 0 ≤ latency)
    (fit : ((if complex then 2 else 1) * n) * (if floating then 32 else w.toNat) ≤ flintmax) :
    (uniformCircuit n w b latency floating complex misc mode).Valid ∧
    (uniformCircuit n w b latency floating complex misc mode).lanes.length =
      (if complex then 2 else 1) * n := by
  exact ⟨resolve_valid _ _ (uniform_parameters_resolve n w b latency floating complex misc mode
    hn hw hb hlat fit), by simp [uniformCircuit]⟩

theorem complex_orientation_witness (xs : List Int) (n : Nat) (column : Bool) :
    expandVector ⟨xs,column⟩ n true = adjacentDouble (tile (n / xs.length) xs) := rfl

theorem overflow_divisor_witness :
    resolve {
      widths := ⟨[3,4,5,6], true⟩, points := ⟨[0],false⟩,
      floating := 0, overflow := ⟨[0,1],true⟩ } = .ok (some
        ⟨[⟨3,0,.wrap⟩,⟨4,0,.saturate⟩,⟨5,0,.wrap⟩,⟨6,0,.saturate⟩],.fixed,24,2,false⟩) := by decide

theorem stale_mode_witness :
    resolveOverflow [1,-7,2,99] = .error (.undefinedOverflow (-7)) ∧
    resolve { overflow := ⟨[1,-7,2,99],true⟩ } = .error (.invalidPolicy 2 (-7)) := by decide

theorem first_invalid_mode_witness :
    resolveOverflow [-1, 0] = .error (.undefinedOverflow (-1)) := by decide

theorem library_empty_witness : resolve libraryDefaults = .ok none ∧
    resolve { libraryDefaults with canonicalLibrary := false } =
      .ok (some ⟨[⟨32,0,.saturate⟩],.floating,24,2,false⟩) := by decide

theorem empty_priority_witness :
    resolve { libraryDefaults with
      widths := ⟨[0, 0], true⟩,
      points := ⟨[], false⟩, overflow := ⟨[], false⟩, latency := -9 } = .ok none := by decide

theorem negative_latency_witness :
    resolve { libraryDefaults with widths := ⟨[8], false⟩, latency := -1 } =
      .error (.negativeLatency (-1)) := by decide

theorem negative_point_witness :
    ∃ c, resolve { libraryDefaults with
      widths := ⟨[3], false⟩,
      points := ⟨[-4], false⟩, floating := 0, latency := 0 } = .ok (some c) ∧
      c.lanes = [⟨3, -4, .saturate⟩] := by
  refine ⟨⟨[⟨3, -4, .saturate⟩], .fixed, 24, 0, false⟩, ?_⟩
  decide

theorem numeric_flag_distinction_witness :
    (effectivePoints { libraryDefaults with floating := 1 }).values = [0] ∧
    (effectivePoints { libraryDefaults with floating := 2 }).values = [8] := by decide

theorem input_length_priority_witness :
    resolve { libraryDefaults with
      widths := ⟨[1, 1], false⟩,
      points := ⟨[0, 0, 0], false⟩, overflow := ⟨[], false⟩,
      floating := 0, latency := -1 } = .error (.inputLengthConflict 2 3) := by decide

theorem child_format_priority_witness :
    resolve {
      widths := ⟨[0,8],false⟩, points := ⟨[0],false⟩,
      floating := 0, latency := -1 } = .error (.nonpositiveWidth 0 0) := by decide

theorem binary_point_priority_witness :
    resolve {
      widths := ⟨[3],false⟩, points := ⟨[4],false⟩,
      floating := 0, latency := -1 } = .error (.binaryPoint 0 4 3) := by decide

theorem empty_vector_rejection_witness :
    resolve { widths := ⟨[],false⟩, floating := 0 } = .ok none ∧
    resolve { overflow := ⟨[],false⟩ } = .error (.overflowReplication 1 0) := by decide

theorem nondivisor_overflow_witness :
    resolve { nVectors := 3, complex := true, overflow := ⟨[0, 1],true⟩ } =
      .error (.overflowReplication 3 2) := by decide

theorem floating_override_witness :
    resolve {
      widths := ⟨[8],false⟩, points := ⟨[99,99,99],true⟩, nVectors := 2,
      expWidth := 5, fracWidth := 11, floatType := 2 } =
      .ok (some ⟨[⟨16,0,.saturate⟩,⟨16,0,.saturate⟩],.floating,11,2,false⟩) := by decide

/- Evaluated MATLAB values. Dimensions are MATLAB size vectors. Payloads are
column-major. A real number and a complex number with zero imaginary part
have the same pair of components. Floating components are exact rationals
or distinguished nonfinite values, after conversion to the input class. -/
inductive Class where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64
  | logical | char
  deriving DecidableEq

inductive Part where
  | finite (q : Rat)
  | posInf | negInf | nan
  deriving DecidableEq

abbrev Number := Part × Part

def realNumber (n : Int) : Number := (.finite n, .finite 0)

def asInteger : Number → Option Int
  | (.finite q, .finite y) => if y = 0 ∧ q.den = 1 then some q.num else none
  | _ => none

inductive Value where
  | array (cls : Class) (dims : List Nat) (data : List Number)
  | cell (dims : List Nat) (data : List Value)

def vector (c : Class) (col : Bool) (xs : List Number) : Value :=
  .array c (if col then [xs.length,1] else [1,xs.length]) xs

def row (xs : List Int) := vector .double false (xs.map realNumber)
def num (x : Int) := row [x]

def utf16 (s : String) : List Nat :=
  s.toList.flatMap fun c =>
    let n := c.toNat
    if n < 65536 then [n]
    else [55296 + (n-65536)/1024, 56320 + (n-65536)%1024]

def text (s : String) : Value :=
  let units := utf16 s
  .array .char (if units.isEmpty then [0,0] else [1,units.length])
    (units.map fun n => realNumber n)

/-- A cell header frames precisely its own children, even for empty cells. -/
inductive Token where
  | leaf (cls : Option Class) (dims : List Nat) (data : List Number)
  | header (dims : List Nat) (count : Nat)
  deriving DecidableEq

mutual
  def view (strict : Bool) : Value → List Token
    | .array c d xs => [.leaf (if strict then some c else none) d xs]
    | .cell d xs => .header d xs.length :: views strict xs
  def views (strict : Bool) : List Value → List Token
    | [] => []
    | v::vs => view strict v ++ views strict vs
end

def hasNaN (v : Value) : Bool :=
  (view false v).any fun t => match t with
    | .header _ _ => false
    | .leaf _ _ xs => xs.any fun z => decide (z.1 = .nan ∨ z.2 = .nan)

def isequaln (a b : Value) := decide (view false a = view false b)
def isequal (a b : Value) := !hasNaN a && !hasNaN b && isequaln a b
def sameValues (a b : Value) := decide (view true a = view true b)

/-- Boolean result in an if condition. A cell of character vectors gives
one comparison per element. Short-circuit operands additionally require
a scalar result, checked in decodeMask before consuming either selector. -/
def strcmp (v : Value) (s : String) : Bool :=
  match v with
  | .cell _ xs => !xs.isEmpty && xs.all (fun x => sameValues x (text s))
  | _ => sameValues v (text s)

def nonScalarCell : Value → Bool
  | .cell d _ => d != [1,1]
  | _ => false

theorem strcmp_scalar_cell (v : Value) (s : String) :
    strcmp (.cell [1,1] [v]) s = sameValues v (text s) := by simp [strcmp]

theorem strcmp_cell_condition (d : List Nat) (xs : List Value) (s : String) :
    strcmp (.cell d xs) s = true ↔ xs ≠ [] ∧ ∀ x ∈ xs, sameValues x (text s) = true := by
  simp [strcmp]

def outerClass : Value → Option Class
  | .array c _ _ => some c
  | .cell _ _ => none

theorem leaf_comparison (c k : Class) (d e : List Nat) (xs ys : List Number) :
    (isequaln (.array c d xs) (.array k e ys) = true ↔ d = e ∧ xs = ys) ∧
    (sameValues (.array c d xs) (.array k e ys) = true ↔ c = k ∧ d = e ∧ xs = ys) := by
  simp [isequaln,sameValues,view]

theorem cell_comparison (b : Bool) (d : List Nat) (vs : List Value) :
    view b (.cell d vs) = .header d vs.length :: vs.flatMap (view b) := by
  rw [view]
  congr 1
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [views,ih]

theorem scalar_shape (c : Class) (x : Number) : vector c true [x] = vector c false [x] := rfl

theorem strict_snapshot (c k : Class) (d e : List Nat) (xs ys : List Number) :
    sameValues (.cell [1,1] [.cell [1,1] [.array c d xs]])
      (.cell [1,1] [.cell [1,1] [.array k e ys]]) = true ↔ c = k ∧ d = e ∧ xs = ys := by
  simp [sameValues,view,views]

theorem numeric_equality (c : Class) (x : Int) :
    isequal (.array c [1,1] [realNumber x]) (num x) = true := by
  simp [isequal,hasNaN,isequaln,realNumber,view,num,row,vector]

theorem equality_examples :
    utf16 "𝄞" = [55348,56606] ∧
    isequal (text "𝄞") (row [55348,56606]) = true ∧
    isequal (text "\x01") (num 1) = true ∧
    isequal (.array .single [1,1] [(.finite 1,.finite 0)]) (num 1) = true ∧
    isequal (.array .double [1,1] [(.finite 1,.finite 1)]) (num 1) = false ∧
    isequaln (.array .double [0,2] []) (.array .double [2,0] []) = false ∧
    isequaln (.array .double [0,0] []) (.array .double [0,2] []) = false ∧
    sameValues (vector .double true [realNumber 1]) (num 1) = true := by decide

theorem nan_comparison (z : Part) :
    let a := Value.array .single [1,1] [(.nan,z)]
    let b := Value.array .double [1,1] [(.nan,z)]
    isequal a b = false ∧ isequaln a b = true ∧ sameValues a b = false := by
  simp [isequal,isequaln,hasNaN,sameValues,view]

abbrev Args := List (String × Value)

def serialize (args : Args) : Value :=
  .cell [1,2 * args.length] (args.flatMap fun p => [text p.1,p.2])

def keyed (defaults args : Args) : Args := ("defaults",serialize defaults) :: args

/-- Examine only odd positions. Each value carries its own recursively
computed lookup, so the defaults source cannot diverge from the key. -/
def pairLookup (name : String) : List (Value × Option Value) → Option (Value × Option Value)
  | (k,_) :: v :: rest => if strcmp k name then some v else pairLookup name rest
  | _ => none

mutual
  def lookupCell (name : String) : Value → Option Value
    | .array _ _ _ => none
    | .cell _ xs =>
      let pairs := lookups name xs
      match pairLookup name pairs with
      | some p => some p.1
      | none => (pairLookup "defaults" pairs).bind Prod.snd
  def lookups (name : String) : List Value → List (Value × Option Value)
    | [] => []
    | v::vs => (v,lookupCell name v)::lookups name vs
end

def getVar (key : Value) (name : String) : Value :=
  (lookupCell name key).getD (.array .double [1,1] [(.nan,.finite 0)])

theorem pair_step (k v : Value) (a b : Option Value) (xs : List (Value × Option Value))
    (name : String) :
    pairLookup name ((k,a)::(v,b)::xs) =
      if strcmp k name then some (v,b) else pairLookup name xs := rfl

theorem recursive_lookup (name : String) (d : List Nat) (xs : List Value) :
    lookupCell name (.cell d xs) =
      let pairs := xs.map fun v => (v, lookupCell name v)
      match pairLookup name pairs with
      | some p => some p.1
      | none => (pairLookup "defaults" pairs).bind Prod.snd := by
  have h : lookups name xs = xs.map (fun v => (v,lookupCell name v)) := by
    induction xs <;> simp_all [lookups]
  rw [lookupCell,h]

theorem lookup_examples :
    getVar (serialize [("k",text "x"),("x",num 8),("x",num 9)]) "x" = num 8 ∧
    getVar (serialize (keyed (keyed [("x",num 7)] []) [("defaults",num 0)])) "x" = num 7 ∧
    getVar (serialize (keyed [("x",num 1)] [("x",num 2)])) "x" = num 2 := by
  constructor
  · rfl
  constructor <;> rfl

def defaults : Args :=
  [("drawing_revision",num 4), ("n_bits_in",row [8,8,8]), ("bin_pt_in",num 8),
   ("cmplx",text "off"), ("floating_point",text "off"), ("float_type",text "single"),
   ("exp_width",num 8), ("frac_width",num 24), ("n_vectors",num 1),
   ("overflow",num 1), ("misc",text "off"), ("csp_latency",num 2)]

structure Mask where
  widths : Value
  points : Value
  floating : Value
  floatType : Value
  expWidth : Value
  fracWidth : Value
  nVectors : Value
  complex : Value
  overflow : Value
  latency : Value
  misc : Value

def callback (m : Mask) : Args :=
  [("n_bits_in",m.widths), ("bin_pt_in",m.points), ("floating_point",m.floating),
   ("float_type",m.floatType), ("exp_width",m.expWidth), ("frac_width",m.fracWidth),
   ("n_vectors",m.nVectors), ("cmplx",m.complex), ("overflow",m.overflow),
   ("csp_latency",m.latency), ("misc",m.misc)]

def libraryMask : Mask :=
  ⟨num 0,num 8,num 1,num 1,num 8,num 24,num 1,text "off",num 1,num 2,text "off"⟩

def readMask (args : Args) : Mask :=
  let get := getVar (serialize (keyed defaults args))
  ⟨get "n_bits_in",get "bin_pt_in",get "floating_point",get "float_type",get "exp_width",
    get "frac_width",get "n_vectors",get "cmplx",get "overflow",get "csp_latency",get "misc"⟩

def floatingOn (v : Value) := strcmp v "on" || isequal v (num 1)
def customOn (v : Value) := isequal v (num 2) || strcmp v "custom"

def scalarInt : Value → Option Int
  | .array c [1,1] [x] => if c = .char then none else asInteger x
  | _ => none

def positiveScalar (name : String) (v : Value) : Except ConfigError Int :=
  match scalarInt v with
  | some z => if 0 < z then .ok z else .error (.badParameter name)
  | none => .error (.badParameter name)

def isEmpty : Value → Bool
  | .array _ d _ | .cell d _ => d.contains 0

def vectorShape : Value → Bool
  | .array _ [r,s] xs => (r == 1 || s == 1) && r*s == xs.length
  | _ => false

def zeroWidths : Value → Bool
  | .array _ _ xs => xs.all fun z => decide (z = realNumber 0)
  | _ => false

def integers (field : String) : Value → Except ConfigError ParamVector
  | .array c [r,s] xs =>
    if c = .char then .error (.badParameter field)
    else match xs.mapM asInteger with
    | none => .error (.badParameter field)
    | some zs => .ok ⟨zs, s == 1 && r != 1⟩
  | _ => .error (.badParameter field)

def canonical (path : String) (lib : Bool) := path == "casper_library_bus/bus_negate" && lib

/-- Unused fields need no conversion. In particular the disabled fixed
descriptors of a floating instance do not constrain the generated lanes. -/
def decodeMask (path : String) (lib : Bool) (m : Mask) : Except ConfigError RawConfig := do
  if nonScalarCell m.floating then throw (.badParameter "floating_point")
  let zero := zeroWidths m.widths
  let fp := floatingOn m.floating && !(canonical path lib && zero)
  if !fp && (isEmpty m.widths || zero) then
    return { floating := 0, canonicalLibrary := canonical path lib }
  let nv ← if fp then positiveScalar "n_vectors" m.nVectors else .ok 1
  if fp && nonScalarCell m.floatType then throw (.badParameter "float_type")
  let custom := fp && customOn m.floatType
  let ew ← if custom then positiveScalar "exp_width" m.expWidth else .ok 8
  let fw ← if custom then positiveScalar "frac_width" m.fracWidth else .ok 24
  if (!fp && (!vectorShape m.widths || !vectorShape m.points)) ||
      (!isEmpty m.overflow && !vectorShape m.overflow) then throw .notVector
  let os ← if isEmpty m.overflow then .ok (⟨[],false⟩ : ParamVector)
    else integers "overflow" m.overflow
  let ws ← if fp then .ok (⟨[0],false⟩ : ParamVector) else integers "n_bits_in" m.widths
  let bs ← if fp then .ok (⟨[0],false⟩ : ParamVector) else integers "bin_pt_in" m.points
  let some latency := scalarInt m.latency | throw (.badParameter "csp_latency")
  return {
    widths := ws, points := bs, overflow := os, floating := if fp then 1 else 0
    floatType := if custom then 2 else 1, expWidth := ew, fracWidth := fw, nVectors := nv
    complex := strcmp m.complex "on", misc := strcmp m.misc "on", latency := latency }

def validate (path maskType : String) (lib : Bool) (args : Args) :
    Except ConfigError (Option Layout) :=
  if maskType = "bus_negate" then (decodeMask path lib (readMask args)).bind prepare
  else .error .maskMismatch

def resolveArgs (path : String) (lib : Bool) (args : Args) :=
  (validate path "bus_negate" lib args).bind finish

theorem selectors (v : Value) :
    (floatingOn v = true ↔ strcmp v "on" = true ∨ isequal v (num 1) = true) ∧
    (customOn v = true ↔ isequal v (num 2) = true ∨ strcmp v "custom" = true) := by
  simp [floatingOn,customOn]

theorem positive_iff (v : Value) (k : String) (z : Int) :
    positiveScalar k v = .ok z ↔ scalarInt v = some z ∧ 0 < z := by
  cases h : scalarInt v <;> simp [positiveScalar,h]
  split <;> simp_all <;> grind

theorem format_override (r : RawConfig) :
    (floatConfig r).widths.values = List.replicate r.nVectors.toNat
      ((if r.floatType = 2 then r.expWidth else 8) + (if r.floatType = 2 then r.fracWidth else 24)) ∧
    (floatConfig r).points = ⟨[0],false⟩ ∧
    (floatConfig r).fracWidth = (if r.floatType = 2 then r.fracWidth else 24) := ⟨rfl,rfl,rfl⟩

theorem floating_layout (r : RawConfig) (hf : r.floating = 1)
    (active : ¬(r.canonicalLibrary = true ∧ allZeroWidths r.widths = true)) :
    prepare r =
      if r.nVectors ≤ 0 then .error (.badParameter "n_vectors")
      else if r.floatType = 2 ∧ r.expWidth ≤ 0 then .error (.badParameter "exp_width")
      else if r.floatType = 2 ∧ r.fracWidth ≤ 0 then .error (.badParameter "frac_width")
      else (normalize (floatConfig r)).map some := by
  rw [prepare,ite_eq_left (And.intro hf active)]

theorem policy_rejection (r : RawConfig) (e : ConfigError)
    (h : checkPolicies r.overflow.values 1 = some e) : normalize r = .error e := by
  simp [normalize,h]

theorem count_rejection (r : RawConfig) (hw : 0 < r.widths.values.length)
    (hb : 0 < (effectivePoints r).values.length)
    (hc : ¬(r.widths.values.length ≠ (effectivePoints r).values.length ∧
      min r.widths.values.length (effectivePoints r).values.length ≠ 1))
    (ho : checkPolicies r.overflow.values 1 = none)
    (bad : r.overflow.values.length = 0 ∨ ¬r.overflow.values.length ∣ componentCount r) :
    normalize r = .error (.overflowReplication (componentCount r) r.overflow.values.length) := by
  have h : sourceOutputLengthConflict (componentCount r) r.overflow.values.length = true := by
    rw [← Bool.not_eq_false,policy_count_exact]
    tauto
  unfold componentCount at *
  simp [normalize,ho,hc,hw.ne',hb.ne',h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem fallback_fixed :
    resolveArgs "" false [] = .ok (some
      ⟨List.replicate 3 ⟨8,8,.saturate⟩,.fixed,24,2,false⟩) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem evaluated_instances :
    resolveArgs "casper_library_bus/bus_negate" true (callback libraryMask) = .ok none ∧
    resolveArgs "model/copied" true (callback libraryMask) =
      .ok (some ⟨[⟨32,0,.saturate⟩],.floating,24,2,false⟩) ∧
    resolveArgs "casper_library_bus/bus_negate" false (callback libraryMask) =
      .ok (some ⟨[⟨32,0,.saturate⟩],.floating,24,2,false⟩) := by decide +kernel

/- A hash is only a fast rejection test. The guarantees hold even if every
argument collides. Parameters store the ordered setfield log and read last. -/
abbrev Hash := Value → Nat

structure Cache where
  version : Option Value := none
  state : Option Nat := none
  snapshot : Option Value := none
  parameters : Option Args := none
  persistent : Bool := false

def sameState (hash : Hash) (c : Cache) (a : Args) : Bool :=
  c.version.any (fun v => isequal v (num 3)) &&
  decide (c.state = some (hash (serialize a))) &&
  c.snapshot.any (fun v => sameValues v (serialize a))

def parameterMatch (ps a : Args) : Bool :=
  decide ((ps.map Prod.fst).eraseDups.length = a.length) &&
    a.all fun p => (ps.reverse.lookup p.1).any fun v =>
      decide (outerClass v = outerClass p.2) && isequaln v p.2

def sameStateExact (hash : Hash) (c : Cache) (a : Args) : Bool :=
  sameState hash c a && c.parameters.any (fun ps => parameterMatch ps a)

def saveState (hash : Hash) (lib : Bool) (args : Args) : Cache :=
  if lib then ⟨none,none,none,some args,true⟩
  else ⟨some (num 3),some (hash (serialize args)),some (serialize args),some args,true⟩

def expire (c : Cache) : Cache := { c with state := none }

def invalidate (c : Cache) : Cache :=
  if c.parameters.isSome && c.state.isSome then expire c else c

private theorem option_hit {α : Type} (p : α → Bool) (v : Option α) :
    v.any p = true ↔ ∃ x, v = some x ∧ p x = true := by cases v <;> simp

theorem snapshot_iff (hash : Hash) (c : Cache) (a : Args) :
    sameState hash c a = true ↔
      (∃ v, c.version = some v ∧ isequal v (num 3) = true) ∧
      c.state = some (hash (serialize a)) ∧
      ∃ v, c.snapshot = some v ∧ view true v = view true (serialize a) := by
  simp [sameState,option_hit,sameValues,and_assoc]

theorem collision_miss (hash : Hash) (c : Cache) (a : Args)
    (h : ∀ v, c.snapshot = some v → view true v ≠ view true (serialize a)) :
    sameState hash c a = false ∧ sameStateExact hash c a = false := by
  have he : sameState hash c a = false := by
    rw [← Bool.not_eq_true,snapshot_iff]
    rintro ⟨_,_,v,hv,hv'⟩
    exact h v hv hv'
  simp [he,sameStateExact]

theorem exact_hit_iff (hash : Hash) (c : Cache) (a : Args) :
    sameStateExact hash c a = true ↔ sameState hash c a = true ∧
      ∃ ps, c.parameters = some ps ∧ (ps.map Prod.fst).eraseDups.length = a.length ∧
        ∀ p ∈ a, ∃ v, ps.reverse.lookup p.1 = some v ∧
          outerClass v = outerClass p.2 ∧ isequaln v p.2 = true := by
  simp [sameStateExact,parameterMatch,option_hit]

theorem saved_hit (hash : Hash) (a b : Args) :
    sameState hash (saveState hash false a) b = true ↔
      hash (serialize a) = hash (serialize b) ∧
      view true (serialize a) = view true (serialize b) := by
  have hv : isequal (num 3) (num 3) = true := by decide
  simp [sameState,saveState,hv,sameValues]

theorem cache_writes (hash : Hash) (a : Args) (c : Cache) :
    saveState hash false a =
      ⟨some (num 3),some (hash (serialize a)),some (serialize a),some a,true⟩ ∧
    saveState hash true a = ⟨none,none,none,some a,true⟩ ∧
    expire c = ⟨c.version,none,c.snapshot,c.parameters,c.persistent⟩ ∧
    invalidate c = (if c.parameters.isSome && c.state.isSome then expire c else c) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem expired_miss (h : Hash) (c : Cache) (a b : Args) :
    sameState h (expire c) a = false ∧ sameState h (saveState h true b) a = false := by
  simp [sameState,expire,saveState]

theorem last_parameter (h : Hash) (lib : Bool) (args : Args) (k : String) (v : Value) :
    ((saveState h lib (args ++ [(k,v)])).parameters.bind fun ps =>
      ps.reverse.lookup k) = some v := by
  cases lib <;> simp [saveState]

structure Located where
  parent : String
  name : String
  handle : Nat

def handles (parent name : String) (xs : List Located) : List Nat :=
  ((xs.filter fun b => b.parent == parent && b.name == name).map (·.handle)).dedup.mergeSort

theorem handles_exact (p n : String) (xs : List Located) :
    handles p n xs =
      ((xs.filter fun b => b.parent == p && b.name == n).map (·.handle)).dedup.mergeSort := rfl

theorem handles_ascending (p n : String) (xs : List Located) :
    (handles p n xs).Pairwise (· ≤ ·) := by
  unfold handles
  have h := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by simp; intros; omega) (by simp; intros; omega)
    (((xs.filter fun b => b.parent == p && b.name == n).map (·.handle)).dedup)
  simpa using h

theorem handle_membership (p n : String) (xs : List Located) (k : Nat) :
    k ∈ handles p n xs ↔ ∃ b ∈ xs, (b.parent = p ∧ b.name = n) ∧ b.handle = k := by
  simp [handles,and_assoc]

theorem distinct_handles (p n : String) (xs : List Located) : (handles p n xs).Nodup := by
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _)

theorem defaults_exact :
    defaults =
      [("drawing_revision",num 4), ("n_bits_in",row [8,8,8]), ("bin_pt_in",num 8),
       ("cmplx",text "off"), ("floating_point",text "off"), ("float_type",text "single"),
       ("exp_width",num 8), ("frac_width",num 24), ("n_vectors",num 1),
       ("overflow",num 1), ("misc",text "off"), ("csp_latency",num 2)] := rfl


theorem libraryMask_exact :
    libraryMask =
      ⟨num 0,num 8,num 1,num 1,num 8,num 24,num 1,text "off",num 1,num 2,text "off"⟩ := rfl


theorem callback_exact (m : Mask) :
    callback m =
      [("n_bits_in",m.widths), ("bin_pt_in",m.points), ("floating_point",m.floating),
       ("float_type",m.floatType), ("exp_width",m.expWidth), ("frac_width",m.fracWidth),
       ("n_vectors",m.nVectors), ("cmplx",m.complex), ("overflow",m.overflow),
       ("csp_latency",m.latency), ("misc",m.misc)] := rfl


theorem readMask_exact (args : Args) :
    readMask args =
      let get := getVar (serialize (keyed defaults args))
      ⟨get "n_bits_in",get "bin_pt_in",get "floating_point",get "float_type",get "exp_width",
        get "frac_width",get "n_vectors",get "cmplx",get "overflow",get "csp_latency",get "misc"⟩ := rfl


theorem decodeMask_exact (path : String) (lib : Bool) (m : Mask) :
    decodeMask path lib m = do
      if nonScalarCell m.floating then throw (.badParameter "floating_point")
      let zero := zeroWidths m.widths
      let fp := floatingOn m.floating && !(canonical path lib && zero)
      if !fp && (isEmpty m.widths || zero) then
        return { floating := 0, canonicalLibrary := canonical path lib }
      let nv ← if fp then positiveScalar "n_vectors" m.nVectors else .ok 1
      if fp && nonScalarCell m.floatType then throw (.badParameter "float_type")
      let custom := fp && customOn m.floatType
      let ew ← if custom then positiveScalar "exp_width" m.expWidth else .ok 8
      let fw ← if custom then positiveScalar "frac_width" m.fracWidth else .ok 24
      if (!fp && (!vectorShape m.widths || !vectorShape m.points)) ||
          (!isEmpty m.overflow && !vectorShape m.overflow) then throw .notVector
      let os ← if isEmpty m.overflow then .ok (⟨[],false⟩ : ParamVector)
        else integers "overflow" m.overflow
      let ws ← if fp then .ok (⟨[0],false⟩ : ParamVector) else integers "n_bits_in" m.widths
      let bs ← if fp then .ok (⟨[0],false⟩ : ParamVector) else integers "bin_pt_in" m.points
      let some latency := scalarInt m.latency | throw (.badParameter "csp_latency")
      return {
        widths := ws, points := bs, overflow := os, floating := if fp then 1 else 0
        floatType := if custom then 2 else 1, expWidth := ew, fracWidth := fw, nVectors := nv
        complex := strcmp m.complex "on", misc := strcmp m.misc "on", latency := latency } := rfl


theorem validate_exact (path maskType : String) (lib : Bool) (args : Args) :
    validate path maskType lib args =
      if maskType = "bus_negate" then (decodeMask path lib (readMask args)).bind prepare
      else .error .maskMismatch := rfl


theorem shape_exact (c : Class) (r s : Nat) (xs : List Number) :
    vectorShape (.array c [r,s] xs) = true ↔ (r = 1 ∨ s = 1) ∧ r*s = xs.length := by
  simp [vectorShape]

theorem scalar_exact (c : Class) (v : Number) :
    scalarInt (.array c [1,1] [v]) = if c = .char then none else asInteger v := rfl

theorem class_integer (c : Class) (x : Int) (h : c ≠ .char) :
    scalarInt (.array c [1,1] [realNumber x]) = some x := by
  simp [scalarInt,h,asInteger,realNumber]

theorem limits_exact (w b : Int) (i a : Nat) (ws bs : List Int) :
    flintmax = 9007199254740992 ∧ firstFormatError (w::ws) (b::bs) i a =
      if w ≤ 0 then some (.nonpositiveWidth i w)
      else if 9007199254740992 < a + w.toNat then some (.offsetLimit i)
      else if w < b then some (.binaryPoint i b w)
      else firstFormatError ws bs (i+1) (a+w.toNat) := ⟨rfl,rfl⟩

theorem decode_exact (x : Int) :
    decodeOverflow x = (if x = 0 then some .wrap else if x = 1 then some .saturate
      else if x = 2 then some .flagError else none) := rfl

theorem overflow_step (x : Int) (xs : List Int) :
    resolveOverflow (x::xs) = match decodeOverflow x with
    | none => .error (.undefinedOverflow x)
    | some m => (resolveOverflow xs).map (m :: ·) := rfl

theorem serialization (a : Args) (ds : Args) :
    serialize a = .cell [1,2*a.length] (a.flatMap fun p => [text p.1,p.2]) ∧
      keyed ds a = ("defaults",serialize ds) :: a := ⟨rfl,rfl⟩

theorem vector_construction (c : Class) (col : Bool) (xs : List Number) :
    vector c col xs = .array c (if col then [xs.length,1] else [1,xs.length]) xs := rfl

theorem character_units (s : String) :
    utf16 s = s.toList.flatMap (fun c =>
      if c.toNat < 0x10000 then [c.toNat]
      else [0xd800 + (c.toNat-0x10000)/1024, 0xdc00 + (c.toNat-0x10000)%1024]) ∧
    text s = .array .char (if (utf16 s).isEmpty then [0,0] else [1,(utf16 s).length])
      ((utf16 s).map fun n => realNumber n) := ⟨rfl,rfl⟩

theorem number_exact (q y : Rat) :
    asInteger (.finite q,.finite y) = (if y = 0 ∧ q.den = 1 then some q.num else none) ∧
    asInteger (.nan,.finite y) = none ∧ asInteger (.posInf,.finite y) = none ∧
    asInteger (.negInf,.finite y) = none := ⟨rfl,rfl,rfl,rfl⟩

theorem comparisons_exact (a b : Value) :
    (isequal a b = true ↔ hasNaN a = false ∧ hasNaN b = false ∧ view false a = view false b) ∧
    (isequaln a b = true ↔ view false a = view false b) ∧
    (sameValues a b = true ↔ view true a = view true b) := by
  simp [isequal,isequaln,sameValues,and_assoc]

theorem recursive_values (v : Value) (vs : List Value) (b : Bool) :
    views b [] = [] ∧ views b (v::vs) = view b v ++ views b vs := ⟨rfl,rfl⟩

theorem getVar_exact (name : String) (v : Value) :
    getVar v name = (lookupCell name v).getD (.array .double [1,1] [(.nan,.finite 0)]) := rfl

theorem class_examples :
    [Class.double,.single,.int8,.uint8,.int16,.uint16,.int32,.uint32,.int64,.uint64,.logical].all
      (fun c => scalarInt (.array c [1,1] [realNumber 1]) == some 1) = true ∧
    floatingOn (text "off") = false ∧ floatingOn (text "on") = true ∧
    floatingOn (num 2) = false ∧ customOn (text "custom") = true ∧
    customOn (text "\x02") = true ∧ positiveScalar "x" (text "\x01") = .error (.badParameter "x") := by
  decide +kernel

theorem invalid_format_examples :
    decodeMask "" false {libraryMask with nVectors := .array .double [1,2] [realNumber 1,realNumber 2]} = .error (.badParameter "n_vectors") ∧
    decodeMask "" false {libraryMask with nVectors := .array .single [1,1] [(.nan,.finite 0)]} =
      .error (.badParameter "n_vectors") ∧
    decodeMask "" false {libraryMask with floatType := text "custom", expWidth := num 0} =
      .error (.badParameter "exp_width") ∧
    decodeMask "" false {libraryMask with floatType := num 2, fracWidth := num (-1)} =
      .error (.badParameter "frac_width") := by decide +kernel

theorem normalization_exact (r : RawConfig) :
    let nw := r.widths.values.length
    let nb := (effectivePoints r).values.length
    let n := max nw nb
    let k := r.overflow.values.length
    normalize r =
      match checkPolicies r.overflow.values 1 with
      | some e => .error e
      | none =>
        if nw ≠ nb ∧ min nw nb ≠ 1 then .error (.inputLengthConflict nw nb)
        else if nw = 0 ∨ nb = 0 then .error .inputReplication
        else if sourceOutputLengthConflict n k then .error (.overflowReplication n k)
        else .ok ⟨r,expandVector r.widths n r.complex,expandVector (effectivePoints r) n r.complex,
          expandVector r.overflow n r.complex⟩ := rfl

theorem attach_exact (w b : Int) (o : Overflow) (ws bs : List Int) (os : List Overflow) :
    attachModes (w::ws) (b::bs) (o::os) =
      ⟨w.toNat,b,o⟩ :: attachModes ws bs os := rfl

theorem resolution_exact (path : String) (lib : Bool) (args : Args) (r : RawConfig) (l : Layout) :
    resolve r = (prepare r).bind finish ∧
    resolveArgs path lib args = (validate path "bus_negate" lib args).bind finish ∧
    finish (some l) = (resolveExpanded l.config l.widths l.points l.policies).map some ∧
    finish none = .ok none := ⟨rfl,rfl,rfl,rfl⟩

theorem exact_float_parameters (r : RawConfig) :
    floatConfig r = { r with
      widths := ⟨List.replicate r.nVectors.toNat ((if r.floatType = 2 then r.expWidth else 8) +
        (if r.floatType = 2 then r.fracWidth else 24)),false⟩
      points := ⟨[0],false⟩
      fracWidth := if r.floatType = 2 then r.fracWidth else 24
      expWidth := if r.floatType = 2 then r.expWidth else 8 } := rfl

theorem fixed_prepare (r : RawConfig) (hf : r.floating ≠ 1) :
    prepare r = if allZeroWidths r.widths then .ok none else (normalize r).map some := by
  simp [prepare,hf]

theorem lane_policy_shape (v : ParamVector) (n : Nat) (b : Bool) :
    expandVector v n b = if b then adjacentDouble (tile (n/v.values.length) v.values)
      else tile (n/v.values.length) v.values := rfl

theorem mixed_column_example :
    resolve { floating := 0, complex := true, widths := ⟨[3,5],true⟩, points := ⟨[-1,4],true⟩,
              overflow := ⟨[0,2],true⟩ } = .ok (some
      ⟨[⟨3,-1,.wrap⟩,⟨3,-1,.wrap⟩,⟨5,4,.flagError⟩,⟨5,4,.flagError⟩],.fixed,24,2,false⟩) := by decide

theorem imaginary_nan (z : Part) :
    let v := Value.array .double [1,1] [(z,.nan)]
    isequal v v = false ∧ isequaln v v = true := by
  simp [isequal,isequaln,hasNaN,view]

theorem empty_dimensions (c : Class) (d : List Nat) (xs : List Number) (vs : List Value) :
    (isEmpty (.array c d xs) = true ↔ 0 ∈ d) ∧ (isEmpty (.cell d vs) = true ↔ 0 ∈ d) := by
  simp [isEmpty]

theorem widths_all_zero (c : Class) (d : List Nat) (xs : List Number) :
    zeroWidths (.array c d xs) = true ↔ ∀ z ∈ xs, z = realNumber 0 := by
  simp [zeroWidths]

theorem integers_ordered (field : String) (c : Class) (r s : Nat) (xs : List Number)
    (zs : List Int) (hc : c ≠ .char) (h : xs.mapM asInteger = some zs) :
    integers field (.array c [r,s] xs) = .ok ⟨zs, s == 1 && r != 1⟩ := by
  simp [integers,hc,h]

-- On a regression, leave the original goal visible. This avoids a second,
-- expensive elaborator reduction when formatting a failed kernel decision.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem evaluated_column_order :
    resolveArgs "" false [("n_bits_in",vector .double true [realNumber 3,realNumber 5]),
        ("bin_pt_in",num 0),("cmplx",text "on")] = .ok (some
      ⟨[⟨3,0,.saturate⟩,⟨3,0,.saturate⟩,⟨5,0,.saturate⟩,⟨5,0,.saturate⟩],.fixed,24,2,false⟩) := by
  try decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem scalar_cell_float :
    resolveArgs "" false [("floating_point",.cell [1,1] [text "on"])] =
      .ok (some ⟨[⟨32,0,.saturate⟩],.floating,24,2,false⟩) := by try decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cell_selector_checks :
    resolveArgs "" false [("floating_point",.cell [1,2] [text "on",text "on"])] =
      .error (.badParameter "floating_point") ∧
    resolveArgs "" false [("floating_point",num 1),("float_type",.cell [0,2] [])] =
      .error (.badParameter "float_type") ∧
    resolveArgs "" false [("floating_point",num 1),("float_type",.cell [1,1] [text "custom"]),
        ("exp_width",num 5),("frac_width",num 11)] =
      .ok (some ⟨[⟨16,0,.saturate⟩],.floating,11,2,false⟩) := by try decide +kernel

end Casper.BusNegateFull
