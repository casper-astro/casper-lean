import CasperLean.Core.Ports
import CasperLean.Blocks.MungeContract

namespace Casper.Munge
open Casper.HW Source

attribute [local simp] Except.map Except.bind

theorem full_success (p : Params) (c : Circuit) (h : full p = .ok c) :
    Source.resolve p = .ok c.plan ∧ c.arithmetic = p.arithmetic ∧ c.binaryPoint = p.binPt := by
  cases hr : Source.resolve p with
  | error e => simp [full, hr] at h
  | ok plan =>
    have hc : c = ⟨plan, p.arithmetic, p.binPt⟩ := by simpa [full, hr] using h.symm
    subst c
    exact ⟨rfl, rfl, rfl⟩

theorem full_routed (p : Params) (c : Circuit) (h : full p = .ok c) : c.plan.Routed := by
  have hr := (full_success p c h).1
  cases hp : c.plan with
  | empty => trivial
  | bypass b => trivial
  | split l =>
    have hl : Source.resolve p = .ok (.split l) := by simpa [hp] using hr
    simpa [Plan.Routed, hp] using Source.resolve_split_routed p l hl

/-- Public principal theorem. The only configuration premise is successful
    elaboration of the public initializer; every structural/child premise is
    discharged internally. Input histories and finite horizons are unrestricted. -/
theorem full_contract (p : Params) (c : Circuit) (h : full p = .ok c)
    (input : Nat → Option TV) (T : Nat) :
    c.run input T = traceSpec c.plan p.arithmetic p.binPt input T := by
  have hs := full_success p c h
  simpa [hs.2.1, hs.2.2] using run_contract c (full_routed p c h) input T

theorem full_sample_contract (p : Params) (c : Circuit) (h : full p = .ok c)
    (input : Option TV) : c.step input = sampleSpec c.plan p.arithmetic p.binPt input := by
  have hs := full_success p c h
  simpa [hs.2.1, hs.2.2] using step_contract c (full_routed p c h) input

/-- A rejection never silently becomes an empty/successful circuit. -/
theorem full_error_iff (p : Params) (e : Error) :
    full p = .error e ↔ Source.resolve p = .error e := by
  cases hr : Source.resolve p <;> simp [full, hr]

/-- Empty success, bypass success, split success and rejection cover every
    signed-integer configuration; every success has the full runtime contract. -/
theorem family_complete (p : Params) :
    (∃ e, full p = .error e) ∨
    (∃ c, full p = .ok c ∧ ∀ input T,
      c.run input T = traceSpec c.plan p.arithmetic p.binPt input T) := by
  cases h : full p with
  | error e => exact Or.inl ⟨e, rfl⟩
  | ok c => exact Or.inr ⟨c, rfl, full_contract p c h⟩

theorem run_shape (c : Circuit) (input : Nat → Option TV) (T : Nat) :
    (c.run input T).size = (if c.plan = .empty then 0 else 1) ∧
      ∀ q (hq : q < (c.run input T).size), ((c.run input T)[q]'hq).size = T+1 := by
  cases hp : c.plan <;> simp [Circuit.run, hp]

/-- Time index zero is included; there is no fill, drain or one-cycle shift. -/
theorem run_sample (c : Circuit) (hn : c.plan ≠ .empty)
    (input : Nat → Option TV) (T t : Nat) :
    ((c.run input T)[0]?.bind (·[t]?)).getD none =
      if t ≤ T then c.step (input t) else none := by
  cases hp : c.plan with
  | empty => exact (hn hp).elim
  | bypass b =>
    by_cases ht : t ≤ T <;>
      simp [Circuit.run, hp, ht]
  | split l =>
    by_cases ht : t ≤ T <;>
      simp [Circuit.run, hp, ht]

/-- Consistent arbitrary prefixes express unbounded combinational operation. -/
theorem prefix_consistency (c : Circuit) (input : Nat → Option TV)
    (T U t : Nat) (ht : t ≤ T) (hu : t ≤ U) :
    ((c.run input T)[0]?.bind (·[t]?)).getD none =
      ((c.run input U)[0]?.bind (·[t]?)).getD none := by
  by_cases hn : c.plan = .empty
  · simp [Circuit.run, hn]
  · rw [run_sample c hn input T t, run_sample c hn input U t]
    simp [ht, hu]

theorem same_cycle (c : Circuit) (x y : Nat → Option TV) (T U t u : Nat)
    (ht : t ≤ T) (hu : u ≤ U) (h : x t = y u) :
    ((c.run x T)[0]?.bind (·[t]?)).getD none =
      ((c.run y U)[0]?.bind (·[u]?)).getD none := by
  by_cases hn : c.plan = .empty
  · simp [Circuit.run, hn]
  · rw [run_sample c hn x T t, run_sample c hn y U u]
    simp [ht, hu, h]

theorem absent_input (c : Circuit) : c.step none = none := by
  cases hp : c.plan <;> simp [Circuit.step, hp]

def fieldValue (ws : List Nat) (q : Nat) (v : TV) : TV :=
  ⟨{w := ws.getD q 0}, v.bits / 2^(v.ty.w-offset ws q-ws.getD q 0) % 2^(ws.getD q 0)⟩

def Enough (l : Layout) (v : TV) : Prop :=
  ∀ q ∈ l.order, offset l.widths q + l.widths.getD q 0 ≤ v.ty.w

instance (l : Layout) (v : TV) : Decidable (Enough l v) :=
  inferInstanceAs (Decidable (∀ q ∈ l.order, offset l.widths q + l.widths.getD q 0 ≤ v.ty.w))

private theorem mapM_guard {α β : Type} (xs : List α) (P : α → Prop) [DecidablePred P]
    (f : α → β) :
    xs.mapM (fun x => if P x then some (f x) else none) =
      if ∀ x ∈ xs, P x then some (xs.map f) else none := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : P x
    · by_cases hs : ∀ y ∈ xs, P y
      · have hsEq : (∀ y ∈ xs, P y) = True := propext (iff_true_intro hs)
        simp [List.mapM_cons, hx, hsEq, ih]
      · simp [List.mapM_cons, hx, hs, ih]
    · simp [List.mapM_cons, hx]

theorem selected_fields (l : Layout) (v : TV) :
    l.order.mapM (fun q => selectedField l.widths q v) =
      if Enough l v then some (l.order.map fun q => fieldValue l.widths q v) else none := by
  exact mapM_guard l.order _ (fun q => fieldValue l.widths q v)

def selectedWord (l : Layout) (a : Arithmetic) (bp : Int) (v : TV) : Word :=
  ⟨(l.order.map fun q => l.widths.getD q 0).sum,
    Casper.concat (l.order.map fun q => ((fieldValue l.widths q v).bits, l.widths.getD q 0)), a, bp⟩

/-- Exact delivery criterion, including empty/undriven joins and too-short
    inputs. Only the selected fields need to fit the actual input width. -/
theorem split_presence_formula (l : Layout) (a : Arithmetic) (bp : Int) (v : TV) :
    sampleSpec (.split l) a bp (some v) =
      if l.order.length = l.joinInputs ∧ l.order ≠ [] ∧ Enough l v then
        some (selectedWord l a bp v) else none := by
  simp only [sampleSpec, selected_fields]
  by_cases hc : l.order.length = l.joinInputs
  · by_cases he : Enough l v
    · cases ho : l.order with
      | nil => simp [he, packedWord]
      | cons q qs =>
        simp [he, ho, packedWord, selectedWord, fieldValue, List.map_map, Function.comp_def]
    · simp [hc, he]
  · simp [hc]

theorem selected_fields_fitted (l : Layout) (v : TV) :
    Casper.Fits (l.order.map fun q => ((fieldValue l.widths q v).bits, l.widths.getD q 0)) := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  exact Nat.mod_lt _ (by positivity)

/-- All output fields, order, shape, metadata and word bound in one relation. -/
def WordContract (l : Layout) (a : Arithmetic) (bp : Int) (v : TV) (y : Word) : Prop :=
  y.width = (l.order.map fun q => l.widths.getD q 0).sum ∧
  y.arithmetic = a ∧ y.binaryPoint = bp ∧
  y.bits < 2^y.width ∧
  (∀ j (hj : j < l.order.length),
    Casper.field (l.order.map fun q => l.widths.getD q 0) y.bits j =
      v.bits / 2^(v.ty.w-offset l.widths l.order[j]-l.widths.getD l.order[j] 0) %
        2^(l.widths.getD l.order[j] 0))

theorem selected_word_contract (l : Layout) (a : Arithmetic) (bp : Int) (v : TV) :
    WordContract l a bp v (selectedWord l a bp v) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · simpa [selectedWord, List.map_map, Function.comp_def] using
      Casper.concat_lt _ (selected_fields_fitted l v)
  · intro j hj
    have h := Casper.field_concat _ (selected_fields_fitted l v) j (by simpa using hj)
    simpa [selectedWord, fieldValue, List.map_map, Function.comp_def] using h

theorem offset_width_le (ws : List Nat) (q : Nat) :
    offset ws q + ws.getD q 0 ≤ ws.sum := by
  induction ws generalizing q with
  | nil => simp [offset]
  | cons w ws ih =>
    cases q with
    | zero => simp [offset]
    | succ q =>
      have h := ih q
      simp only [offset, List.take_succ_cons, List.sum_cons, List.getD_cons_succ] at *
      omega

/-- Every layout has an adequate input width; usefulness does not depend on an
    impossible input-side width or on a permanently absent execution. -/
theorem enough_total_width (l : Layout) (v : TV) (h : v.ty.w = l.widths.sum) : Enough l v := by
  intro q _
  rw [h]
  exact offset_width_le l.widths q

theorem productive_split_connected (p : Params) (l : Layout)
    (hr : Source.resolve p = .ok (.split l)) :
    l.order.length = l.joinInputs := by
  have hi := Source.resolve_layout_invariants p l hr
  exact hi.2.2.2.2.symm

/-- Immediate output production for every successful nonempty split order,
    every actual input event with sufficient width, and every arithmetic mode.
    Child correctness and scheduler service are not assumptions. -/
theorem full_delivery (p : Params) (c : Circuit) (l : Layout)
    (hg : full p = .ok c) (hp : c.plan = .split l) (ho : l.order ≠ [])
    (v : TV) (hw : Enough l v) :
    c.step (some v) = some (selectedWord l p.arithmetic p.binPt v) ∧
      WordContract l p.arithmetic p.binPt v (selectedWord l p.arithmetic p.binPt v) := by
  have hr : Source.resolve p = .ok (.split l) := by simpa [hp] using (full_success p c hg).1
  have hc := productive_split_connected p l hr
  constructor
  · rw [full_sample_contract p c hg, hp, split_presence_formula]
    simp [hc, ho, hw]
  · exact selected_word_contract l p.arithmetic p.binPt v

/-- Parameterized productive witness for EVERY successful nonempty layout,
    at EVERY clock of an arbitrary-length prefix. -/
theorem full_productive (p : Params) (c : Circuit) (l : Layout)
    (hg : full p = .ok c) (hp : c.plan = .split l) (ho : l.order ≠ [])
    (T t : Nat) (ht : t ≤ T) :
    ∃ v y, v.ty.w = l.widths.sum ∧ v.bits < 2^v.ty.w ∧
      ((c.run (fun _ => some v) T)[0]?.bind (·[t]?)).getD none = some y ∧
      WordContract l p.arithmetic p.binPt v y := by
  let v : TV := ⟨{w := l.widths.sum}, 0⟩
  have hd := full_delivery p c l hg hp ho v (enough_total_width l v rfl)
  refine ⟨v, _, rfl, by simp [v], ?_, hd.2⟩
  rw [run_sample c (by simp [hp]) _ T t]
  simp [ht, hd.1]

/-- Strong nonvacuity: EVERY successful nonempty split configuration has a
    canonical input carrying a real set bit, and a present NONZERO output.
    The witness also works at every arbitrary clock and prefix horizon. -/
theorem full_nonzero_productive (p : Params) (c : Circuit) (l : Layout)
    (hg : full p = .ok c) (hp : c.plan = .split l) (ho : l.order ≠ [])
    (T t : Nat) (ht : t ≤ T) :
    ∃ v y, 0 < v.ty.w ∧ 0 < v.bits ∧ v.bits < 2^v.ty.w ∧ 0 < y.bits ∧
      ((c.run (fun _ => some v) T)[0]?.bind (·[t]?)).getD none = some y ∧
      WordContract l p.arithmetic p.binPt v y := by
  have hr : Source.resolve p = .ok (.split l) := by simpa [hp] using (full_success p c hg).1
  have hi := Source.resolve_layout_invariants p l hr
  have h0 : 0 < l.order.length := List.length_pos_iff.mpr ho
  let q := l.order[0]'h0
  have hq : q < l.widths.length := hi.2.1 q (List.getElem_mem h0)
  have hw : 0 < l.widths.getD q 0 := by
    rw [List.getD_eq_getElem _ _ hq]
    exact hi.1 _ (List.getElem_mem hq)
  have hoff := offset_width_le l.widths q
  let e := l.widths.sum - offset l.widths q - l.widths.getD q 0
  have he : e < l.widths.sum := by dsimp [e]; omega
  let v : TV := ⟨{w := l.widths.sum}, 2^e⟩
  have hvfit : v.bits < 2^v.ty.w := Nat.pow_lt_pow_right (by decide) he
  have hfield : (fieldValue l.widths q v).bits = 1 := by
    change 2^e / 2^e % 2^(l.widths.getD q 0) = 1
    rw [Nat.div_self (by positivity), Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]
  have hd := full_delivery p c l hg hp ho v (enough_total_width l v rfl)
  let y := selectedWord l p.arithmetic p.binPt v
  have hread := hd.2.2.2.2.2 0 h0
  have hread' : Casper.field (l.order.map fun i => l.widths.getD i 0) y.bits 0 = 1 := by
    simpa [y, q, fieldValue] using hread.trans hfield
  have hy : 0 < y.bits := by
    by_contra hh
    have hz : y.bits = 0 := by omega
    simp [hz, Casper.field] at hread'
  refine ⟨v, y, by dsimp [v]; omega, by dsimp [v]; positivity, hvfit, hy, ?_, hd.2⟩
  rw [run_sample c (by simp [hp]) _ T t]
  simp [ht, hd.1, y]

theorem bypass_delivery (p : Params) (c : Circuit) (b : Int)
    (hg : full p = .ok c) (hp : c.plan = .bypass b) (v : TV) :
    c.step (some v) = some ⟨v.ty.w, v.bits, p.arithmetic, p.binPt⟩ := by
  rw [full_sample_contract p c hg, hp]
  rfl

/-- Every successful split drives every join input. The selected width
    governs the emitted word, even for repeated ports and scalar widths. -/
theorem split_delivery (p : Params) (c : Circuit) (l : Layout)
    (hg : full p = .ok c) (hp : c.plan = .split l) (v : TV) (hw : Enough l v) :
    c.step (some v) = some (selectedWord l p.arithmetic p.binPt v) ∧
    ((selectedWord l p.arithmetic p.binPt v).width : Int) = l.annotationWidth ∧
    l.order ≠ [] ∧ l.joinInputs = l.order.length := by
  have hr : Source.resolve p = .ok (.split l) := by simpa [hp] using (full_success p c hg).1
  have hn := (resolve_split_dimensions p l hr).2.1
  exact ⟨(full_delivery p c l hg hp hn v hw).1, (selected_width p l hr).1.symm, hn,
    (productive_split_connected p l hr).symm⟩

/-- Even a manually constructed split with no selections produces no sample. -/
theorem empty_order_absent (c : Circuit) (l : Layout) (hp : c.plan = .split l)
    (ho : l.order = []) (input : Option TV) : c.step input = none := by
  cases input <;> simp [Circuit.step, hp, ho, executeJoin]

/-- Fixed-point decoding is exact and performs no rounding or saturation.
    Floating-format encoding remains raw because no vendor decoder is pinned. -/
def Word.fixedValue (w : Word) : Option Rat :=
  match w.arithmetic with
  | .floating => none
  | .unsigned => some ((w.bits : Rat) / (2 : Rat)^w.binaryPoint)
  | .signed => some (((if 0 < w.width ∧ 2^(w.width-1) ≤ w.bits then
      (w.bits : Int) - 2^w.width else w.bits : Int) : Rat) / (2 : Rat)^w.binaryPoint)

theorem fixed_decode (w : Word) :
    (w.arithmetic = .unsigned → w.fixedValue = some ((w.bits : Rat)/(2 : Rat)^w.binaryPoint)) ∧
    (w.arithmetic = .signed → w.fixedValue = some
      (((if 0 < w.width ∧ 2^(w.width-1) ≤ w.bits then
        (w.bits : Int)-2^w.width else w.bits : Int) : Rat)/(2 : Rat)^w.binaryPoint)) ∧
    (w.arithmetic = .floating → w.fixedValue = none) := by
  cases ha : w.arithmetic <;> simp [Word.fixedValue, ha]

/-- Ghost event labels instrument the already pointwise circuit interpreter;
    they are not extra physical ports. Payload equality cannot identify events. -/
def Circuit.taggedStep {α : Type} (c : Circuit) (input : Option (α × TV)) : Option (α × Word) := do
  let (identity, value) ← input
  let out ← c.step (some value)
  pure (identity, out)

theorem event_identity {α : Type} (c : Circuit) (identity : α) (v : TV) (y : Word)
    (h : c.step (some v) = some y) :
    c.taggedStep (some (identity, v)) = some (identity, y) := by
  simp [Circuit.taggedStep, h]

/-- Source-event/field provenance at each output lane, including intentional
    duplicated fields. The source event index is the current clock. -/
def origins (l : Layout) (time : Nat) : List (Nat × Nat) := l.order.map fun q => (time, q)

theorem lane_event_identity (l : Layout) (time j : Nat) (hj : j < l.order.length) :
    (connections l)[j]? = some (l.order[j], j) ∧
    (origins l time)[j]? = some (time, l.order[j]) := by
  exact ⟨connection_identity l j hj, by simp [origins, List.getElem?_eq_getElem hj]⟩

/-- Loss/duplication freedom is conditional on the requested ACTUAL order being
    a permutation; arbitrary selection and the zero-deletion bug need not be. -/
theorem permutation_events (l : Layout) (time : Nat)
    (h : l.order.Perm (List.range l.widths.length)) :
    (origins l time).Perm ((List.range l.widths.length).map fun q => (time, q)) := by
  exact h.map (fun q => (time, q))

end Casper.Munge

namespace Casper.Munge.Mask
open Source Drawing

/- A front end for well-shaped, evaluated numeric/logical mask arrays.
   Numeric entries denote values after MATLAB's conversions. The initializer
   accepts linear order arrays but requires a width vector. -/
def integer : Number → Option Int
  | (.finite r,.finite i) => if i = 0 ∧ r.den = 1 then some r.num else none
  | _ => none

def scalarInt : Value → Option Int
  | .array c [1,1] [x] => if c = .char then none else integer x
  | _ => none

def integers (requireVector : Bool) : Value → Option (List Int)
  | .array c dims xs =>
    if c = .char ∨ (requireVector ∧ ¬(∃ n ∈ dims, dims = [1,n] ∨ dims = [n,1])) then none
    else xs.mapM integer
  | _ => none

def belowOne : Number → Bool
  | (.finite r,_) => decide (r < 1)
  | (.negInf,_) => true
  | _ => false

def emptyBranch : Value → Bool
  | .array _ _ xs => !xs.isEmpty && xs.all belowOne
  | _ => false

def extent : Value → Nat
  | .array _ dims xs => if xs.isEmpty then 0 else dims.foldl max 0
  | .cell dims _ => dims.foldl max 0

inductive Failure where
  | divisions | order | widths | format | rejected (reason : Source.Error)
  deriving DecidableEq, Repr

def decodeFormat (a : Value) : Option Arithmetic :=
  if a = text "Unsigned" then some .unsigned
  else if a = text "Signed  (2's comp)" then some .signed
  else if a = text "Floating-point" then some .floating else none

def decode (d w o a b : Value) : Except Failure Params := do
  if emptyBranch d then return ⟨0,[],[],(decodeFormat a).getD .unsigned,(scalarInt b).getD 0⟩
  let some n := scalarInt d | throw .divisions
  if n ≤ 0 then throw .divisions
  if extent w ≠ 1 ∧ (extent w : Int) ≠ n then throw (.rejected .widthLength)
  let some os := integers false o | throw .order
  if os.any (fun q => q < 0 ∨ n ≤ q) then throw (.rejected .orderRange)
  let some ws := integers true w | throw .widths
  let some ar := decodeFormat a | throw .format
  let some bp := scalarInt b | throw .format
  return ⟨n,ws,os,ar,bp⟩

theorem integer_contract (r i : Rat) (c : Class) :
    integer (.finite r,.finite i) = (if i = 0 ∧ r.den = 1 then some r.num else none) ∧
    scalarInt (.array c [1,1] [(.finite r,.finite i)]) =
      (if c = .char then none else integer (.finite r,.finite i)) ∧
    integer (.nan,.finite i) = none ∧ integer (.negInf,.finite i) = none ∧
    integer (.posInf,.finite i) = none := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem imaginary_nan_integer (r : Part) :
    integer (r, .nan) = none := by
  cases r <;> rfl

/-- The initial clear branch has priority. Otherwise reject nonscalar
    divisions before examining any other parameter. -/
theorem nonscalar_divisions (c : Class) (dims : List Nat) (xs : List Number)
    (w o a b : Value) (h : dims ≠ [1,1] ∨ xs.length ≠ 1) :
    scalarInt (.array c dims xs) = none ∧
    (emptyBranch (.array c dims xs) = false →
      decode (.array c dims xs) w o a b = .error .divisions) := by
  have hs : scalarInt (.array c dims xs) = none := by
    unfold scalarInt
    split
    · rename_i heq
      cases heq
      simp at h
    · rfl
  refine ⟨hs, ?_⟩
  intro he
  simp only [decode, he, Bool.false_eq_true, ↓reduceIte, hs]
  rfl

theorem array_contract (c : Class) (dims : List Nat) (xs : List Number) :
    integers false (.array c dims xs) = (if c = .char then none else xs.mapM integer) ∧
    integers true (.array c dims xs) =
      (if c = .char ∨ ¬(∃ n ∈ dims, dims = [1,n] ∨ dims = [n,1]) then none else xs.mapM integer) ∧
    emptyBranch (.array c dims xs) = (!xs.isEmpty && xs.all belowOne) ∧
    extent (.array c dims xs) = (if xs.isEmpty then 0 else dims.foldl max 0) := by
  simp [integers, emptyBranch, extent]

theorem validation_order (d w o a b : Value) :
    decode d w o a b =
    if emptyBranch d then .ok ⟨0,[],[],(decodeFormat a).getD .unsigned,(scalarInt b).getD 0⟩
    else match scalarInt d with
    | none => .error .divisions
    | some n =>
      if n ≤ 0 then .error .divisions
      else if extent w ≠ 1 ∧ (extent w : Int) ≠ n then .error (.rejected .widthLength)
      else match integers false o with
      | none => .error .order
      | some os =>
        if os.any (fun q => q < 0 ∨ n ≤ q) then .error (.rejected .orderRange)
        else match integers true w, decodeFormat a, scalarInt b with
        | some ws, some ar, some bp => .ok ⟨n,ws,os,ar,bp⟩
        | none, _, _ => .error .widths
        | _, _, _ => .error .format := by
  unfold decode
  split
  · rfl
  · cases scalarInt d with
    | none => rfl
    | some n =>
      by_cases hn : n ≤ 0
      · simp only [hn, ↓reduceIte]; rfl
      by_cases hw : extent w ≠ 1 ∧ (extent w : Int) ≠ n
      · simp only [hn, ↓reduceIte]
        rw [ite_eq_left hw, ite_eq_left hw]; rfl
      cases integers false o with
      | none => simp only [hn,hw, ↓reduceIte]; rfl
      | some os =>
        by_cases ho : os.any (fun q => q < 0 ∨ n ≤ q) = true
        · simp only [hn,hw,ho, ↓reduceIte]; rfl
        cases integers true w <;> cases decodeFormat a <;> cases scalarInt b <;>
          simp only [hn,hw,ho, ↓reduceIte] <;> rfl

def prepare (args : Args) :=
  let (d,w,o,a,b) := reads args
  decode d w o a b

theorem prepare_callback (d w o a b : Value) :
    prepare (callback d w o a b) = decode d w o a b := by rw [prepare,callback_reads]

theorem prepare_defaults :
    prepare [] = .ok initializerDefaults ∧ prepare maskArgs = .ok ⟨0,[],[],.unsigned,0⟩ := by
  unfold prepare
  rw [default_reads.1, default_reads.2]
  exact ⟨rfl,rfl⟩

structure Stored where
  parentCache : Cache
  splitCache : Cache
  joinCache : Cache

inductive Action where
  | hit (unchanged : Cache)
  | rebuild (expired saved : Cache)

def children (hash : Hash) (lib : Bool) (old : Stored) : Plan → List Action
  | .split l =>
    let s := splitArgs l.widths
    let j := joinArgs l.joinInputs
    [if sameExact hash old.splitCache s then .hit old.splitCache
     else .rebuild (expire old.splitCache) (save hash lib s),
     if sameState hash old.joinCache j then .hit old.joinCache
     else .rebuild (expire old.joinCache) (save hash lib j)]
  | _ => []

inductive Outcome where
  | reuse (old : Stored)
  | reject (error : Failure) (old : Stored)
  | redraw (expired : Cache) (diagram : Diagram) (actions : List Action)
      (saved : Cache) (circuit : Circuit)

def initMask (hash : Hash) (lib : Bool) (old : Stored) (a : Args) : Outcome :=
  if sameExact hash old.parentCache (parent a) then .reuse old
  else match prepare a with
  | .error e => .reject e old
  | .ok p =>
    match full p with
    | .error e => .reject (.rejected e) old
    | .ok c => .redraw (expire old.parentCache) (draw p c.plan) (children hash lib old c.plan)
        (save hash lib (parent a)) c

theorem child_actions (hash : Hash) (lib : Bool) (old : Stored) (l : Layout) (b : Int) :
    children hash lib old .empty = [] ∧ children hash lib old (.bypass b) = [] ∧
    children hash lib old (.split l) =
      [if sameExact hash old.splitCache (splitArgs l.widths) then .hit old.splitCache
       else .rebuild (expire old.splitCache) (save hash lib (splitArgs l.widths)),
       if sameState hash old.joinCache (joinArgs l.joinInputs) then .hit old.joinCache
       else .rebuild (expire old.joinCache) (save hash lib (joinArgs l.joinInputs))] := ⟨rfl,rfl,rfl⟩

theorem initialize_contract (hash : Hash) (lib : Bool) (old : Stored) (a : Args) :
    initMask hash lib old a =
    if sameExact hash old.parentCache (("defaults",key defaults)::a) then .reuse old
    else match prepare a with
    | .error e => .reject e old
    | .ok p =>
      match specification p with
      | .error e => .reject (.rejected e) old
      | .ok plan => .redraw (expire old.parentCache) (draw p plan) (children hash lib old plan)
          (save hash lib (("defaults",key defaults)::a)) ⟨plan,p.arithmetic,p.binPt⟩ := by
  unfold initMask parent
  split
  · rfl
  · cases prepare a with
    | error => rfl
    | ok p =>
      simp only [full,resolve_specification]
      cases specification p <;> rfl

theorem redraw_run (hash : Hash) (lib : Bool) (old : Stored) (a : Args) (p : Params) (c : Circuit)
    (miss : sameExact hash old.parentCache (parent a) = false)
    (hp : prepare a = .ok p) (hg : full p = .ok c) (input : Nat → Option Casper.HW.TV) (T : Nat) :
    initMask hash lib old a =
      .redraw (expire old.parentCache) (draw p c.plan) (children hash lib old c.plan)
        (save hash lib (parent a)) c ∧
    c.run input T = traceSpec c.plan p.arithmetic p.binPt input T := by
  exact ⟨by simp [initMask,miss,hp,hg], full_contract p c hg input T⟩

end Casper.Munge.Mask

namespace Casper.Munge.Mask
open Source

mutual
def noNaN : Value → Bool
  | .array _ _ data => data.all (fun x => x.1 != .nan && x.2 != .nan)
  | .cell _ cells => cellsNoNaN cells
def cellsNoNaN : Cells → Bool
  | .nil => true
  | .cons x xs => noNaN x && cellsNoNaN xs
end

def isequal (v w : Value) := noNaN v && noNaN w && isequaln v w

/-- The version check has a finite scalar on the right. It therefore
    specializes to ordinary isequal even for malformed, nested versions. -/
theorem version_isequal (v : Value) :
    versionOK (some v) = isequal v (num 3) := by
  by_cases e : versionOK (some v) = true
  · obtain ⟨c,hc⟩ := (version_iff _).mp e
    cases hc
    rfl
  · have h : isequaln v (num 3) = false := Bool.eq_false_iff.mpr e
    simp [versionOK,isequal,h]

theorem nan_comparison (c : Class) :
    isequal (scalar c (.nan,.finite 0)) (num 3) = false ∧
    isequal (scalar c (.nan,.finite 0)) (scalar c (.nan,.finite 0)) = false ∧
    isequaln (scalar c (.nan,.finite 0)) (scalar c (.nan,.finite 0)) = true := by
  simp [isequal,isequaln,scalar,noNaN]

theorem imaginary_nan_comparison (c : Class) (r : Part) :
    isequal (scalar c (r,.nan)) (scalar c (r,.nan)) = false ∧
    isequaln (scalar c (r,.nan)) (scalar c (r,.nan)) = true := by
  simp [isequal,isequaln,scalar,noNaN]

theorem format_contract (a : Value) :
    decodeFormat a =
    (if a = text "Unsigned" then some .unsigned
     else if a = text "Signed  (2's comp)" then some .signed
     else if a = text "Floating-point" then some .floating else none) := rfl

theorem typed_constructor (i : Int) (c : Class) (xs : List Number) :
    real i = (.finite i,.finite 0) ∧ num i = .array .double [1,1] [(.finite i,.finite 0)] ∧
    vector c false xs = .array c [1,xs.length] xs ∧
    vector c true xs = .array c [xs.length,1] xs := ⟨rfl,rfl,rfl,rfl⟩

theorem below_contract (q : Rat) (imag : Part) :
    belowOne (.finite q,imag) = decide (q < 1) ∧ belowOne (.negInf,imag) = true ∧
    belowOne (.posInf,imag) = false ∧ belowOne (.nan,imag) = false := ⟨rfl,rfl,rfl,rfl⟩

theorem lookup_prefix (k : String) (pre tail : Args)
    (absent : ∀ p ∈ pre, text p.1 ≠ text k) :
    findKey k (entries (pre ++ tail)) = findKey k (entries tail) := by
  induction pre with
  | nil => rfl
  | cons p pre ih =>
    rw [List.cons_append, entries, lookup_pair, ite_eq_right (absent p List.mem_cons_self)]
    exact ih (fun x h => absent x (List.mem_cons_of_mem _ h))

theorem explicit_first (k : String) (v : Value) (pre tail : Args)
    (absent : ∀ p ∈ pre, text p.1 ≠ text k) :
    getVar k (entries (pre ++ (k,v)::tail)) = v := by
  apply lookup_priority
  rw [lookup_prefix _ _ _ absent, entries, lookup_pair, ite_eq_left rfl]

theorem recursive_first (k : String) (pre tail : Args) (d : List Nat) (vs : Cells)
    (noKey : ∀ p ∈ pre ++ ("defaults",Value.cell d vs)::tail, text p.1 ≠ text k)
    (first : ∀ p ∈ pre, text p.1 ≠ text "defaults") :
    getVar k (entries (pre ++ ("defaults",Value.cell d vs)::tail)) = getVar k vs := by
  apply fallback _ _ _ d
  · have hh := lookup_prefix k _ [] noKey
    rw [List.append_nil] at hh
    exact hh
  · rw [lookup_prefix _ _ _ first,entries,lookup_pair,ite_eq_left rfl]

/-- Versionless SLX instances force a first draw, including the splitter
    carrying an old nonempty hash. -/
theorem legacy_miss (hash : Hash) (old : Cache) (a : Args) (h : old.version = none) :
    sameState hash old a = false ∧ sameExact hash old a = false := by
  simp [sameExact,sameState,h,versionOK]

theorem expired_miss (hash : Hash) (old : Cache) (ps a : Args) (h : old.parameters = some ps) :
    sameState hash (expire old) a = false ∧ sameExact hash (expire old) a = false := by
  simp [sameExact,sameState,expire,h]

theorem mask_miss (hash : Hash) (lib : Bool) (old : Stored) (a : Args)
    (diff : old.parentCache.snapshot ≠ some (key (parent a))) :
    initMask hash lib old a ≠ .reuse old := by
  simp only [initMask,(collision_miss _ _ _ diff).2,Bool.false_eq_true, ↓reduceIte]
  cases prepare a with
  | error => simp
  | ok p => cases hg : full p <;> simp [hg]

end Casper.Munge.Mask

namespace Casper.Munge
namespace Simulink
open Casper.Simulink

open Source

def inputs (width : Nat) : Ports := single (packed width)

def outputWidth (c : Circuit) (width : Nat) : Nat :=
  match c.plan with
  | .empty => 0
  | .bypass _ => width
  | .split l => (l.order.map fun i => l.widths.getD i 0).sum

def outputs (c : Circuit) (width : Nat) : Ports :=
  single { w := outputWidth c width, arith := c.arithmetic.carrier, bp := c.binaryPoint }

def frame (c : Circuit) (w : Nat) (pulse : Bool) (t : Nat)
    (ys : Array (Array (Option Word))) : PortFrame (outputs c w) :=
  let y := (ys[0]?.bind (·[t]?)).getD none
  ⟨fun _ => BitVec.ofNat _ ((y.map Word.bits).getD 0), pulse⟩

def block (c : Circuit) (w : Nat) : SimulinkBlock (inputs w) (outputs c w) :=
  ⟨fun x t => frame c w (x t).sync t (c.run (fun k => some ((x k).tv ())) t)⟩

theorem spec (p : Params) (c : Circuit) (h : full p = .ok c) (w : Nat) :
    Spec (block c w) (fun x t => frame c w (x t).sync t
      (traceSpec c.plan p.arithmetic p.binPt (fun k => some ((x k).tv ())) t)) := by
  intro x
  funext t
  exact congrArg (frame c w (x t).sync t) (full_contract p c h _ t)

theorem sync (c : Circuit) (w : Nat) : SyncContract (block c w) 0 :=
  ⟨rfl, rfl, fun _ => rfl⟩

end Simulink
end Casper.Munge
