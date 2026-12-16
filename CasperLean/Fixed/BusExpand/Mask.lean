import Std

/-! Evaluated masks. Entries carry the MATLAB class and shape even when the
initializer only reads the first element. Integer payloads are unbounded.
The other scalar cases preserve invalid values in keys and ignored tails. -/
namespace Casper.Fixed.BusExpand

inductive Scalar where
  | int (z : Int)
  | other (representation : String)
  deriving DecidableEq

inductive Class where
  | double | single | sint (bits : Nat) | uint (bits : Nat) | logical
  deriving DecidableEq

inductive Shape where
  | row | column | emptyMatrix
  deriving DecidableEq

inductive Value where
  | text (s : String)
  | array (cls : Class) (shape : Shape) (items : List Scalar)
  deriving DecidableEq

abbrev Args := List (String × Value)

def scalar (z : Int) := Value.array .double .row [.int z]

def defaults : Args :=
  [("mode", .text "divisions of equal size"), ("outputNum", scalar 2),
   ("outputWidth", scalar 8), ("outputBinaryPt", scalar 7), ("outputArithmeticType", scalar 1),
   ("outputToWorkspace", .text "off"), ("variablePrefix", .text "out"),
   ("outputToModelAsWell", .text "off"), ("block_version", scalar 1), ("draw_version", scalar 3)]

def libraryArgs : Args :=
  [("mode", .text "divisions of equal size"), ("outputNum", scalar 2),
   ("outputWidth", scalar 16), ("outputBinaryPt", scalar 0), ("outputArithmeticType", scalar 0),
   ("show_format", .text "off"), ("outputToWorkspace", .text "off"),
   ("variablePrefix", .text "out"), ("outputToModelAsWell", .text "on")]

def findKey (key : String) : Args → Option Value
  | [] => none
  | (name,v)::tail => if key = name then some v else findKey key tail

def getVar (args : Args) (key : String) : Option Value :=
  (findKey key args).orElse fun _ => findKey key defaults

theorem find_skip (k : String) (pre post : Args) (h : k ∉ pre.map Prod.fst) :
    findKey k (pre ++ post) = findKey k post := by
  induction pre with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [findKey, h.1, ih h.2]

/-- Even a preceding value equal to the requested name or to "defaults" is inert. -/
theorem first_key (k : String) (pre post : Args) (v : Value) (h : k ∉ pre.map Prod.fst) :
    getVar (pre ++ (k,v)::post) k = some v := by
  rw [getVar, find_skip _ _ _ h]
  simp [findKey]

theorem fallback (k : String) (args : Args) (h : k ∉ args.map Prod.fst) :
    getVar args k = findKey k defaults := by
  have e := find_skip k args [] h
  rw [List.append_nil] at e
  rw [getVar, e]
  rfl

/-! The expression tree is at the mat2str boundary. A wide integer is split
into an arithmetic high word and its nonnegative low word before printing.
Shape is explicit for both matrix literals and reshape of nonstandard empties. -/
inductive Literal where
  | number (x : Scalar)
  | words (hi lo : Int)
  deriving DecidableEq

def literal (splitWords : Bool) : Scalar → Literal
  | .int x => if splitWords then .words (x / 4294967296) (x % 4294967296) else .number (.int x)
  | .other s => .number (.other s)

def readLiteral : Literal → Scalar
  | .number x => x
  | .words hi lo => .int (lo + 4294967296 * hi)

theorem word_pair_exact (s : Bool) (x : Scalar) : readLiteral (literal s x) = x := by
  cases x with
  | other => rfl
  | int z => cases s <;> simp [literal, readLiteral, Int.emod_add_mul_ediv]

inductive Expr where
  | char (s : String)
  | matrix (cls : Class) (shape : Shape) (xs : List Literal)
  | reshapeEmpty (cls : Class) (shape : Shape)
  | field (name : String)

def maxBits : Nat := 2^53

def Class.integer : Class → Bool
  | .sint _ | .uint _ => true
  | _ => false

def wide (c : Class) (xs : List Scalar) : Bool :=
  match c with
  | .sint _ | .uint _ => xs.any fun x =>
    match x with
    | .int z => decide (maxBits ≤ z.natAbs)
    | _ => false
  | _ => false

def toExpr : Value → Expr
  | .text s => .char s
  | .array c d xs =>
    if xs.isEmpty && d != .emptyMatrix then .reshapeEmpty c d
    else .matrix c d (xs.map (literal (wide c xs)))

/-- The threshold is inclusive and one wide element selects the word path
for the entire integer vector, regardless of its orientation. -/
theorem wide_iff (c : Class) (xs : List Scalar) :
    wide c xs = true ↔ c.integer = true ∧ ∃ z : Int, .int z ∈ xs ∧ 2^53 ≤ z.natAbs := by
  cases c <;> simp [wide, Class.integer, maxBits]
  all_goals
    constructor
    · rintro ⟨x,hx,h⟩
      cases x with
      | int z => exact ⟨z,hx,of_decide_eq_true h⟩
      | other => contradiction
    · rintro ⟨z,hz,h⟩
      exact ⟨.int z,hz,decide_eq_true h⟩

theorem wide_words (c : Class) (d : Shape) (xs : List Scalar) (z : Int)
    (hc : c.integer = true) (hz : .int z ∈ xs) (h : 2^53 ≤ z.natAbs) :
    toExpr (.array c d xs) = .matrix c d (xs.map fun x => match x with
      | .int v => .words (v / 4294967296) (v % 4294967296)
      | .other s => .number (.other s)) := by
  have hw := (wide_iff c xs).mpr ⟨hc,z,hz,h⟩
  cases xs with
  | nil => contradiction
  | cons =>
    simp only [toExpr, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hw]
    congr 1

def evalExpr (saved : Args) : Expr → Option Value
  | .char s => some (.text s)
  | .matrix c d xs => some (.array c d (xs.map readLiteral))
  | .reshapeEmpty c d => some (.array c d [])
  | .field k => findKey k saved

theorem serialize_exact (v : Value) (saved : Args) : evalExpr saved (toExpr v) = some v := by
  cases v with
  | text => rfl
  | array c d xs =>
    cases xs <;> simp [toExpr] <;> try split
    all_goals simp [evalExpr, Function.comp_def, word_pair_exact]

def backpopulate (printedLength : Expr → Nat) (args : Args) (k : String) : Option Expr := do
  let v ← getVar args k
  let e := toExpr v
  return if printedLength e > 100 then .field k else e

/-- The long-field path reads the saved typed value. Applies to every class,
orientation, length and threshold, including singleton and empty columns. -/
theorem backpopulate_exact (size : Expr → Nat) (args saved : Args) (k : String) (v : Value)
    (h : getVar args k = some v) (hs : findKey k saved = some v) :
    (backpopulate size args k).bind (evalExpr saved) = some v := by
  simp [backpopulate, h]
  split
  · exact hs
  · exact serialize_exact v saved

theorem column_roundtrip (size : Expr → Nat) (k : String) (c : Class) (xs : List Scalar)
    (tail : Args) :
    let args := (k, Value.array c .column xs)::tail
    (backpopulate size args k).bind (evalExpr args) = some (.array c .column xs) := by
  exact backpopulate_exact _ _ _ _ _ (by simp [getVar, findKey]) (by simp [findKey])

inductive Kind where
  | unsigned | signed | boolean | discard
  deriving DecidableEq

structure Lane where
  width : Nat
  bp : Int
  kind : Kind
  deriving DecidableEq

def Lane.kept (l : Lane) := decide (l.kind ≠ .discard)
def Lane.Valid (l : Lane) : Prop :=
  0 < l.width ∧ l.bp ≤ l.width ∧ (l.kind = .boolean → l.width = 1 ∧ l.bp = 0)
instance (l : Lane) : Decidable l.Valid := by unfold Lane.Valid; infer_instance

def Kind.code : Kind → Int
  | .unsigned => 0 | .signed => 1 | .boolean => 2 | .discard => 9

def kindOf : Int → Option Kind
  | 0 => some .unsigned | 1 => some .signed | 2 => some .boolean | 9 => some .discard
  | _ => none

def decode : Scalar → Scalar → Scalar → Option Lane
  | .int w, .int b, .int a => do
    let k ← kindOf a
    let l : Lane := ⟨w.toNat, b, k⟩
    if l.Valid then some l else none
  | _, _, _ => none

theorem decode_valid {w b a : Scalar} {l : Lane} (h : decode w b a = some l) : l.Valid := by
  cases w <;> cases b <;> cases a <;> simp [decode] at h
  obtain ⟨k, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> simp_all

theorem decode_all (l : Lane) (h : l.Valid) :
    decode (.int l.width) (.int l.bp) (.int l.kind.code) = some l := by
  have hk : kindOf l.kind.code = some l.kind := by cases l.kind <;> rfl
  simp [decode, hk, h]

def total (ls : List Lane) := (ls.map Lane.width).sum

theorem total_append (a b : List Lane) : total (a ++ b) = total a + total b := by
  simp [total]

@[simp] theorem total_cons (l : Lane) (ls : List Lane) : total (l::ls) = l.width + total ls := rfl

theorem total_repeat (n : Nat) (l : Lane) : total (List.replicate n l) = n * l.width := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [List.replicate_succ, total_cons, ih, Nat.succ_mul, Nat.add_comm]

def Legal (ls : List Lane) : Prop := (∀ l ∈ ls, l.Valid) ∧ total ls ≤ maxBits

/-- Source divisibility bound, before replication. -/
def equal (count : List Scalar) (ws bs ks : List Scalar) : Option (List Lane) := do
  let [.int n] := count | none
  if n ≤ 0 then none else
    let l ← decode (← ws.head?) (← bs.head?) (← ks.head?)
    if n.toNat > maxBits / l.width then none else some (List.replicate n.toNat l)

def broadcast (n : Nat) (xs : List Scalar) : Option (List Scalar) :=
  match xs with
  | [a] => some (List.replicate n a)
  | _ => if xs.length = n then some xs else none

def divisions (acc : Nat) : List Scalar → List Scalar → List Scalar → Option (List Lane)
  | [], [], [] => some []
  | w::ws, b::bs, k::ks => do
    let l ← decode w b k
    if l.width > maxBits - acc then none else
      return l :: (← divisions (acc + l.width) ws bs ks)
  | _, _, _ => none

def arbitrary (ws bs ks : List Scalar) : Option (List Lane) := do
  divisions 0 ws (← broadcast ws.length bs) (← broadcast ws.length ks)

theorem equal_all (n : Nat) (l : Lane) (hn : 0 < n) (hl : l.Valid) (ws bs ks : List Scalar) :
    equal [.int n] (.int l.width::ws) (.int l.bp::bs) (.int l.kind.code::ks) =
    if n * l.width ≤ maxBits then some (List.replicate n l) else none := by
  simp [equal, Nat.ne_of_gt hn, decode_all l hl, ← Nat.le_div_iff_mul_le hl.1, gt_iff_lt,
    ← Nat.not_le, ite_not]

theorem broadcast_scalar (n : Nat) (x : Scalar) : broadcast n [x] = some (List.replicate n x) := rfl

theorem broadcast_same (xs : List Scalar) : broadcast xs.length xs = some xs := by
  match xs with
  | [] | [_] | _::_::_ => simp [broadcast]

theorem divisions_all (ls : List Lane) (acc : Nat)
    (h : ∀ l ∈ ls, l.Valid) (ha : acc ≤ maxBits) :
    divisions acc (ls.map fun l => .int l.width) (ls.map fun l => .int l.bp)
      (ls.map fun l => .int l.kind.code) =
      if acc + total ls ≤ maxBits then some ls else none := by
  induction ls generalizing acc with
  | nil => simp [divisions, total, ha]
  | cons l ls ih =>
    have step := total_cons l ls
    by_cases hh : acc + total (l::ls) ≤ maxBits
    · have ht : acc + l.width + total ls ≤ maxBits := by omega
      have he := ih (acc + l.width) (fun x hx => h x (by simp [hx])) (by omega)
      simp [divisions, decode_all l (h l (by simp)), show ¬ l.width > maxBits - acc by omega,
        he, ht, show acc + (l.width + total ls) ≤ maxBits by omega]
    · simp only [List.map_cons, divisions, decode_all l (h l (by simp)), bind, Option.bind_some,
        hh, ↓reduceIte]
      split
      · rfl
      · rw [ih (acc + l.width) (fun x hx => h x (by simp [hx])) (by omega)]
        simp [show ¬ acc + l.width + total ls ≤ maxBits by omega]

theorem arbitrary_all (ls : List Lane) (h : ∀ l ∈ ls, l.Valid) :
    arbitrary (ls.map fun l => .int l.width) (ls.map fun l => .int l.bp)
      (ls.map fun l => .int l.kind.code) =
      if total ls ≤ maxBits then some ls else none := by
  have bb (f : Lane → Scalar) : broadcast ls.length (ls.map f) = some (ls.map f) := by
    simpa using broadcast_same (ls.map f)
  simp [arbitrary, bb, divisions_all ls 0 h (Nat.zero_le _)]

end Casper.Fixed.BusExpand
