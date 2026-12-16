import CasperLean.Fixed.BusExpand.Mask

namespace Casper.Fixed.BusScale
open BusExpand (Class Scalar)

/-- Evaluated arrays in MATLAB linear order. Dimensions distinguish 0-by-1
and 1-by-0 and give a unique shape to a singleton. Scalar.other carries
the class-specific isequaln representative of any non-integral payload. -/
inductive Value where
  | array (cls : Class) (rows cols : Nat) (xs : List Scalar)
  | text (s : String)
  | str (s : String)
  | cells (rows cols : Nat) (xs : List String)
  | other (className : String) (dims : List Nat) (data : String)
  deriving DecidableEq

abbrev Args := List (String × Value)

def empty : Value → Bool
  | .array _ _ _ xs => xs.isEmpty
  | .text s => s.isEmpty
  | .cells _ _ xs => xs.isEmpty
  | .other _ dims _ => dims.contains 0
  | .str _ => false

/-- MATLAB if consumes a nonempty, all-true result of strcmp. -/
def on : Value → Bool
  | .text s | .str s => s == "on"
  | .cells _ _ xs => !xs.isEmpty && xs.all (· == "on")
  | _ => false

theorem strcmp_exact (s : String) (r c : Nat) (xs : List String) :
    (on (.text s) = true ↔ s = "on") ∧ (on (.str s) = true ↔ s = "on") ∧
    on (.cells 1 1 [s]) = on (.text s) ∧
    (on (.cells r c xs) = true ↔ xs ≠ [] ∧ ∀ v ∈ xs, v = "on") := by
  simp [on]

def vector (c : Class) (column : Bool) (xs : List Scalar) : Value :=
  if column then .array c xs.length 1 xs else .array c 1 xs.length xs

def num (z : Int) := vector .double false [.int z]

def defaults : Args :=
  [("drawing_revision",num 3),("n_bits_in",vector .double false (List.replicate 4 (.int 9))),
   ("bin_pt_in",num 8),("type_in",num 1),("cmplx",.text "off"),
   ("scale_factor",num (-1)),("misc",.text "on")]

def library : Args :=
  [("n_bits_in",.array .double 0 0 []),("bin_pt_in",num 8),("type_in",num 1),
   ("cmplx",.text "off"),("scale_factor",num 2),("misc",.text "on")]

def get (a : Args) (k : String) := ((a ++ defaults).lookup k).getD (.other "missing" [] "")

theorem first_key (pre post : Args) (name : String) (v : Value)
    (h : name ∉ pre.map Prod.fst) : get (pre ++ (name,v)::post) name = v := by
  induction pre with
  | nil => simp [get]
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simpa [get, List.lookup, beq_eq_false_iff_ne.mpr h.1] using ih h.2

/-- Integer conversion to binary64. Round at the spacing of the binade,
including carry into the next binade, with ties to an even significand. -/
def magnitude (n : Nat) : Nat :=
  if n ≤ 2^53 then n else
    let step := 2^(n.log2 - 52)
    let q := n / step
    let twice := 2 * (n % step)
    if twice > step ∨ (twice = step ∧ q % 2 = 1) then (q+1)*step else q*step

def double (z : Int) : Int :=
  if z < 0 then -(magnitude z.natAbs : Int) else magnitude z.natAbs

theorem exact_cast (z : Int) (h : z.natAbs ≤ 2^53) : double z = z := by
  simp only [double, magnitude, h, ↓reduceIte]
  split <;> omega

theorem ties_even :
    double 9007199254740993 = 9007199254740992 ∧
    double (-9007199254740995) = -9007199254740996 ∧
    double 18446744073709551615 = 18446744073709551616 := by decide

def row : Value → Option (Class × List Scalar)
  | .array c r s xs => if r = 1 ∨ s = 1 then some (c,xs) else none
  | _ => none

theorem reshape_vector (c : Class) (d : Bool) (xs : List Scalar) :
    row (vector c d xs) = some (c,xs) := by cases d <;> simp [row,vector]

def asInt : Scalar → Option Int
  | .int z => some z
  | .other _ => none

def numbers (positive : Bool) (xs : List Scalar) : Option (List Int) := do
  let zs ← xs.mapM asInt
  if positive && !zs.all (· > 0) then none else some (zs.map double)

theorem validated_cast (p : Bool) (xs : List Int) :
    numbers p (xs.map Scalar.int) =
      if p = true ∧ ¬ (∀ z ∈ xs, 0 < z) then none else some (xs.map double) := by
  have h : (xs.map Scalar.int).mapM asInt = some xs := by
    induction xs with
    | nil => rfl
    | cons z zs ih => simp [List.mapM_cons, asInt, ih]
  simp [numbers, h, ← Bool.not_eq_true]

def allowed (x : Scalar) := decide (x = .int 0 ∨ x = .int 1 ∨ x = .int 2)

def repeatTo {α : Type} (n : Nat) (xs : List α) :=
  match xs with
  | [v] => List.replicate n v
  | _ => xs

def physical {α : Type} (complex : Bool) (xs : List α) :=
  if complex then xs.flatMap (fun x => [x,x]) else xs

def fits (n k : Nat) := k = 1 ∨ k = n
instance (n k : Nat) : Decidable (fits n k) := by unfold fits; infer_instance

theorem count_criterion (ns : List Nat) (n : Nat) (h : ∀ k ∈ ns, k ≤ n) :
    (∀ k ∈ ns, fits n k) ↔
      (∀ k ∈ ns, k = n) ∨ (1 ∈ ns ∧ 1 < n ∧ ∀ k ∈ ns, k = 1 ∨ k = n) := by
  unfold fits
  by_cases ha : ∀ k ∈ ns, k = n
  · exact iff_of_true (fun k hk => Or.inr (ha k hk)) (Or.inl ha)
  have bad : ∃ k ∈ ns, k ≠ n := by grind
  obtain ⟨k,hk,ne⟩ := bad
  constructor
  · intro hb
    have he := (hb k hk).resolve_right ne
    have := h k hk
    exact Or.inr ⟨he ▸ hk,by omega,hb⟩
  · rintro (he|he)
    · exact (ne (he k hk)).elim
    · exact he.2.2

structure Plan where
  widths : List Int
  points : List Int
  types : List Scalar
  factorClass : Class
  factors : List Scalar
  misc : Bool
  deriving DecidableEq

def align (ws bs : List Int) (ts : List Scalar) (c : Class) (fs : List Scalar)
    (cx m : Bool) : Option Plan :=
  let n := max (max ws.length bs.length) (max ts.length fs.length)
  if ts.all allowed && decide (fits n ws.length ∧ fits n bs.length ∧
      fits n ts.length ∧ fits n fs.length) then
    some ⟨physical cx (repeatTo n ws),physical cx (repeatTo n bs),
      physical cx (repeatTo n ts),c,physical cx (repeatTo n fs),m⟩
  else none

def validate (w b t f cx m : Value) : Option Plan := do
  let (_,ws) ← row w
  let (_,bs) ← row b
  let (_,ts) ← row t
  let (fc,fs) ← row f
  align (← numbers true ws) (← numbers false bs) ts fc fs (on cx) (on m)

/-- none rejects before lookup. some none selects the separate empty-width path. -/
def resolve (a : Args) : Option (Option Plan) :=
  let w := get a "n_bits_in"
  if empty w then some none else
    (validate w (get a "bin_pt_in") (get a "type_in") (get a "scale_factor")
      (get a "cmplx") (get a "misc")).map some

theorem initializer_default :
    resolve [] = some (some ⟨[9,9,9,9],[8,8,8,8],List.replicate 4 (.int 1),
      .double,List.replicate 4 (.int (-1)),true⟩) ∧ resolve library = some none := by decide

/-- Arbitrary independent orientations, including a scalar in any subset of
the four positions. No double conversion is applied to scale_factor. -/
theorem vector_contract (cw cb ct cf : Class) (dw db dt df : Bool)
    (ws bs : List Int) (ts fs : List Scalar) (cx m : Value) (n : Nat)
    (size : max (max ws.length bs.length) (max ts.length fs.length) = n)
    (hw : ∀ z ∈ ws, 0 < z) (ht : ∀ t ∈ ts, allowed t = true)
    (shape : fits n ws.length ∧ fits n bs.length ∧ fits n ts.length ∧ fits n fs.length) :
    validate (vector cw dw (ws.map Scalar.int)) (vector cb db (bs.map Scalar.int))
      (vector ct dt ts) (vector cf df fs) cx m =
    some ⟨physical (on cx) (repeatTo n (ws.map double)),
          physical (on cx) (repeatTo n (bs.map double)),physical (on cx) (repeatTo n ts),
          cf,physical (on cx) (repeatTo n fs),on m⟩ := by
  have w : numbers true (ws.map Scalar.int) = some (ws.map double) := by
    rw [validated_cast, ite_eq_right (fun h => h.2 hw)]
  have b : numbers false (bs.map Scalar.int) = some (bs.map double) := by
    rw [validated_cast, ite_eq_right (by simp)]
  simp only [validate, reshape_vector, bind, Option.bind_some, w, b, align, List.length_map,
    size, List.all_eq_true.mpr ht, decide_eq_true shape, Bool.and_self, ↓reduceIte]

theorem adjacent {α : Type} (pre post : List α) (x : α) :
    physical true (pre ++ x::post) = physical true pre ++ x::x::physical true post ∧
    physical false (pre ++ x::post) = pre ++ x::post := by simp [physical]

theorem broadcast {α : Type} (n : Nat) (x : α) (xs : List α) :
    repeatTo n [x] = List.replicate n x ∧ repeatTo xs.length xs = xs := by
  match xs with
  | [] | [_] | _::_::_ => simp [repeatTo]

theorem allowed_exact (t : Scalar) :
    allowed t = true ↔ t = .int 0 ∨ t = .int 1 ∨ t = .int 2 := by simp [allowed]

theorem revision : get [] "drawing_revision" = num 3 := rfl

theorem mask_bindings (a : Args) :
    resolve a = if empty (get a "n_bits_in") then some none else
      (validate (get a "n_bits_in") (get a "bin_pt_in") (get a "type_in")
        (get a "scale_factor") (get a "cmplx") (get a "misc")).map some := rfl

theorem conflict (ws bs : List Int) (ts fs : List Scalar) (fc : Class) (cx m : Bool)
    (n : Nat) (hn : max (max ws.length bs.length) (max ts.length fs.length) = n)
    (bad : ¬ (fits n ws.length ∧ fits n bs.length ∧ fits n ts.length ∧ fits n fs.length)) :
    align ws bs ts fc fs cx m = none := by
  simp only [align,hn,decide_eq_false bad,Bool.and_false,Bool.false_eq_true,↓reduceIte]

end Casper.Fixed.BusScale
