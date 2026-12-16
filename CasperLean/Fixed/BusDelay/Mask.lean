import CasperLean.Fixed.BusScale.Mask

namespace Casper.Fixed.BusDelay
open BusExpand (Class Scalar)
open BusScale (num vector on empty double)

abbrev Value := BusScale.Value
abbrev Args := BusScale.Args

def defaults : Args :=
  [("drawing_revision",num 4),("n_bits",vector .double false [.int 8,.int 8]),
   ("cmplx",.text "off"),("enable",.text "on"),("csp_latency",num 1),
   ("misc",.text "off"),("reg_retiming",.text "on"),("draw_version",num 1)]

def library : Args :=
  [("enable",.text "off"),("cmplx",.text "off"),("n_bits",num 8),
   ("csp_latency",num (-1)),("reg_retiming",.text "on"),("misc",.text "off")]

def get (a : Args) (k : String) := ((a ++ defaults).lookup k).getD (.other "missing" [] "")

theorem first_key (pre post : Args) (name : String) (v : Value)
    (h : name ∉ pre.map Prod.fst) : get (pre ++ (name,v)::post) name = v := by
  induction pre with
  | nil => simp [get]
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simpa [get, List.lookup, beq_eq_false_iff_ne.mpr h.1] using ih h.2

def latency : Value → Option Int
  | .array _ 1 1 [.int n] => some n
  | _ => none

/-- Linear order is the order of a row or column after reshape.
Scalar.other includes nonreal, nonfinite and fractional payloads. -/
def widths (cx : Bool) (w : Value) : Option (List Nat) := do
  let (_,xs) ← BusScale.row w
  if xs.isEmpty then none else
    let zs ← BusScale.numbers true xs
    return zs.map fun z => if cx then 2*z.toNat else z.toNat

structure Plan where
  ws : List Nat
  cycles : Option Int
  enable : Bool
  misc : Bool
  retime : Bool
  deriving DecidableEq

/-- none is preflight failure. some none requests the empty drawing. -/
def resolve (a : Args) : Option (Option Plan) :=
  let w := get a "n_bits"
  let l := latency (get a "csp_latency")
  if empty w || l == some (-1) then some none else
    (widths (on (get a "cmplx")) w).map fun ws =>
      some ⟨ws,l,on (get a "enable"),on (get a "misc"),on (get a "reg_retiming")⟩

theorem revision_defaults :
    defaults = [("drawing_revision",num 4),("n_bits",.array .double 1 2 [.int 8,.int 8]),
      ("cmplx",.text "off"),("enable",.text "on"),("csp_latency",num 1),
      ("misc",.text "off"),("reg_retiming",.text "on"),("draw_version",num 1)] := rfl

theorem default_calls :
    resolve [] = some (some ⟨[8,8],some 1,true,false,true⟩) ∧
    library = [("enable",.text "off"),("cmplx",.text "off"),("n_bits",num 8),
      ("csp_latency",num (-1)),("reg_retiming",.text "on"),("misc",.text "off")] ∧
    resolve library = some none := ⟨rfl,rfl,rfl⟩

theorem latency_exact (c : Class) (n : Int) :
    latency (.array c 1 1 [.int n]) = some n := rfl

theorem vector_contract (c : Class) (column cx : Bool) (zs : List Int) :
    widths cx (vector c column (zs.map Scalar.int)) =
      if zs ≠ [] ∧ ∀ z ∈ zs, 0 < z then
        some (zs.map fun z => (if cx then 2 else 1) * (double z).toNat) else none := by
  rw [widths,BusScale.reshape_vector]
  simp only [bind,Option.bind_some,BusScale.validated_cast]
  by_cases h : zs = []
  · simp [h]
  by_cases hp : ∀ z ∈ zs, 0 < z
  · rw [ite_eq_right (by simp [h]), ite_eq_right (fun hn => hn.2 hp), ite_eq_left ⟨h,hp⟩]
    cases cx <;> simp [Function.comp_def]
  · simp [h,hp]

def Valid (w : Value) : Prop :=
  ∃ c r s zs, w = .array c r s (List.map Scalar.int zs) ∧
    (r = 1 ∨ s = 1) ∧ zs ≠ [] ∧ ∀ z ∈ zs, 0 < z

theorem widths_iff (cx : Bool) (w : Value) : (widths cx w).isSome = true ↔ Valid w := by
  have good (xs : List Scalar) :
      (BusScale.numbers true xs).isSome = true ↔
        ∃ zs : List Int, xs = zs.map Scalar.int ∧ ∀ z ∈ zs, 0 < z := by
    constructor
    · intro h
      have inv (ys : List Scalar) (zs : List Int) (he : ys.mapM BusScale.asInt = some zs) :
          ys = zs.map Scalar.int := by
        induction ys generalizing zs with
        | nil => simp at he; subst zs; rfl
        | cons x ys ih =>
          cases x <;> simp [List.mapM_cons,BusScale.asInt] at he
          obtain ⟨ts,ht,h⟩ := Option.bind_eq_some_iff.mp he
          cases h
          rw [ih ts ht]
          rfl
      cases he : xs.mapM BusScale.asInt with
      | none => simp [BusScale.numbers,he] at h
      | some zs =>
        obtain rfl := inv xs zs he
        exact ⟨zs,rfl,by simpa [BusScale.validated_cast] using h⟩
    · rintro ⟨zs,rfl,h⟩
      simpa [BusScale.validated_cast] using h
  cases w with
  | array c r s xs =>
    by_cases shape : r = 1 ∨ s = 1
    · cases xs with
      | nil => simp [widths,BusScale.row,shape,Valid] <;> grind
      | cons x xs =>
        have h := good (x::xs)
        cases he : BusScale.numbers true (x::xs) <;>
          simp [widths,BusScale.row,shape,he,Valid] at h ⊢ <;> grind
    · simp [widths,BusScale.row,shape,Valid] <;> grind
  | _ => simp [Valid,widths,BusScale.row]

theorem empty_iff (a : Args) :
    resolve a = some none ↔ empty (get a "n_bits") = true ∨
      latency (get a "csp_latency") = some (-1) := by
  simp [resolve]
  grind

theorem invalid (a : Args) (hn : empty (get a "n_bits") = false)
    (hl : latency (get a "csp_latency") ≠ some (-1)) :
    resolve a = none ↔ ¬Valid (get a "n_bits") := by
  simp [resolve,hn,hl,← widths_iff (on (get a "cmplx"))]

theorem raw_vectors (a : Args) (c : Class) (column : Bool) (zs : List Int)
    (w : get a "n_bits" = vector c column (zs.map Scalar.int))
    (hn : zs ≠ []) (hp : ∀ z ∈ zs, 0 < z ∧ z ≤ 2^53)
    (hl : latency (get a "csp_latency") ≠ some (-1)) :
    resolve a = some (some ⟨zs.map (fun z =>
        if on (get a "cmplx") then 2*z.toNat else z.toNat),
      latency (get a "csp_latency"),on (get a "enable"),
      on (get a "misc"),on (get a "reg_retiming")⟩) := by
  have he : empty (vector c column (zs.map Scalar.int)) = false := by
    cases column <;> simp [empty,vector,hn]
  simp only [resolve,w,he,Bool.false_or,beq_eq_false_iff_ne.mpr hl,Bool.false_eq_true,
    ↓reduceIte,vector_contract,ite_eq_left (And.intro hn (fun z hz => (hp z hz).1)),Option.map_some]
  congr 3
  apply List.map_congr_left
  intro z hz
  have := hp z hz
  rw [BusScale.exact_cast z (by omega)]
  split <;> simp

structure Config where
  ws : List Nat
  delay : Nat
  enable : Bool
  misc : Bool
  retime : Bool
  deriving DecidableEq

def describe (c : Config) : Plan := ⟨c.ws,some c.delay,c.enable,c.misc,c.retime⟩

def Legal (c : Config) : Prop :=
  0 < c.ws.length ∧ c.ws.length < 2^53 ∧ c.ws.sum ≤ 2^53 ∧
    (∀ w ∈ c.ws, 0 < w) ∧ (c.enable = true → 0 < c.delay)

/-- Post-redraw child and primitive domain, separate from validateattributes. -/
def elaborate (p : Plan) : Option Config := do
  let l ← p.cycles
  if l < 0 || (p.enable && l == 0) || p.ws.isEmpty || p.ws.length ≥ 2^53 ||
      p.ws.sum > 2^53 || p.ws.contains 0 then none
  else some ⟨p.ws,l.toNat,p.enable,p.misc,p.retime⟩

theorem elaborate_iff (p : Plan) (c : Config) :
    elaborate p = some c ↔ describe c = p ∧ Legal c := by
  rcases p with ⟨ws,_|l,en,m,r⟩ <;> rcases c with ⟨ws',n,e,m',r'⟩
  · simp [elaborate,describe]
  simp [elaborate,describe,Legal,List.length_pos_iff]
  grind

end Casper.Fixed.BusDelay
