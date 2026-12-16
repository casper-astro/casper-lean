import CasperLean.Fixed.BusDelay.Mask
import CasperLean.Fixed.BusScale.Validation

namespace Casper.Fixed.BusRelational
open BusExpand (Class Scalar)
open BusScale (num vector on empty fits repeatTo)

abbrev Value := BusScale.Value
abbrev Args := BusScale.Args

def defaults : Args :=
  [("drawing_revision",num 3),("n_bits_a",vector .double false [.int 8,.int 8]),
   ("bin_pt_a",num 0),("type_a",num 1),("n_bits_b",num 8),("bin_pt_b",num 0),
   ("type_b",num 1),("mode",.text "a=b"),("csp_latency",num 1),("en",.text "off"),
   ("misc",.text "off")]

def get (a : Args) (k : String) := ((a ++ defaults).lookup k).getD (.other "missing" [] "")

theorem first_key (pre post : Args) (name : String) (v : Value)
    (h : name ∉ pre.map Prod.fst) : get (pre ++ (name,v)::post) name = v := by
  induction pre with
  | nil => simp [get]
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simpa [get, List.lookup, beq_eq_false_iff_ne.mpr h.1] using ih h.2

structure Triple (α : Type) where
  widths : α
  points : α
  types : α
  deriving DecidableEq

abbrev Raw := Triple Value
abbrev Rows := Triple (List Scalar)

def flag (b : Bool) : Value := .text (if b then "on" else "off")

def call (a b : Raw) (en misc : Bool) (mode : String) (lat : Value) : Args :=
  [("n_bits_a",a.widths),("bin_pt_a",a.points),("type_a",a.types),
   ("n_bits_b",b.widths),("bin_pt_b",b.points),("type_b",b.types),
   ("en",flag en),("misc",flag misc),("mode",.text mode),("csp_latency",lat)]

def library := call ⟨num 0,num 0,num 1⟩ ⟨num 8,num 0,num 1⟩ false false "a=b" (num 1)

def left (a : Args) : Raw := ⟨get a "n_bits_a",get a "bin_pt_a",get a "type_a"⟩
def right (a : Args) : Raw := ⟨get a "n_bits_b",get a "bin_pt_b",get a "type_b"⟩

theorem callback (a b : Raw) (en m : Bool) (s : String) (l : Value) :
    call a b en m s l =
      [("n_bits_a",a.widths),("bin_pt_a",a.points),("type_a",a.types),
       ("n_bits_b",b.widths),("bin_pt_b",b.points),("type_b",b.types),
       ("en",.text (if en then "on" else "off")),("misc",.text (if m then "on" else "off")),
       ("mode",.text s),("csp_latency",l)] ∧
    left (call a b en m s l) = a ∧ right (call a b en m s l) = b ∧
    on (get (call a b en m s l) "en") = en ∧ on (get (call a b en m s l) "misc") = m ∧
    get (call a b en m s l) "mode" = .text s ∧ get (call a b en m s l) "csp_latency" = l := by
  cases en <;> cases m <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Opaque nonintegral real representatives carry a leading minus for
negative numbers, including negative infinity. NaN is unsigned. -/
def nonpositive : Scalar → Bool
  | .int z => decide (z ≤ 0)
  | .other s => s.startsWith "-"

def shutdown (v : Value) : Bool :=
  empty v || match v with
    | .array _ _ _ xs => xs.all nonpositive
    | _ => false

def reshape (a : Raw) : Option Rows := do
  let (_,w) ← BusScale.row a.widths
  let (_,p) ← BusScale.row a.points
  let (_,t) ← BusScale.row a.types
  return ⟨w,p,t⟩

def vectors (c : Triple Class) (d : Triple Bool) (a : Rows) : Raw :=
  ⟨vector c.widths d.widths a.widths,vector c.points d.points a.points,
    vector c.types d.types a.types⟩

def count (a : Rows) := max a.widths.length (max a.points.length a.types.length)

def lengths (a : Rows) := [a.widths.length,a.points.length,a.types.length]

def normalize (a : Rows) : Rows :=
  ⟨repeatTo (count a) a.widths,repeatTo (count a) a.points,repeatTo (count a) a.types⟩

def compatible (a b : Rows) : Bool :=
  (lengths a ++ lengths b).all fun k => decide (fits (max (count a) (count b)) k)

def align (a b : Rows) : Option (Rows × Rows) :=
  if a.types.all BusScale.allowed && b.types.all BusScale.allowed && compatible a b
    then some (normalize a,normalize b) else none

structure Plan where
  a : Rows
  b : Rows
  mode : Value
  cycles : Option Int
  enable : Bool
  misc : Bool
  deriving DecidableEq

def plan (args : Args) (ab : Rows × Rows) : Plan :=
  ⟨ab.1,ab.2,get args "mode",BusDelay.latency (get args "csp_latency"),
    on (get args "en"),on (get args "misc")⟩

/-- The sentinel path precedes all six vector tests. Shape and type
errors precede both cache lookup and the first edit. -/
def resolve (args : Args) : Option (Option Plan) :=
  let a := left args
  let b := right args
  if shutdown a.widths || shutdown b.widths then some none else do
    let x ← reshape a
    let y ← reshape b
    return some (plan args (← align x y))

theorem revision_defaults :
    defaults = [("drawing_revision",num 3),("n_bits_a",.array .double 1 2 [.int 8,.int 8]),
      ("bin_pt_a",num 0),("type_a",num 1),("n_bits_b",num 8),("bin_pt_b",num 0),
      ("type_b",num 1),("mode",.text "a=b"),("csp_latency",num 1),
      ("en",.text "off"),("misc",.text "off")] ∧
    library = [("n_bits_a",num 0),("bin_pt_a",num 0),("type_a",num 1),
      ("n_bits_b",num 8),("bin_pt_b",num 0),("type_b",num 1),("en",.text "off"),
      ("misc",.text "off"),("mode",.text "a=b"),("csp_latency",num 1)] := ⟨rfl,rfl⟩

theorem default_calls :
    resolve [] = some (some ⟨⟨[.int 8,.int 8],[.int 0,.int 0],[.int 1,.int 1]⟩,
      ⟨[.int 8],[.int 0],[.int 1]⟩,.text "a=b",some 1,false,false⟩) ∧
    resolve library = some none := by decide

theorem shutdown_iff (c : Class) (r s : Nat) (zs : List Int) :
    shutdown (.array c r s (zs.map Scalar.int)) = true ↔ zs = [] ∨ ∀ z ∈ zs, z ≤ 0 := by
  simp [shutdown,empty,nonpositive]

theorem empty_iff (a : Args) :
    resolve a = some none ↔ shutdown (get a "n_bits_a") = true ∨
      shutdown (get a "n_bits_b") = true := by
  simp [resolve,left,right,Option.bind_eq_some_iff]
  grind

theorem row_contract (c : Triple Class) (d : Triple Bool) (x : Rows) :
    reshape (vectors c d x) = some x ∧
    shutdown (vectors c d x).widths = x.widths.all nonpositive := by
  constructor
  · simp [reshape,vectors,BusScale.reshape_vector]
  · cases hd : d.widths <;> cases hw : x.widths <;> simp [vectors,hd,hw,vector,shutdown,empty]

theorem matrix_rejected (x : Raw) (v : Value) (c : Class) (r s : Nat) (xs : List Scalar)
    (hv : v ∈ [x.widths,x.points,x.types]) (he : v = .array c r s xs)
    (hr : r ≠ 1) (hs : s ≠ 1) : reshape x = none := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  have hn : BusScale.row v = none := by simp [he,BusScale.row,hr,hs]
  rcases hv with rfl|rfl|rfl <;> simp [reshape,hn]

end Casper.Fixed.BusRelational
