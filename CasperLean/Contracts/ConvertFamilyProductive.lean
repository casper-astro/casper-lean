/- Evaluated mask values and same_state. Cells retain dimensions, order and
   nesting. Finite values denote the exact numbers after MATLAB evaluation. -/
import CasperLean.Contracts.ConvertFamily
namespace Casper.Convert.Family
open Casper.Fixed Casper.HW

inductive Class where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64
  | logical | char
  deriving DecidableEq, Repr

inductive Part where
  | finite (value : ℚ)
  | nan | posInf | negInf
  deriving DecidableEq, Repr

structure Scalar where
  re : Part
  im : Part := .finite 0
  deriving DecidableEq, Repr

def realInt (z : ℤ) : Scalar := ⟨.finite z,.finite 0⟩
def Scalar.nan (x : Scalar) : Bool := decide (x.re = .nan ∨ x.im = .nan)

abbrev Shape := List ℕ

inductive Value where
  | array (cls : Class) (shape : Shape) (data : List Scalar) (complexStorage : Bool := false)
  | cell (shape : Shape) (items : List Value)
  deriving Repr

def units (c : Char) : List ℕ :=
  let n := c.toNat
  if n < 0x10000 then [n]
  else [0xd800 + (n-0x10000)/1024,0xdc00 + (n-0x10000)%1024]

def text (s : String) : Value :=
  let u := s.toList.flatMap units
  .array .char (if s.isEmpty then [0,0] else [1,u.length]) (u.map fun n => realInt n)

def row (cls : Class) (xs : List Scalar) : Value := .array cls [1,xs.length] xs
def column (cls : Class) (xs : List Scalar) : Value := .array cls [xs.length,1] xs
def num (n : ℤ) : Value := row .double [realInt n]
def missing : Value := row .double [⟨.nan,.finite 0⟩]

/-- Preorder encoding, with arity as well as cell dimensions. Typed comparison
    applies the class guard at every numeric or character leaf. Storage of a
    zero imaginary component does not affect the value. -/
inductive Token where
  | branch (shape : Shape) (count : ℕ)
  | leaf (cls : Option Class) (shape : Shape) (items : List Scalar)
  deriving DecidableEq

def view (typed : Bool) : Value → List Token
  | .array k s xs _ => [.leaf (if typed then some k else none) s xs]
  | .cell s xs => .branch s xs.length :: xs.flatMap (view typed)

def hasNaN (v : Value) : Bool :=
  (view false v).any fun
    | .branch _ _ => false
    | .leaf _ _ xs => xs.any Scalar.nan

def sameValues (a b : Value) := decide (view true a = view true b)
def isequaln (a b : Value) := decide (view false a = view false b)
def isequal (a b : Value) := isequaln a b && !hasNaN a && !hasNaN b

theorem array_comparisons (k l : Class) (s t : Shape) (xs ys : List Scalar) (u v : Bool) :
    let a := Value.array k s xs u
    let b := Value.array l t ys v
    (isequaln a b = true ↔ s = t ∧ xs = ys) ∧
    (isequal a b = true ↔ s = t ∧ xs = ys ∧ xs.any Scalar.nan = false) ∧
    (sameValues a b = true ↔ k = l ∧ s = t ∧ xs = ys) := by
  simp [isequal,isequaln,sameValues,view,hasNaN]
  grind

theorem recursive_snapshot (s t : Shape) (xs ys : List Value) :
    sameValues (.cell s xs) (.cell t ys) = true ↔
      s = t ∧ xs.length = ys.length ∧ xs.flatMap (view true) = ys.flatMap (view true) := by
  simp [sameValues,view,and_assoc]

theorem nested_typed (s t : Shape) (pre post : List Value) (a b : Value) :
    sameValues (.cell s (pre ++ a::post)) (.cell t (pre ++ b::post)) = true ↔
      s = t ∧ sameValues a b = true := by
  simp [sameValues,view]

theorem utf16_exact (c : Char) :
    units c = if c.toNat < 65536 then [c.toNat]
      else [55296+(c.toNat-65536)/1024,56320+(c.toNat-65536)%1024] := rfl

theorem text_comparison (s : String) (k : Class) (dims : Shape) (ys : List Scalar) :
    isequaln (text s) (.array k dims ys) = true ↔
      (if s.isEmpty then [0,0] else [1,(s.toList.flatMap units).length]) = dims ∧
      (s.toList.flatMap units).map (fun n => realInt n) = ys := by
  simp [text,isequaln,view]

theorem singleton_shapes (k l : Class) (xs ys : List Scalar) :
    isequaln (row k xs) (column l ys) = true ↔ xs = ys ∧ xs.length = 1 := by
  simp [isequaln,row,column,view]
  grind

theorem equality_edges :
    units (Char.ofNat 65535) = [65535] ∧ units (Char.ofNat 65536) = [55296,56320] ∧
    units (Char.ofNat 1114111) = [56319,57343] ∧
    isequaln (text "😀") (row .uint16 [realInt 55357,realInt 56832]) = true ∧
    isequal (text "A") (num 65) = true ∧
    isequal (column .logical [realInt 1]) (num 1) = true ∧
    sameValues (.array .double [1,1] [realInt 3] true) (num 3) = true ∧
    isequal missing missing = false ∧ isequaln missing missing = true ∧
    isequaln (.cell [1,1] [num 1]) (.cell [1,1] [row .single [realInt 1]]) = true ∧
    sameValues (.cell [1,1] [num 1]) (.cell [1,1] [row .single [realInt 1]]) = false := by
  simp only [isequal,isequaln,sameValues,hasNaN,text,row,column,num,missing,view,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  decide +kernel

abbrev Args := List (String × Value)

def pack (a : Args) : Value :=
  .cell [1,2*a.length] (a.flatMap fun p => [text p.1,p.2])

def defaults : Args := [("csp_latency",num initializerLatencyDefault)]
def stateArgs (a : Args) : Args := ("defaults",pack defaults)::("draw_version",num 5)::a

/-- Search only odd positions, left to right. Nonmatching pairs are
    consumed together, including when a value equals the search name. -/
def findPair (key : String) : List Value → Option Value
  | k::v::tail => if sameValues k (text key) then some v else findPair key tail
  | _ => none

private theorem smaller (k : String) (xs : List Value) (x : Value)
    (h : findPair k xs = some x) : sizeOf x < sizeOf xs := by
  induction xs using findPair.induct k with
  | case1 a b t e => simp [findPair,e] at h; subst b; simp; omega
  | case2 a b t e ih => simp [findPair,e] at h; have := ih h; simp; omega
  | case3 => rw [findPair] at h; contradiction; assumption

def getVar (name : String) (v : Value) : Value :=
  match v with
  | .cell _ xs =>
    match findPair name xs with
    | some x => x
    | none =>
      match _h : findPair "defaults" xs with
      | some d => getVar name d
      | none => missing
  | _ => missing
termination_by sizeOf v
decreasing_by
  have := smaller _ _ _ _h
  simp
  omega

theorem get_var_recursive (name : String) (dims : Shape) (xs : List Value) :
    getVar name (.cell dims xs) =
    match findPair name xs with
    | some x => x
    | none => match findPair "defaults" xs with
      | some d => getVar name d
      | none => missing := by
  rw [getVar]
  cases h : findPair name xs <;> cases hd : findPair "defaults" xs <;> simp

theorem first_match (name : String) (x : Value) (tail : List Value) :
    findPair name (text name::x::tail) = some x := by simp [findPair,sameValues]

theorem skip_value (name : String) (k v : Value) (tail : List Value)
    (h : sameValues k (text name) = false) :
    findPair name (k::v::tail) = findPair name tail := by simp [findPair,h]

def lookup (a : Args) (k : String) := getVar k (pack (("defaults",pack defaults)::a))

def nestedDefaults : ℕ → Value → Value
  | 0, v => pack [("x",v)]
  | n+1, v => pack [("other",text "x"),("defaults",nestedDefaults n v),("defaults",pack [])]

theorem full_traversal (n : ℕ) (v : Value) : getVar "x" (nestedDefaults n v) = v := by
  induction n with
  | zero => rw [nestedDefaults,pack,get_var_recursive]; simp [first_match]
  | succ n ih =>
    rw [nestedDefaults,pack,get_var_recursive]
    have a : sameValues (text "other") (text "x") = false := by simp only [sameValues,text,view]; decide +kernel
    have b : sameValues (text "defaults") (text "x") = false := by simp only [sameValues,text,view]; decide +kernel
    have c : sameValues (text "other") (text "defaults") = false := by simp only [sameValues,text,view]; decide +kernel
    have d : sameValues (text "defaults") (text "defaults") = true := by simp [sameValues]
    simp [findPair,a,b,c,d,ih]

def fields : Args → Args
  | [] => []
  | (k,v)::xs => if k ∈ xs.map Prod.fst then fields xs else (k,v)::fields xs

theorem last_write (a : Args) (k : String) (v : Value) :
    (fields (a ++ [(k,v)])).lookup k = some v := by
  induction a with
  | nil => simp [fields]
  | cons p a ih =>
    simp only [List.cons_append,fields]
    split
    · exact ih
    · rename_i h
      have ne : k ≠ p.1 := by intro e; simp [← e] at h
      simp [List.lookup,beq_eq_false_iff_ne.mpr ne,ih]

structure Cache where
  version : Option Value := none
  state : Option ℕ := none
  snapshot : Option Value := none
  parameters : Args := []
  persistent : Bool := false

abbrev Hash := Value → ℕ

def hit (hash : Hash) (old : Cache) (a : Args) : Bool :=
  let key := pack (stateArgs a)
  (old.version.any fun v => isequal v (num 3)) &&
    old.state == some (hash key) && (old.snapshot.any fun s => sameValues s key)

def save (hash : Hash) (lib : Bool) (a : Args) : Cache :=
  let key := pack (stateArgs a)
  let ps := fields (stateArgs a)
  if lib then ⟨none,none,none,ps,true⟩ else ⟨some (num 3),some (hash key),some key,ps,true⟩

theorem key_order (a : Args) :
    stateArgs a = ("defaults",.cell [1,2] [text "csp_latency",num 2])::("draw_version",num 5)::a := rfl

theorem hit_iff (hash : Hash) (old : Cache) (a : Args) :
    hit hash old a = true ↔
      (∃ v, old.version = some v ∧ isequal v (num 3) = true) ∧
      old.state = some (hash (pack (stateArgs a))) ∧
      ∃ v, old.snapshot = some v ∧ view true v = view true (pack (stateArgs a)) := by
  simp [hit,sameValues,Option.any_eq_true,and_assoc]

theorem collision_miss (hash : Hash) (old : Cache) (a : Args)
    (h : ∀ v, old.snapshot = some v → view true v ≠ view true (pack (stateArgs a))) :
    hit hash old a = false := by
  rw [← Bool.not_eq_true,hit_iff]
  grind

theorem save_contract (hash : Hash) (a : Args) :
    save hash true a = ⟨none,none,none,fields (stateArgs a),true⟩ ∧
    save hash false a = ⟨some (num 3),some (hash (pack (stateArgs a))),
      some (pack (stateArgs a)),fields (stateArgs a),true⟩ := ⟨rfl,rfl⟩

theorem saved_hit (hash : Hash) (a : Args) :
    hit hash (save hash false a) a = true ∧ hit hash (save hash true a) a = false := by
  simp [save,hit,isequal,isequaln,hasNaN,num,row,Scalar.nan,realInt,sameValues,view]

end Casper.Convert.Family
