import CasperLean.Fixed.BusMux.Mask
import CasperLean.Fixed.BusDelay.Cache

namespace Casper.Fixed.BusMux
open BusExpand (Class Scalar)
open BusScale (num vector)

structure Key where
  cell : Args
  args : Args
  deriving DecidableEq

def key (a : Args) : Key := ⟨defaults,a⟩
abbrev Hash := Key → Nat

abbrev fields := BusDelay.fields

/-- The defaults field itself has class cell. Unlike the recursive snapshot
check, isequaln on its numeric elements permits equal values across classes. -/
def cellForm (a : Args) : Args := a.map fun (k,v) => (k,match v with
  | .array _ r s xs => .array .double r s xs
  | x => x)

/-- MATLAB character arrays store UTF-16 code units. The empty character
literal has size 0 by 0. The numeric payloads are exact integers. -/
def charRow (s : String) : Value :=
  let xs := s.toList.flatMap fun ch =>
    let n : Nat := ch.toNat
    if n < 65536 then [Scalar.int (Int.ofNat n)]
    else [Scalar.int (Int.ofNat (55296 + (n-65536)/1024)),
          Scalar.int (Int.ofNat (56320 + (n-65536)%1024))]
  .array .double (if xs.isEmpty then 0 else 1) xs.length xs

/-- Only the contents of the separate parameters.defaults cell admit
cross-class comparisons. The snapshot retains the original arguments. -/
def cellData (a : Args) : Args := (cellForm a).map fun (k,v) =>
  (k,match v with
  | .text s => charRow s
  | other => other)

theorem cell_values (k t : String) (r s : Nat) (xs : List String) (dims : List Nat) :
    cellForm [(k,.text t), (k,.str t), (k,.cells r s xs), (k,.other t dims k)] =
      [(k,.text t), (k,.str t), (k,.cells r s xs), (k,.other t dims k)] ∧
    cellForm [("misc",.text "on"),("misc",.text "off"),("misc",num 1)] =
      [("misc",.text "on"),("misc",.text "off"),("misc",num 1)] := ⟨rfl,rfl⟩

theorem cell_entries (a : Args) (k : String) (v : Value) :
    cellData [] = [] ∧ cellData ((k,v)::a) = (k,match v with
      | .text s => charRow s
      | .array _ r s xs => .array .double r s xs
      | z => z)::cellData a := by
  cases v <;> exact ⟨rfl,rfl⟩

theorem character_codes :
    charRow "O" = .array .double 1 1 [.int 79] ∧
    charRow "o" = .array .double 1 1 [.int 111] ∧
    charRow "OFF" = .array .double 1 3 [.int 79,.int 70,.int 70] ∧
    charRow "off" = .array .double 1 3 [.int 111,.int 102,.int 102] ∧
    charRow "OFF" ≠ charRow "off" ∧
    charRow "on" = .array .double 1 2 [.int 111,.int 110] ∧
    charRow "" = .array .double 0 0 [] ∧
    charRow "𝄞" = .array .double 1 2 [.int 55348,.int 56606] := by decide

/-- Every single character preserves its original code point. A surrogate
pair must be in range and decode to that same character. -/
theorem character_codepoint (c : Char) :
    (c.toNat < 65536 →
      charRow (String.singleton c) = .array .double 1 1 [.int c.toNat]) ∧
    (65536 ≤ c.toNat → ∃ hi lo : Nat,
      charRow (String.singleton c) = .array .double 1 2 [.int hi,.int lo] ∧
      55296 ≤ hi ∧ hi < 56320 ∧ 56320 ≤ lo ∧ lo < 57344 ∧
      65536 + (hi - 55296) * 1024 + (lo - 56320) = c.toNat) := by
  have hv : c.toNat < 55296 ∨ 57343 < c.toNat ∧ c.toNat < 1114112 := c.valid
  constructor
  · intro h
    simp [charRow,h]
  · intro h
    refine ⟨55296 + (c.toNat-65536)/1024,56320 + (c.toNat-65536)%1024,?_,?_⟩
    · simp [charRow,Nat.not_lt.mpr h]
    · omega

/-- Concatenate the units of the original characters in order, including
both units of every supplementary character. -/
theorem character_row (s : String) :
    let units := s.toList.flatMap fun c =>
      match charRow (String.singleton c) with
      | .array _ _ _ xs => xs
      | _ => []
    charRow s = .array .double (if s.isEmpty then 0 else 1) units.length units := by
  simp only [charRow,String.toList_singleton,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  cases h : s.toList with
  | nil => simp_all
  | cons c cs =>
    have hn : s.isEmpty = false := by
      simp
      rintro rfl
      simp at h
    simp only [hn,List.flatMap_cons]
    split <;> rfl

structure Cache where
  version : Option Nat
  state : Option Nat
  snapshot : Option Key
  cell : Option Args
  parameters : Args

def save (hash : Hash) (lib : Bool) (a : Args) : Cache :=
  if lib then ⟨none,none,none,some defaults,fields a⟩
  else ⟨some 3,some (hash (key a)),some (key a),some defaults,fields a⟩

def expire (old : Cache) : Cache := {old with state := none}

def hit (hash : Hash) (old : Cache) (a : Args) :=
  decide (old.version = some 3 ∧ old.state = some (hash (key a)) ∧
    old.snapshot = some (key a)) &&
  decide (old.cell.map cellData = some (cellData defaults) ∧ old.parameters.length = a.length) &&
  a.all (fun p => decide (old.parameters.lookup p.1 = some p.2))

theorem key_contents (a : Args) :
    key a = ⟨[("n_inputs",num 1),("n_bits",vector .double false [.int 8,.int 7,.int 3,.int 4]),
      ("mux_latency",num 0),("cmplx",.text "off"),("misc",.text "off"),("draw_version",num 4)],a⟩ := rfl

theorem hit_iff (hash : Hash) (old : Cache) (a : Args) :
    hit hash old a = true ↔ old.version = some 3 ∧ old.state = some (hash ⟨defaults,a⟩) ∧
      old.snapshot = some ⟨defaults,a⟩ ∧ old.cell.map cellData = some (cellData defaults) ∧
      old.parameters.length = a.length ∧ ∀ p ∈ a, old.parameters.lookup p.1 = some p.2 := by
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc]
  rfl

/-- The fifth default is misc. Even a matching hash, snapshot and named
arguments cannot authorize either of these corrupted defaults. -/
theorem misc_default_miss (hash : Hash) (old : Cache) (a : Args) :
    hit hash {old with cell := some (defaults.set 4 ("misc",.text "on"))} a = false ∧
    hit hash {old with cell := some (defaults.set 4 ("misc",num 1))} a = false := by
  have ht : cellData (defaults.set 4 ("misc",.text "on")) ≠ cellData defaults := by decide
  have hn : cellData (defaults.set 4 ("misc",num 1)) ≠ cellData defaults := by decide
  simp [hit,ht,hn]

theorem parent_case_miss (hash : Hash) (old : Cache) (a : Args) :
    hit hash {old with cell := some (defaults.set 4 ("misc",.text "OFF"))} a = false ∧
    hit hash {old with cell := some (defaults.set 3 ("cmplx",.text "OFF"))} a = false := by
  have hm : cellData (defaults.set 4 ("misc",.text "OFF")) ≠ cellData defaults := by decide
  have hc : cellData (defaults.set 3 ("cmplx",.text "OFF")) ≠ cellData defaults := by decide
  simp [hit,hm,hc]

theorem misc_default_codes (hash : Hash) (old : Cache) (a : Args) :
    hit hash {old with cell := some (defaults.set 4
      ("misc",.array (.uint 8) 1 3 [.int 111,.int 102,.int 102]))} a =
    hit hash {old with cell := some defaults} a := by
  have he : cellData (defaults.set 4 ("misc",.array (.uint 8) 1 3
      [.int 111,.int 102,.int 102])) = cellData defaults := by rfl
  simp only [hit,Option.map_some,he]

theorem cache_writes (hash : Hash) (old : Cache) (a : Args) :
    expire old = ⟨old.version,none,old.snapshot,old.cell,old.parameters⟩ ∧
    save hash true a = ⟨none,none,none,some defaults,fields a⟩ ∧
    save hash false a = ⟨some 3,some (hash (key a)),some (key a),some defaults,fields a⟩ :=
  ⟨rfl,rfl,rfl⟩

theorem expired (hash : Hash) (old : Cache) (a : Args) : hit hash (expire old) a = false := by
  simp [hit,expire]

theorem library_miss (hash : Hash) (a b : Args) : hit hash (save hash true a) b = false := by
  simp [hit,save]

theorem collision_miss (hash : Hash) (old : Cache) (a : Args)
    (diff : old.snapshot ≠ some (key a)) : hit hash old a = false := by
  simp [hit,diff]

theorem typed_miss (hash : Hash) (pre post : Args) (k : String) (c d : Class)
    (r s u v : Nat) (xs ys : List Scalar)
    (diff : c ≠ d ∨ r ≠ u ∨ s ≠ v ∨ xs ≠ ys) :
    hit hash (save hash false (pre ++ (k,.array c r s xs)::post))
      (pre ++ (k,.array d u v ys)::post) = false := by
  apply collision_miss
  simp [save,key]
  grind

theorem damaged_miss (hash : Hash) (old : Cache) (a : Args) (p : String × Value)
    (hp : p ∈ a) (bad : old.parameters.lookup p.1 ≠ some p.2) :
    hit hash old a = false := by
  cases he : hit hash old a
  · rfl
  exact False.elim (bad (((hit_iff _ _ _).mp he).2.2.2.2.2 p hp))

theorem saved_hit (hash : Hash) (a b : Args) (h : (a.map Prod.fst).Nodup) :
    hit hash (save hash false a) b = true ↔ a = b := by
  rw [hit_iff]
  constructor
  · intro k
    simpa [save,key] using k.2.2.1
  rintro rfl
  simp only [save,Bool.false_eq_true,↓reduceIte,BusDelay.unique_fields _ h]
  refine ⟨trivial,rfl,rfl,rfl,trivial,?_⟩
  intro p hp
  induction a with
  | nil => contradiction
  | cons q a ih =>
    simp only [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp hp with rfl|hm
    · rcases p with ⟨_,_⟩; simp [List.lookup]
    have hn : p.1 ≠ q.1 := by
      intro e
      exact h.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) hm)
    simp [List.lookup,beq_eq_false_iff_ne.mpr hn,ih h.2 hm]

theorem duplicate_miss (hash : Hash) (k : String) (x y : Value) :
    hit hash (save hash false [(k,x),(k,y)]) [(k,x),(k,y)] = false := by
  simp [hit,save,BusDelay.fields]

theorem parameter_class (a : Args) (k : String) (c : Class) (r s : Nat) (xs : List Scalar) :
    cellForm ((k,.array c r s xs)::a) = (k,.array .double r s xs)::cellForm a := rfl

theorem ordered_fields (a : Args) (k : String) (v : Value) :
    (fields (a ++ [(k,v)])).lookup k = some v := BusDelay.last_write _ _ _

end Casper.Fixed.BusMux
