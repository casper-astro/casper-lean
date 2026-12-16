import CasperLean.Fixed.BusDelay.Mask

namespace Casper.Fixed.BusDelay
open BusExpand (Class Scalar)
open BusScale (num vector)

structure Key where
  cell : Args
  args : Args
  deriving DecidableEq

def key (a : Args) : Key := ⟨defaults,a⟩
abbrev Hash := Key → Nat

/-- Keep one field for each name, written by the last occurrence. -/
def fields : Args → Args
  | [] => []
  | (k,v)::xs => if k ∈ xs.map Prod.fst then fields xs else (k,v)::fields xs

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
    simp only [List.cons_append,fields]
    split
    · exact ih
    · rename_i h
      have ne : k ≠ p.1 := by intro e; simp [← e] at h
      simp [List.lookup,beq_eq_false_iff_ne.mpr ne,ih]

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
  decide (old.cell = some defaults ∧ old.parameters.length = a.length) &&
  a.all (fun p => decide (old.parameters.lookup p.1 = some p.2))

theorem key_contents (a : Args) :
    key a = ⟨[("drawing_revision",num 4),("n_bits",vector .double false [.int 8,.int 8]),
      ("cmplx",.text "off"),("enable",.text "on"),("csp_latency",num 1),
      ("misc",.text "off"),("reg_retiming",.text "on"),("draw_version",num 1)],a⟩ := rfl

theorem hit_iff (hash : Hash) (old : Cache) (a : Args) :
    hit hash old a = true ↔ old.version = some 3 ∧ old.state = some (hash ⟨defaults,a⟩) ∧
      old.snapshot = some ⟨defaults,a⟩ ∧ old.cell = some defaults ∧
      old.parameters.length = a.length ∧ ∀ p ∈ a, old.parameters.lookup p.1 = some p.2 := by
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc]
  rfl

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
  simp only [save,Bool.false_eq_true,↓reduceIte,unique_fields _ h]
  refine ⟨trivial,rfl,rfl,trivial,trivial,?_⟩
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
  simp [hit,save,fields]

end Casper.Fixed.BusDelay
