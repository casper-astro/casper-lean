import CasperLean.Fixed.BusExpand.Cache
import CasperLean.Fixed.BusRelational.Mask
import CasperLean.Fixed.BusDelay.Cache

namespace Casper.Fixed.BusRelational
open BusExpand (Class Scalar)
open BusDelay (fields)

abbrev Key := BusDelay.Key
abbrev Cache := BusDelay.Cache
abbrev Hash := BusDelay.Hash
def key (a : Args) : Key := ⟨defaults,a⟩

def save (hash : Hash) (lib : Bool) (a : Args) : Cache :=
  if lib then ⟨none,none,none,some defaults,fields a⟩
  else ⟨some 3,some (hash (key a)),some (key a),some defaults,fields a⟩

def expire (old : Cache) : Cache := {old with state := none}

/-- The parent calls same_state. Only the expanders also recheck parameters. -/
def hit (hash : Hash) (old : Cache) (a : Args) :=
  decide (old.version = some 3 ∧ old.state = some (hash (key a)) ∧ old.snapshot = some (key a))

theorem hit_iff (hash : Hash) (old : Cache) (a : Args) :
    hit hash old a = true ↔ old.version = some 3 ∧ old.state = some (hash ⟨defaults,a⟩) ∧
      old.snapshot = some ⟨defaults,a⟩ := decide_eq_true_iff

theorem cache_writes (hash : Hash) (old : Cache) (a : Args) :
    expire old = ⟨old.version,none,old.snapshot,old.cell,old.parameters⟩ ∧
    save hash true a = ⟨none,none,none,some defaults,fields a⟩ ∧
    save hash false a = ⟨some 3,some (hash ⟨defaults,a⟩),some ⟨defaults,a⟩,some defaults,fields a⟩ :=
  ⟨rfl,rfl,rfl⟩

theorem last_write (hash : Hash) (lib : Bool) (a : Args) (k : String) (v : Value) :
    (save hash lib (a ++ [(k,v)])).parameters.lookup k = some v := by
  cases lib <;> exact BusDelay.last_write _ _ _

theorem expired (hash : Hash) (old : Cache) (a : Args) : hit hash (expire old) a = false := by
  simp [hit,expire]

theorem library_miss (hash : Hash) (a b : Args) : hit hash (save hash true a) b = false := by
  simp [hit,save]

theorem collision_miss (hash : Hash) (old : Cache) (a : Args)
    (diff : old.snapshot ≠ some ⟨defaults,a⟩) : hit hash old a = false := by
  simp [hit,key,diff]

theorem saved_hit (hash : Hash) (a b : Args) :
    hit hash (save hash false a) b = true ↔ a = b := by
  rw [hit_iff]
  simp [save,key]
  grind

theorem typed_miss (hash : Hash) (pre post : Args) (k : String) (c d : Class)
    (r s u v : Nat) (xs ys : List Scalar)
    (diff : c ≠ d ∨ r ≠ u ∨ s ≠ v ∨ xs ≠ ys) :
    hit hash (save hash false (pre ++ (k,.array c r s xs)::post))
      (pre ++ (k,.array d u v ys)::post) = false := by
  rw [← Bool.not_eq_true,saved_hit]
  simp
  grind

theorem parent_fields (hash : Hash) (s : Cache) (a : Args) (other : Option Args) (params : Args) :
    hit hash {s with cell := other,parameters := params} a = hit hash s a := rfl

/- An expander has one cell-valued field, the alternating defaults row.
   The other fields are arrays or character vectors. Only the cell's contents
   are compared without a class guard. The typed snapshot keeps every class. -/

/-- The inputs to the expander use orientation tags. MATLAB assigns size
[1,1] to either singleton vector. The three empty shapes stay distinct. -/
def matlabShape : BusExpand.Shape → List Scalar → BusExpand.Shape
  | .column, [_] => .row
  | d, _ => d

theorem shape_exact (d : BusExpand.Shape) (xs : List Scalar) :
    matlabShape d xs = if xs.length = 1 ∧ d = .column then .row else d := by
  cases d <;> cases xs with
  | nil => rfl
  | cons x xs => cases xs <;> rfl

/-- Typed fields and both parts of the hash key keep the evaluated class. -/
def typedValue : BusExpand.Value → BusExpand.Value
  | .array c d xs => .array c (matlabShape d xs) xs
  | .text s => .text s

def typedArgs (a : BusExpand.Args) := a.map fun p => (p.1,typedValue p.2)

def typedKey (k : BusExpand.Key) : BusExpand.Key := ⟨typedArgs k.cell,typedArgs k.args⟩

theorem typed_shape (c d : Class) (u v : BusExpand.Shape) (xs ys : List Scalar) :
    typedValue (.array c u xs) = typedValue (.array d v ys) ↔
      c = d ∧ matlabShape u xs = matlabShape v ys ∧ xs = ys := by
  simp [typedValue]

theorem key_components (a b : BusExpand.Args) :
    typedKey ⟨a,b⟩ = ⟨a.map (fun p => (p.1,typedValue p.2)),
      b.map (fun p => (p.1,typedValue p.2))⟩ := rfl

/-- MATLAB characters are UTF-16 code units. In a cell, isequaln can
compare a character vector to a row of numeric character codes. -/
def charUnits (c : Char) : List Scalar :=
  let n := c.toNat
  if n < 65536 then [.int n]
  else [.int (0xd800 + (n-65536)/1024 : Nat), .int (0xdc00 + (n-65536)%1024 : Nat)]

theorem utf16_boundaries :
    charUnits (Char.ofNat 65535) = [.int 65535] ∧
    charUnits (Char.ofNat 65536) = [.int 55296,.int 56320] ∧
    charUnits (Char.ofNat 1114111) = [.int 56319,.int 57343] := by decide

theorem char_units_exact (c : Char) :
    charUnits c = if c.toNat < 65536 then [.int c.toNat]
      else [.int (55296 + (c.toNat-65536)/1024 : Nat),
            .int (56320 + (c.toNat-65536)%1024 : Nat)] := rfl

/-- Recover the exact Unicode scalar from either one unit or a surrogate pair. -/
def readUnits : List Scalar → Nat
  | [.int n] => n.toNat
  | [.int hi,.int lo] => 65536 + (hi.toNat - 55296)*1024 + (lo.toNat - 56320)
  | _ => 0

theorem char_code (c : Char) : readUnits (charUnits c) = c.toNat := by
  rw [char_units_exact]
  split
  · rfl
  · change 65536 + (55296 + (c.toNat-65536)/1024 - 55296)*1024 +
      (56320 + (c.toNat-65536)%1024 - 56320) = c.toNat
    omega

/-- Payloads are evaluated values. Each NaN has the same scalar token
`.other "NaN"` in every floating class. Locations and dimensions still matter. -/
def cellItem : BusExpand.Value → BusExpand.Shape × List Scalar
  | .array _ d xs => (matlabShape d xs,xs)
  | .text s => (if s.isEmpty then .emptyMatrix else .row, s.toList.flatMap charUnits)

def cellView (xs : BusExpand.Args) := xs.map fun p => (p.1,cellItem p.2)

theorem cell_iff (a b : BusExpand.Args) :
    cellView a = cellView b ↔
      a.map Prod.fst = b.map Prod.fst ∧ a.map (fun p => cellItem p.2) = b.map (fun p => cellItem p.2) := by
  induction a generalizing b with
  | nil => cases b <;> simp [cellView]
  | cons p ps ih =>
    cases b with
    | nil => simp [cellView]
    | cons q qs =>
      simp only [cellView,List.map_cons,List.cons.injEq,Prod.mk.injEq] at *
      rw [ih]
      exact and_and_and_comm

theorem text_units (s : String) :
    cellItem (.text s) = (if s.isEmpty then .emptyMatrix else .row,
      s.toList.flatMap charUnits) := rfl

theorem nested_numeric (pre post : BusExpand.Args) (name : String) (c d : Class)
    (u v : BusExpand.Shape) (xs ys : List Scalar) :
    cellView (pre ++ (name,.array c u xs)::post) =
      cellView (pre ++ (name,.array d v ys)::post) ↔
      matlabShape u xs = matlabShape v ys ∧ xs = ys := by
  simp [cellView,cellItem]

theorem row_column_iff (c d : Class) (xs ys : List Scalar) :
    cellItem (.array c .row xs) = cellItem (.array d .column ys) ↔
      xs = ys ∧ xs.length = 1 := by
  simp only [cellItem,shape_exact,Prod.mk.injEq]
  grind

theorem distinct_vectors :
    cellView [("x",.array .double .row [.int 1,.int 2])] ≠
      cellView [("x",.array .double .column [.int 1,.int 2])] ∧
    cellItem (.array .double .row []) ≠ cellItem (.array .double .column []) ∧
    cellItem (.array .double .emptyMatrix []) ≠ cellItem (.array .double .row []) ∧
    cellItem (.array .double .emptyMatrix []) ≠ cellItem (.array .double .column []) := by decide

theorem character_cases :
    charUnits (Char.ofNat 2) = [.int 2] ∧
    cellItem (.text "\x02") = cellItem (BusExpand.scalar 2) ∧
    charUnits 'O' ≠ charUnits 'o' ∧
    cellView [("x",.text "OFF")] ≠ cellView [("x",.text "off")] := by decide

theorem nested_values :
    cellView [("x",.array .single .row [.int 1,.other "NaN"])] =
      cellView [("x",.array .double .row [.int 1,.other "NaN"])] ∧
    cellView [("x",.array .single .row [.int 1,.other "NaN"])] ≠
      cellView [("x",.array .double .row [.other "NaN",.int 1])] ∧
    cellView [("x",.array .logical .row [.int 1])] = cellView [("x",BusExpand.scalar 1)] ∧
    cellView [("x",.text "A")] = cellView [("x",BusExpand.scalar 65)] ∧
    cellView [("x",.text "on")] ≠ cellView [("x",.text "no")] := by decide

def expandSave (hash : BusExpand.Hash) (lib : Bool) (a : BusExpand.Args) : BusExpand.Cache :=
  BusExpand.save (fun k => hash (typedKey k)) lib a

/-- same_state_exact first runs the recursive class-sensitive same_state.
    parameterCell represents a present field of class cell. For the nine
    ordinary fields, class plus isequaln is equality of evaluated typed values. -/
def expandHit (hash : BusExpand.Hash) (old : BusExpand.Cache) (args : BusExpand.Args) : Bool :=
  BusExpand.sameState hash {old with snapshot := old.snapshot.map typedKey}
    (typedKey (BusExpand.key args)) &&
    decide (old.parameterCell.map cellView = some (cellView BusExpand.defaults) ∧
      old.parameters.length = args.length) &&
    args.all fun p => decide ((BusExpand.findKey p.1 old.parameters).map typedValue = some (typedValue p.2))

def Exact (hash : BusExpand.Hash) (old : BusExpand.Cache) (args : BusExpand.Args) : Prop :=
  old.version = some 3 ∧ old.hash = some (hash (typedKey ⟨BusExpand.defaults,args⟩)) ∧
  old.snapshot.map typedKey = some (typedKey ⟨BusExpand.defaults,args⟩) ∧
  (∃ saved, old.parameterCell = some saved ∧ saved.map Prod.fst = BusExpand.defaults.map Prod.fst ∧
    saved.map (fun p => cellItem p.2) = BusExpand.defaults.map (fun p => cellItem p.2)) ∧
  old.parameters.length = args.length ∧
  ∀ x ∈ args, (BusExpand.findKey x.1 old.parameters).map typedValue = some (typedValue x.2)

theorem expand_hit_iff (hash : BusExpand.Hash) (old : BusExpand.Cache) (args : BusExpand.Args) :
    expandHit hash old args = true ↔ Exact hash old args := by
  simp only [expandHit,BusExpand.sameState,Exact,Bool.and_eq_true,
    decide_eq_true_eq,Option.map_eq_some_iff,cell_iff,List.all_eq_true]
  simp only [BusExpand.key,and_assoc]

theorem snapshot_miss (hash : BusExpand.Hash) (old : BusExpand.Cache) (a : BusExpand.Args)
    (diff : old.snapshot.map typedKey ≠ some (typedKey ⟨BusExpand.defaults,a⟩)) :
    expandHit hash old a = false := by
  simp [expandHit,BusExpand.sameState,BusExpand.key,diff]

theorem outer_class_miss (hash : BusExpand.Hash) (old : BusExpand.Cache) (args : BusExpand.Args)
    (name : String) (c d : Class) (u v : BusExpand.Shape) (xs ys : List Scalar)
    (requested : (name,.array c u xs) ∈ args)
    (saved : BusExpand.findKey name old.parameters = some (.array d v ys)) (diff : c ≠ d) :
    expandHit hash old args = false := by
  rw [← Bool.not_eq_true,expand_hit_iff]
  intro he
  have h := he.2.2.2.2.2 _ requested
  simp [saved,typedValue,Ne.symm diff] at h

theorem saved_cell (hash : BusExpand.Hash) (a : BusExpand.Args) (h : (a.map Prod.fst).Nodup)
    (cell : Option BusExpand.Args) :
    expandHit hash {expandSave hash false a with parameterCell := cell} a = true ↔
      cell.map cellView = some (cellView BusExpand.defaults) := by
  have hf : ∀ p ∈ a, (BusExpand.findKey p.1 a).map typedValue = some (typedValue p.2) := by
    intro p hp
    rw [BusExpand.find_member a h p hp]
    rfl
  simp only [expandHit,BusExpand.sameState,expandSave,BusExpand.save,Option.map_some,Bool.false_eq_true,↓reduceIte,
    BusExpand.store_unique a h,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    and_true,true_and]
  exact ⟨And.left,fun hc => ⟨hc,hf⟩⟩

theorem expand_saved (hash : BusExpand.Hash) (a : BusExpand.Args) (h : (a.map Prod.fst).Nodup) :
    expandHit hash (expandSave hash false a) a = true ∧
    expandHit hash (expandSave hash true a) a = false := by
  exact ⟨(saved_cell hash a h (some BusExpand.defaults)).mpr rfl,
    snapshot_miss _ _ _ (by simp [expandSave,BusExpand.save])⟩

/-- Only parameters.defaults.outputNum changes, from double(2) to single(2). -/
def singleDefaults : BusExpand.Args :=
  BusExpand.defaults.set 1 ("outputNum",.array .single .row [.int 2])

def retyped (hash : BusExpand.Hash) (a : BusExpand.Args) : BusExpand.Cache :=
  {expandSave hash false a with parameterCell := some singleDefaults}

theorem single_defaults (hash : BusExpand.Hash) (a : BusExpand.Args) :
    BusExpand.findKey "outputNum" BusExpand.defaults = some (.array .double .row [.int 2]) ∧
    singleDefaults = BusExpand.defaults.take 1 ++
      ("outputNum",.array .single .row [.int 2]) :: BusExpand.defaults.drop 2 ∧
    retyped hash a = ⟨some 3,some (hash (typedKey ⟨BusExpand.defaults,a⟩)),some ⟨BusExpand.defaults,a⟩,
      some singleDefaults,BusExpand.storeFields a⟩ := ⟨rfl,rfl,rfl⟩

theorem cell_vs_snapshot (hash : BusExpand.Hash) (a : BusExpand.Args) (h : (a.map Prod.fst).Nodup) :
    singleDefaults ≠ BusExpand.defaults ∧
    (retyped hash a).snapshot = some ⟨BusExpand.defaults,a⟩ ∧
    expandHit hash (retyped hash a) a = true ∧
    expandHit hash {retyped hash a with snapshot := some ⟨singleDefaults,a⟩} a = false := by
  have diff : singleDefaults ≠ BusExpand.defaults := by decide
  refine ⟨diff,rfl,(saved_cell hash a h (some singleDefaults)).mpr rfl,?_⟩
  apply snapshot_miss
  intro he
  have hc := congrArg BusExpand.Key.cell (Option.some.inj he)
  exact (show typedArgs singleDefaults ≠ typedArgs BusExpand.defaults by decide) hc

/-- Replace just the value paired with outputNum in the saved defaults row. -/
def outputDefaults (v : BusExpand.Value) : BusExpand.Args :=
  BusExpand.defaults.set 1 ("outputNum",v)

theorem output_defaults (v : BusExpand.Value) :
    outputDefaults v = BusExpand.defaults.take 1 ++
      ("outputNum",v) :: BusExpand.defaults.drop 2 ∧
    (cellView (outputDefaults v) = cellView BusExpand.defaults ↔
      cellItem v = (.row,[.int 2])) := by
  refine ⟨rfl,?_⟩
  change ((_,_) :: ("outputNum",cellItem v) :: _ : List (String × BusExpand.Shape × List Scalar)) =
    (_,_) :: ("outputNum",cellItem (BusExpand.scalar 2)) :: _ ↔ _
  simp only [List.cons.injEq,Prod.mk.injEq,true_and,and_true]
  rfl

def withOutput (hash : BusExpand.Hash) (args : BusExpand.Args) (v : BusExpand.Value) :=
  {expandSave hash false args with parameterCell := some (outputDefaults v)}

theorem output_hit_iff (hash : BusExpand.Hash) (args : BusExpand.Args)
    (h : (args.map Prod.fst).Nodup) (v : BusExpand.Value) :
    expandHit hash (withOutput hash args v) args = true ↔ cellItem v = (.row,[.int 2]) := by
  rw [withOutput,saved_cell _ _ h,Option.map_some,Option.some.injEq,(output_defaults v).2]

theorem scalar_hits (hash : BusExpand.Hash) (a : BusExpand.Args) (h : (a.map Prod.fst).Nodup) :
    expandHit hash (withOutput hash a (.array .single .column [.int 2])) a = true ∧
    expandHit hash (withOutput hash a (.array .double .column [.int 2])) a = true ∧
    expandHit hash (withOutput hash a (.text "\x02")) a = true := by
  exact ⟨(output_hit_iff hash a h _).mpr rfl,(output_hit_iff hash a h _).mpr rfl,
    (output_hit_iff hash a h _).mpr rfl⟩

/-- Identical MATLAB size in the hash input, snapshot and ordinary fields.
The typed snapshot still distinguishes nested classes. -/
theorem singleton_key (hash : BusExpand.Hash) (x : Scalar) (c : Class) :
    let col : BusExpand.Args := [("outputNum",.array c .column [x])]
    let row : BusExpand.Args := [("outputNum",.array c .row [x])]
    let a := expandSave hash false row
    let b := expandSave hash false col
    a.hash = b.hash ∧ expandHit hash a col = true ∧ expandHit hash b row = true ∧
    expandHit hash {a with snapshot := some ⟨outputDefaults (.array .double .column [.int 2]),row⟩} row = true ∧
    expandHit hash {a with snapshot := some ⟨outputDefaults (.array .single .column [.int 2]),row⟩} row = false := by
  intro col row a b
  have hr := (expand_saved hash row (by simp [row])).1
  refine ⟨rfl,hr,hr,hr,?_⟩
  apply snapshot_miss
  intro he
  have hc := congrArg BusExpand.Key.cell (Option.some.inj he)
  exact (show typedArgs (outputDefaults (.array .single .column [.int 2])) ≠
    typedArgs BusExpand.defaults by decide) hc

end Casper.Fixed.BusRelational
