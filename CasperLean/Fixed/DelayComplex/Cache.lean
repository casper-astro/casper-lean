import CasperLean.Fixed.DelayComplex.Mask

namespace Casper.Fixed.DelayComplex

abbrev Hash := Args → Nat

/-- Parameters are a setfield log. A repeated name reads its last write. -/
structure Cache where
  version : Option Nat
  state : Option Nat
  snapshot : Option Args
  parameters : Option Args
  persistent : Bool

def empty : Cache := ⟨none,none,none,none,false⟩

def save (hash : Hash) (lib : Bool) (a : Args) : Cache :=
  if lib then ⟨none,none,none,some a,true⟩
  else ⟨some 3,some (hash a),some a,some a,true⟩

def invalidate (c : Cache) : Cache :=
  if c.parameters.isSome then { c with state := none } else c

def sameState (hash : Hash) (c : Cache) (a : Args) : Bool :=
  decide (c.version = some 3) && decide (c.state = some (hash a)) &&
  decide (c.snapshot = some a)

def sameStateExact (hash : Hash) (c : Cache) (a : Args) : Bool :=
  sameState hash c a && match c.parameters with
  | none => false
  | some ps => decide ((ps.map Prod.fst).eraseDups.length = a.length) &&
      a.all (fun p => decide (ps.reverse.lookup p.1 = some p.2))

/-- MATLAB char stores UTF-16 code units. A supplementary scalar occupies two columns. -/
def utf16 (s : String) : List Nat :=
  s.toList.flatMap fun c =>
    let u := c.toNat
    if u < 0x10000 then [u]
    else [0xD800 + (u - 0x10000) / 1024, 0xDC00 + (u - 0x10000) % 1024]

/-- Only the separate timing field permits cross-class comparison. A scalar is
a one-column row. Raw char rows can also contain unpaired UTF-16 units. -/
def timingRow : Value → Option (List Int)
  | .timing d l _ => some [d,l]
  | .text s => some ((utf16 s).map Int.ofNat)
  | .other cls shape xs =>
    if shape == [1,xs.length] &&
        ((cls == "char" && xs.all (· < 65536)) || (cls == "logical" && xs.all (· < 2)))
    then some (xs.map Int.ofNat) else none
  | v => (integer v).map fun z => [z]

/-- MATLAB isequal on timing payloads. The class names in a child's timing
cell are themselves part of its data. -/
def timingEqual (saved expected : Value) : Bool :=
  match expected with
  | .typedTiming k m kc mc _ =>
    match saved with
    | .typedTiming d l dc lc _ => decide (d = k ∧ l = m ∧ dc = kc ∧ lc = mc)
    | _ => false
  | _ => (timingRow expected).any fun row => decide (timingRow saved = some row)

def sameBram (hash : Hash) (c : Cache) (a : Args) (t : Value) : Bool :=
  sameState hash c a &&
    (c.parameters.bind fun ps => ps.reverse.lookup "exact_bram_timing").any
      (fun v => timingEqual v t)

def timing (p : Config) : Value :=
  if p.bram && p.depth > 0 then .timing p.depth p.latency else .num .double 0

def key (a : Args) (p : Config) : Args :=
  ("defaults", .defaults defaults) :: a ++ [("exact_bram_timing", timing p)]

def cached (hash : Hash) (c : Cache) (a : Args) (p : Config) : Bool :=
  sameBram hash c (key a p) (timing p)

theorem save_exact (h : Hash) (a : Args) :
    save h false a = ⟨some 3,some (h a),some a,some a,true⟩ ∧
    save h true a = ⟨none,none,none,some a,true⟩ ∧
    empty = ⟨none,none,none,none,false⟩ := ⟨rfl,rfl,rfl⟩

theorem invalidation (h : Hash) (ps a : Args) (c : Cache) (hp : c.parameters = some ps) :
    invalidate c = { c with state := none } ∧
    sameState h (invalidate c) a = false ∧
    invalidate { c with parameters := none } = { c with parameters := none } := by
  simp [invalidate, hp, sameState]

theorem snapshot_iff (h : Hash) (c : Cache) (a : Args) :
    sameState h c a = true ↔
    c.version = some 3 ∧ c.state = some (h a) ∧ c.snapshot = some a := by
  simp [sameState, and_assoc]

theorem exact_iff (h : Hash) (c : Cache) (a : Args) :
    sameStateExact h c a = true ↔
    c.version = some 3 ∧ c.state = some (h a) ∧ c.snapshot = some a ∧
      ∃ ps, c.parameters = some ps ∧ (ps.map Prod.fst).eraseDups.length = a.length ∧
        ∀ p ∈ a, ps.reverse.lookup p.1 = some p.2 := by
  cases hp : c.parameters <;> simp [sameStateExact, hp, snapshot_iff, and_assoc]

theorem collision_miss (h : Hash) (c : Cache) (a : Args) (t : Value)
    (hne : c.snapshot ≠ some a) :
    sameState h c a = false ∧ sameStateExact h c a = false ∧ sameBram h c a t = false := by
  simp [sameStateExact, sameBram, sameState, hne]

theorem typed_change (h : Hash) (a : Args) (k : String) (z : Int) (c c' : Numeric)
    (s s' data : List Nat) (hc : c ≠ c') (hs : s ≠ s') :
    sameState h (save h false ((k,.num c z)::a)) ((k,.num c' z)::a) = false ∧
    sameState h (save h false ((k,.other "double" s data)::a))
      ((k,.other "double" s' data)::a) = false := by
  simp [sameState, save, hc, hs]

theorem key_exact (a : Args) (p : Config) :
    key a p = [("defaults", .defaults [("n_bits", .number 18), ("bin_pt", .number 17),
      ("use_bram", .number 0), ("bram_latency", .number 2), ("block_version", .number 3)])] ++
      a ++ [("exact_bram_timing",
        if p.bram = true ∧ 0 < p.depth then .timing p.depth p.latency .double else .num .double 0)] := by
  simp [key, defaults, timing]

theorem utf16_units (s : String) :
    utf16 s = s.toList.flatMap (fun c =>
      if c.toNat ≤ 65535 then [c.toNat]
      else [55296 + (c.toNat - 65536) / 1024, 56320 + (c.toNat - 65536) % 1024]) := by
  simp [utf16, Nat.lt_succ_iff]

/-- Character literals and explicitly shaped arrays that represent the given row. -/
def CodeRow (v : Value) (row : List Int) : Prop :=
  match v with
  | .text s => (utf16 s).map Int.ofNat = row
  | .other cls shape xs => shape = [1,xs.length] ∧
    ((cls = "char" ∧ ∀ x ∈ xs, x ≤ 65535) ∨ (cls = "logical" ∧ ∀ x ∈ xs, x ≤ 1)) ∧
    xs.map Int.ofNat = row
  | _ => False

theorem timing_scalar_iff (v t : Value) (z : Int) (ht : integer t = some z) :
    timingEqual v t = true ↔ (∃ c, v = .num c z) ∨
      (v = .logical false ∧ z = 0) ∨ (v = .logical true ∧ z = 1) ∨ CodeRow v [z] := by
  have h : timingEqual v t = true ↔ timingRow v = some [z] := by
    cases t <;> simp only [integer, reduceCtorEq] at ht <;> try contradiction
    all_goals simp [timingEqual, timingRow, integer, Option.some.inj ht] <;> exact decide_eq_true_iff
  rw [h]
  cases v <;> simp [timingRow, CodeRow, integer, Nat.lt_succ_iff, and_assoc]
  rename_i b
  cases b <;> simp [eq_comm]

theorem timing_row_iff (v : Value) (d l : Nat) (c : Numeric) :
    timingEqual v (.timing d l c) = true ↔ (∃ s, v = .timing d l s) ∨ CodeRow v [d,l] := by
  cases v <;> simp [timingEqual, timingRow, CodeRow, integer, Nat.lt_succ_iff, and_assoc]
  omega

theorem timing_cell_iff (v : Value) (d l : Nat) (dc lc c : Numeric) :
    timingEqual v (.typedTiming d l dc lc c) = true ↔
      ∃ s, v = .typedTiming d l dc lc s := by
  cases v <;> simp [timingEqual]

theorem nan_timing_miss (v : Value) :
    timingEqual (.other "double" [1,1] []) v = false ∧
    timingEqual v (.other "double" [1,1] []) = false := by
  cases v <;> simp [timingEqual, timingRow, integer]

theorem timing_symmetric (v w : Value) : timingEqual v w = timingEqual w v := by
  have symm (x y : Option (List Int)) :
      (y.any fun r => decide (x = some r)) = (x.any fun r => decide (y = some r)) := by
    cases x <;> cases y <;> simp [eq_comm]
  cases v <;> cases w <;> simp only [timingEqual]
  all_goals first | apply symm | rfl | simp [timingRow, integer] <;> grind

theorem char_timing (s : String) (c : Numeric) (d l : Nat) (b : Bool) :
    (timingEqual (.text s) (.num c d) = true ↔ utf16 s = [d]) ∧
    (timingEqual (.text s) (.logical b) = true ↔ utf16 s = [if b then 1 else 0]) ∧
    (timingEqual (.text s) (.timing d l c) = true ↔ utf16 s = [d,l]) := by
  have units (xs : List Nat) :
      (utf16 s).map Int.ofNat = xs.map Int.ofNat ↔ utf16 s = xs := by
    constructor
    · intro h
      have := congrArg (List.map Int.toNat) h
      simpa [List.map_map, Function.comp_def] using this
    · rintro rfl
      rfl
  cases b <;> simp only [timingEqual, timingRow, integer, Option.map_some, Option.any_some,
    decide_eq_true_eq, Option.some.injEq]
  · exact ⟨units [d], units [0], units [d,l]⟩
  · exact ⟨units [d], units [1], units [d,l]⟩

theorem same_bram_iff (h : Hash) (c : Cache) (a : Args) (t : Value) :
    sameBram h c a t = true ↔
      c.version = some 3 ∧ c.state = some (h a) ∧ c.snapshot = some a ∧
      ∃ ps v, c.parameters = some ps ∧ ps.reverse.lookup "exact_bram_timing" = some v ∧
        timingEqual v t = true := by
  cases hp : c.parameters <;> simp [sameBram, hp, snapshot_iff, and_assoc, Option.any_eq_true]

theorem typed_guards (h : Hash) (c : Numeric) (hc : c ≠ .double) :
    let a : Args := [("exact_bram_timing", .num .double 0)]
    let ps : Args := [("exact_bram_timing", .num c 0)]
    let saved := { save h false a with parameters := some ps }
    sameBram h saved a (.num .double 0) = true ∧
    sameStateExact h saved a = false ∧
    sameBram h { saved with snapshot := some ps } a (.num .double 0) = false := by
  simp [sameBram, sameStateExact, sameState, save, timingEqual, timingRow, integer, hc]

theorem cache_iff (h : Hash) (c : Cache) (a : Args) (p : Config) :
    cached h c a p = true ↔
      c.version = some 3 ∧ c.state = some (h (key a p)) ∧ c.snapshot = some (key a p) ∧
      ∃ ps v, c.parameters = some ps ∧ ps.reverse.lookup "exact_bram_timing" = some v ∧
        (if p.bram = true ∧ 0 < p.depth then
          (∃ s, v = .timing p.depth p.latency s) ∨ CodeRow v [p.depth,p.latency]
         else (∃ s, v = .num s 0) ∨ v = .logical false ∨ CodeRow v [0]) := by
  rw [cached, same_bram_iff]
  by_cases hb : p.bram = true ∧ 0 < p.depth
  · simp [timing, hb, timing_row_iff]
  · simp [timing, hb, timing_scalar_iff _ (.num .double 0) 0 rfl]

theorem zero_timing_hit (h : Hash) (a : Args) (n : Nat) (bp : Int) (b : Bool) (c : Numeric) :
    let p : Config := ⟨0,n,bp,b,0⟩
    let saved := save h false (key a p)
    cached h { saved with parameters := some [("exact_bram_timing", .num c 0)] } a p = true ∧
    cached h { saved with parameters := some [("exact_bram_timing", .logical false)] } a p = true := by
  simp [cache_iff, save]

theorem zero_timing_miss (h : Hash) (a : Args) (n : Nat) (bp : Int) (b : Bool)
    (c : Numeric) (z : Int) (hz : z ≠ 0) :
    let p : Config := ⟨0,n,bp,b,0⟩
    let saved := save h false (key a p)
    cached h { saved with parameters := some [("exact_bram_timing", .num c z)] } a p = false ∧
    cached h { saved with parameters := some [("exact_bram_timing", .other "double" [1,1] [])] }
      a p = false := by
  simp [Bool.eq_false_iff, cache_iff, save, hz, CodeRow]

theorem ok_timing_cache (h : Hash) :
    let a := callback (.num .double 79) (.num .double 18) (.num .double 17)
      (.num .double 1) (.num .double 75)
    let p : Config := ⟨79,18,17,true,75⟩
    let field := fun v => { save h false (key a p) with
      parameters := some (key a p ++ [("exact_bram_timing", v)]) }
    resolve a = .draw p ∧ Legal p ∧
    cached h (field (.text "OK")) a p = true ∧
    cached h (field (.other "char" [1,2] [79,75])) a p = true ∧
    cached h (field (.other "string" [1,1] [79,75])) a p = false ∧
    cached h (field (.text "NO")) a p = false ∧
    cached h (field (.other "char" [2,1] [79,75])) a p = false := by
  refine ⟨rfl, by unfold Legal; decide, ?_⟩
  simp [cached, sameBram, sameState, save]
  decide

theorem char_snapshot_strict (h : Hash) :
    let a : Args := [("exact_bram_timing", .timing 79 75)]
    let ps : Args := [("exact_bram_timing", .text "OK")]
    let saved := { save h false a with parameters := some ps }
    sameStateExact h saved a = false ∧
    sameBram h { saved with snapshot := some ps } a (.timing 79 75) = false := by
  simp [sameStateExact, sameBram, sameState, save]

theorem save_roundtrip (h : Hash) (lib : Bool) (a b : Args) (p q : Config) :
    cached h (save h lib (key a p)) b q = true ↔
      lib = false ∧ a = b ∧ timing p = timing q := by
  have hk : key a p = key b q ↔ a = b ∧ timing p = timing q := by
    simp [key]
  cases lib
  · rw [cache_iff]
    simp only [save, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, hk]
    constructor
    · rintro ⟨_,_,ha,_⟩
      exact ⟨trivial,ha⟩
    · rintro ⟨_,ha⟩
      refine ⟨trivial, congrArg h (hk.mpr ha), ha, _, timing q, rfl, ?_, ?_⟩
      · simp [key, ha.2]
      · by_cases hb : q.bram = true ∧ 0 < q.depth <;> simp [timing, hb]
  · simp [cached, sameBram, sameState, save]

end Casper.Fixed.DelayComplex
