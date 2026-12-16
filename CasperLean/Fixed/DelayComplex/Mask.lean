import CasperLean.Fixed.DelayComplex.Ring

namespace Casper.Fixed.DelayComplex

inductive Numeric
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64
  deriving DecidableEq

/-- Numbers and text in the fixed defaults cell arrays. -/
inductive Literal
  | number (n : Int)
  | text (s : String)
  deriving DecidableEq

/-- Exact classes and dimensions. Other payloads are canonical isequaln codes. -/
inductive Value
  | num (cls : Numeric) (n : Int)
  | logical (b : Bool)
  | other (cls : String) (size data : List Nat)
  | text (s : String)
  | defaults (pairs : List (String × Literal))
  | timing (d l : Nat) (rowClass : Numeric := .double)
  | typedTiming (d l : Nat) (dc lc : Numeric) (rowClass : Numeric := .double)
  deriving DecidableEq

abbrev Args := List (String × Value)

def defaults : List (String × Literal) :=
  [("n_bits", .number 18), ("bin_pt", .number 17), ("use_bram", .number 0),
   ("bram_latency", .number 2), ("block_version", .number 3)]

def callback (d n bp b l : Value) : Args :=
  [("delay", d), ("n_bits", n), ("bin_pt", bp), ("use_bram", b), ("bram_latency", l)]

def guide : List (String × String) :=
  [("Delay Depth", "delay"), ("Bit Width", "n_bits"), ("Binary Point", "bin_pt"),
   ("Use BRAM", "use_bram"), ("BRAM Latency", "bram_latency")]

def mask : List (String × String × Int) :=
  [("delay", "Delay Length", 6), ("n_bits", "Sample Bit Width", 18),
   ("bin_pt", "Binary Point", 17), ("use_bram", "Use BRAM (0=no, 1=yes)", 1),
   ("bram_latency", "BRAM Latency", 3)]

def seed : Args := mask.map fun p => (p.1, .num .double p.2.2)

theorem guide_alignment (d n bp b l : Value) :
    guide = [("Delay Depth", "delay"), ("Bit Width", "n_bits"), ("Binary Point", "bin_pt"),
      ("Use BRAM", "use_bram"), ("BRAM Latency", "bram_latency")] ∧
    guide.map Prod.snd = mask.map Prod.fst ∧
    guide.map Prod.snd = (callback d n bp b l).map Prod.fst ∧
    callback d n bp b l = [("delay", d), ("n_bits", n), ("bin_pt", bp),
      ("use_bram", b), ("bram_latency", l)] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem saved_mask :
    mask = [("delay", "Delay Length", 6), ("n_bits", "Sample Bit Width", 18),
      ("bin_pt", "Binary Point", 17), ("use_bram", "Use BRAM (0=no, 1=yes)", 1),
      ("bram_latency", "BRAM Latency", 3)] ∧
    seed = callback (.num .double 6) (.num .double 18) (.num .double 17)
      (.num .double 1) (.num .double 3) := ⟨rfl, rfl⟩

def fallback (name : String) : Value :=
  match defaults.lookup name with
  | some (.number z) => .num .double z
  | some (.text s) => .text s
  | none => .other "double" [1,1] []  -- scalar NaN

def get (name : String) (args : Args) : Value := (args.lookup name).getD (fallback name)

theorem get_first (name : String) (v : Value) (xs ys : Args)
    (h : ∀ p ∈ xs, p.1 ≠ name) :
    get name (xs ++ (name,v) :: ys) = v := by
  induction xs with
  | nil => simp [get]
  | cons p ps ih =>
    simp only [List.forall_mem_cons] at h
    rcases p with ⟨k,v⟩
    have hn : k ≠ name := h.1
    simp [get, List.lookup, show (name == k) = false by simp [Ne.symm hn]]
    exact ih h.2

theorem get_missing (name : String) (a : Args) (h : ∀ p ∈ a, p.1 ≠ name) :
    get name a = fallback name := by
  induction a with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.forall_mem_cons] at h
    rcases p with ⟨k,v⟩
    have hn : k ≠ name := h.1
    simp [get, List.lookup, show (name == k) = false by simp [Ne.symm hn]]
    exact ih h.2

theorem defaults_exact :
    defaults = [("n_bits", .number 18), ("bin_pt", .number 17), ("use_bram", .number 0),
      ("bram_latency", .number 2), ("block_version", .number 3)] ∧
    get "delay" [] = .other "double" [1,1] [] ∧ get "n_bits" [] = .num .double 18 ∧
    get "bin_pt" [] = .num .double 17 ∧ get "use_bram" [] = .num .double 0 ∧
    get "bram_latency" [] = .num .double 2 ∧ get "block_version" [] = .num .double 3 := by
  decide

def integer : Value → Option Int
  | .num _ v => some v
  | .logical b => some (if b then 1 else 0)
  | _ => none

def natural (v : Value) : Option Nat := do
  let z ← integer v
  if 0 ≤ z then some z.toNat else none

theorem natural_iff (v : Value) (n : Nat) :
    natural v = some n ↔ (∃ c, v = .num c n) ∨
      (v = .logical false ∧ n = 0) ∨ (v = .logical true ∧ n = 1) := by
  cases v <;> simp [natural, integer]
  · omega
  · rename_i b
    cases b <;> simp [eq_comm]

structure Config where
  depth : Nat
  bits : Nat
  point : Int
  bram : Bool
  latency : Nat
  deriving DecidableEq

inductive Edit
  | reject
  | external
  | draw (p : Config)
  deriving DecidableEq

/-- External denotes a vendor/format question outside the evaluated scalar domain.
A disabled latency is not validated. Its original value remains in the key. -/
def check (d l : Value) (b : Bool) (n : Nat) (bp : Int) : Edit :=
  match natural d with
  | none => if b then .reject else .external
  | some k =>
    if b && k != 0 then
      match natural l with
      | some m => if valid k m then .draw ⟨k,n,bp,true,m⟩ else .reject
      | none => .reject
    else .draw ⟨k,n,bp,b,0⟩

def resolve (a : Args) : Edit :=
  match natural (get "n_bits" a), integer (get "bin_pt" a), integer (get "use_bram" a) with
  | some n, some bp, some b => check (get "delay" a) (get "bram_latency" a) (b != 0) n bp
  | _, _, _ => .external

theorem callback_resolved (d l : Value) (n : Nat) (bp b : Int) (cn cp cb : Numeric) :
    resolve (callback d (.num cn n) (.num cp bp) (.num cb b) l) =
      check d l (decide (b ≠ 0)) n bp := by
  change (match natural (.num cn n), some bp, some b with
    | some k, some q, some u => check d l (u != 0) k q
    | _, _, _ => Edit.external) = _
  have h : (b != 0) = decide (b ≠ 0) := by apply Bool.eq_iff_iff.mpr; simp
  simp [natural, integer, h]

theorem fallback_resolved (d : Nat) :
    resolve [("delay", .num .double d)] = .draw ⟨d,18,17,false,0⟩ ∧
    resolve seed = .draw ⟨6,18,17,true,3⟩ ∧ resolve [] = .external := by
  refine ⟨?_, rfl, rfl⟩
  change check (.num .double d) (.num .double 2) false 18 17 = _
  simp [check, natural, integer]

theorem zero_dispatch (l : Value) (n : Nat) (bp : Int) (b : Bool) (d : Value)
    (hd : natural d = some 0) :
    check d l b n bp = .draw ⟨0,n,bp,b,0⟩ := by simp [check, hd]

theorem slr_dispatch (d l : Value) (n k : Nat) (bp : Int) (hd : natural d = some k) :
    check d l false n bp = .draw ⟨k,n,bp,false,0⟩ := by simp [check, hd]

theorem bram_dispatch (d l : Value) (n k m : Nat) (bp : Int)
    (hd : natural d = some k) (hl : natural l = some m) (hk : 0 < k) :
    check d l true n bp =
      if k ≤ 2^53 ∧ 1 ≤ m ∧ m+2 ≤ k then .draw ⟨k,n,bp,true,m⟩ else .reject := by
  simp [check, hd, hl, valid_iff, Nat.ne_of_gt hk, Nat.succ_le_iff]

theorem invalid_depth (d l : Value) (n : Nat) (bp : Int) (h : natural d = none) :
    check d l true n bp = .reject ∧ check d l false n bp = .external := by simp [check, h]

theorem invalid_latency (d l : Value) (n k : Nat) (bp : Int)
    (h : natural d = some k) (hk : 0 < k) (hl : natural l = none) :
    check d l true n bp = .reject := by simp [check, h, hl, Nat.ne_of_gt hk]

theorem integer_iff (v : Value) (z : Int) :
    integer v = some z ↔ (∃ c, v = .num c z) ∨
      (v = .logical false ∧ z = 0) ∨ (v = .logical true ∧ z = 1) := by
  cases v <;> simp [integer]
  rename_i b
  cases b <;> simp [eq_comm]

/-- A format outside the scalar domain takes precedence over any geometry check. -/
theorem format_external (a : Args)
    (bad : natural (get "n_bits" a) = none ∨ integer (get "bin_pt" a) = none ∨
      integer (get "use_bram" a) = none) :
    resolve a = .external := by
  unfold resolve
  split <;> grind

theorem negative_width_external (d bp b l : Value) (c : Numeric) (z : Int) (hz : z < 0) :
    resolve (callback d (.num c z) bp b l) = .external := by
  apply format_external
  left
  change natural (.num c z) = none
  simp [natural, integer, Int.not_le.mpr hz]

theorem nan_selector_external (d n bp l : Value) :
    resolve (callback d n bp (.other "double" [1,1] []) l) = .external :=
  format_external _ (.inr (.inr rfl))

/-- Once the format is known, only selected BRAM geometry can reject an edit. -/
theorem scalar_resolved (a : Args) (n : Nat) (bp b : Int)
    (hn : natural (get "n_bits" a) = some n) (hp : integer (get "bin_pt" a) = some bp)
    (hb : integer (get "use_bram" a) = some b) :
    resolve a =
      match natural (get "delay" a) with
      | none => if b = 0 then .external else .reject
      | some k =>
        if b = 0 then .draw ⟨k,n,bp,false,0⟩
        else if k = 0 then .draw ⟨0,n,bp,true,0⟩
        else match natural (get "bram_latency" a) with
          | none => .reject
          | some m => if k ≤ 2^53 ∧ 1 ≤ m ∧ m+2 ≤ k then .draw ⟨k,n,bp,true,m⟩ else .reject := by
  simp only [resolve, hn, hp, hb]
  cases hd : natural (get "delay" a) with
  | none => by_cases h : b = 0 <;> simp [check, hd, h]
  | some k =>
    by_cases h : b = 0
    · simp [check, hd, h]
    cases k with
    | zero => simp [check, hd, h]
    | succ k =>
      cases hl : natural (get "bram_latency" a) <;>
        simp [check, hd, h, hl, valid_iff, Nat.succ_le_iff]

def Legal (p : Config) : Prop :=
  p.bram = true → p.depth = 0 ∨ (p.depth ≤ 2^53 ∧ 1 ≤ p.latency ∧ p.latency+2 ≤ p.depth)

theorem resolved_legal (a : Args) (p : Config) (h : resolve a = .draw p) : Legal p := by
  unfold resolve at h
  split at h <;> try contradiction
  unfold check at h
  split at h
  · split at h <;> contradiction
  split at h
  · split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i hv
    rw [valid_iff] at hv
    cases h
    simp only [Legal]
    omega
  · rename_i hb
    cases h
    simp only [Legal]
    simp at hb
    grind

theorem configuration_coverage (a : Args) :
    resolve a = .reject ∨ resolve a = .external ∨
    ∃ p, resolve a = .draw p ∧ (p.depth = 0 ∨ (0 < p.depth ∧ p.bram = false) ∨
      (p.bram = true ∧ p.depth ≤ 2^53 ∧ 1 ≤ p.latency ∧ p.latency + 2 ≤ p.depth)) := by
  cases h : resolve a with
  | reject => exact .inl rfl
  | external => exact .inr (.inl rfl)
  | draw p =>
    have hl := resolved_legal a p h
    refine .inr (.inr ⟨p,rfl,?_⟩)
    unfold Legal at hl
    cases hb : p.bram <;> simp [hb] at * <;> omega

end Casper.Fixed.DelayComplex
