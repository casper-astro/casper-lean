import Std

/-! The exact arithmetic planner of SID 411. Raw MATLAB evaluation and vendor
elaboration are distinguished from the total resolved circuit below. -/
namespace CasperLean.Blocks.XengDescramble

structure RawConfig where
  antennas : Int
  inputBits : Int
  accumulation : Int
  demux : Int
  deriving DecidableEq, Repr

structure Config where
  antennas : Nat
  inputBits : Nat
  accumulation : Nat
  demux : Nat
  deriving DecidableEq, Repr

def maskDefaults : RawConfig := ⟨8, 4, 128, 8⟩
def defaultConfig : Config := ⟨8, 4, 128, 8⟩

def bitLength (n : Nat) : Nat := n.log2 + 1
def ceilLog2 (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1
def taps (c : Config) : Nat := c.antennas / 2 + 1
def validCount (c : Config) : Nat := c.antennas * taps c
def elements (c : Config) : Nat := c.antennas * (c.antennas - 1) / 2 + c.antennas
def pivot (c : Config) : Nat := 3 * validCount c / 4
def inputWidth (c : Config) : Nat := 2 * c.inputBits + 1 + ceilLog2 c.accumulation
def paddedWidth (c : Config) : Nat := 2 ^ ceilLog2 (inputWidth c)
def packedWidth (c : Config) : Nat := 8 * paddedWidth c
def outputWidth (c : Config) : Nat := packedWidth c / c.demux
def pulseLength (c : Config) : Nat := ((c.antennas + 1) / 2) * c.accumulation
def rawGap (c : Config) : Int := (c.accumulation / (taps c * c.demux) : Nat) - (1 : Int)
def gap (c : Config) : Nat := c.accumulation / (taps c * c.demux) - 1
def insufficientSpace (c : Config) : Bool := c.accumulation < taps c * c.demux
def readWords (c : Config) : Nat := c.demux * elements c
def readStop (c : Config) : Nat := if gap c = 0 then readWords c - 1 else readWords c
def readWidth (c : Config) : Nat := ceilLog2 (readStop c + 1)
def gapWidth (c : Config) : Nat := max 1 (ceilLog2 (gap c + 1))
def memoryDepth (c : Config) : Nat := (elements c + 1) * c.demux
def triggerPosition (c : Config) : Nat := (3 * validCount c + 3) / 4
def antWidth (c : Config) : Nat := ceilLog2 c.antennas
def validWidth (c : Config) : Nat := bitLength (validCount c)
def tapWidth (c : Config) : Nat := bitLength (taps c)
def addressWidth (c : Config) : Nat := ceilLog2 (elements c)
def extenderWidth (c : Config) : Nat := ceilLog2 (pulseLength c + 1)

/-- Numerical domain of the total primitive model. Mask admission additionally
requires a nonnegative shipping delay, checked by elaborate and preflight. -/
def Resolved (c : Config) : Prop :=
  0 < c.antennas ∧ 0 < c.inputBits ∧ 0 < c.accumulation ∧
  (c.demux = 1 ∨ c.demux = 2 ∨ c.demux = 4 ∨ c.demux = 8) ∧
  3 * validCount c % 4 = 0 ∧ 0 < pivot c ∧ pivot c < elements c ∧
  inputWidth c ≤ paddedWidth c

instance (c : Config) : Decidable (Resolved c) := inferInstanceAs (Decidable (_ ∧ _))

inductive Resolution where
  | rawEvaluationBoundary
  | outputSpaceError
  | unassignedOffsets
  | vendorResolutionBoundary (configuration : Config)
  | resolved (configuration : Config)
  deriving DecidableEq, Repr

def nonpositive (r : RawConfig) : Bool :=
  r.antennas ≤ 0 || r.inputBits ≤ 0 || r.accumulation ≤ 0
def supportedDemux (r : RawConfig) : Bool :=
  r.demux == 1 || r.demux == 2 || r.demux == 4 || r.demux == 8
def toConfig (r : RawConfig) : Config :=
  ⟨r.antennas.toNat, r.inputBits.toNat, r.accumulation.toNat, r.demux.toNat⟩

/-- A negative ship_el_del raises casper:xengDescrambleOutputSpace before drawing. -/
def elaborate (r : RawConfig) : Resolution :=
  if nonpositive r then .rawEvaluationBoundary
  else if !(supportedDemux r) then .unassignedOffsets
  else if insufficientSpace (toConfig r) then .outputSpaceError
  else if Resolved (toConfig r) then .resolved (toConfig r)
  else .vendorResolutionBoundary (toConfig r)

theorem configurations_exhaustive (r : RawConfig) :
    elaborate r = .rawEvaluationBoundary ∨ elaborate r = .unassignedOffsets ∨
    elaborate r = .outputSpaceError ∨ (∃ c, elaborate r = .vendorResolutionBoundary c) ∨
    (∃ c, elaborate r = .resolved c ∧ Resolved c) := by
  unfold elaborate
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem resolved_configuration (r : RawConfig) (c : Config)
    (h : elaborate r = .resolved c) : Resolved c ∧ taps c * c.demux ≤ c.accumulation := by
  unfold elaborate at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  simp_all [insufficientSpace]

theorem raw_negative_preserved (r : RawConfig) (h : r.antennas ≤ 0) :
    elaborate r = .rawEvaluationBoundary := by
  simp [elaborate, nonpositive, h]

theorem negative_delay_rejected (r : RawConfig) (hp : nonpositive r = false)
    (hd : supportedDemux r = true) :
    elaborate r = .outputSpaceError ↔ rawGap (toConfig r) < 0 := by
  have h : 0 < (toConfig r).demux := by
    simp [supportedDemux] at hd
    unfold toConfig
    dsimp
    omega
  have ht : 0 < taps (toConfig r) := by unfold taps; omega
  have hn : (toConfig r).accumulation / (taps (toConfig r) * (toConfig r).demux) < 1 ↔
      (toConfig r).accumulation < taps (toConfig r) * (toConfig r).demux := by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos ht h), Nat.one_mul]
  have iff : insufficientSpace (toConfig r) = true ↔ rawGap (toConfig r) < 0 := by
    simp only [insufficientSpace, decide_eq_true_eq, rawGap]
    omega
  rw [← iff]
  cases he : insufficientSpace (toConfig r) <;> simp [elaborate, hp, hd, he]
  split <;> simp

theorem spacing_partition (c : Config) :
    gap c = 0 ∨ 0 < gap c := by omega

theorem gap_width_positive (c : Config) : 0 < gapWidth c := by
  unfold gapWidth
  omega

theorem default_resolved : elaborate maskDefaults = .resolved defaultConfig := by decide
theorem default_inventory :
    taps defaultConfig = 5 ∧ validCount defaultConfig = 40 ∧
    elements defaultConfig = 36 ∧ pivot defaultConfig = 30 ∧
    inputWidth defaultConfig = 16 ∧ paddedWidth defaultConfig = 16 ∧
    gap defaultConfig = 2 ∧ readWords defaultConfig = 288 ∧
    memoryDepth defaultConfig = 296 ∧ pulseLength defaultConfig = 512 := by decide

theorem all_demux_modes_resolved :
    Resolved ⟨8,4,128,1⟩ ∧ Resolved ⟨8,4,128,2⟩ ∧
    Resolved ⟨8,4,128,4⟩ ∧ Resolved ⟨8,4,128,8⟩ := by decide

theorem odd_antenna_witness : Resolved ⟨7,4,128,8⟩ := by decide
theorem non_power_two_witness : Resolved ⟨6,4,128,4⟩ := by decide
theorem dense_witness : Resolved ⟨4,2,24,8⟩ ∧
    insufficientSpace ⟨4,2,24,8⟩ = false ∧ gap ⟨4,2,24,8⟩ = 0 := by decide
theorem unsupported_demux_witness : elaborate ⟨8,4,128,3⟩ = .unassignedOffsets := by decide
theorem fractional_pivot_witness : elaborate ⟨3,4,128,8⟩ =
    .vendorResolutionBoundary ⟨3,4,128,8⟩ := by decide

/- The parent checks the same output-space bound before the RAM schedule. -/
namespace Parent

def frame (c : Config) := c.antennas * c.accumulation
def period (c : Config) := max 1 (frame c / validCount c / c.demux)
def duration (c : Config) := readWords c * period c

def slotClock (c : Config) (s : Nat) :=
  (s / taps c) * c.accumulation + s % taps c

def upper (c : Config) (s : Nat) : Bool :=
  s % taps c < taps c - 1 - s / taps c

def lowerWrites (c : Config) :=
  ((List.range (validCount c)).filter fun s => !upper c s).map fun s => slotClock c s + 2

def upperWrites (c : Config) :=
  ((List.range (validCount c)).filter fun s => upper c s && s % taps c != 0).map
    fun s => slotClock c s + 2

/-- Only the upper triangle carries the preceding integration. -/
def writes (c : Config) :=
  lowerWrites c ++ (upperWrites c).map (· + frame c)

/-- Compare the *unrounded* pivot, including the parent special case. -/
def coverage (c : Config) : Bool :=
  4 * (lowerWrites c).length == (if c.antennas == 4 then 36 else 3 * validCount c) &&
    (lowerWrites c).length + (upperWrites c).length == elements c

def readStart (c : Config) := slotClock c (triggerPosition c - 1) + 3
def firstRead (c : Config) (j : Nat) := readStart c + (j * c.demux + 1) * period c
def lastRead (c : Config) (j : Nat) := firstRead c j + (c.demux - 1) * period c

def conflict (c : Config) (j : Nat) : Bool :=
  match (writes c)[j]? with
  | none => true
  | some w => firstRead c j ≤ w || lastRead c j ≥ w + frame c

inductive Fault where
  | outputSpace | overrun | count | lifetime (address : Nat)
  deriving DecidableEq

def preflight (c : Config) : Option Fault :=
  if insufficientSpace c then some .outputSpace
  else if duration c > frame c then some .overrun
  else if !coverage c then some .count
  else ((List.range (elements c)).find? (conflict c)).map Fault.lifetime

def Safe (c : Config) : Prop :=
  taps c * c.demux ≤ c.accumulation ∧ readWords c * (gap c + 1) ≤ frame c ∧
  4 * (lowerWrites c).length = (if c.antennas = 4 then 36 else 3 * validCount c) ∧
  (writes c).length = elements c ∧
  ∀ j < elements c, ∃ w, (writes c)[j]? = some w ∧
    w < firstRead c j ∧ lastRead c j < w + frame c

theorem period_eq (c : Config) (ha : 0 < c.antennas) : period c = gap c + 1 := by
  unfold period frame validCount gap
  rw [Nat.mul_div_mul_left _ _ ha, Nat.div_div_eq_div_mul]
  omega

theorem conflict_free (c : Config) (j : Nat) :
    conflict c j = false ↔ ∃ w, (writes c)[j]? = some w ∧
      w < firstRead c j ∧ lastRead c j < w + frame c := by
  cases h : (writes c)[j]? <;> simp [conflict, h]

/-- Both directions, including equality at the frame deadline and strict
inequalities at both RAM boundaries. No hypothesis about a previous drawing. -/
theorem preflight_iff (c : Config) (ha : 0 < c.antennas) :
    preflight c = none ↔ Safe c := by
  have free : (List.range (elements c)).find? (conflict c) = none ↔
      ∀ j < elements c, ∃ w, (writes c)[j]? = some w ∧
        w < firstRead c j ∧ lastRead c j < w + frame c := by
    simp only [List.find?_eq_none, List.mem_range, Bool.not_eq_true, conflict_free]
  have test : preflight c = none ↔ taps c * c.demux ≤ c.accumulation ∧
      duration c ≤ frame c ∧ coverage c = true ∧
      (List.range (elements c)).find? (conflict c) = none := by
    by_cases hs : taps c * c.demux ≤ c.accumulation
    · have hf : insufficientSpace c = false := by simp [insufficientSpace, hs]
      simp only [hs, true_and]
      by_cases h : duration c > frame c
      · simp [preflight, hf, h, Nat.not_le.mpr h]
      · cases hc : coverage c <;> simp [preflight, hf, hc, h, Nat.le_of_not_lt h]
    · simp [preflight, insufficientSpace, hs, Nat.lt_of_not_ge hs]
  rw [test, free]
  simp [Safe, coverage, duration, period_eq c ha, writes, and_assoc]

theorem reject_output_space (c : Config) (h : c.accumulation < taps c * c.demux) :
    preflight c = some .outputSpace := by simp [preflight, insufficientSpace, h]

theorem all_read_beats_live (c : Config) (ha : 0 < c.antennas)
    (ok : preflight c = none) (j k : Nat) (hj : j < elements c) (hk : k < c.demux) :
    ∃ w, (writes c)[j]? = some w ∧
      w < readStart c + (j * c.demux + k + 1) * period c ∧
      readStart c + (j * c.demux + k + 1) * period c < w + frame c := by
  obtain ⟨w, hw, h₁, h₂⟩ := ((preflight_iff c ha).mp ok).2.2.2.2 j hj
  refine ⟨w, hw, ?_⟩
  have := Nat.mul_le_mul_right (period c) (show k ≤ c.demux - 1 by omega)
  unfold lastRead firstRead at h₂
  unfold firstRead at h₁
  rw [show j * c.demux + k + 1 = j * c.demux + 1 + k by omega, Nat.add_mul]
  omega

theorem output_space_boundary :
    preflight ⟨6,4,7,2⟩ = some .outputSpace ∧ preflight ⟨6,4,8,2⟩ = none ∧
    preflight ⟨4,4,20,8⟩ = some .outputSpace ∧ preflight ⟨4,4,24,8⟩ = none := by decide

theorem rejection_examples :
    preflight ⟨6,4,6,2⟩ = some .outputSpace ∧
    preflight ⟨7,4,128,8⟩ = some .count ∧
    preflight ⟨6,4,14,2⟩ = some (.lifetime 20) := by decide

end Parent

theorem output_space_error_witness :
    elaborate ⟨4,1,1,8⟩ = .outputSpaceError ∧ rawGap ⟨4,1,1,8⟩ = -1 ∧
    elaborate ⟨6,4,7,2⟩ = .outputSpaceError ∧
    elaborate ⟨6,4,8,2⟩ = .resolved ⟨6,4,8,2⟩ := by decide

namespace Mask

/-- Array shapes are the dimensions returned by size. Components denote
already represented values, with real storage distinguished for isreal. -/
inductive Numeric where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64 | logical
  deriving DecidableEq

inductive Part where
  | finite (q : Rat) | negInf | posInf | nan
  deriving DecidableEq

abbrev Sample := Part × Part
abbrev Shape := List Nat
abbrev Units := List Nat

inductive Value where
  | num (kind : Numeric) (dims : Shape) (data : List Sample) (complex : Bool)
  | text (s : String)
  | chars (dims : Shape) (units : Units)
  | string (s : String)
  | cell (dims : Shape) (items : List Value)

def realCode (q : Rat) : Sample := (.finite q, .finite 0)
def scalar (k : Numeric) (z : Int) : Value := .num k [1,1] [realCode z] false
def number := scalar .double
def missing : Value := .num .double [1,1] [(.nan,.finite 0)] false

def utf16 (s : String) : Units := s.toList.flatMap fun c =>
  let u := c.toNat
  if u < 65536 then [u]
  else [55296 + (u - 65536) / 1024, 56320 + (u - 65536) % 1024]

def rowShape (xs : List α) : Shape := if xs.isEmpty then [0,0] else [1,xs.length]

def shape : Value → Shape
  | .text s => rowShape (utf16 s)
  | .string _ => [1,1]
  | .num _ d _ _ | .chars d _ | .cell d _ => d

inductive Kind where
  | numeric (k : Numeric) | char | string | cell
  deriving DecidableEq

def kind : Value → Kind
  | .num k _ _ _ => .numeric k
  | .text _ | .chars .. => .char
  | .string _ => .string
  | .cell .. => .cell

def charRow : Value → Option Units
  | .text s => some (utf16 s)
  | .chars d xs =>
    if (d == [1,xs.length] || (xs.isEmpty && d == [0,0])) && xs.all (· < 65536)
    then some xs else none
  | _ => none

def expression : Value → Option Units
  | .string s => some (utf16 s)
  | v => charRow v

def strcmp (v : Value) (s : String) : Bool :=
  let units := match v with
    | .cell [1,1] [x] => charRow x
    | _ => expression v
  units == some (utf16 s)

def codes : Value → Option (List Sample)
  | .num _ _ xs _ => some xs
  | .text s => some ((utf16 s).map fun (u : Nat) => realCode u)
  | .chars _ xs => if xs.all (· < 65536) then some (xs.map fun (u : Nat) => realCode u) else none
  | _ => none

def sameCodes (nanOK : Bool) (a b : Value) : Bool :=
  match codes a, codes b with
  | some xs, some ys => shape a == shape b && decide (xs = ys) &&
      (nanOK || xs.all fun z => decide (z.1 ≠ .nan ∧ z.2 ≠ .nan))
  | _, _ => false

mutual
/-- Ordinary equality can cross classes at leaves. same_values imposes
class and shape at every level, including every nested cell. -/
def compareValues (strict nanOK : Bool) (a b : Value) : Bool :=
  (!strict || (decide (kind a = kind b) && shape a == shape b)) &&
  match a, b with
  | .cell d xs, .cell e ys => d == e && compareItems strict nanOK xs ys
  | .string s, v | v, .string s => expression v == some (utf16 s)
  | _, _ => sameCodes nanOK a b
termination_by structural a

def compareItems (strict nanOK : Bool) (xs ys : List Value) : Bool :=
  match xs, ys with
  | [], [] => true
  | x::xs', y::ys' => compareValues strict nanOK x y && compareItems strict nanOK xs' ys'
  | _, _ => false
termination_by structural xs
end

def isequal := compareValues false false
def isequaln := compareValues false true
def snapshotEqual := compareValues true true

abbrev Args := List (String × Value)

def serialize (a : Args) : Value :=
  let vs := a.flatMap fun p => [Value.text p.1, p.2]
  .cell (rowShape vs) vs

mutual
/-- The explicit first match takes precedence over the first defaults cell.
The recursion consumes the actual serialized argument tree. -/
def lookupArgs (key : String) (args : Value) : Option Value :=
  match args with
  | .cell _ xs => (lookupPairs key xs).1.or (lookupPairs key xs).2
  | _ => none
termination_by structural args

def lookupPairs (key : String) (xs : List Value) : Option Value × Option Value :=
  match xs with
  | k :: v :: rest =>
    let later := lookupPairs key rest
    (if strcmp k key then some v else later.1,
     if strcmp k "defaults" then lookupArgs key v else later.2)
  | _ => (none,none)
termination_by structural xs
end

def getVar (key : String) (args : Value) := (lookupArgs key args).getD missing

def withDefaults (defaults args : Args) := serialize (("defaults", serialize defaults) :: args)

abbrev Hash := Value → Nat

structure Cache where
  version : Value
  state : Option Nat
  snapshot : Value
  parameters : Option Args
  persistent : Bool

def empty : Cache := ⟨missing, none, missing, none, false⟩

def sameState (hash : Hash) (saved : Cache) (key : Value) : Bool :=
  isequal saved.version (number 3) && saved.state == some (hash key) &&
    snapshotEqual saved.snapshot key

def invalidate (saved : Cache) : Cache :=
  if saved.parameters.isSome then { saved with state := none } else saved

def fields (args : Args) : Args :=
  args.foldr (fun p acc => if acc.any (fun q => q.1 == p.1) then acc else p :: acc) []

def sameParameters (a b : Args) : Bool :=
  a.length == b.length && a.all fun p =>
    (b.lookup p.1).any fun v => decide (kind p.2 = kind v) && isequaln p.2 v

def savedData (hash : Hash) (lib : Bool) (key : Value) (args : Args) : Cache :=
  if lib then ⟨missing, none, missing, some (fields args), true⟩
  else ⟨number 3, some (hash key), key, some (fields args), true⟩

/-- Separate-key save_state can suppress a write only on a persistent,
fully equal structure, including a typed key and top-level parameter classes. -/
def saveNeeded (hash : Hash) (lib separate : Bool) (saved : Cache)
    (key : Value) (args : Args) : Bool :=
  !(separate && !lib && saved.persistent && sameState hash saved key &&
    saved.parameters.any (fun ps => sameParameters ps (fields args)))

def addHandle (h : Nat) : List Nat → List Nat
  | [] => [h]
  | x::xs => if h < x then h::x::xs else if h = x then x::xs else x::addHandle h xs

def handles (parent : String) (hits : List (String × Nat)) :=
  ((hits.filter fun h => h.1 == parent).map Prod.snd).foldr addHandle []

theorem handles_exact (p : String) (hits : List (String × Nat)) :
    handles p hits =
      ((hits.filter fun h => h.1 == p).map Prod.snd).foldr addHandle [] := rfl

theorem insert_exact (h x : Nat) (xs : List Nat) :
    addHandle h [] = [h] ∧ addHandle h (x::xs) =
      (if h < x then h::x::xs else if h = x then x::xs else x::addHandle h xs) :=
  ⟨rfl,rfl⟩

theorem cache_iff (hash : Hash) (saved : Cache) (key : Value) :
    sameState hash saved key = true ↔
      isequal saved.version (number 3) = true ∧ saved.state = some (hash key) ∧
      snapshotEqual saved.snapshot key = true := by simp [sameState, and_assoc]

theorem invalidated_miss (hash : Hash) (saved : Cache) (key : Value)
    (h : saved.parameters.isSome = true) : sameState hash (invalidate saved) key = false := by
  simp [sameState, invalidate, h]

theorem class_collision_miss (hash : Hash) (saved : Cache) (key : Value)
    (h : kind saved.snapshot ≠ kind key) : sameState hash saved key = false := by
  cases he : saved.snapshot <;> cases key <;>
    simp_all [sameState, snapshotEqual, compareValues, kind]

theorem utf16_exact (s : String) :
    utf16 s = s.toList.flatMap (fun c =>
      if c.toNat ≤ 65535 then [c.toNat]
      else [0xD800 + (c.toNat - 0x10000) / 1024, 0xDC00 + (c.toNat - 0x10000) % 1024]) := by
  simp [utf16, Nat.lt_succ_iff]

theorem array_equality (a b : Numeric) (d e : Shape) (xs ys : List Sample) (p q : Bool) :
    let x := Value.num a d xs p
    let y := Value.num b e ys q
    (isequaln x y = true ↔ d = e ∧ xs = ys) ∧
    (isequal x y = true ↔ d = e ∧ xs = ys ∧ ∀ z ∈ xs, z.1 ≠ .nan ∧ z.2 ≠ .nan) ∧
    (snapshotEqual x y = true ↔ a = b ∧ d = e ∧ xs = ys) := by
  simp [isequaln, isequal, snapshotEqual, compareValues, sameCodes, kind, codes, shape,
    List.all_eq_true, and_assoc]

theorem cell_snapshot (d e : Shape) (xs ys : List Value) :
    snapshotEqual (.cell d xs) (.cell e ys) =
      (d == e && compareItems true true xs ys) := by
  simp [snapshotEqual, compareValues, kind, shape]

theorem equality_examples :
    snapshotEqual (.text "𝄞") (.chars [1,2] [55348,56606]) = true ∧
    isequal (.text "A") (scalar .uint8 65) = true ∧
    isequal (.num .single [1,1] [realCode 3] true) (number 3) = true ∧
    isequaln (.num .double [1,1] [(.posInf,.nan)] true)
      (.num .double [1,1] [(.negInf,.nan)] true) = false ∧
    isequal (.num .double [1,1] [(.finite 1,.nan)] true)
      (.num .double [1,1] [(.finite 1,.nan)] true) = false ∧
    isequal (.num .double [0,0] [] false) (.num .double [0,1] [] false) = false ∧
    isequal (.num .double [0,1] [] false) (.num .double [1,0] [] false) = false ∧
    isequal (.chars [0,0] []) (.num .double [0,0] [] false) = true ∧
    snapshotEqual (.chars [0,0] []) (.num .double [0,0] [] false) = false ∧
    isequal (.string "") (.text "") = true ∧
    isequal (.string "4") (.text "4") = true ∧
    isequaln (.num .int64 [1,1] [realCode 5] false)
      (.num .uint64 [1,1] [realCode 5] false) = true ∧
    snapshotEqual (.num .int64 [1,1] [realCode 5] false)
      (.num .uint64 [1,1] [realCode 5] false) = false ∧
    snapshotEqual (.cell [1,1] [.cell [1,1] [number 1]])
      (.cell [1,1] [.cell [1,1] [scalar .logical 1]]) = false ∧
    strcmp (.cell [1,1] [.chars [1,1] [52]]) "4" = true ∧
    strcmp (.string "4") "4" = true ∧
    strcmp (.cell [1,1] [.string "4"]) "4" = false ∧
    handles "P" [("P",7),("Q",1),("P",3),("P",7)] = [3,7] := by decide +kernel

structure BlockState where
  source : String
  params : List (String × String)
  deriving DecidableEq, Repr

def mergeParams (existing updates : List (String × String)) : List (String × String) :=
  let updatedKeys := updates.map Prod.fst
  existing.filter (fun p => !updatedKeys.contains p.1) ++ updates

def normalizeSource (s : String) : String :=
  String.ofList (s.toList.map fun c => (if c == '\n' then ' ' else c).toLower)

inductive ReuseResult where
  | added (state : BlockState)
  | reused (state : BlockState)
  | replaced (state : BlockState)
  | multipleBlocks
  deriving DecidableEq, Repr

/-- Exact reuse_block decision: direct-parent handle deduplication, case-insensitive
newline-normalized source match preserving omitted parameters on reuse, replacement
otherwise, and casper:MultipleBlocksForName when multiple direct children match. -/
def reuseBlock (parent : String) (hits : List (String × Nat))
    (existing : Option BlockState) (refblk : String)
    (updates : List (String × String)) : ReuseResult :=
  match handles parent hits with
  | [] => .added ⟨refblk, updates⟩
  | [_] =>
    match existing with
    | none => .added ⟨refblk, updates⟩
    | some cur =>
      if normalizeSource cur.source == normalizeSource refblk then
        .reused ⟨cur.source, mergeParams cur.params updates⟩
      else
        .replaced ⟨refblk, updates⟩
  | _ :: _ :: _ => .multipleBlocks

theorem mergeParams_preserves_omitted (existing updates : List (String × String))
    (k v : String) (hmem : (k, v) ∈ existing)
    (homit : k ∉ updates.map Prod.fst) :
    (k, v) ∈ mergeParams existing updates := by
  simp only [mergeParams, List.mem_append, List.mem_filter]
  left
  refine ⟨hmem, ?_⟩
  cases hc : (updates.map Prod.fst).contains k
  · rfl
  · exact absurd (List.contains_iff_mem.mp hc) homit

theorem mergeParams_updates_supplied (existing updates : List (String × String))
    (p : String × String) (hmem : p ∈ updates) :
    p ∈ mergeParams existing updates := by
  simp only [mergeParams, List.mem_append]
  exact Or.inr hmem

theorem reuse_preserves_omitted (parent : String) (hits : List (String × Nat))
    (cur : BlockState) (refblk : String) (updates : List (String × String))
    (h : Nat) (hh : handles parent hits = [h])
    (hmatch : (normalizeSource cur.source == normalizeSource refblk) = true)
    (k v : String) (hmem : (k, v) ∈ cur.params) (homit : k ∉ updates.map Prod.fst) :
    ∃ st, reuseBlock parent hits (some cur) refblk updates = .reused st ∧
      (k, v) ∈ st.params := by
  refine ⟨⟨cur.source, mergeParams cur.params updates⟩, ?_,
    mergeParams_preserves_omitted cur.params updates k v hmem homit⟩
  simp [reuseBlock, hh, hmatch]

theorem reuse_mismatch_replaces (parent : String) (hits : List (String × Nat))
    (cur : BlockState) (refblk : String) (updates : List (String × String))
    (h : Nat) (hh : handles parent hits = [h])
    (hdiff : (normalizeSource cur.source == normalizeSource refblk) = false) :
    reuseBlock parent hits (some cur) refblk updates = .replaced ⟨refblk, updates⟩ := by
  simp [reuseBlock, hh, hdiff]

theorem reuse_multiple_blocks (parent : String) (hits : List (String × Nat))
    (existing : Option BlockState) (refblk : String) (updates : List (String × String))
    (h₁ h₂ : Nat) (rest : List Nat) (hh : handles parent hits = h₁ :: h₂ :: rest) :
    reuseBlock parent hits existing refblk updates = .multipleBlocks := by
  simp [reuseBlock, hh]

theorem reuse_examples :
    reuseBlock "xeng" [("xeng", 10), ("xeng/sub", 20)]
      (some ⟨"CASPER_LIBRARY_CORRELATOR/xeng_descramble",
             [("UserData", "saved"), ("num_ants", "6")]⟩)
      "casper_library_correlator/xeng_descramble"
      [("num_ants", "8")] =
      .reused ⟨"CASPER_LIBRARY_CORRELATOR/xeng_descramble",
               [("UserData", "saved"), ("num_ants", "8")]⟩ ∧
    reuseBlock "xeng" [("xeng", 10)]
      (some ⟨"casper_library_correlator/xeng_descramble_4ant",
             [("UserData", "saved")]⟩)
      "casper_library_correlator/xeng_descramble"
      [("num_ants", "8")] =
      .replaced ⟨"casper_library_correlator/xeng_descramble", [("num_ants", "8")]⟩ ∧
    reuseBlock "xeng" [("xeng", 10), ("xeng", 11)] none
      "casper_library_correlator/xeng_descramble" [] = .multipleBlocks := by
  decide

theorem recursive_defaults :
    getVar "n" (serialize [("defaults", serialize [("defaults",
      serialize [("n", number 8),("n",number 9)])])]) = number 8 ∧
    getVar "n" (withDefaults [("n",number 8)] [("n",number 7),("n",number 2)]) = number 7 :=
  by constructor <;> rfl

end Mask

namespace Parent
open Mask

def defaults : Args :=
  [("n_ants",number 8), ("n_bits",number 4), ("use_ded_mult",number 1),
   ("use_bram_delay",number 1), ("demux_factor",.text "1"), ("add_latency",number 1),
   ("mult_latency",number 1), ("bram_latency",number 2), ("acc_len",number 128)]

/-- SID 410 dialog order differs from both the fallback and drawing key. -/
def callback (n b l d a m r u w : Value) : Args :=
  [("n_ants",n), ("n_bits",b), ("acc_len",l), ("demux_factor",d),
   ("add_latency",a), ("mult_latency",m), ("bram_latency",r),
   ("use_ded_mult",u), ("use_bram_delay",w)]

def libraryArgs := callback (number 0) (number 4) (number 128) (.text "4")
  (number 1) (number 1) (number 2) (number 1) (number 1)

/-- Numeric validation precedes conversion. A complex storage flag fails
isreal even for data that compare equal to a real array. -/
def integer (allowLogical : Bool) : Value → Option Int
  | .num k [1,1] [(.finite q,.finite im)] false =>
    if (allowLogical || decide (k ≠ .logical)) && q.den == 1 && im == 0
    then some q.num else none
  | _ => none

def multiplier (count : Nat) : Value → Option Value
  | .num _ [m,n] xs false =>
    if (m == 1 || n == 1) && m*n == xs.length &&
       (xs.length == 1 || xs.length == count) &&
       xs.all (fun z => decide (z ∈ [realCode 0,realCode 1,realCode 2]))
    then some (.num .double [m,n] xs false) else none
  | _ => none

/-- str2double (NaN means none) and slResolve in the caller's workspace. -/
structure Resolver where
  parse : Units → Option Value
  resolve : Units → Option Value

def demuxValue (r : Resolver) (v : Value) : Value :=
  match expression v with
  | none => v
  | some s => match r.parse s with
    | some x => x
    | none => (r.resolve s).getD missing

inductive Error where
  | badAttribute (name : String) | expressionFailure (name : String)
  | antennas | cmac | accumulation | width | bram | mult | demux | schedule (fault : Fault)
  | childFailure (block : String)
  deriving DecidableEq

def requireInt (name : String) (logical : Bool) (v : Value) : Except Error Int :=
  match integer logical v with
  | none => .error (.badAttribute name)
  | some i => .ok i

def tapInteger (r : Resolver) (key : String) (args : Value) : Except Error Int :=
  let v := getVar key args
  match expression v with
  | none => requireInt key true v
  | some s => match r.resolve s with
    | none => .error (.expressionFailure key)
    | some x => requireInt key true x

structure Drawing where
  requested : Int
  config : Config
  addDelay : Int
  multDelay : Int
  ramDelay : Int
  dedicated : Value
  multipliers : Value
  bram : Int

def validated (r : Resolver) (args : Args) : Except Error (Option Drawing) := do
  let a := withDefaults defaults args
  let requested ← requireInt "n_ants" false (getVar "n_ants" a)
  if requested = 0 then return none
  let n := max 4 requested.toNat
  if n = 5 then throw .antennas
  let l ← requireInt "acc_len" false (getVar "acc_len" a)
  let u := getVar "use_ded_mult" a
  let mt := getVar "mult_type" (withDefaults [("mult_type",u)] args)
  let w ← tapInteger r "use_bram_delay" a
  let b ← tapInteger r "n_bits" a
  let add ← tapInteger r "add_latency" a
  let mul ← tapInteger r "mult_latency" a
  let br ← tapInteger r "bram_latency" a
  let d := demuxValue r (getVar "demux_factor" a)
  if add < 0 ∨ mul < 0 ∨ add + mul < 1 then throw .cmac
  let t := n/2 + 1
  if l ≤ t then throw .accumulation
  if b < 1 then throw .width
  if w ≠ 0 ∧ (br < 1 ∨ l ≤ br + 1) then throw .bram
  let some m := multiplier t mt | throw .mult
  let some factor := integer false d | throw .demux
  if factor ∉ [1,2,4,8] then throw .demux
  return some ⟨requested, ⟨n,b.toNat,l.toNat,factor.toNat⟩, add,mul,br,u,m,w⟩

def keyArgs (p : Drawing) (args : Args) : Args :=
  let c := p.config
  [("block_version",number 4), ("n_ants",number c.antennas), ("n_bits",number c.inputBits),
   ("acc_len",number c.accumulation), ("demux_factor",number c.demux),
   ("add_latency",number p.addDelay), ("mult_latency",number p.multDelay),
   ("bram_latency",number p.ramDelay), ("use_ded_mult",p.dedicated),
   ("mult_type",p.multipliers), ("use_bram_delay",number p.bram)] ++
    args.filter fun pair => pair.1 != "mult_type" && !(defaults.map Prod.fst).contains pair.1

def backfill (state args : Args) : Args :=
  state.take 1 ++ (state.drop 1).map fun pair =>
    (pair.1, getVar pair.1 (withDefaults state args))

def zeroArgs (args : Args) : Args :=
  ("block_version",number 4) :: ("defaults",serialize defaults) :: args

inductive Event where
  | setFour | same | munge | unlink | invalidate | deleteLines
  | general (c : Config) | specialized | clean | annotate | clear | save | writeData
  deriving DecidableEq

structure Environment where
  resolver : Resolver
  nDialog : Value
  hash : Hash
  library : Bool
  saved : Cache

structure Outcome where
  failure : Option Error
  events : List Event
  cache : Cache

def reject (e : Environment) (err : Error) : Outcome := ⟨some err, [], e.saved⟩

def save (e : Environment) (old : Cache) (separate : Bool) (key : Value)
    (params : Args) (events : List Event) : Outcome :=
  if saveNeeded e.hash e.library separate old key params then
    ⟨none, events ++ [.save,.writeData], savedData e.hash e.library key params⟩
  else ⟨none, events ++ [.save], old⟩

def clearGraph (e : Environment) (args : Args) : Outcome :=
  let key := serialize (zeroArgs args)
  if sameState e.hash e.saved key then ⟨none,[.same],e.saved⟩
  else save e (invalidate e.saved) false key (zeroArgs args)
    [.same,.munge,.invalidate,.deleteLines,.clean,.clear]

def selectChild (c : Config) : Event :=
  if c.antennas = 4 then .specialized else .general c

/-- Project the successful parent callback onto the SID 411 boundary, with an
optional child error after delete_lines invalidates the parent state cache. -/
def drawWithChild (e : Environment) (p : Drawing) (args : Args)
    (childErr : Option String) : Outcome :=
  let state := keyArgs p args
  let key := serialize state
  let params := backfill state args
  let events : List Event :=
    if p.requested < 4 && !strcmp e.nDialog "4" then [.setFour,.same] else [.same]
  if sameState e.hash e.saved key then save e e.saved true key params events
  else
    let invalidated := invalidate e.saved
    match childErr with
    | some blk =>
      ⟨some (.childFailure blk), events ++ [.munge,.unlink,.invalidate,.deleteLines], invalidated⟩
    | none =>
      save e invalidated true key params
        (events ++ [.munge,.unlink,.invalidate,.deleteLines,selectChild p.config,.clean,.annotate])

def draw (e : Environment) (p : Drawing) (args : Args) : Outcome :=
  drawWithChild e p args none

def runScheduleWithChild (e : Environment) (p : Drawing) (args : Args)
    (childErr : Option String) : Outcome :=
  match preflight p.config with
  | some fault => reject e (.schedule fault)
  | none => drawWithChild e p args childErr

def runSchedule (e : Environment) (p : Drawing) (args : Args) : Outcome :=
  runScheduleWithChild e p args none

def initParentWithChild (e : Environment) (args : Args)
    (childErr : Option String) : Outcome :=
  match validated e.resolver args with
  | .error err => reject e err
  | .ok none => clearGraph e args
  | .ok (some p) => runScheduleWithChild e p args childErr

def initParent (e : Environment) (args : Args) : Outcome :=
  initParentWithChild e args none

theorem initParent_eq_no_child_error (e : Environment) (args : Args) :
    initParent e args = initParentWithChild e args none := rfl

theorem typed_rejection (e : Environment) (args : Args) (err : Error)
    (h : validated e.resolver args = .error err) :
    initParent e args = ⟨some err, [], e.saved⟩ := by rw [initParent, initParentWithChild, h]; rfl

theorem schedule_rejection (e : Environment) (args : Args) (p : Drawing) (f : Fault)
    (h : validated e.resolver args = .ok (some p)) (bad : preflight p.config = some f) :
    initParent e args = ⟨some (.schedule f), [], e.saved⟩ := by
  simp [initParent, initParentWithChild, h, runScheduleWithChild, bad, reject]

theorem child_error_short_circuits (e : Environment) (args : Args) (p : Drawing)
    (blk : String) (h : validated e.resolver args = .ok (some p))
    (ok : preflight p.config = none)
    (hmiss : sameState e.hash e.saved (serialize (keyArgs p args)) = false) :
    let out := initParentWithChild e args (some blk)
    out.failure = some (.childFailure blk) ∧
    out.cache = invalidate e.saved ∧
    .clean ∉ out.events ∧ .annotate ∉ out.events ∧ .save ∉ out.events ∧ .writeData ∉ out.events ∧
    (e.saved.parameters.isSome = true → ∀ k, sameState e.hash out.cache k = false) := by
  have hout : initParentWithChild e args (some blk) =
      ⟨some (.childFailure blk),
       (if p.requested < 4 && !strcmp e.nDialog "4" then [.setFour,.same] else [.same]) ++
         [.munge,.unlink,.invalidate,.deleteLines],
       invalidate e.saved⟩ := by
    simp [initParentWithChild, h, runScheduleWithChild, ok, drawWithChild, hmiss]
  rw [hout]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, fun hp k => invalidated_miss e.hash e.saved k hp⟩
  all_goals split <;> simp

theorem child_error_not_triggered_on_hit (e : Environment) (args : Args) (p : Drawing)
    (childErr : Option String) (h : validated e.resolver args = .ok (some p))
    (ok : preflight p.config = none)
    (hhit : sameState e.hash e.saved (serialize (keyArgs p args)) = true) :
    initParentWithChild e args childErr = initParent e args := by
  simp [initParent, initParentWithChild, h, runScheduleWithChild, ok, drawWithChild, hhit]

theorem admission_iff (e : Environment) (args : Args) (p : Drawing)
    (h : validated e.resolver args = .ok (some p)) (ha : 0 < p.config.antennas) :
    (initParent e args).failure = none ↔ Safe p.config := by
  rw [← preflight_iff p.config ha]
  cases hp : preflight p.config
  · simp only [initParent, initParentWithChild, h, runScheduleWithChild, hp, drawWithChild, save]
    split <;> split <;> simp
  · simp [initParent, initParentWithChild, h, runScheduleWithChild, hp, reject]

def literalResolver : Resolver :=
  ⟨fun s => ([1,2,4,8] : List Nat).find? (fun n => s == utf16 (toString n)) |>.map
    (fun n => number n), fun _ => none⟩

def sampleArgs (n l d : Int) : Args :=
  [("n_ants",number n),("acc_len",number l),("demux_factor",number d)]

theorem typed_examples :
    integer false (scalar .logical 1) = none ∧ integer true (scalar .logical 1) = some 1 ∧
    integer true (.num .single [1,1] [realCode ⟨3,2,by decide,by decide⟩] false) = none ∧
    integer true (.num .double [1,1] [realCode 3] true) = none ∧
    integer true (.num .single [2,1] [realCode 3] false) = none ∧
    integer true (.num .double [1,1] [(.posInf,.finite 0)] false) = none ∧
    integer true (.num .double [1,1] [(.finite 0,.nan)] true) = none := by decide

theorem zero_default (r : Resolver) : validated r libraryArgs = .ok none := rfl

theorem callback_rejects (e : Environment) :
    initParent e (sampleArgs 4 1 8) = ⟨some .accumulation, [], e.saved⟩ ∧
    initParent e (sampleArgs 6 6 2) = ⟨some (.schedule .outputSpace), [], e.saved⟩ ∧
    initParent e (sampleArgs 7 128 8) = ⟨some (.schedule .count), [], e.saved⟩ ∧
    initParent e (sampleArgs 6 14 2) = ⟨some (.schedule (.lifetime 20)), [], e.saved⟩ :=
  ⟨rfl,rfl,rfl,rfl⟩

end Parent
end CasperLean.Blocks.XengDescramble
