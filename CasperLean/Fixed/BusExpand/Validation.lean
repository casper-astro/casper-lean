import CasperLean.Fixed.BusExpand.Mask

namespace Casper.Fixed.BusExpand

theorem divisions_sound (acc : Nat) (ws bs ks : List Scalar) (ls : List Lane)
    (ha : acc ≤ maxBits) (h : divisions acc ws bs ks = some ls) :
    (∀ l ∈ ls, l.Valid) ∧ acc + total ls ≤ maxBits ∧ ls.length = ws.length := by
  induction ws generalizing acc bs ks ls with
  | nil =>
    cases bs <;> cases ks <;> simp [divisions] at h
    subst ls
    simp [total, ha]
  | cons w ws ih =>
    cases bs <;> cases ks <;> simp [divisions] at h
    obtain ⟨l, hd, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · contradiction
    obtain ⟨tail, ht, he⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj he
    obtain ⟨hv, hb, hn⟩ := ih _ _ _ tail (by omega) ht
    simp [decode_valid hd, hn, ← Nat.add_assoc, hb]
    exact hv

theorem equal_sound (ns ws bs ks : List Scalar) (ls : List Lane)
    (h : equal ns ws bs ks = some ls) :
    Legal ls ∧ ∃ n l, ns = [.int (n : Nat)] ∧ 0 < n ∧ ls = List.replicate n l := by
  unfold equal at h
  split at h <;> try contradiction
  rename_i n
  split at h <;> try contradiction
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,_,l,hd,h⟩ := h
  split at h <;> try contradiction
  obtain rfl := Option.some.inj h
  refine ⟨⟨?_,?_⟩, n.toNat, l, by simp [Int.toNat_of_nonneg (by omega : 0 ≤ n)], by omega, rfl⟩
  · intro x hx
    have := (List.mem_replicate.mp hx).2
    subst x
    exact decode_valid hd
  · rw [total_repeat]
    exact Nat.mul_le_of_le_div _ _ _ (by omega)

theorem arbitrary_sound (ws bs ks : List Scalar) (ls : List Lane)
    (h : arbitrary ws bs ks = some ls) : Legal ls ∧ ls.length = ws.length := by
  simp only [arbitrary, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,hd⟩ := h
  obtain ⟨hv, hb, hn⟩ := divisions_sound _ _ _ _ _ (Nat.zero_le _) hd
  exact ⟨⟨hv, by simpa using hb⟩, hn⟩

def numeric : Option Value → Option (List Scalar)
  | some (.array .logical _ _) => none
  | some (.array _ .emptyMatrix xs) => if xs.isEmpty then some [] else none
  | some (.array _ _ xs) => some xs
  | _ => none

/-- Largest consecutive nonnegative integer of the count class. The
initializer adds one before subtracting p. Port counters are doubles. -/
def countLimit : Class → Nat
  | .double => 2^53
  | .single => 2^24
  | .uint b => 2^b - 1
  | .sint b => 2^(b-1) - 1
  | .logical => 0

theorem count_limits (b : Nat) :
    countLimit .double = 2^53 ∧ countLimit .single = 2^24 ∧
    countLimit (.uint b) = 2^b - 1 ∧ countLimit (.sint b) = 2^(b-1) - 1 :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- Domain guard, not an extra assertion in MATLAB. -/
def typedCount (v : Option Value) : Option (List Scalar) :=
  match v with
  | some (.array c _ [.int n]) =>
    if n.toNat < countLimit c ∧ n.toNat < maxBits then numeric v else none
  | _ => none

theorem count_domain (c : Class) (d : Shape) (n : Nat) (hd : d ≠ .emptyMatrix)
    (hc : c ≠ .logical) :
    typedCount (some (.array c d [.int n])) =
      if n < countLimit c ∧ n < 2^53 then some [.int n] else none := by
  cases c <;> cases d <;> first | contradiction | rfl

/-- For integer counts the addition saturates at intmax before subtraction.
Only p in 1..n is used, so the difference is nonnegative. -/
def integerBlock (c : Class) (n p : Nat) := min (n+1) (countLimit c) - p

theorem count_exact (c : Class) (d : Shape) (n p : Nat)
    (h : typedCount (some (.array c d [.int n])) = some [.int n]) :
    n + 1 ≤ countLimit c ∧ n + 1 ≤ 2^53 ∧
    (c.integer = true → integerBlock c n p = n + 1 - p) := by
  have ok : n < countLimit c ∧ n < 2^53 := by
    apply Classical.byContradiction
    intro hn
    simp [typedCount, maxBits, hn] at h
  exact ⟨ok.1, ok.2, fun _ => by rw [integerBlock, Nat.min_eq_left ok.1]⟩

theorem uint8_boundary (p : Nat) :
    typedCount (some (.array (.uint 8) .row [.int 254])) = some [.int 254] ∧
    typedCount (some (.array (.uint 8) .row [.int 255])) = none ∧
    integerBlock (.uint 8) 255 p = 255 - p ∧
    integerBlock (.uint 8) 255 1 = 254 ∧ integerBlock (.uint 8) 255 255 = 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- In ones(1,n) * integerScalar the double operand must itself be
scalar. A nonsingleton metadata vector never takes this mtimes branch. -/
def broadcastOK (n : Nat) : Option Value → Bool
  | some (.array c _ xs) => !(c.integer && xs.length == 1) || n == 1
  | _ => false

theorem broadcast_classes (n b : Nat) (d : Shape) (xs : List Scalar) :
    broadcastOK n (some (.array (.uint b) d xs)) = decide (xs.length ≠ 1 ∨ n = 1) ∧
    broadcastOK n (some (.array (.sint b) d xs)) = decide (xs.length ≠ 1 ∨ n = 1) ∧
    broadcastOK n (some (.array .single d xs)) = true ∧
    broadcastOK n (some (.array .double d xs)) = true := by
  by_cases h : xs.length = 1 <;> by_cases hn : n = 1 <;> simp [broadcastOK, Class.integer, h, hn]

def arbitraryOK (args : Args) (n : Nat) : Bool :=
  decide (n < maxBits) && broadcastOK n (getVar args "outputBinaryPt") &&
    broadcastOK n (getVar args "outputArithmeticType")

theorem arbitrary_domain (args : Args) (n : Nat) :
    arbitraryOK args n = true ↔ n < 2^53 ∧
      broadcastOK n (getVar args "outputBinaryPt") = true ∧
      broadcastOK n (getVar args "outputArithmeticType") = true := by
  simp only [arbitraryOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  rfl

def normalize (args : Args) : Option (List Lane) := do
  let ws ← numeric (getVar args "outputWidth")
  let bs ← numeric (getVar args "outputBinaryPt")
  let ks ← numeric (getVar args "outputArithmeticType")
  if getVar args "mode" = some (.text "divisions of arbitrary size") then
    if arbitraryOK args ws.length then arbitrary ws bs ks else none
  else if getVar args "mode" = some (.text "divisions of equal size") then
    equal (← typedCount (getVar args "outputNum")) ws bs ks
  else none

theorem logical_width_rejected (a : Args) (d : Shape) (xs : List Scalar)
    (h : getVar a "outputWidth" = some (.array .logical d xs)) :
    normalize a = none := by
  simp [normalize, h, numeric]

theorem integer_broadcast_rejected (a : Args) (ws : List Scalar) (c : Class)
    (d : Shape) (x : Scalar) (hc : c.integer = true) (hn : ws.length ≠ 1)
    (hm : getVar a "mode" = some (.text "divisions of arbitrary size"))
    (hw : numeric (getVar a "outputWidth") = some ws)
    (hs : getVar a "outputBinaryPt" = some (.array c d [x]) ∨
          getVar a "outputArithmeticType" = some (.array c d [x])) :
    normalize a = none := by
  have bad : arbitraryOK a ws.length = false := by
    rcases hs with h|h <;> simp [arbitraryOK, broadcastOK, h, hc, hn]
  simp [normalize, hm, hw, bad]

theorem count_excluded (a : Args)
    (hm : getVar a "mode" = some (.text "divisions of equal size"))
    (hn : typedCount (getVar a "outputNum") = none) : normalize a = none := by
  simp [normalize, hm, hn]

theorem normalize_sound (args : Args) (ls : List Lane) (h : normalize args = some ls) :
    Legal ls := by
  simp only [normalize, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h
  · split at h <;> try contradiction
    exact (arbitrary_sound _ _ _ _ h).1
  split at h <;> try contradiction
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  exact (equal_sound _ _ _ _ _ h).1

structure Switches where
  log : Bool
  alsoModel : Bool
  stem : String
  showFormat : Bool
  deriving DecidableEq

def Switches.model (s : Switches) : Bool := !s.log || (s.log && s.alsoModel)
structure Config where
  lanes : List Lane
  switches : Switches
  deriving DecidableEq

def onOff (b : Bool) := Value.text (if b then "on" else "off")
def options (s : Switches) : Args :=
  [("outputToWorkspace", onOff s.log), ("outputToModelAsWell", onOff s.alsoModel),
   ("variablePrefix", .text s.stem), ("show_format", onOff s.showFormat)]

def resolve (isvarname : String → Bool) (args : Args) : Option Config := do
  let ls ← normalize args
  let some (.text stem) := getVar args "variablePrefix" | none
  let log := decide (getVar args "outputToWorkspace" = some (.text "on"))
  if log && !isvarname stem then none else
    some ⟨ls, log, decide (getVar args "outputToModelAsWell" = some (.text "on")), stem,
      decide (getVar args "show_format" = some (.text "on"))⟩

theorem resolve_sound (v : String → Bool) (a : Args) (c : Config) (h : resolve v a = some c) :
    Legal c.lanes ∧ (c.switches.log = true → v c.switches.stem = true) := by
  unfold resolve at h
  obtain ⟨ls,hn,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  obtain rfl := Option.some.inj h
  exact ⟨normalize_sound _ _ hn, by simp_all⟩

def vectors (ls : List Lane) (s : Switches) : Args :=
  [("mode", .text "divisions of arbitrary size"),
   ("outputWidth", .array (.uint 64) .column (ls.map fun l => .int l.width)),
   ("outputBinaryPt", .array .double .row (ls.map fun l => .int l.bp)),
   ("outputArithmeticType", .array .double .column (ls.map fun l => .int l.kind.code))] ++ options s

theorem all_vectors (ls : List Lane) (s : Switches) (v : String → Bool) (h : Legal ls)
    (hc : ls.length < maxBits)
    (hp : s.log = true → v s.stem = true) :
    resolve v (vectors ls s) = some ⟨ls,s⟩ := by
  have hn : normalize (vectors ls s) = some ls := by
    change (if arbitraryOK (vectors ls s) (ls.map fun l => Scalar.int l.width).length then
      arbitrary (ls.map fun l => .int l.width) (ls.map fun l => .int l.bp)
        (ls.map fun l => .int l.kind.code) else none) = _
    have ok : arbitraryOK (vectors ls s) ls.length = true := by
      change (decide (ls.length < maxBits) && true && true) = true
      simp [hc]
    rw [List.length_map, ite_eq_left ok]
    rw [arbitrary_all _ h.1, ite_eq_left h.2]
  rcases s with ⟨l,m,p,f⟩
  cases l <;> cases m <;> cases f <;> simp only [resolve, hn, bind, Option.bind_some]
  all_goals first | rfl | (have hv : v p = true := hp rfl; simp [hv, vectors, options, getVar, findKey, onOff])

theorem library_default (v : String → Bool) :
    resolve v libraryArgs = some ⟨[⟨16,0,.unsigned⟩,⟨16,0,.unsigned⟩], false,true,"out",false⟩ := rfl

theorem initializer_default (v : String → Bool) :
    resolve v [] = some ⟨[⟨8,7,.signed⟩,⟨8,7,.signed⟩], false,false,"out",false⟩ := rfl

end Casper.Fixed.BusExpand
