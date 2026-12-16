import CasperLean.Blocks.DelayTreeResolvedRegularPlan

import CasperLean.Blocks.DelayTreeResolvedFamily

/-! The fixed mask callback and its bridge to the ordinary constructor.
The lower-level rational resolver remains useful for arbitrary plan tests.
The callback takes evaluated mask arguments and selects the plan itself. -/
namespace Casper.Blocks.DelayTree.Resolved
open Casper.HW

/-- Public outport inventory of every ordinary drawing: exactly one outport per
row `r < fanout`, with resolved port number `r+1`; padding leaves are not
public outputs. -/
theorem regular_outport_iff (s : Shape) (rt : Bool) (hs : s.Valid) (n : Node) (port : ℕ) :
    (n, .outport port) ∈ (regularDrawing s rt).blocks ↔
      ∃ r, r < s.fanout ∧ n = embedVertex (.output r) ∧ port = r + 1 := by
  constructor
  · intro h
    obtain ⟨⟨v, p⟩, hv, he⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨hn, hp⟩ := he
    subst hp
    obtain ⟨r, -, hr, hv', hport⟩ := (Casper.Blocks.DelayTree.outport_membership s rt v port).mp hv
    subst hv'
    exact ⟨r, hr, hn.symm, hport⟩
  · rintro ⟨r, hr, rfl, rfl⟩
    exact List.mem_map.mpr ⟨(.output r, .outport (r + 1)),
      (Casper.Blocks.DelayTree.outport_membership s rt _ _).mpr
        ⟨r, lt_of_lt_of_le hr hs.2.2.2, hr, rfl, rfl⟩, rfl⟩

/-- End-to-end ordinary contract: every successful exact-name resolution is
accepted by the actual initializer, whose graph has exactly `fanout` public
outports numbered `1..fanout`, each at structural latency `columns+1`, and whose
actual recursive execution equals the independent contract for every input
history and horizon. -/
theorem regular_end_to_end (p : Params) (s : Shape)
    (h : Casper.Blocks.DelayTree.resolve p = .ok s) :
    initializeResolved false p empty (regularPlan s) = .constructed (regularDrawing s true) ∧
      WellFormed (regularDrawing s true) ∧
      (∀ n port, (n, .outport port) ∈ (regularDrawing s true).blocks ↔
        ∃ r, r < s.fanout ∧ n = embedVertex (.output r) ∧ port = r + 1) ∧
      (∀ r < s.fanout, origin (regularDrawing s true) (embedVertex (.output r)) = some s.latency) ∧
      ∀ x T, execute (regularDrawing s true) x T = contract (regularDrawing s true) x T := by
  obtain ⟨hw, ho, he⟩ := regular_resolved_contract p s h true
  exact ⟨regular_initialize p s h, hw,
    fun n port => regular_outport_iff s true (Casper.Blocks.DelayTree.resolve_valid h) n port,
    ho, he⟩

end Casper.Blocks.DelayTree.Resolved

namespace Casper.Blocks.DelayTree.Fixed
open Casper.HW Resolved

/-! Canonical evaluated arrays. Numeric classes have distinct identifiers.
Character and logical entries carry their code units and 0/1 values.
The cell payload is a spine of cons entries ending in nil, in linear order.
A single NaN constructor gives the leaf comparison of isequaln. -/
inductive Kind where
  | numeric (name : String)
  | char
  | logical
  deriving DecidableEq

inductive Number where
  | real (q : ℚ)
  | nan
  | infinity (negative : Bool)
  | complex (re im : ℚ)
  deriving DecidableEq

inductive Value where
  | array (kind : Kind) (dims : List ℕ) (data : List Number)
  | cell (dims : List ℕ) (entries : Value)
  | cons (head tail : Value)
  | nil
  deriving DecidableEq

def scalar (q : ℚ) (k : Kind := .numeric "double") : Value :=
  .array k [1,1] [.real q]

def chars (s : String) : Value :=
  .array .char [1,s.length] (s.toList.map fun c => .real c.toNat)

def row (xs : List Value) : Value := .cell [1,xs.length] (xs.foldr .cons .nil)

abbrev Args := List (String × Value)

def defaults : Args :=
  [("fanout",scalar 4), ("bfac",scalar 2), ("block_version",scalar 2)]

def maskArgs (f b : Value) : Args := [("fanout",f), ("bfac",b)]

def key (args : Args) : Value :=
  row (args.flatMap fun p => [chars p.1,p.2])

def arguments (args : Args) : Args := ("defaults",key defaults) :: args

/-- Preserve every character code, including case and control characters.
A singleton is still a two-dimensional row. -/
theorem encoding_rows (s : String) (xs : List Value) :
    chars s = .array .char [1,s.length] (s.toList.map fun c => .real c.toNat) ∧
    row xs = .cell [1,xs.length] (xs.foldr .cons .nil) := ⟨rfl,rfl⟩

theorem encoding_keys (a : Args) :
    key a = row (a.flatMap fun p =>
      [Value.array .char [1,p.1.length] (p.1.toList.map fun c => .real c.toNat),p.2]) := rfl

theorem encoding_examples :
    chars "A" = .array .char [1,1] [.real 65] ∧
    chars "\x03" = .array .char [1,1] [.real 3] ∧
    chars "defaults" = .array .char [1,8]
      [.real 100,.real 101,.real 102,.real 97,.real 117,.real 108,.real 116,.real 115] ∧
    row [scalar 2] = .cell [1,1] (.cons (scalar 2) .nil) := by decide +kernel

theorem callback_key (f b : Value) :
    arguments (maskArgs f b) =
      [("defaults",row [chars "fanout",scalar 4,chars "bfac",scalar 2,
         chars "block_version",scalar 2]),("fanout",f),("bfac",b)] ∧
    key (arguments (maskArgs f b)) =
      row [chars "defaults",row [chars "fanout",scalar 4,chars "bfac",scalar 2,
        chars "block_version",scalar 2],chars "fanout",f,chars "bfac",b] := ⟨rfl,rfl⟩

/-- Equality at numeric leaves does not distinguish zero imaginary parts.
Keep the original storage representation for validation, hashing and saving. -/
def comparisonNumber : Number → Number
  | .complex r i => if i = 0 then .real r else .complex r i
  | n => n

/-- The snapshot compares classes throughout the tree. Parameter isequaln
inside cells ignores element classes. Both preserve shape and order. -/
def comparisonTree (keepClass : Bool) : Value → Value
  | .array k d xs => .array (if keepClass then k else .numeric "double") d
      (xs.map comparisonNumber)
  | .cell d xs => .cell d (comparisonTree keepClass xs)
  | .cons x xs => .cons (comparisonTree keepClass x) (comparisonTree keepClass xs)
  | .nil => .nil

def typed := comparisonTree true
def loose := comparisonTree false

def topClass : Value → Option Kind
  | .array k .. => some k
  | _ => none

def parameterEq (x y : Value) : Bool :=
  decide (topClass x = topClass y ∧ loose x = loose y)

/-- The version comparison is against the finite scalar double 3. -/
def versionOK (v : Option Value) : Bool :=
  match v with
  | some (.array _ [1,1] [.real q]) => decide (q = 3)
  | some (.array _ [1,1] [.complex r i]) => decide (r = 3 ∧ i = 0)
  | _ => false

structure Cache where
  version : Option Value := none
  state : Option ℤ := none
  snapshot : Option Value := none
  parameters : Option Args := none
  persistent : Bool := false

abbrev Hash := Value → ℤ

/-- Empty-mask checks precede this try/catch. Missing or unusable fields
give a miss. The canonical typed tree compares every class and dimension. -/
def sameState (hash : Hash) (c : Cache) (args : Args) : Bool :=
  versionOK c.version && decide (c.state = some (hash (key args))) &&
    decide (c.snapshot.map typed = some (typed (key args)))

def sameStateExact (hash : Hash) (c : Cache) (args : Args) : Bool :=
  sameState hash c args && match c.parameters with
  | none => false
  | some ps => decide (ps.length = args.length) &&
      args.all fun (name,v) => ((ps.lookup name).map (parameterEq v)).getD false

/-- Last assignment to each struct field wins. The key keeps every pair. -/
def fields : Args → Args
  | [] => []
  | (k,v) :: xs =>
    let rest := fields xs
    if (rest.lookup k).isSome then rest else (k,v) :: rest

/-- The leading argument here is always the character name defaults.
This caller never supplies a separate key. -/
def saveState (hash : Hash) (lib : Bool) (args : Args) : Cache :=
  let base : Cache := { parameters := some (fields args), persistent := true }
  if lib then base else
    { base with version := some (scalar 3), state := some (hash (key args)),
                snapshot := some (key args) }

theorem version_iff (v : Option Value) :
    versionOK v = true ↔ (∃ k, v = some (.array k [1,1] [.real 3])) ∨
      (∃ k, v = some (.array k [1,1] [.complex 3 0])) := by
  unfold versionOK
  split
  · simp
  · simp
  · rename_i hr hc
    simp only [Bool.false_eq_true, false_iff, not_or, not_exists]
    exact ⟨fun k he => hr k 3 he,fun k he => hc k 3 0 he⟩

theorem typed_hit_iff (hash : Hash) (c : Cache) (args : Args) :
    sameState hash c args = true ↔
      ((∃ k, c.version = some (.array k [1,1] [.real 3])) ∨
       (∃ k, c.version = some (.array k [1,1] [.complex 3 0]))) ∧
      c.state = some (hash (key args)) ∧ c.snapshot.map typed = some (typed (key args)) := by
  simp only [sameState, Bool.and_eq_true, version_iff, decide_eq_true_eq, and_assoc]

theorem collision_miss (hash : Hash) (c : Cache) (args : Args)
    (h : c.snapshot.map typed ≠ some (typed (key args))) : sameState hash c args = false := by
  simp [sameState,h]

theorem save_contract (hash : Hash) (args : Args) :
    saveState hash false args =
      ⟨some (.array (.numeric "double") [1,1] [.real 3]),some (hash (key args)),
        some (key args),some (fields args),true⟩ ∧
    saveState hash true args = ⟨none,none,none,some (fields args),true⟩ ∧
    sameState hash (saveState hash false args) args = true ∧
    sameState hash (saveState hash true args) args = false := by
  refine ⟨rfl,rfl,?_,rfl⟩
  exact (typed_hit_iff ..).mpr ⟨Or.inl ⟨.numeric "double",rfl⟩,rfl,rfl⟩

theorem exact_fields_iff (hash : Hash) (c : Cache) (args ps : Args)
    (hp : c.parameters = some ps) :
    sameStateExact hash c args = true ↔ sameState hash c args = true ∧
      ps.length = args.length ∧ ∀ p ∈ args, ∃ w, ps.lookup p.1 = some w ∧
        topClass p.2 = topClass w ∧ loose p.2 = loose w := by
  simp only [sameStateExact,hp,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  rintro ⟨n,v⟩
  cases ps.lookup n <;> simp [parameterEq]

theorem version_cases :
    versionOK (some (scalar 3 .char)) = true ∧ versionOK (some (chars "3")) = false ∧
    versionOK (some (scalar 3 (.numeric "uint8"))) = true ∧
    versionOK (some (.array .char [1,2] [.real 3,.real 3])) = false ∧
    versionOK (some (.array (.numeric "double") [1,1] [.nan])) = false ∧
    versionOK (some (scalar 2)) = false ∧ versionOK none = false := by decide

theorem complex_version (hash : Hash) (a : Args) :
    let saved := saveState hash false a
    sameState hash {saved with version := some (.array (.numeric "double") [1,1]
      [.complex 3 0])} a = true ∧
    sameState hash {saved with version := some (.array (.numeric "double") [1,1]
      [.complex 3 1])} a = false := by
  simp [sameState,saveState,versionOK]

theorem nested_classes (hash : Hash) (f b : Value) (k : Kind) (hk : k ≠ .numeric "double") :
    let a := arguments (maskArgs f b)
    let changed := row [chars "fanout",scalar 4 k,chars "bfac",scalar 2,
      chars "block_version",scalar 2]
    let alt := ("defaults",changed) :: maskArgs f b
    let saved := saveState hash false a
    parameterEq changed (key defaults) = true ∧
    sameState hash {saved with snapshot := some (key alt)} a = false ∧
    sameStateExact hash {saved with parameters := some alt} a = true := by
  refine ⟨by simp [parameterEq,topClass,row,key,defaults,loose,comparisonTree,scalar], ?_, ?_⟩
  · apply collision_miss
    simp [arguments,key,maskArgs,defaults,row,scalar,hk,typed,comparisonTree]
  · simp [sameStateExact,
      sameState,saveState,versionOK,parameterEq,topClass,arguments,maskArgs,
      key,defaults,row,loose,comparisonTree,scalar,List.lookup]

theorem cache_distinctions :
    let a := arguments (maskArgs (scalar 2) (scalar 2))
    let h : Hash := fun _ => 7
    let c := saveState h false a
    let nan := Value.array (.numeric "single") [1,1] [.nan]
    sameState h {c with parameters := none} a = true ∧
    sameStateExact h {c with parameters := none} a = false ∧
    sameStateExact h {c with parameters := some a.tail} a = false ∧
    sameStateExact h {c with parameters := some (("extra",scalar 2)::a)} a = false ∧
    sameStateExact h {c with parameters := some (a.reverse)} a = true ∧
    sameStateExact h {c with parameters := some (arguments
      (maskArgs (scalar 2 (.numeric "single")) (scalar 2)))} a = false ∧
    sameState h c (arguments (maskArgs (scalar 2 .char) (scalar 2))) = false ∧
    sameState h c (arguments (maskArgs (scalar 2) (scalar 3))) = false ∧
    sameState h c (arguments ((maskArgs (scalar 2) (scalar 2)).reverse)) = false ∧
    sameState h c [] = false ∧
    sameState h {c with snapshot := some (.cell [6,1]
      ((a.flatMap fun p => [chars p.1,p.2]).foldr .cons .nil))} a = false ∧
    sameState h {c with state := none} a = false ∧
    sameState h {c with state := some 8} a = false ∧
    sameState h {c with version := some (scalar 2)} a = false ∧
    sameStateExact h (saveState h false [("x",nan)]) [("x",nan)] = true ∧
    fields [("x",scalar 1),("x",scalar 2)] = [("x",scalar 2)] := by decide

/-! The integer loop in delay_tree_columns.m. Its decreasing argument is
the remaining population, independent of the logarithmic specification. -/
def ceilingLoop (b n : ℕ) : ℕ :=
  if h : 1 < b ∧ 1 < n then
    ceilingLoop b ((n - 1) / b + 1) + 1
  else 0
termination_by n
decreasing_by
  have := Nat.div_lt_self (n := n - 1) (by omega) h.1
  omega

theorem loop_correct (b n : ℕ) (hb : 2 ≤ b) : ceilingLoop b n = Nat.clog b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [ceilingLoop]
    by_cases hn : 1 < n
    · have hd := Nat.div_lt_self (n := n-1) (by omega) hb
      rw [dite_eq_left ⟨hb,hn⟩,ih _ (by omega),Nat.clog_of_one_lt hb hn,
        ← Nat.add_div_right _ (show 0 < b by omega), show n-1+b = n+b-1 by omega]
    · rw [dite_eq_right (by omega), Nat.clog_of_right_le_one (by omega)]

def columns (f b : ℕ) : ℕ :=
  if b = 2 then Nat.clog 2 f else ceilingLoop b f

theorem columns_exact (f b : ℕ) (hb : 2 ≤ b) : columns f b = Nat.clog b f := by
  unfold columns
  split
  · subst b; rfl
  · exact loop_correct b f hb

theorem columns_minimal (f b : ℕ) (hb : 2 ≤ b) :
    f ≤ b ^ columns f b ∧ ∀ j < columns f b, b ^ j < f := by
  rw [columns_exact f b hb]
  exact ⟨Nat.le_pow_clog hb f,fun _ h => Nat.pow_lt_of_lt_clog h⟩

/-- Only validated integral values can reach the range checks. Negative
integers have no lower attribute bound. Conversion preserves their sign. -/
def readInteger : Value → Option ℤ
  | .array (.numeric _) [1,1] [.real q] =>
    if q.den = 1 ∧ q.num ≤ 9007199254740992 then some q.num else none
  | _ => none

theorem attribute_iff (v : Value) (n : ℤ) : readInteger v = some n ↔
    ∃ k q, v = .array (.numeric k) [1,1] [.real q] ∧
      q.den = 1 ∧ q.num ≤ 2^53 ∧ q.num = n := by
  unfold readInteger
  split
  · simp only [Value.array.injEq,Kind.numeric.injEq,List.cons.injEq, Number.real.injEq,
      and_true, show (2:ℤ)^53 = 9007199254740992 by norm_num]
    split <;> simp_all
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_exists]
    rintro k q ⟨he,_⟩
    exact h k q he

theorem complex_leaf (k j : Kind) (d e : List ℕ) (r i s : ℚ) :
    let z := Value.array k d [.complex r i]
    let x := Value.array j e [.real s]
    (typed z = typed x ↔ k = j ∧ d = e ∧ i = 0 ∧ r = s) ∧
    (parameterEq z x = true ↔ k = j ∧ d = e ∧ i = 0 ∧ r = s) ∧
    (loose z = loose x ↔ d = e ∧ i = 0 ∧ r = s) := by
  by_cases h : i = 0 <;>
    simp [typed,loose,comparisonTree,comparisonNumber,parameterEq,topClass,h]

theorem complex_equality :
    let z := Value.array (.numeric "double") [1,1] [.complex 3 0]
    let w := Value.array (.numeric "double") [1,1] [.complex 3 1]
    let a := [("defaults",row [chars "x",scalar 3])]
    let b := [("defaults",row [chars "x",z])]
    let h : Hash := fun _ => 7
    sameStateExact h (saveState h false a) b = true ∧
    sameStateExact h (saveState h false b) a = true ∧
    sameState h (saveState h false a) [("defaults",row [chars "x",w])] = false ∧
    sameState h (saveState h false b)
      [("defaults",row [chars "x",scalar 3 (.numeric "single")])] = false ∧
    parameterEq z (scalar 3) = true ∧ parameterEq w (scalar 3) = false ∧
    parameterEq z (scalar 3 (.numeric "single")) = false ∧
    readInteger z = none := by decide +kernel

/-- For fanout and bfac the first defaults pair is always the one
prepended by delay_tree_init, before any supplied defaults. -/
def getVar (a : Args) (name : String) : Value :=
  ((a.lookup name).or (defaults.lookup name)).getD (.array (.numeric "double") [1,1] [.nan])

inductive Problem where
  | unresolved (name : String)
  | emptyMismatch (name : String)
  | maskType
  | fanoutAttribute
  | branchingAttribute
  | dialog (e : EarlyError)
  deriving DecidableEq

def geometry (f b : ℤ) : Except Problem Shape :=
  if f < 1 then .error (.dialog .fanoutBelowOne)
  else if b < 2 then .error (.dialog .branchingBelowTwo)
  else if b > f then .error (.dialog .branchingExceedsFanout)
  else .ok ⟨f.toNat,b.toNat,columns f.toNat b.toNat⟩

def validate (a : Args) : Except Problem Shape :=
  match readInteger (getVar a "fanout") with
  | none => .error .fanoutAttribute
  | some f =>
    match readInteger (getVar a "bfac") with
    | none => .error .branchingAttribute
    | some b => geometry f b

theorem geometry_contract (f b : ℤ) :
    geometry f b =
      if f ≤ 0 then .error (.dialog .fanoutBelowOne)
      else if b ≤ 1 then .error (.dialog .branchingBelowTwo)
      else if f < b then .error (.dialog .branchingExceedsFanout)
      else .ok ⟨f.toNat,b.toNat,Nat.clog b.toNat f.toNat⟩ := by
  unfold geometry
  split_ifs <;> first | omega | rfl | rw [columns_exact _ _ (by omega)]

theorem validate_mask (f b : Value) :
    validate (maskArgs f b) =
      match readInteger f with
      | none => .error .fanoutAttribute
      | some i => match readInteger b with
        | none => .error .branchingAttribute
        | some j => geometry i j := by
  cases h : readInteger f <;> cases g : readInteger b <;>
    simp [validate,getVar,maskArgs,h,g,List.lookup]

theorem valid_tree (a : Args) (s : Shape) (h : validate a = .ok s) :
    s.Valid ∧ s.fanout ≤ 2^53 ∧ s.columns = Nat.clog s.bfac s.fanout := by
  unfold validate at h
  split at h
  · contradiction
  next f hf =>
    obtain ⟨_,_,_,_,hbound,rfl⟩ := (attribute_iff _ _).mp hf
    split at h
    · contradiction
    next b _ =>
      rw [geometry_contract] at h
      split_ifs at h
      cases h
      exact ⟨natural_shape_valid _ _ (by omega) (by omega),by dsimp; omega,rfl⟩

theorem validation_examples :
    let run := fun f b => validate (maskArgs f b)
    let bad := scalar (5/2)
    let two := scalar 2
    validate [] = .ok ⟨4,2,2⟩ ∧ run two two = .ok ⟨2,2,1⟩ ∧
    getVar [("other",chars "fanout"),("fanout",two),("fanout",bad)] "fanout" = two ∧
    getVar [("defaults",bad)] "bfac" = two ∧
    run bad bad = .error .fanoutAttribute ∧ run (scalar 0) bad = .error .branchingAttribute ∧
    run (scalar (-1)) (scalar 1) = .error (.dialog .fanoutBelowOne) ∧
    run (scalar 1) (scalar 1) = .error (.dialog .branchingBelowTwo) ∧
    run (scalar 1) two = .error (.dialog .branchingExceedsFanout) ∧
    readInteger (scalar 9007199254740992) = some 9007199254740992 ∧
    readInteger (scalar 9007199254740993) = none ∧
    readInteger (scalar 2 .char) = none ∧ readInteger (scalar 1 .logical) = none ∧
    readInteger (.array (.numeric "single") [1,2] [.real 2,.real 3]) = none ∧
    readInteger (.array (.numeric "double") [1,1] [.complex 2 1]) = none ∧
    readInteger (.array (.numeric "double") [1,1] [.infinity false]) = none ∧
    readInteger (.array (.numeric "single") [1,1] [.nan]) = none ∧
    readInteger (scalar 2 (.numeric "uint64")) = some 2 := by decide +kernel

/-! Observations for the depth warning. Each entry is a depth-one Outport
with Port 1, in find_system order. -/
inductive Line where
  | unconnected
  | missingDriver
  | driver (name : String)
  deriving DecidableEq

structure Ports where
  count : ℕ := 0
  firstPortMatches : List Line := []

def savedDepth (p : Ports) : ℕ :=
  match p.firstPortMatches with
  | .driver name :: _ =>
    match name.toList with
    | 'd'::'e'::'l'::'a'::'y'::'_'::'c'::rest =>
      match rest.reverse with
      | '1'::'r'::'_'::digits =>
        if digits.all Char.isDigit then
          digits.reverse.foldl (fun n c => 10*n + (c.toNat - 48)) 0
        else 0
      | _ => 0
    | _ => 0
  | _ => 0

abbrev Warning := String × ℕ × ℕ

def warning (s : Shape) (p : Ports) : Option Warning :=
  if s.bfac != 2 && p.count == s.fanout && savedDepth p > s.columns + 1 then
    some ("casper:delayTreeLatency",s.columns+1,savedDepth p)
  else none

theorem warning_iff (s : Shape) (p : Ports) (w : Warning) :
    warning s p = some w ↔ s.bfac ≠ 2 ∧ p.count = s.fanout ∧
      s.columns + 1 < savedDepth p ∧ w = ("casper:delayTreeLatency",s.columns+1,savedDepth p) := by
  simp [warning,and_assoc,eq_comm (a := w)]

theorem saved_depth_cases :
    savedDepth {} = 0 ∧ savedDepth ⟨3,[.unconnected]⟩ = 0 ∧
    savedDepth ⟨3,[.missingDriver]⟩ = 0 ∧
    savedDepth ⟨3,[.driver "delay_c007_r1",.driver "delay_c8_r1"]⟩ = 7 ∧
    savedDepth ⟨3,[.driver "delay_c123_r1"]⟩ = 123 ∧
    savedDepth ⟨3,[.driver "delay_c7_r2"]⟩ = 0 ∧
    savedDepth ⟨3,[.driver "xdelay_c7_r1"]⟩ = 0 ∧
    savedDepth ⟨3,[.driver "delay_c-7_r1"]⟩ = 0 ∧
    savedDepth ⟨3,[.driver "delay_c7_r1x"]⟩ = 0 ∧
    warning ⟨2,2,1⟩ ⟨2,[.driver "delay_c7_r1"]⟩ = none ∧
    warning ⟨3,3,1⟩ ⟨2,[.driver "delay_c7_r1"]⟩ = none ∧
    warning ⟨3,3,1⟩ ⟨3,[.driver "delay_c2_r1"]⟩ = none ∧
    warning ⟨3,3,1⟩ ⟨3,[.driver "delay_c1_r1"]⟩ = none := by decide +kernel

/-- A resolved edit readback for an empty value. Skip represents a literal
parameter or an empty mask expression. -/
inductive Readback where
  | skip | unresolved | empty | nonempty
  deriving DecidableEq

def isEmptyValue : Value → Bool
  | .array _ d _ | .cell d _ => d.contains 0
  | _ => false

def checkEmpty (read : String → Readback) (p : String × Value) : Option Problem :=
  if isEmptyValue p.2 then
    match read p.1 with
    | .unresolved => some (.unresolved p.1)
    | .nonempty => some (.emptyMismatch p.1)
    | _ => none
  else none

structure Context where
  read : String → Readback := fun _ => .skip
  mask : String := "delay_tree"
  library : Bool := false
  ports : Ports := {}

inductive Decision where
  | stop (problem : Problem)
  | hit
  | draw (shape : Shape)
  deriving DecidableEq

def check (hash : Hash) (env : Context) (c : Cache) (a : Args) : Decision :=
  match (arguments a).findSome? (checkEmpty env.read) with
  | some e => .stop e
  | none =>
    if sameState hash c (arguments a) then .hit
    else if env.mask ≠ "delay_tree" then .stop .maskType
    else match validate a with
      | .error e => .stop e
      | .ok s => .draw s

theorem check_contract (hash : Hash) (env : Context) (c : Cache) (a : Args) :
    let first := a.findSome? (checkEmpty env.read)
    let hit := ((∃ k, c.version = some (.array k [1,1] [.real 3])) ∨
      (∃ k, c.version = some (.array k [1,1] [.complex 3 0]))) ∧
      c.state = some (hash (key (arguments a))) ∧
      c.snapshot.map typed = some (typed (key (arguments a)))
    (∀ e, first = some e → check hash env c a = .stop e) ∧
    (check hash env c a = .hit ↔ first = none ∧ hit) ∧
    (first = none → ¬hit → env.mask ≠ "delay_tree" → check hash env c a = .stop .maskType) ∧
    (first = none → ¬hit → env.mask = "delay_tree" →
      check hash env c a = (match validate a with | .error e => .stop e | .ok s => .draw s)) := by
  have h : (arguments a).findSome? (checkEmpty env.read) =
      a.findSome? (checkEmpty env.read) := rfl
  dsimp only
  rw [← typed_hit_iff]
  unfold check
  rw [h]
  cases a.findSome? (checkEmpty env.read) <;> cases sameState hash c (arguments a) <;>
    cases validate a <;> simp <;> split <;> simp_all

theorem empty_priority :
    let a := maskArgs (.array (.numeric "double") [0,0] []) (.cell [0,1] .nil)
    let h : Hash := fun _ => 0
    let c := saveState h false (arguments a)
    check h {read := fun _ => .unresolved} c a = .stop (.unresolved "fanout") ∧
    check h {read := fun n => if n = "fanout" then .empty else .nonempty} c a =
      .stop (.emptyMismatch "bfac") ∧
    check h {read := fun _ => .empty} c a = .hit ∧
    check h {mask := "bad"} c a = .hit ∧
    check h {mask := "bad"} {} a = .stop .maskType ∧
    check h {} {} a = .stop .fanoutAttribute ∧
    check h {read := fun _ => .unresolved} {} (maskArgs (scalar 1) (scalar 2)) =
      .stop (.dialog .branchingExceedsFanout) := by decide +kernel

inductive Action where
  | clearUserData | disableLink | dumbdown | unmask | invalidate | deleteLines
  | reuse | wire | clean | resize (width height : ℕ) | annotate (label : String) | save
  deriving DecidableEq

/-- For a linearized defaults cell, keep the first direct match and the
result from the first defaults pair separate. A direct match anywhere
at this level takes precedence, even after a defaults pair. -/
def scanPairs (name : String) : Value → Option Value × Option Value
  | .cell _ entries => scanPairs name entries
  | .cons field (.cons v rest) =>
    let tail := scanPairs name rest
    (if field = chars name then some v else tail.1,
     if field = chars "defaults" then
       let inner := scanPairs name v
       inner.1.or inner.2
     else tail.2)
  | _ => (none,none)

/-- munge_block forwards only the supplied pairs to get_var. Absence
(in MATLAB, NaN) selects neither character mode. -/
def forwardedVar (a : Args) (name : String) : Option Value :=
  match a.lookup name with
  | some v => some v
  | none => match a.lookup "defaults" with
    | some v =>
      let inner := scanPairs name v
      inner.1.or inner.2
    | none => none

theorem forwarded_outer (a : Args) (name : String) (v : Value)
    (h : a.lookup name = some v) : forwardedVar a name = some v := by
  simp [forwardedVar,h]

/-- Adding a defaults-only wrapper preserves lookup at arbitrary depth. -/
theorem recursive_defaults (v : Value) :
    forwardedVar [("defaults",row [chars "defaults",v])] "munge" =
      forwardedVar [("defaults",v)] "munge" := rfl

def munge (lib : Bool) (a : Args) : List Action :=
  if lib then [] else
    let mode := forwardedVar a "munge"
    [.disableLink] ++
      if mode = some (chars "dumbdown") then [.dumbdown]
      else if mode = some (chars "unmask") then [.unmask] else []

theorem munge_contract (a : Args) :
    munge true a = [] ∧
    munge false (("munge",chars "dumbdown") :: a) = [.disableLink,.dumbdown] ∧
    munge false (("munge",chars "unmask") :: a) = [.disableLink,.unmask] ∧
    munge false [] = [.disableLink] := ⟨rfl,rfl,rfl,rfl⟩

theorem munge_nested :
    let d := row [chars "munge",chars "unmask"]
    munge false [("defaults",d)] = [.disableLink,.unmask] ∧
    munge false [("defaults",row [chars "x",chars "munge",chars "defaults",d])] =
      [.disableLink,.unmask] ∧
    munge false [("defaults",row [chars "defaults",row [chars "defaults",d]])] =
      [.disableLink,.unmask] ∧
    munge false [("defaults",row [chars "x",d]),("defaults",d)] = [.disableLink] ∧
    munge true [("defaults",d)] = [] := by decide +kernel

theorem munge_override :
    let d := row [chars "munge",chars "unmask"]
    munge false [("defaults",d),("munge",chars "dumbdown")] = [.disableLink,.dumbdown] ∧
    munge false [("munge",chars "other"),("defaults",d),("munge",chars "unmask")] =
      [.disableLink] ∧
    munge false [("defaults",row [chars "defaults",d,chars "munge",chars "dumbdown"])] =
      [.disableLink,.dumbdown] ∧
    munge false [("defaults",row [chars "defaults",
      row [chars "defaults",d,chars "munge",chars "dumbdown"]])] =
      [.disableLink,.dumbdown] := by decide +kernel

structure Result where
  outcome : Outcome
  cache : Cache
  problem : Option Problem := none
  notice : Option Warning := none
  actions : List Action := []

def finishDraw (hash : Hash) (env : Context) (old : Cache) (a : Args) (s : Shape)
    (out : Outcome) : Result :=
  let before := [Action.clearUserData] ++ munge env.library a ++
    [.invalidate,.deleteLines,.reuse,.wire]
  let cleared : Cache := { persistent := old.persistent }
  let base : Result := ⟨out,cleared,none,warning s env.ports,before⟩
  match out with
  | .constructed _ =>
    { base with
      actions := before ++ [.clean,.resize 50 (15*s.fanout),
        .annotate ("delay=" ++ Nat.repr (s.columns+1)),.save]
      cache := saveState hash env.library (arguments a) }
  | .constructionFailed f =>
    { base with actions := before ++ (if f.phase = .cleanup then [.clean] else []) }
  | _ => base

/-- Stop and hit both retain the old graph. The problem field distinguishes
errors from cache returns. Only draw invokes the source-ordered constructor. -/
def callback (hash : Hash) (env : Context) (old : Netlist Node) (c : Cache) (a : Args) : Result :=
  match check hash env c a with
  | .stop e => ⟨.cached old,c,some e,none,[]⟩
  | .hit => ⟨.cached old,c,none,none,[]⟩
  | .draw s => finishDraw hash env c a s (construct old (regularPlan s))

theorem failure_clears (hash : Hash) (env : Context) (c : Cache) (a : Args) (s : Shape)
    (f : Failure) :
    finishDraw hash env c a s (.constructionFailed f) =
      ⟨.constructionFailed f,⟨none,none,none,none,c.persistent⟩,none,warning s env.ports,
        [.clearUserData] ++ munge env.library a ++ [.invalidate,.deleteLines,.reuse,.wire] ++
          (if f.phase = .cleanup then [.clean] else [])⟩ := rfl

theorem success_saves (hash : Hash) (env : Context) (c : Cache) (a : Args) (s : Shape)
    (nl : Netlist Node) :
    finishDraw hash env c a s (.constructed nl) =
      ⟨.constructed nl,saveState hash env.library (("defaults",key defaults)::a),
        none,warning s env.ports,[.clearUserData] ++ munge env.library a ++
        [.invalidate,.deleteLines,.reuse,.wire] ++ [.clean,.resize 50 (15*s.fanout),
          .annotate ("delay=" ++ Nat.repr (s.columns+1)),.save]⟩ := rfl

theorem callback_contract (hash : Hash) (env : Context) (old : Netlist Node)
    (c : Cache) (a : Args) (wf : WellFormed old) :
    let r := callback hash env old c a
    (match check hash env c a with
    | .stop e => r = ⟨.cached old,c,some e,none,[]⟩
    | .hit => r = ⟨.cached old,c,none,none,[]⟩
    | .draw s => Construction old (regularPlan s) r.outcome ∧
        r = finishDraw hash env c a s r.outcome) ∧
    WellFormed r.outcome.graph ∧
    ∀ x T, Resolved.execute r.outcome.graph x T = Resolved.contract r.outcome.graph x T := by
  unfold callback
  cases check hash env c a
  · exact ⟨rfl,wf,Resolved.execute_contract _ wf⟩
  · exact ⟨rfl,wf,Resolved.execute_contract _ wf⟩
  next s =>
    dsimp only
    have hc := (construction_exact old (regularPlan s) _).mpr rfl
    have hw := construct_wellFormed old (regularPlan s) wf
    cases he : construct old (regularPlan s) <;> rw [he] at hc hw <;>
      exact ⟨⟨hc,rfl⟩,hw,Resolved.execute_contract _ hw⟩

/-- Exact child and wire specifications use only fanout, branching and depth.
Rows and columns are zero based here, while printed names start at one. -/
def regId (c r : ℕ) : Node := .reg (Nat.repr (c+1)) (Nat.repr (r+1))

def leafId (s : Shape) (r : ℕ) : Node :=
  if r < s.fanout then .output (Nat.repr (r+1)) else .terminator (Nat.repr (r+1))

def children (s : Shape) : List (Node × Prim) :=
  [(.input,.inport 1)] ++
  (List.range (s.columns+1)).flatMap (fun c =>
    (List.range (s.bfac^c)).map fun r => (regId c r,.delay 1 true)) ++
  (List.range (s.bfac^s.columns)).map fun r =>
    (leafId s r,if r < s.fanout then .outport (r+1) else .sink "built-in/terminator" [])

def routing (s : Shape) : List (Wire Node) :=
  (List.range (s.columns+1)).flatMap (fun c =>
    (List.range (s.bfac^c)).map fun r =>
      ⟨if c = 0 then .input else regId (c-1) (r/s.bfac),1,regId c r,1⟩) ++
  (List.range (s.bfac^s.columns)).map fun r => ⟨regId s.columns r,1,leafId s r,1⟩

theorem graph_inventory (s : Shape) :
    (regularDrawing s true).blocks = children s ∧
    (regularDrawing s true).wires = routing s := by
  have t (r : ℕ) : embedVertex (Casper.Blocks.DelayTree.terminal s r) = leafId s r := by
    unfold Casper.Blocks.DelayTree.terminal leafId
    split <;> rfl
  have p (c r : ℕ) : embedVertex (parent s c r) =
      if c = 0 then .input else regId (c-1) (r/s.bfac) := by
    unfold parent
    split <;> rfl
  simp only [regularDrawing,transcribe,drawing,children,routing,List.map_append,List.map_flatMap,
    List.map_map,Function.comp_def,List.map_cons,List.map_nil,t,p]
  exact ⟨rfl,rfl⟩

theorem plan_inventory (s : Shape) (hs : s.Valid) :
    creations (regularPlan s) = children s ∧
    (requests (regularPlan s)).map (fun q => (⟨q.src,1,q.dst,1⟩ : Wire Node)) = routing s ∧
    (regularPlan s).cleanupOrder = none ∧
    (∀ c r g, (regularPlan s).destination c r g = Nat.repr ((r-1)*s.bfac+g)) := by
  exact ⟨(regularPlan_creations s).trans (graph_inventory s).1,
    (regularPlan_requests_wires s (by have := hs.1; omega)).trans (graph_inventory s).2,
    rfl,fun _ _ _ => rfl⟩

theorem names_and_ports (c r : ℕ) :
    nodeName .input = "in" ∧
    nodeName (regId c r) = "delay_c" ++ Nat.repr (c+1) ++ "_r" ++ Nat.repr (r+1) ∧
    nodeName (.output (Nat.repr (r+1))) = "out" ++ Nat.repr (r+1) ∧
    nodeName (.terminator (Nat.repr (r+1))) = "term" ++ Nat.repr (r+1) ∧
    Resolved.terminalPrim ⟨Nat.repr r,true,r⟩ = .outport r ∧
    Resolved.terminalPrim ⟨Nat.repr r,false,r⟩ = .sink "built-in/terminator" [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem reuse_existing (n : Node) (p q : Prim) (bs rest : List (Node × Prim))
    (h : n ∉ bs.map Prod.fst) :
    upsertBlocks n p (bs ++ (n,q)::rest) = bs ++ (n,p)::rest := by
  induction bs with
  | nil => simp [upsertBlocks]
  | cons a bs ih =>
    have ha : a.1 ≠ n := by intro he; exact h (by simp [he])
    have ht : n ∉ bs.map Prod.fst := by intro hm; exact h (by simp [hm])
    simp [upsertBlocks,ha,ih ht]

/-- The helper sees a resolved list of block search hits (parent, handle)
for the requested name. The supplied comparison is for normalized sources. -/
inductive Reuse where
  | add (path : String)
  | update (handle : ℕ)
  | replace (handle : ℕ) (path : String)
  | multiple
  deriving DecidableEq

def selectChild (blk name : String) (hits : List (String × ℕ))
    (sourceMatches forced : Bool) : Reuse :=
  let path := blk ++ "/" ++ String.ofList (name.toList.flatMap fun c => if c = '/' then [c,c] else [c])
  match ((hits.filter fun p => p.1 == blk).map Prod.snd).eraseDups with
  | [] => .add path
  | [h] => if sourceMatches || forced then .update h else .replace h path
  | _ => .multiple

theorem reuse_branches :
    let choose := selectChild "sys/sub" "a/b"
    let child := ("sys/sub",8)
    let other := ("sys",9)
    choose [other] true true = .add "sys/sub/a//b" ∧
    choose [other,child,child] true false = .update 8 ∧
    choose [child] false true = .update 8 ∧
    choose [child] false false = .replace 8 "sys/sub/a//b" ∧
    choose [child,("sys/sub",9)] true true = .multiple := by decide +kernel


theorem default_pairs :
    defaults = [("fanout",scalar 4),("bfac",scalar 2),("block_version",scalar 2)] ∧
      arguments [] = [("defaults",key defaults)] := by decide +kernel

theorem stale_hash_redraw (hash : Hash) (c : Cache) (a : Args) (s : Shape)
    (hv : validate a = .ok s) (h : c.snapshot.map typed ≠ some (typed (key (arguments a)))) :
    check hash {} c a = .draw s := by
  have skip : a.findSome? (checkEmpty (fun _ => .skip)) = none := by
    clear hv h
    induction a with
    | nil => rfl
    | cons x xs ih =>
      have he : checkEmpty (fun _ => .skip) x = none := by simp [checkEmpty]
      simp [List.findSome?,he,ih]
  have hc := (check_contract hash {} c a).2.2.2 skip (fun e => h e.2.2) rfl
  rw [hc,hv]

theorem start_fresh (hash : Hash) (p : Ports) (a : Args) (s : Shape)
    (h : validate a = .ok s) :
    callback hash {ports := p} empty {} a =
      finishDraw hash {ports := p} {} a s (.constructed (regularDrawing s true)) := by
  have hd : check hash {ports := p} {} a = .draw s := stale_hash_redraw hash {} a s h (by simp)
  unfold callback
  simp only [hd,regular_construct s (valid_tree a s h).1]

theorem munge_callback (hash : Hash) :
    (callback hash {} empty {} [("defaults",row [chars "munge",chars "unmask"])]).actions =
      [.clearUserData,.disableLink,.unmask,.invalidate,.deleteLines,.reuse,.wire,
        .clean,.resize 50 60,.annotate "delay=3",.save] := by
  have hv : validate [("defaults",row [chars "munge",chars "unmask"])] =
      .ok ⟨4,2,2⟩ := by decide +kernel
  rw [show ({} : Context) = {ports := {}} from rfl,start_fresh _ _ _ _ hv]
  simp only [finishDraw,munge_nested.1]
  rfl

theorem fresh_contract (hash : Hash) (p : Ports) (a : Args) (s : Shape)
    (h : validate a = .ok s) :
    let r := callback hash {ports := p} empty {} a
    r.outcome = .constructed (regularDrawing s true) ∧
    r.outcome.graph.blocks = children s ∧ r.outcome.graph.wires = routing s ∧
    r.cache = saveState hash false (arguments a) ∧ r.notice = warning s p ∧
    (∀ n k, (n,.outport k) ∈ r.outcome.graph.blocks ↔
      ∃ i, i < s.fanout ∧ n = .output (Nat.repr (i+1)) ∧ k = i+1) ∧
    (∀ i < s.fanout, origin r.outcome.graph (.output (Nat.repr (i+1))) =
      some (Nat.clog s.bfac s.fanout + 1)) ∧
    ∀ x T, Resolved.execute r.outcome.graph x T = Resolved.contract r.outcome.graph x T := by
  obtain ⟨hs,_,hc⟩ := valid_tree a s h
  rw [start_fresh hash p a s h]
  refine ⟨rfl,(graph_inventory s).1,(graph_inventory s).2,rfl,rfl,
    regular_outport_iff s true hs,?_,Resolved.execute_contract _ (regularDrawing_wellFormed s true)⟩
  intro i hi
  rw [← hc]
  exact regular_output_origin s true hs i hi

theorem fixed_power_243 (hash : Hash) :
    let a := maskArgs (scalar 243) (scalar 3)
    let p : Ports := ⟨243,[.driver "delay_c7_r1"]⟩
    let r := callback hash {ports := p} empty {} a
    columns 243 3 = 5 ∧ validate a = .ok ⟨243,3,5⟩ ∧
    r.outcome = .constructed (regularDrawing ⟨243,3,5⟩ true) ∧
    r.notice = some ("casper:delayTreeLatency",6,7) ∧
    (∀ n k, (n,.outport k) ∈ r.outcome.graph.blocks ↔
      ∃ i, i < 243 ∧ n = .output (Nat.repr (i+1)) ∧ k = i+1) ∧
    ∀ i < 243, origin r.outcome.graph (.output (Nat.repr (i+1))) = some 6 := by
  have hc : columns 243 3 = 5 := by
    rw [columns_exact _ _ (by decide)]
    exact Nat.clog_pow 3 5 (by decide)
  have hv : validate (maskArgs (scalar 243) (scalar 3)) = .ok ⟨243,3,5⟩ := by
    change Except.ok (α := Shape) (ε := Problem) ⟨243,3,columns 243 3⟩ = _
    rw [hc]
  have h := fresh_contract hash ⟨243,[.driver "delay_c7_r1"]⟩ _ _ hv
  refine ⟨hc,hv,h.1,h.2.2.2.2.1.trans ?_,h.2.2.2.2.2.1,?_⟩
  · decide +kernel
  · intro i hi
    exact (h.2.2.2.2.2.2.1 i hi).trans (by rfl)


theorem key_layout (x y : Value) :
    key [("fanout",x),("bfac",y)] =
      .cell [1,4] (.cons (.array .char [1,6]
        [.real 102,.real 97,.real 110,.real 111,.real 117,.real 116]) (.cons x
        (.cons (.array .char [1,4] [.real 98,.real 102,.real 97,.real 99]) (.cons y .nil)))) :=
  by
    have hf : chars "fanout" = .array .char [1,6]
        [.real 102,.real 97,.real 110,.real 111,.real 117,.real 116] := by decide +kernel
    have hb : chars "bfac" = .array .char [1,4]
        [.real 98,.real 102,.real 97,.real 99] := by decide +kernel
    rw [← hf, ← hb]
    rfl

theorem parameter_cells (d e : List ℕ) (x y : Value) :
    parameterEq (.cell d x) (.cell e y) = true ↔ d = e ∧ loose x = loose y := by
  simp [parameterEq,topClass,loose,comparisonTree]

theorem parameter_arrays (k j : Kind) (d e : List ℕ) (xs ys : List Number) :
    parameterEq (.array k d xs) (.array j e ys) = true ↔ k = j ∧ d = e ∧
      xs.map comparisonNumber = ys.map comparisonNumber := by
  simp [parameterEq,topClass,loose,comparisonTree]

theorem untyped_cell_elements (k j : Kind) (d : List ℕ) (xs : List Number) (tail : Value) :
    loose (.cons (.array k d xs) tail) = loose (.cons (.array j d xs) tail) := rfl

theorem argument_fields (f b : Value) :
    fields (arguments (maskArgs f b)) =
      [("defaults",key defaults),("fanout",f),("bfac",b)] := rfl

theorem check_saved (hash : Hash) (old : Netlist Node) (a : Args)
    (env : Context) (h : a.findSome? (checkEmpty env.read) = none) :
    callback hash env old (saveState hash false (arguments a)) a =
      ⟨.cached old,saveState hash false (arguments a),none,none,[]⟩ := by
  have hit := (check_contract hash env (saveState hash false (arguments a)) a).2.1.mpr
    ⟨h,(typed_hit_iff ..).mp (save_contract hash (arguments a)).2.2.1⟩
  unfold callback
  rw [hit]

theorem mask_and_fallback (hash : Hash) :
    let a := maskArgs (scalar 2) (scalar 2)
    let saved := saveState hash false (arguments a)
    maskDefaults = ⟨2,2⟩ ∧ initializerDefaults = ⟨4,2⟩ ∧
    (callback hash {} empty {} a).actions = [.clearUserData,.disableLink,.invalidate,
        .deleteLines,.reuse,.wire,.clean,.resize 50 30,.annotate "delay=2",.save] ∧
    (callback hash {} empty {} []).actions = [.clearUserData,.disableLink,.invalidate,
        .deleteLines,.reuse,.wire,.clean,.resize 50 60,.annotate "delay=3",.save] ∧
    sameState hash saved (arguments []) = false ∧
    sameState hash { saved with parameters := none } (arguments a) = true := by
  have hm : validate (maskArgs (scalar 2) (scalar 2)) = .ok ⟨2,2,1⟩ := by decide
  have hf : validate [] = .ok ⟨4,2,2⟩ := by decide
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · rw [show ({} : Context) = {ports := {}} from rfl,start_fresh _ _ _ _ hm]
    rfl
  · rw [show ({} : Context) = {ports := {}} from rfl,start_fresh _ _ _ _ hf]
    rfl
  · apply collision_miss
    simp [saveState,arguments,key,row,maskArgs,typed,comparisonTree]
  · exact (save_contract hash _).2.2.1

theorem binary_and_boundaries :
    (∀ f, columns f 2 = Nat.clog 2 f) ∧
    (∀ b f, 2 < b → columns f b = ceilingLoop b f) ∧
    columns 242 3 = 5 ∧ columns 244 3 = 6 ∧ columns (2^53) 2 = 53 := by
  refine ⟨fun _ => rfl,fun b f hb => by simp [columns,show b ≠ 2 by omega],?_,?_,?_⟩
  · rw [columns_exact _ _ (by decide)]
    decide
  · rw [columns_exact _ _ (by decide)]
    decide
  · exact Nat.clog_pow 2 53 (by decide)
end Casper.Blocks.DelayTree.Fixed
