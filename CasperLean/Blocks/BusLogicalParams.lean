import CasperLean.Blocks.BusExpandComplete
import CasperLean.Blocks.BusParamLemmas

/-!
# Source parameters of `casper_library_bus/bus_logical`

Pinned at xzackli/mlib_devel 6989d899ee09873333fdad1b6c182869bcfa027f.
Resolved descriptors retain their storage order. The parent checks all nine
shapes and type codes before redrawing. The expander then validates widths,
cumulative Slice offsets, binary points and Boolean formats in lane order.
-/

namespace Casper.BusLogical
open Casper.HW Casper.Blocks

/-- Column-major storage. A bare empty row represents the mask literal []. -/
inductive ArrayLayout where
  | row
  | column
  | matrix (rows columns : Nat)
  | tensor (dimensions : List Nat)
  deriving DecidableEq, Repr, Inhabited

structure BusLogicalLayouts where
  nBitsA : ArrayLayout := .row
  binPtA : ArrayLayout := .row
  typeA : ArrayLayout := .row
  nBitsB : ArrayLayout := .row
  binPtB : ArrayLayout := .row
  typeB : ArrayLayout := .row
  nBitsOut : ArrayLayout := .row
  binPtOut : ArrayLayout := .row
  typeOut : ArrayLayout := .row
  deriving Repr

def dimensions (layout : ArrayLayout) (n : Nat) : List Nat :=
  match layout with
  | .row => if n = 0 then [0,0] else [1,n]
  | .column => [n,1]
  | .matrix r c => [r,c]
  | .tensor ds => ds

/-- isvector uses two dimensions, disregarding trailing singleton axes.
The explicit 1-by-0 and 0-by-1 shapes pass isvector but cannot replicate. -/
def vectorShape (layout : ArrayLayout) (xs : List Int) : Bool :=
  match dimensions layout xs.length with
  | r::c::ds => (r == 1 || c == 1) && xs.length == r*c && ds.all (· == 1)
  | _ => false

/-- After reshape to a row, length is exactly the storage length. -/
def arrayLength (_layout : ArrayLayout) (xs : List Int) := xs.length

theorem arrayLength_positive (layout : ArrayLayout) (xs : List Int)
    (h : xs.isEmpty = false) : 0 < arrayLength layout xs := by
  cases xs <;> simp_all [arrayLength]

structure BusLogicalP where
  nBitsA : List Int
  binPtA : List Int
  typeA : List Int
  nBitsB : List Int
  binPtB : List Int
  typeB : List Int
  nBitsOut : List Int
  binPtOut : List Int
  typeOut : List Int
  latency : Int
  en : Bool
  cmplx : Bool
  misc : Bool
  alignBP : Bool
  operation : String
  layouts : BusLogicalLayouts := {}
  deriving Repr

/-- Library-mask values, not initializer fallback values. The A-width vector is
empty, so this is a successful empty placeholder. -/
def libraryDefaults : BusLogicalP :=
  ⟨[],[3],[1],[4],[3],[1],[8],[3],[1],1,true,true,true,true,"AND",{}⟩

/-- Fallback defaults in the initializer: eight A/B components and alignment
disabled, unlike the library mask. -/
def initializerDefaults : BusLogicalP :=
  ⟨List.replicate 8 8,[3],[1],List.replicate 8 4,[3],[1],[8],[3],[1],
    1,true,true,true,false,"AND",{}⟩

def complexFactor (complex : Bool) : Nat := if complex then 2 else 1

@[simp] theorem complexFactor_positive (complex : Bool) : 0 < complexFactor complex := by
  cases complex <;> decide

def BusLogicalP.countA (p : BusLogicalP) : Nat :=
  max (arrayLength p.layouts.nBitsA p.nBitsA)
    (max (arrayLength p.layouts.binPtA p.binPtA) (arrayLength p.layouts.typeA p.typeA))

def BusLogicalP.countB (p : BusLogicalP) : Nat :=
  max (arrayLength p.layouts.nBitsB p.nBitsB)
    (max (arrayLength p.layouts.binPtB p.binPtB) (arrayLength p.layouts.typeB p.typeB))

def BusLogicalP.countOut (p : BusLogicalP) : Nat :=
  max (arrayLength p.layouts.nBitsOut p.nBitsOut)
    (max (arrayLength p.layouts.binPtOut p.binPtOut) (arrayLength p.layouts.typeOut p.typeOut))

def BusLogicalP.components (p : BusLogicalP) : Nat := max p.countA p.countB

def BusLogicalP.lengths (p : BusLogicalP) : List Nat :=
  [arrayLength p.layouts.nBitsA p.nBitsA,arrayLength p.layouts.binPtA p.binPtA,
   arrayLength p.layouts.typeA p.typeA,arrayLength p.layouts.nBitsB p.nBitsB,
   arrayLength p.layouts.binPtB p.binPtB,arrayLength p.layouts.typeB p.typeB,
   arrayLength p.layouts.nBitsOut p.nBitsOut,arrayLength p.layouts.binPtOut p.binPtOut,
   arrayLength p.layouts.typeOut p.typeOut]

/-- Literal sorted-unique length test after row normalization. -/
def BusLogicalP.conflictingSizes (p : BusLogicalP) : Prop :=
  let sizes := p.lengths.eraseDups.mergeSort (· ≤ ·)
  sizes.length > 2 ∨ (sizes.length = 2 ∧ sizes.head? ≠ some 1)

instance (p : BusLogicalP) : Decidable p.conflictingSizes :=
  inferInstanceAs (Decidable (_ ∨ _))

def decodeOperation : String → Except String LogicFn
  | "AND" => .ok .and
  | "NAND" => .ok .nand
  | "OR" => .ok .or
  | "NOR" => .ok .nor
  | "XOR" => .ok .xor
  | "XNOR" => .ok .xnor
  | _ => .error "Logical child: unknown logical_function"

@[simp] theorem decodeOperation_str (op : LogicFn) : decodeOperation op.str = .ok op := by
  cases op <;> rfl

def outputSign (tag : Int) : Option Arith :=
  if tag = 0 then some .unsigned else if tag = 1 then some .signed else none

theorem sign_selection (tag : Int) :
    outputSign tag = (if tag = 0 then some .unsigned else if tag = 1 then some .signed else none) :=
  rfl

def OutputValid (ty : Ty) : Prop := 0 < ty.w ∧ ty.bool = false

abbrev CheckedOutput := {ty : Ty // OutputValid ty}

/-- Output BP is any integer: the initializer passes it through and has no
`bp ≤ width` check for Logical outputs. This does not import the input Slice's
different BP restriction. -/
def decodeOutput (sign : Arith) (width bp : Int) : Except String CheckedOutput :=
  if hw : width ≤ 0 then .error "Logical child: output width must be positive"
  else .ok ⟨⟨width.toNat,sign,bp,false⟩,by
    constructor
    · dsimp; omega
    · rfl⟩

private theorem repeat_flatten_length (xs : List Int) (n : Nat) :
    ((List.replicate n xs).flatten).length = n * xs.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]

/-- Proof-carrying form of the repository's exact `repmat` implementation. -/
def replicateField (xs : List Int) (n : Nat) :
    Except String {ys : List Int // ys.length = n} :=
  if h : xs.length = 0 ∨ n % xs.length ≠ 0 then
    .error "Replication factors must be integers"
  else .ok ⟨(List.replicate (n / xs.length) xs).flatten,by
    rw [repeat_flatten_length]
    have hm : n % xs.length = 0 := by omega
    have hd := Nat.mod_add_div n xs.length
    simpa [hm,Nat.mul_comm] using hd⟩

theorem replicateField_source (xs : List Int) (n : Nat) :
    (replicateField xs n).map Subtype.val = repTo xs n := by
  unfold replicateField repTo
  split <;> rfl

theorem duplicate_length (xs : List Int) : (dup xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [dup,List.flatMap_cons,dup] at *; omega

def expandField (complex : Bool) (n : Nat) (xs : {ys : List Int // ys.length = n}) :
    {ys : List Int // ys.length = complexFactor complex * n} :=
  if h : complex then ⟨dup xs.val,by simp [complexFactor,h,duplicate_length,xs.property]⟩
  else ⟨xs.val,by simp [complexFactor,h,xs.property]⟩

/-- Flattening a vector to a row preserves column-major storage. -/
def replicateResolvedField (_layout : ArrayLayout) (xs : List Int) (n : Nat) :=
  replicateField xs n

def complexResolvedField (complex : Bool) (_layout : ArrayLayout) (_xs : List Int)
    (n : Nat) (repeated : {ys : List Int // ys.length = n}) :
    Except String {ys : List Int // ys.length = complexFactor complex * n} :=
  .ok (expandField complex n repeated)

def normalizeField (_input : Bool) (complex : Bool) (layout : ArrayLayout)
    (xs : List Int) (n : Nat) :
    Except String {ys : List Int // ys.length = complexFactor complex * n} := do
  let repeated ← replicateResolvedField layout xs n
  complexResolvedField complex layout xs n repeated

theorem column_vectors (input complex : Bool) (xs : List Int) (n : Nat) :
    normalizeField input complex .column xs n = normalizeField input complex .row xs n ∧
    (normalizeField input complex .column xs n).map Subtype.val =
      (repTo xs n).map (fun ys => if complex then ys.flatMap (fun x => [x,x]) else ys) := by
  refine ⟨rfl,?_⟩
  rw [← replicateField_source]
  unfold normalizeField replicateResolvedField
  cases replicateField xs n <;> cases complex <;> rfl

/-- Dependent fields package used to keep source phases separate without
changing any numeric data or appealing to a hardware correctness premise. -/
structure BusLogicalFields (aCount bCount outCount : Nat) where
  nBitsA : {ys : List Int // ys.length = aCount}
  binPtA : {ys : List Int // ys.length = aCount}
  typeA : {ys : List Int // ys.length = aCount}
  nBitsB : {ys : List Int // ys.length = bCount}
  binPtB : {ys : List Int // ys.length = bCount}
  typeB : {ys : List Int // ys.length = bCount}
  nBitsOut : {ys : List Int // ys.length = outCount}
  binPtOut : {ys : List Int // ys.length = outCount}
  typeOut : {ys : List Int // ys.length = outCount}

def replicateSourceFields (p : BusLogicalP) :
    Except String (BusLogicalFields p.countA p.countB p.components) := do
  let wa ← replicateResolvedField p.layouts.nBitsA p.nBitsA p.countA
  let ba ← replicateResolvedField p.layouts.binPtA p.binPtA p.countA
  let ta ← replicateResolvedField p.layouts.typeA p.typeA p.countA
  let wb ← replicateResolvedField p.layouts.nBitsB p.nBitsB p.countB
  let bb ← replicateResolvedField p.layouts.binPtB p.binPtB p.countB
  let tb ← replicateResolvedField p.layouts.typeB p.typeB p.countB
  let wo ← replicateResolvedField p.layouts.nBitsOut p.nBitsOut p.components
  let bo ← replicateResolvedField p.layouts.binPtOut p.binPtOut p.components
  let tout ← replicateResolvedField p.layouts.typeOut p.typeOut p.components
  return ⟨wa,ba,ta,wb,bb,tb,wo,bo,tout⟩

def complexSourceFields (p : BusLogicalP)
    (f : BusLogicalFields p.countA p.countB p.components) :
    Except String (BusLogicalFields (complexFactor p.cmplx * p.countA)
      (complexFactor p.cmplx * p.countB) (complexFactor p.cmplx * p.components)) := do
  let wa ← complexResolvedField p.cmplx p.layouts.nBitsA p.nBitsA p.countA f.nBitsA
  let ba ← complexResolvedField p.cmplx p.layouts.binPtA p.binPtA p.countA f.binPtA
  let ta ← complexResolvedField p.cmplx p.layouts.typeA p.typeA p.countA f.typeA
  let wb ← complexResolvedField p.cmplx p.layouts.nBitsB p.nBitsB p.countB f.nBitsB
  let bb ← complexResolvedField p.cmplx p.layouts.binPtB p.binPtB p.countB f.binPtB
  let tb ← complexResolvedField p.cmplx p.layouts.typeB p.typeB p.countB f.typeB
  let wo ← complexResolvedField p.cmplx p.layouts.nBitsOut p.nBitsOut p.components f.nBitsOut
  let bo ← complexResolvedField p.cmplx p.layouts.binPtOut p.binPtOut p.components f.binPtOut
  let tout ← complexResolvedField p.cmplx p.layouts.typeOut p.typeOut p.components f.typeOut
  return ⟨wa,ba,ta,wb,bb,tb,wo,bo,tout⟩

def normalizeSourceFields (p : BusLogicalP) :
    Except String (BusLogicalFields (complexFactor p.cmplx * p.countA)
      (complexFactor p.cmplx * p.countB) (complexFactor p.cmplx * p.components)) := do
  let repeated ← replicateSourceFields p
  complexSourceFields p repeated

/-- A data-only normalization package is sufficient to instantiate the next
phase. No child behavior, output value, or refinement hypothesis is supplied. -/
theorem normalizeSourceFields_eq (p : BusLogicalP)
    (repeated : BusLogicalFields p.countA p.countB p.components)
    (expanded : BusLogicalFields (complexFactor p.cmplx * p.countA)
      (complexFactor p.cmplx * p.countB) (complexFactor p.cmplx * p.components))
    (hr : replicateSourceFields p = .ok repeated)
    (he : complexSourceFields p repeated = .ok expanded) :
    normalizeSourceFields p = .ok expanded := by
  simp [normalizeSourceFields,hr,he,bind,Except.bind]

@[simp] theorem replicateResolvedField_row (xs : List Int) (n : Nat) :
    replicateResolvedField .row xs n = replicateField xs n := by
  rfl

@[simp] theorem complexResolvedField_row (complex : Bool) (xs : List Int)
    (n : Nat) (repeated : {ys : List Int // ys.length = n}) :
    complexResolvedField complex .row xs n repeated = .ok (expandField complex n repeated) := rfl

/-- All nine reshapings precede replication. The result is independent of
the original vector orientation, including mixtures of rows and columns. -/
theorem all_orientations (p : BusLogicalP) (layouts : BusLogicalLayouts) :
    normalizeSourceFields {p with layouts := layouts} = normalizeSourceFields p := rfl

theorem expanded_fields (p : BusLogicalP)
    (r : BusLogicalFields p.countA p.countB p.components)
    (h : replicateSourceFields p = .ok r) :
    normalizeSourceFields p = .ok
      ⟨expandField p.cmplx _ r.nBitsA, expandField p.cmplx _ r.binPtA,
       expandField p.cmplx _ r.typeA, expandField p.cmplx _ r.nBitsB,
       expandField p.cmplx _ r.binPtB, expandField p.cmplx _ r.typeB,
       expandField p.cmplx _ r.nBitsOut, expandField p.cmplx _ r.binPtOut,
       expandField p.cmplx _ r.typeOut⟩ := by
  unfold normalizeSourceFields
  rw [h]
  rfl

def boundedVector (used : Nat) : List Int → List Int → List Int →
    Except String (List BusExpandCheckedLane)
  | [],_,_ => .ok []
  | w::ws,bp::bps,t::ts => do
    if w ≤ 0 then throw "Need non-zero output width!"
    if used + w.toNat > 9007199254740992 then
      throw "Total bus width exceeds the exact integer range for Slice offsets"
    let head ← busExpandDecodeLane w bp t
    let tail ← boundedVector (used + w.toNat) ws bps ts
    return head::tail
  | _,_,_ => .error "Index exceeds the number of array elements"

theorem offset_guard (u : Nat) (w b t : Int) (ws bs ts : List Int) (hw : 0 < w) :
    boundedVector u (w::ws) (b::bs) (t::ts) =
      if u + w.toNat > 2^53 then
        .error "Total bus width exceeds the exact integer range for Slice offsets"
      else do
        let l ← busExpandDecodeLane w b t
        let ls ← boundedVector (u+w.toNat) ws bs ts
        return l::ls := by
  by_cases h : u + w.toNat > 9007199254740992
  · simp [boundedVector,not_le.mpr hw,h]; rfl
  · simp [boundedVector,not_le.mpr hw,h]

private theorem decodeVector_length (used : Nat) (ws bps tags : List Int)
    (ls : List BusExpandCheckedLane)
    (h : boundedVector used ws bps tags = .ok ls) : ls.length = ws.length := by
  induction ws generalizing used bps tags ls with
  | nil => simp [boundedVector] at h; subst ls; rfl
  | cons w ws ih =>
    cases bps with
    | nil => simp [boundedVector] at h
    | cons bp bps =>
      cases tags with
      | nil => simp [boundedVector] at h
      | cons tag tags =>
        by_cases hw : 0 < w
        · rw [offset_guard _ _ _ _ _ _ _ hw] at h
          split at h
          · contradiction
          cases hd : busExpandDecodeLane w bp tag with
          | error e => simp [hd,bind,Except.bind] at h
          | ok l =>
            cases hr : boundedVector (used + w.toNat) ws bps tags with
            | error e => simp [hd,hr,bind,Except.bind] at h
            | ok tail =>
              simp [hd,hr,bind,pure,Except.bind,Except.pure] at h
              subst ls
              simpa using congrArg Nat.succ (ih _ bps tags tail hr)
        · simp [boundedVector,le_of_not_gt hw] at h
          contradiction

def decodeInput (n : Nat) (ws bps tags : {ys : List Int // ys.length = n}) :
    Except String {ls : List BusExpandCheckedLane // ls.length = n} :=
  match h : boundedVector 0 ws.val bps.val tags.val with
  | .error e => .error e
  | .ok ls => .ok ⟨ls,(decodeVector_length _ _ _ _ _ h).trans ws.property⟩

/-- The parent has already excluded discarded divisions and invalid signs. -/
def decodeOperationRow (p : BusLogicalP) (a b : List BusExpandCheckedLane)
    (index : Nat) (w bp tag : Int) :
    Except String CheckedOutput := do
  let some sign := outputSign tag
    | throw "Invalid type_out"
  let _ ← decodeOperation p.operation
  if p.latency < 0 then throw "Logical child: latency must be nonnegative"
  let out ← decodeOutput sign w bp
  let some av := a[index % a.length]?
    | throw "Invalid a_debus port"
  let some bv := b[index % b.length]?
    | throw "Invalid b_debus port"
  if !p.alignBP && av.val.ty.bp != bv.val.ty.bp then
    throw "Logical child: align_bp off requires equal input binary points"
  return out

/-- Once the sign and operation are known, latency is checked independently
of enable, port availability, output width and alignment. -/
theorem negative_latency_row (p : BusLogicalP) (a b : List BusExpandCheckedLane)
    (index : Nat) (w bp tag : Int) (sign : Arith) (op : LogicFn)
    (hs : outputSign tag = some sign) (ho : decodeOperation p.operation = .ok op)
    (hn : p.latency < 0) :
    decodeOperationRow p a b index w bp tag =
      .error "Logical child: latency must be nonnegative" := by
  simp [decodeOperationRow,hs,ho,hn,bind,Except.bind]
  rfl

def decodeOperations (p : BusLogicalP) (a b : List BusExpandCheckedLane) :
    Nat → List Int → List Int → List Int →
    Except String (List CheckedOutput)
  | _,[],_,_ => .ok []
  | index,w::ws,bp::bps,tag::tags => do
      let out ← decodeOperationRow p a b index w bp tag
      let rest ← decodeOperations p a b (index+1) ws bps tags
      return out :: rest
  | _,_,_,_ => .error "Index exceeds the number of array elements"

private theorem decodeOperations_length (p : BusLogicalP) (a b : List BusExpandCheckedLane)
    (index : Nat) (ws bps tags : List Int)
    (out : List CheckedOutput)
    (h : decodeOperations p a b index ws bps tags = .ok out) :
    out.length = ws.length := by
  induction ws generalizing index bps tags out with
  | nil => simp [decodeOperations] at h; subst out; rfl
  | cons w ws ih =>
    cases bps with
    | nil => simp [decodeOperations] at h
    | cons bp bps =>
      cases tags with
      | nil => simp [decodeOperations] at h
      | cons tag tags =>
        cases hd : decodeOperationRow p a b index w bp tag with
        | error e => simp [decodeOperations,hd,bind,Except.bind] at h
        | ok head =>
          cases hr : decodeOperations p a b (index+1) ws bps tags with
          | error e => simp [decodeOperations,hd,hr,bind,Except.bind] at h
          | ok tail =>
            simp [decodeOperations,hd,hr,bind,pure,Except.bind,Except.pure] at h
            subst out
            simpa using congrArg Nat.succ (ih _ bps tags tail hr)

structure BusLogicalChecked where
  a : List BusExpandCheckedLane
  b : List BusExpandCheckedLane
  output : List Ty
  componentCount : Nat
  latency : Nat
  enabled : Bool
  cmplx : Bool
  misc : Bool
  alignBP : Bool
  operation : LogicFn
  aNonempty : 0 < a.length
  bNonempty : 0 < b.length
  outputNonempty : 0 < output.length
  aKept : ∀ l ∈ a, l.val.kind ≠ .ignored
  bKept : ∀ l ∈ b, l.val.kind ≠ .ignored
  outputValid : ∀ ty ∈ output, OutputValid ty
  componentPositive : 0 < componentCount
  outputCount : output.length = complexFactor cmplx * componentCount

inductive BusLogicalResolved where
  | empty
  | configured (config : BusLogicalChecked)

def vectors (p : BusLogicalP) : Bool :=
  vectorShape p.layouts.nBitsA p.nBitsA && vectorShape p.layouts.binPtA p.binPtA &&
  vectorShape p.layouts.typeA p.typeA && vectorShape p.layouts.nBitsB p.nBitsB &&
  vectorShape p.layouts.binPtB p.binPtB && vectorShape p.layouts.typeB p.typeB &&
  vectorShape p.layouts.nBitsOut p.nBitsOut && vectorShape p.layouts.binPtOut p.binPtOut &&
  vectorShape p.layouts.typeOut p.typeOut

def scanCodes (name : String) (allowed : List Int) : Nat → List Int → Except String Unit
  | _, [] => .ok ()
  | i, x::xs => if x ∈ allowed then scanCodes name allowed (i+1) xs
                 else .error s!"Invalid {name} at lane {i}: {x}"

def checkCodes (name : String) (allowed xs : List Int) := scanCodes name allowed 1 xs

theorem first_invalid (name : String) (allowed pre post : List Int) (x : Int)
    (ok : ∀ y ∈ pre, y ∈ allowed) (bad : x ∉ allowed) :
    checkCodes name allowed (pre ++ x::post) =
      .error s!"Invalid {name} at lane {pre.length+1}: {x}" := by
  suffices ∀ i, scanCodes name allowed i (pre ++ x::post) =
      .error s!"Invalid {name} at lane {pre.length+i}: {x}" from this 1
  induction pre with
  | nil => simp [scanCodes,bad]
  | cons a pre ih =>
    intro i
    simp [scanCodes,ok a (by simp),ih (fun y hy => ok y (by simp [hy])),
      Nat.add_assoc,Nat.add_comm 1]

def validate (p : BusLogicalP) : Except String Unit := do
  if !vectors p then throw "Lane descriptors must be nonempty vectors"
  checkCodes "type_a" [0,1,2] p.typeA
  checkCodes "type_b" [0,1,2] p.typeB
  checkCodes "type_out" [0,1] p.typeOut
  if p.conflictingSizes then throw "conflicting component sizes"
  if p.countOut > p.components then throw "more output components than inputs"
  return ()

def early (p : BusLogicalP) := p.nBitsA.isEmpty || p.nBitsB.isEmpty

/-- Parent validation and normalization are complete before either cache probe. -/
def prepare (p : BusLogicalP) : Except String Unit := do
  if early p then return ()
  validate p
  let _ ← normalizeSourceFields p
  return ()

def busLogicalResolve (p : BusLogicalP) : Except String BusLogicalResolved := do
  if hempty : p.nBitsA.isEmpty || p.nBitsB.isEmpty then return .empty
  else
    validate p
    let fields ← normalizeSourceFields p
    let a ← decodeInput (complexFactor p.cmplx * p.countA)
      fields.nBitsA fields.binPtA fields.typeA
    let b ← decodeInput (complexFactor p.cmplx * p.countB)
      fields.nBitsB fields.binPtB fields.typeB
    if p.en && p.components > 9007199254740992 then
      throw "Total bus width exceeds the exact integer range for Slice offsets"
    match houts : decodeOperations {p with layouts := {}} a.val b.val 0
        fields.nBitsOut.val fields.binPtOut.val fields.typeOut.val with
    | .error e => .error e
    | .ok outs => do
      let op ← decodeOperation p.operation
      if ha : ∀ l ∈ a.val, l.val.kind ≠ .ignored then
        if hb : ∀ l ∈ b.val, l.val.kind ≠ .ignored then
          have hna : 0 < p.countA := by
            have hw : p.nBitsA.isEmpty = false := by
              cases h : p.nBitsA.isEmpty <;> simp_all
            have hwn := arrayLength_positive p.layouts.nBitsA p.nBitsA hw
            exact lt_of_lt_of_le hwn (Nat.le_max_left _ _)
          have hnb : 0 < p.countB := by
            have hw : p.nBitsB.isEmpty = false := by
              cases h : p.nBitsB.isEmpty <;> simp_all
            have hwn := arrayLength_positive p.layouts.nBitsB p.nBitsB hw
            exact lt_of_lt_of_le hwn (Nat.le_max_left _ _)
          have hn : 0 < p.components := lt_of_lt_of_le hna (Nat.le_max_left _ _)
          have ho : outs.length = complexFactor p.cmplx * p.components :=
            (decodeOperations_length {p with layouts := {}} a.val b.val 0 _ _ _ outs houts).trans fields.nBitsOut.property
          return .configured {
            a := a.val, b := b.val, output := outs.map Subtype.val,
            componentCount := p.components, latency := p.latency.toNat,
            enabled := p.en, cmplx := p.cmplx, misc := p.misc, alignBP := p.alignBP,
            operation := op,
            aNonempty := by rw [a.property]; exact Nat.mul_pos (complexFactor_positive _) hna,
            bNonempty := by rw [b.property]; exact Nat.mul_pos (complexFactor_positive _) hnb,
            outputNonempty := by simp only [List.length_map,ho]; exact Nat.mul_pos (complexFactor_positive _) hn,
            aKept := ha, bKept := hb,
            outputValid := by
              intro ty hty
              obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hty
              exact t.property,
            componentPositive := hn,
            outputCount := by simpa using ho }
        else throw "Invalid b_debus port"
      else throw "Invalid a_debus port"

/-- Exhaustive result partition for every represented resolved raw configuration;
no data output, child correctness, or implementation/spec equality is assumed. -/
theorem configuration_partition (p : BusLogicalP) :
    (∃ error, busLogicalResolve p = .error error) ∨
    busLogicalResolve p = .ok .empty ∨
    ∃ config, busLogicalResolve p = .ok (.configured config) := by
  cases h : busLogicalResolve p with
  | error e => exact Or.inl ⟨e,rfl⟩
  | ok r =>
    cases r with
    | empty => exact Or.inr (Or.inl rfl)
    | configured c => exact Or.inr (Or.inr ⟨c,rfl⟩)

theorem empty_precedes_all_checks (p : BusLogicalP)
    (h : p.nBitsA = [] ∨ p.nBitsB = []) : busLogicalResolve p = .ok .empty := by
  rcases h with h | h <;> simp [busLogicalResolve,h,pure,Except.pure]

theorem library_default_empty : busLogicalResolve libraryDefaults = .ok .empty := by
  apply empty_precedes_all_checks
  exact Or.inl rfl

set_option maxRecDepth 10000 in
/-- The initializer fallback is a concrete productive configuration, distinct
from the empty library instance: eight complex components give sixteen physical
Logical instructions, while the enable bus still has eight divisions. -/
theorem initializer_defaults_productive :
    ∃ c : BusLogicalChecked,
      busLogicalResolve initializerDefaults = .ok (.configured c) ∧
      c.componentCount = 8 ∧ c.a.length = 16 ∧ c.b.length = 16 ∧
      c.output.length = 16 ∧ c.latency = 1 ∧ c.operation = .and ∧
      c.cmplx = true ∧ c.enabled = true ∧ c.misc = true ∧ c.alignBP = false := by
  let summary (c : BusLogicalChecked) :=
    c.componentCount == 8 && c.a.length == 16 && c.b.length == 16 &&
      c.output.length == 16 && c.latency == 1 && c.operation == LogicFn.and &&
      c.cmplx && c.enabled && c.misc && !c.alignBP
  have hs : (match busLogicalResolve initializerDefaults with
      | .ok (.configured c) => summary c
      | _ => false) = true := by
    simp [busLogicalResolve,validate,initializerDefaults,BusLogicalP.conflictingSizes,
      BusLogicalP.lengths,List.eraseDups_cons,BusLogicalP.countOut,
      arrayLength,BusLogicalP.countA,BusLogicalP.countB,BusLogicalP.components]
    rfl
  cases h : busLogicalResolve initializerDefaults with
  | error e => simp [h] at hs
  | ok r =>
    cases r with
    | empty => simp [h] at hs
    | configured c =>
      refine ⟨c,rfl,?_⟩
      simpa [h,summary,and_assoc] using hs


theorem validation_error (p : BusLogicalP) (msg : String) (h : early p = false)
    (hv : validate p = .error msg) :
    busLogicalResolve p = .error msg ∧ prepare p = .error msg := by
  unfold early at h
  simp [prepare,early,busLogicalResolve,h,hv,bind,Except.bind]

theorem nonvector_rejected (p : BusLogicalP) (h : early p = false) (hv : vectors p = false) :
    busLogicalResolve p = .error "Lane descriptors must be nonempty vectors" := by
  apply (validation_error p _ h _).1
  simp [validate,hv]; rfl

theorem input_a_rejected (p : BusLogicalP) (msg : String) (h : early p = false)
    (v : vectors p = true) (bad : checkCodes "type_a" [0,1,2] p.typeA = .error msg) :
    busLogicalResolve p = .error msg ∧ prepare p = .error msg := by
  apply validation_error p _ h
  simp [validate,v,bad,bind,Except.bind]

theorem input_b_rejected (p : BusLogicalP) (msg : String) (h : early p = false)
    (v : vectors p = true) (a : checkCodes "type_a" [0,1,2] p.typeA = .ok ())
    (bad : checkCodes "type_b" [0,1,2] p.typeB = .error msg) :
    busLogicalResolve p = .error msg ∧ prepare p = .error msg := by
  apply validation_error p _ h
  simp [validate,v,a,bad,bind,Except.bind]

theorem output_rejected (p : BusLogicalP) (msg : String) (h : early p = false)
    (v : vectors p = true) (a : checkCodes "type_a" [0,1,2] p.typeA = .ok ())
    (b : checkCodes "type_b" [0,1,2] p.typeB = .ok ())
    (bad : checkCodes "type_out" [0,1] p.typeOut = .error msg) :
    busLogicalResolve p = .error msg ∧ prepare p = .error msg := by
  apply validation_error p _ h
  simp [validate,v,a,b,bad,bind,Except.bind]

theorem code_check_iff (name : String) (allowed xs : List Int) :
    checkCodes name allowed xs = .ok () ↔ ∀ x ∈ xs, x ∈ allowed := by
  unfold checkCodes
  generalize 1 = i
  induction xs generalizing i with
  | nil => simp [scanCodes]
  | cons x xs ih =>
    by_cases h : x ∈ allowed <;> simp [scanCodes,h,ih]

def validDescriptors (p : BusLogicalP) : Prop :=
  vectors p = true ∧ (∀ x ∈ p.typeA, x ∈ ([0,1,2] : List Int)) ∧
    (∀ x ∈ p.typeB, x ∈ ([0,1,2] : List Int)) ∧ (∀ x ∈ p.typeOut, x ∈ ([0,1] : List Int))

theorem sizes_checked (p : BusLogicalP) (v : validDescriptors p) :
    validate p = if p.conflictingSizes then .error "conflicting component sizes"
      else if p.countOut > p.components then .error "more output components than inputs"
      else .ok () := by
  obtain ⟨hv,a,b,o⟩ := v
  simp [validate,hv,(code_check_iff "type_a" _ _).2 a,(code_check_iff "type_b" _ _).2 b,
    (code_check_iff "type_out" _ _).2 o,bind,Except.bind,pure,Except.pure]
  split_ifs <;> rfl

private theorem negative_operations (p : BusLogicalP) (a b : List BusExpandCheckedLane)
    (ws bps tags : List Int) (hn : p.latency < 0) (hw : 0 < ws.length) :
    ∃ msg, decodeOperations p a b 0 ws bps tags = .error msg := by
  cases ws with
  | nil => simp at hw
  | cons w ws =>
    cases bps with
    | nil => exact ⟨_,rfl⟩
    | cons bp bps =>
      cases tags with
      | nil => exact ⟨_,rfl⟩
      | cons tag tags =>
        have he : ∃ msg, decodeOperationRow p a b 0 w bp tag = .error msg := by
          cases hs : outputSign tag with
          | none => simp [decodeOperationRow,hs]; exact ⟨_,rfl⟩
          | some sign =>
            cases ho : decodeOperation p.operation with
            | error msg => exact ⟨msg,by simp [decodeOperationRow,hs,ho,bind,Except.bind]⟩
            | ok op => exact ⟨_,negative_latency_row p a b _ _ _ _ _ _ hs ho hn⟩
        obtain ⟨msg,h⟩ := he
        exact ⟨msg,by simp [decodeOperations,h,bind,Except.bind]⟩

/-- Any nonempty call with negative latency fails. Earlier diagnostics
retain their precedence, including descriptor and expander errors. -/
theorem negative_latency_rejected (p : BusLogicalP) (h : early p = false)
    (hn : p.latency < 0) : ∃ msg, busLogicalResolve p = .error msg := by
  have ha : p.nBitsA.isEmpty = false := (Bool.or_eq_false_iff.mp h).1
  have hw : 0 < p.components := lt_of_lt_of_le (arrayLength_positive _ _ ha)
    (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  unfold early at h
  simp only [busLogicalResolve,h,Bool.false_eq_true,↓reduceDIte,bind,Except.bind]
  cases validate p with
  | error msg => exact ⟨msg,rfl⟩
  | ok u =>
    cases normalizeSourceFields p with
    | error msg => exact ⟨msg,rfl⟩
    | ok f =>
      dsimp only
      cases decodeInput _ f.nBitsA f.binPtA f.typeA with
      | error msg => exact ⟨msg,rfl⟩
      | ok a =>
        cases decodeInput _ f.nBitsB f.binPtB f.typeB with
        | error msg => exact ⟨msg,rfl⟩
        | ok b =>
          obtain ⟨msg,he⟩ := negative_operations {p with layouts := {}} a.val b.val
            f.nBitsOut.val f.binPtOut.val f.typeOut.val hn
            (by rw [f.nBitsOut.property]; exact Nat.mul_pos (complexFactor_positive _) hw)
          dsimp only
          split
          · exact ⟨_,rfl⟩
          · refine ⟨msg,?_⟩
            split
            · rename_i e hdec
              rw [he] at hdec
              cases hdec
              rfl
            · rename_i outs hdec
              rw [he] at hdec
              contradiction

set_option maxRecDepth 10000 in
theorem minus_one_both_modes :
    busLogicalResolve {initializerDefaults with latency := -1, en := false} =
        .error "Logical child: latency must be nonnegative" ∧
    busLogicalResolve {initializerDefaults with latency := -1, en := true} =
        .error "Logical child: latency must be nonnegative" := by
  simp [busLogicalResolve,validate,initializerDefaults,BusLogicalP.conflictingSizes,
    BusLogicalP.lengths,List.eraseDups_cons,BusLogicalP.countOut,
    arrayLength,BusLogicalP.countA,BusLogicalP.countB,BusLogicalP.components]
  exact ⟨rfl,rfl⟩

end Casper.BusLogical
