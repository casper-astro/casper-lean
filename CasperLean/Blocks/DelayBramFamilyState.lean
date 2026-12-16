import CasperLean.Blocks.DelayBramFamilyContract

namespace Casper.DelayBram

open Casper.HW Casper.Blocks

/-- The exact port streams passed by the generated enabled netlist to its RAM.
This uses the executable counter stream, not the reference address function. -/
def enabledRamInputs (D L : ℕ) (ins : Inputs) (T : ℕ) : Inputs :=
  #[delayBramEnabledCounterStream D L ins T,delayBramEnabledInputStream ins T 0,
    delayBramEnabledInputStream ins T 1,delayBramEnabledInputStream ins T 1]

def syncRamInputs (D L : ℕ) (ins : Inputs) (T : ℕ) : Inputs :=
  #[delayBramCounterStream D L T,delayBramInputStream ins T,delayBramWriteStream T]

/-- The drawn wiring and independently specified address schedule agree.
This connects the reference RAM states to the actual generated child inputs. -/
theorem ram_inputs_composition (D L T : ℕ) (hD : L+1 < D) (ins : Inputs) :
    enabledRamInputs D L ins T = optionalRamInputs D L true ins T ∧
    syncRamInputs D L ins T = optionalRamInputs D L false ins T := by
  constructor
  · rw [enabledRamInputs,optional_enabled_counter D L T hD ins]
    rfl
  · rw [syncRamInputs,optional_sync_counter D L T hD ins]
    rfl

/-- Complete all-optional state refinement at each RAM cycle. The physical
array has its declared depth; every address equals the independent last-write
memory, and the held read equals the independent read-before-write observation. -/
theorem ram_state_contract (D L T t : ℕ) (gated : Bool) (ins : Inputs) :
    let ramIns := optionalRamInputs D L gated ins T
    let depth := 2^delayBramBitwidth D
    (spramState depth gated ramIns t).1.size = depth ∧
    (∀ j, (spramState depth gated ramIns t).1.getD j 0 =
      optionalMemory depth gated ramIns t j) ∧
    (spramState depth gated ramIns t).2 = optionalRead depth gated ramIns t := by
  dsimp only
  exact ⟨optional_ram_size _ _ _ _,fun j => optional_memory_refinement _ _ _ _ j,
    optional_read_refinement _ _ _ _⟩

theorem ram_initial (D L T : ℕ) (gated : Bool) (ins : Inputs) :
    let ramIns := optionalRamInputs D L gated ins T
    spramState (2^delayBramBitwidth D) gated ramIns 0 =
      (Array.replicate (2^delayBramBitwidth D) 0,some ⟨spramInitialTy ramIns,0⟩) := rfl

/-- Source-level RAM transition with read-before-write and missing-input
priority. `spramAdvance` is the primitive's executable transition; its refinement
to functional memory and read observations is proved in ram_state_contract. -/
theorem ram_transition (D L T t : ℕ) (gated : Bool) (ins : Inputs) :
    let ramIns := optionalRamInputs D L gated ins T
    spramState (2^delayBramBitwidth D) gated ramIns (t+1) =
      spramAdvance (2^delayBramBitwidth D) gated ramIns t
        (spramState (2^delayBramBitwidth D) gated ramIns t) := rfl

theorem enabled_ram_inputs_legal (D L T : ℕ) (hD : L+1 < D)
    (ins : Inputs) (ty : Ty) (data : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, sample ins 0 s = some ⟨ty,data s⟩)
    (he : ∀ s ≤ T, sample ins 1 s =
      some ⟨{w:=1,bool:=true},if en s then 1 else 0⟩) :
    SpramEnabledRingInputs (D-L) T (enabledRamInputs D L ins T)
      ty data {w:=delayBramBitwidth D} en := by
  constructor
  · intro s hs
    simpa [enabledRamInputs] using
      delayBramEnabledCounterStream_value D L T s hD ins en he hs
  · intro s hs
    simpa [enabledRamInputs,sample,delayBramEnabledInputStream_value ins T 0 s hs] using hx s hs
  · intro s hs
    simpa [enabledRamInputs,sample,delayBramEnabledInputStream_value ins T 1 s hs] using he s hs
  · intro s hs
    simpa [enabledRamInputs,sample,delayBramEnabledInputStream_value ins T 1 s hs] using he s hs

/-- The complete physical RAM array, not just its current output, follows the
enabled cyclic update law for every finite legal input history. -/
theorem enabled_memory_contract (D L T t : ℕ) (hD : L+1 < D) (ht : t ≤ T+1)
    (ins : Inputs) (ty : Ty) (data : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, sample ins 0 s = some ⟨ty,data s⟩)
    (he : ∀ s ≤ T, sample ins 1 s =
      some ⟨{w:=1,bool:=true},if en s then 1 else 0⟩) :
    (spramState (2^delayBramBitwidth D) true (enabledRamInputs D L ins T) t).1 =
      spramEnabledMemory (2^delayBramBitwidth D) (D-L) data en t := by
  exact spramState_enabled_ring_memory _ _ T (by omega)
    (le_trans (Nat.sub_le D L) (delayBramBitwidth_fits D)) _ ty data _ en
    (enabled_ram_inputs_legal D L T hD ins ty data en hx he) t ht

/-- Every used physical slot has an independently identified input-history
age. The current read slot is oldest; following slots are successively newer. -/
theorem enabled_memory_slots (D L T t j : ℕ) (hD : L+1 < D)
    (ht : t ≤ T+1) (hj : j < D-L)
    (ins : Inputs) (ty : Ty) (data : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, sample ins 0 s = some ⟨ty,data s⟩)
    (he : ∀ s ≤ T, sample ins 1 s =
      some ⟨{w:=1,bool:=true},if en s then 1 else 0⟩) :
    (spramState (2^delayBramBitwidth D) true (enabledRamInputs D L ins T) t).1[(enabledCount en t+j)%(D-L)]! =
      historySpec (D-L-j) 0 data en t := by
  rw [enabled_memory_contract D L T t hD ht ins ty data en hx he,
    spramEnabledMemory_slot _ _ (by omega)
      (le_trans (Nat.sub_le D L) (delayBramBitwidth_fits D)) data en t j hj,
    historySpec_pipeline]

/-- The RAM's held read adds one enabled stage to the R-word physical ring. -/
theorem enabled_read_contract (D L T t : ℕ) (hD : L+1 < D) (ht : t ≤ T+1)
    (ins : Inputs) (ty : Ty) (data : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, sample ins 0 s = some ⟨ty,data s⟩)
    (he : ∀ s ≤ T, sample ins 1 s =
      some ⟨{w:=1,bool:=true},if en s then 1 else 0⟩) :
    (spramState (2^delayBramBitwidth D) true (enabledRamInputs D L ins T) t).2 =
      some ⟨ty,historySpec (D-L+1) 0 data en t⟩ := by
  rw [historySpec_pipeline]
  exact spramState_enabled_ring_read _ _ T (by omega)
    (le_trans (Nat.sub_le D L) (delayBramBitwidth_fits D)) _ ty data _ en
    (enabled_ram_inputs_legal D L T hD ins ty data en hx he) t ht

/-- Every generated explicit register stage is proved, not only the terminal
output. Stage zero here is the registered RAM output; k counts added delays. -/
theorem enabled_stage_contract (D L k T t : ℕ) (hD : L+1 < D)
    (ins : Inputs) (ty : Ty) (data : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, sample ins 0 s = some ⟨ty,data s⟩)
    (he : ∀ s ≤ T, sample ins 1 s =
      some ⟨{w:=1,bool:=true},if en s then 1 else 0⟩) (ht : t ≤ T) :
    (delayBramEnabledStageStream D L ins T k)[t]?.getD none =
      some ⟨ty,historySpec (k+(D-L+1)) 0 data en t⟩ := by
  rw [delayBramEnabledStageStream_value D L k T t hD ins ty data en hx he ht,
    enabledPipeline_append,historySpec_pipeline]

/-- Every modeled memory/read/register state starts at zero, independently of
the initial data payload or future stalls. -/
theorem enabled_stage_initial (D L k T : ℕ) (hD : L+1 < D)
    (ins : Inputs) (ty : Ty) (data : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, sample ins 0 s = some ⟨ty,data s⟩)
    (he : ∀ s ≤ T, sample ins 1 s =
      some ⟨{w:=1,bool:=true},if en s then 1 else 0⟩) :
    (delayBramEnabledStageStream D L ins T k)[0]?.getD none = some ⟨ty,0⟩ := by
  rw [enabled_stage_contract D L k T 0 hD ins ty data en hx he (by omega),
    historySpec_initial _ (by omega)]

end Casper.DelayBram


namespace Casper.DelayBram.Mask
open Casper.HW Casper.Blocks

/-- Evaluated numeric values are exact, after the MATLAB class conversion.
Char array elements are UTF-16 code units. Dimensions are MATLAB size vectors. -/
inductive Kind
  | double | single | logical | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64 | char
  deriving DecidableEq

def className : Kind → String
  | .double => "double" | .single => "single" | .logical => "logical"
  | .int8 => "int8" | .uint8 => "uint8" | .int16 => "int16" | .uint16 => "uint16"
  | .int32 => "int32" | .uint32 => "uint32" | .int64 => "int64" | .uint64 => "uint64"
  | .char => "char"

inductive Part
  | finite (q : ℚ) | posInf | negInf | nan
  deriving DecidableEq

abbrev Number := Part × Part

def num (z : ℤ) : Number := (.finite z, .finite 0)

inductive Value
  | array (kind : Kind) (shape : List ℕ) (data : List Number) (complex : Bool := false)
  | chars (s : String)
  | cell (shape : List ℕ) (data : List Value)

def scalar (k : Kind) (z : ℤ) := Value.array k [1,1] [num z]
def double := scalar .double
def logical (b : Bool) := scalar .logical (if b then 1 else 0)
def nan := Value.array .double [1,1] [(.nan,.finite 0)]
def utf16 (s : String) : List ℕ := s.toList.flatMap fun c =>
  let n := c.toNat
  if n < 65536 then [n] else [55296 + (n-65536)/1024, 56320 + (n-65536)%1024]

def text := Value.chars

abbrev Args := List Value

def row (xs : Args) := Value.cell [1,xs.length] xs

/-- Length-delimited preorder. A cell boundary, arity and dimensions are
recorded even when empty. Storage complexity is immaterial to equality. -/
inductive Token
  | data (cls : Option Kind) (shape : List ℕ) (xs : List Number)
  | cells (shape : List ℕ) (arity : ℕ)
  deriving DecidableEq

mutual
def snapshot (strict : Bool) : Value → List Token
  | .array k dims xs _ => [.data (if strict then some k else none) dims xs]
  | .chars s =>
    let units := utf16 s
    [.data (if strict then some .char else none) (if units.isEmpty then [0,0] else [1,units.length])
      (units.map fun n => num n)]
  | .cell dims xs => .cells dims xs.length :: snapshots strict xs
def snapshots (strict : Bool) : List Value → List Token
  | [] => []
  | x :: xs => snapshot strict x ++ snapshots strict xs
end

theorem snapshots_eq (strict : Bool) (xs : Args) :
    snapshots strict xs = xs.flatMap (snapshot strict) := by
  induction xs <;> simp [snapshots, *]

def hasNaN : Token → Bool
  | .cells .. => false
  | .data _ _ xs => xs.any fun x => decide (x.1 = .nan ∨ x.2 = .nan)

def isequaln (a b : Value) := decide (snapshot false a = snapshot false b)
def isequal (a b : Value) := isequaln a b && !(snapshot false a).any hasNaN
def sameValues (a b : Value) := decide (snapshot true a = snapshot true b)

theorem array_snapshot (k j : Kind) (d e : List ℕ) (x y : List Number) (b c : Bool) :
    sameValues (.array k d x b) (.array j e y c) = true ↔ k = j ∧ d = e ∧ x = y := by
  simp [sameValues,snapshot]

theorem numeric_equality (k j : Kind) (d e : List ℕ) (x y : List Number) (b c : Bool) :
    isequaln (.array k d x b) (.array j e y c) = true ↔ d = e ∧ x = y := by
  simp [isequaln,snapshot]

theorem numeric_exact (k j : Kind) (d e : List ℕ) (x y : List Number) (b c : Bool) :
    isequal (.array k d x b) (.array j e y c) = true ↔
    (d = e ∧ x = y) ∧ ∀ v ∈ x, v.1 ≠ .nan ∧ v.2 ≠ .nan := by
  simp [isequal,isequaln,snapshot,hasNaN]

theorem cell_snapshot (strict : Bool) (dims : List ℕ) (xs : Args) :
    snapshot strict (.cell dims xs) =
      .cells dims xs.length :: xs.flatMap (snapshot strict) := by rw [snapshot,snapshots_eq]

theorem cell_equality (dims ds : List ℕ) (xs ys : Args) :
    sameValues (.cell dims xs) (.cell ds ys) = true ↔
      dims = ds ∧ xs.length = ys.length ∧ xs.flatMap (snapshot true) = ys.flatMap (snapshot true) := by
  simp [sameValues,snapshot,snapshots_eq,and_assoc]

theorem nested_change (pre post : Args) (dims : List ℕ) (x y : Value) :
    sameValues (.cell dims (pre ++ x :: post)) (.cell dims (pre ++ y :: post)) =
      sameValues x y := by
  simp [sameValues,snapshot,snapshots_eq]

theorem utf16_exact (s : String) :
    utf16 s = s.toList.flatMap (fun c =>
      if c.toNat < 65536 then [c.toNat] else
        [55296 + (c.toNat-65536)/1024,56320 + (c.toNat-65536)%1024]) := rfl

theorem char_units (s : String) (strict : Bool) :
    snapshot strict (text s) = snapshot strict (.array .char (if (utf16 s).isEmpty then [0,0] else [1,(utf16 s).length])
      ((utf16 s).map fun n => num n) false) := rfl

theorem equality_examples :
    utf16 "𝄞" = [55348,56606] ∧
    isequal (text "𝄞") (.array .uint16 [1,2] [num 55348,num 56606]) = true ∧
    isequal nan nan = false ∧ isequaln nan nan = true ∧
    sameValues nan nan = true ∧
    sameValues (row [scalar .int8 1]) (row [double 1]) = false ∧
    isequal (.array .single [1,1] [num 1] true) (logical true) = true ∧
    sameValues (text "") (.array .char [0,2] []) = false ∧
    isequal (.cell [2,0] []) (.cell [0,2] []) = false := by decide

def defaults : Args :=
  [text "DelayLen",double 0,text "bram_latency",double 2,text "use_dsp48",text "off",
   text "async",text "off",text "block_version",double 5]

def callback (d l dsp a : Value) : Args :=
  [text "DelayLen",d,text "bram_latency",l,text "use_dsp48",dsp,text "async",a]

/-- A character-vector name has a fast String representation. Explicit
UTF-16 arrays use the same typed character comparison as snapshots. -/
def named (v : Value) (key : String) :=
  match v with
  | .chars s => s == key
  | _ => sameValues v (text key)

theorem named_exact (s k : String) : named (text s) k = true ↔ s = k := by
  simp [named,text]

def first (key : String) : Args → Option Value
  | k :: v :: rest => if named k key then some v else first key rest
  | _ => none

/- Search actual serialized name/value pairs. Only the first defaults cell
is expanded, only after every explicit name has been checked. -/
mutual
def lookup (key : String) : List Value → Value
  | [] | [_] => nan
  | k :: v :: rest =>
    if named k key then v
    else if named k "defaults" then
      (first key rest).getD (lookupCell key v)
    else lookup key rest
def lookupCell (key : String) : Value → Value
  | .cell _ xs => lookup key xs
  | _ => nan
end

def getVar (key : String) (a : Args) := lookup key (text "defaults" :: row defaults :: a)

theorem first_pair (name : String) (k v : Value) (xs : Args) :
    first name (k::v::xs) =
      if named k name then some v else first name xs := rfl

theorem defaults_recursive (q : String) (ds : List ℕ) (inner outer : Args)
    (hne : named (text "defaults") q = false) :
    lookup q (text "defaults" :: .cell ds inner :: outer) =
      (first q outer).getD (lookup q inner) := by
  rw [lookup, hne]
  simp [named,text,lookupCell]

/-- Explicit arrays match the same names as character vectors, including
surrogate pairs. Both the char class and the row shape are required. -/
theorem named_array_iff (k : Kind) (dims : List ℕ) (data : List Number) (b : Bool) (key : String) :
    named (.array k dims data b) key = true ↔
      k = .char ∧ dims = (if (utf16 key).isEmpty then [0,0] else [1,(utf16 key).length]) ∧
      data = (utf16 key).map (fun n => num n) := by
  simp [named,sameValues,snapshot,text]

theorem getVar_char (key : String) (v : Value) (xs : Args) (hne : key ≠ "defaults") :
    getVar key (.array .char (if (utf16 key).isEmpty then [0,0] else [1,(utf16 key).length])
      ((utf16 key).map (fun n => num n)) false :: v :: xs) = v := by
  rw [getVar,row,defaults_recursive key _ _ _ (by simp [named,text,Ne.symm hne]),first,
    ite_eq_left ((named_array_iff ..).mpr ⟨rfl,rfl,rfl⟩)]
  rfl

theorem first_wins (q : String) (v : Value) (xs : Args) :
    lookup q (text q :: v :: xs) = v := by rw [lookup]; simp [named,text]

theorem lookup_step (q : String) (k v : Value) (xs : Args)
    (h : named k q = false) (hd : named k "defaults" = false) :
    lookup q (k :: v :: xs) = lookup q xs := by rw [lookup,h,hd]; rfl

theorem parameter_order (d l dsp a : Value) :
    callback d l dsp a = [text "DelayLen",d,text "bram_latency",l,
      text "use_dsp48",dsp,text "async",a] ∧
    getVar "DelayLen" (callback d l dsp a) = d ∧
    getVar "bram_latency" (callback d l dsp a) = l ∧
    getVar "use_dsp48" (callback d l dsp a) = dsp ∧
    getVar "async" (callback d l dsp a) = a := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem defaults_exact :
    defaults = [text "DelayLen",double 0,text "bram_latency",double 2,
      text "use_dsp48",text "off",text "async",text "off",text "block_version",double 5] ∧
    getVar "DelayLen" [] = double 0 ∧ getVar "bram_latency" [] = double 2 ∧
    getVar "use_dsp48" [] = text "off" ∧ getVar "async" [] = text "off" ∧
    getVar "block_version" [] = double 5 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩


def integer : Value → Option ℤ
  | .array k [1,1] [(.finite q,.finite i)] false =>
    if k ≠ .char ∧ i = 0 ∧ q.den = 1 then some q.num else none
  | _ => none

theorem integer_exact (v : Value) (z : ℤ) :
    integer v = some z ↔ ∃ k q, k ≠ Kind.char ∧ (q : ℚ).den = 1 ∧ q.num = z ∧
      v = .array k [1,1] [(.finite q,.finite 0)] false := by
  constructor
  · unfold integer
    split
    · next k q i =>
        split
        · next h => intro hz; exact ⟨k,q,h.1,h.2.2,Option.some.inj hz,by rw [h.2.1]⟩
        · simp
    · simp
  · rintro ⟨k,q,hk,hq,rfl,rfl⟩
    simp [integer,hk,hq]

def kindOf : Value → String
  | .array k .. => className k
  | .cell .. => "cell"
  | .chars _ => "char"

/-- Normalized zero-depth latency is a don't-care. The key keeps the raw value. -/
def validate (d l : Value) (dsp a : Bool) : Except String Config :=
  match integer d with
  | none => .error addressError
  | some n =>
    if n < 0 ∨ flint < n then .error addressError
    else if n = 0 then .ok ⟨0,0,dsp,a⟩
    else match integer l with
      | none => .error latencyError
      | some m =>
        if m < 1 ∨ flint < m then .error latencyError
        else if addressCount n m = 0 then .error sourceError
        else .ok ⟨n,m,dsp,a⟩

def resolve (xs : Args) :=
  validate (getVar "DelayLen" xs) (getVar "bram_latency" xs)
    (sameValues (getVar "use_dsp48" xs) (text "on"))
    (sameValues (getVar "async" xs) (text "on"))

theorem validation_exact (d l : Value) (dsp a : Bool) (p : Config) :
    validate d l dsp a = .ok p ↔
      (integer d = some 0 ∧ p = ⟨0,0,dsp,a⟩) ∨
      (integer d = some p.delayLen ∧ integer l = some p.bramLatency ∧
        p.useDsp48 = dsp ∧ p.async = a ∧ HasOutput p) := by
  unfold validate HasOutput addressCount flint
  cases p
  cases integer d <;> cases integer l <;> dsimp only
  all_goals (try split_ifs) <;> simp <;> grind

theorem accepted_typed (xs : Args) (p : Config) (h : resolve xs = .ok p) :
    p.delayLen = 0 ∨ HasOutput p := by
  rcases (validation_exact _ _ _ _ _).mp h with ⟨_,rfl⟩ | ⟨_,_,_,_,hp⟩
  · exact .inl rfl
  · exact .inr hp

theorem validation_order (d l : Value) (dsp a : Bool) :
    validate d l dsp a =
      match integer d with
      | none => .error addressError
      | some n =>
        if n < 0 ∨ 2^53 < n then .error addressError
        else if n = 0 then .ok ⟨0,0,dsp,a⟩
        else match integer l with
          | none => .error latencyError
          | some m =>
            if m < 1 ∨ 2^53 < m then .error latencyError
            else if n-m < 2 then .error sourceError
            else .ok ⟨n,m,dsp,a⟩ := by
  unfold validate addressCount flint
  cases integer d <;> cases integer l <;> dsimp only
  all_goals split_ifs <;> first | rfl | omega

theorem resolve_callback (d l dsp a : Value) :
    resolve (callback d l dsp a) =
      validate d l (sameValues dsp (text "on")) (sameValues a (text "on")) := by
  obtain ⟨_,hd,hl,hb,ha⟩ := parameter_order d l dsp a
  rw [resolve,hd,hl,hb,ha]

/-- The class strings refer to the original operands, even for logical masks. -/
def timing (xs : Args) (p : Config) : Value :=
  if p.delayLen > 0 then
    row [.array .double [1,2] [num p.delayLen,num p.bramLatency],
         text (kindOf (getVar "DelayLen" xs)),text (kindOf (getVar "bram_latency" xs))]
  else double 0

def stateArgs (xs : Args) (tap : Bool) (p : Config) : Args :=
  [text "defaults",row defaults,text "tap_child",logical tap] ++ xs ++
    [text "exact_bram_timing",timing xs p]

theorem timing_exact (xs : Args) (p : Config) :
    timing xs p =
      if p.delayLen > 0 then
        .cell [1,3] [.array .double [1,2] [num p.delayLen,num p.bramLatency] false,
          text (kindOf (getVar "DelayLen" xs)),text (kindOf (getVar "bram_latency" xs))]
      else .array .double [1,1] [num 0] false := rfl

theorem key_exact (xs : Args) (tap : Bool) (p : Config) :
    stateArgs xs tap p =
      [text "defaults",.cell [1,10] defaults,text "tap_child",scalar .logical (if tap then 1 else 0)]
        ++ xs ++ [text "exact_bram_timing",timing xs p] := rfl

/-- Observational interface to the existing hash, with no injectivity premise. -/
abbrev Hash := Args → ℕ
structure Cache where
  state : Option ℕ
  version : Option Value
  saved : Option Value
  parameters : Option Args
  persistent : Bool

def save (h : Hash) (lib : Bool) (xs : Args) : Cache :=
  if lib then ⟨none,none,none,some xs,true⟩
  else ⟨some (h xs),some (double 3),some (row xs),some xs,true⟩

def invalidate (c : Cache) : Cache :=
  if c.parameters.isSome then {c with state := none} else c

/-- The parameter struct observes the last setfield for each key. -/
def parameter (key : String) : Args → Option Value
  | k :: v :: rest =>
    parameter key rest <|> (if named k key then some v else none)
  | _ => none

def sameState (h : Hash) (c : Cache) (xs : Args) : Bool :=
  c.version.any (fun v => isequal v (double 3)) &&
  decide (c.state = some (h xs)) &&
  c.saved.any (fun v => sameValues v (row xs))

def sameBram (h : Hash) (c : Cache) (xs : Args) (tap : Bool) (p : Config) : Bool :=
  sameState h c (stateArgs xs tap p) &&
  (c.parameters.bind (parameter "exact_bram_timing")).any (fun t => isequal t (timing xs p))

theorem same_state_iff (h : Hash) (c : Cache) (xs : Args) :
    sameState h c xs = true ↔
    ((∃ v, c.version = some v ∧ isequal v (double 3) = true) ∧ c.state = some (h xs)) ∧
      ∃ v, c.saved = some v ∧ snapshot true v = snapshot true (.cell [1,xs.length] xs) := by
  cases hs : c.saved <;> simp [sameState,hs,sameValues,row,Option.any_eq_true]
  intro _ _ _ _
  exact decide_eq_true_iff

theorem same_bram_iff (h : Hash) (c : Cache) (xs : Args) (tap : Bool) (p : Config) :
    sameBram h c xs tap p = true ↔
      sameState h c (stateArgs xs tap p) = true ∧
      ∃ ps t, c.parameters = some ps ∧ parameter "exact_bram_timing" ps = some t ∧
        isequal t (timing xs p) = true := by
  cases hc : c.parameters <;> simp [sameBram,hc,Option.any_eq_true]

theorem save_exact (h : Hash) (xs : Args) :
    save h true xs = ⟨none,none,none,some xs,true⟩ ∧
    save h false xs = ⟨some (h xs),some (double 3),some (.cell [1,xs.length] xs),some xs,true⟩ :=
  ⟨rfl,rfl⟩

theorem save_roundtrip (h : Hash) (lib : Bool) (xs ys : Args) :
    sameState h (save h lib xs) ys = true ↔
      lib = false ∧ h xs = h ys ∧ snapshot true (row xs) = snapshot true (row ys) := by
  have hv : isequal (double 3) (double 3) = true := by decide
  cases lib <;> simp [sameState,save,hv,sameValues]

theorem collision_miss (h : Hash) (xs ys : Args) (lib : Bool) (p : Config) (tap : Bool)
    (hne : snapshot true (row xs) ≠ snapshot true (row (stateArgs ys tap p))) :
    sameBram h (save h lib xs) ys tap p = false := by
  cases hh : sameBram h (save h lib xs) ys tap p with
  | false => rfl
  | true => exact False.elim <| hne ((save_roundtrip _ _ _ _).mp ((same_bram_iff _ _ _ _ _).mp hh).1).2.2

theorem invalidate_miss (h : Hash) (c : Cache) (xs ps : Args) (hp : c.parameters = some ps) :
    (invalidate c).parameters = some ps ∧ sameState h (invalidate c) xs = false := by
  simp [invalidate,hp,sameState]

theorem names_exact :
    [Kind.double,.single,.logical,.int8,.uint8,.int16,.uint16,.int32,.uint32,.int64,.uint64,.char].map
      className = ["double","single","logical","int8","uint8","int16","uint16","int32","uint32",
        "int64","uint64","char"] := rfl

theorem scalar_exact (c : Kind) (n : ℤ) :
    scalar c n = .array c [1,1] [(.finite n,.finite 0)] false ∧
    kindOf (scalar c n) = className c := ⟨rfl,rfl⟩

theorem cache_class_change (h : Hash) (a b : Args) (n : ℤ) (c c' : Kind) (hn : c ≠ c') :
    sameState h (save h false (a ++ scalar c n :: b)) (a ++ scalar c' n :: b) = false := by
  have diff : sameValues (row (a ++ scalar c n :: b)) (row (a ++ scalar c' n :: b)) = false := by
    simp [row,sameValues,snapshot,snapshots_eq,scalar,hn]
  simp [sameState,save,diff]

theorem parameter_last (key : String) (v : Value) (xs : Args) (he : xs.length % 2 = 0) :
    parameter key (xs ++ [text key,v]) = some v := by
  induction xs using List.twoStepInduction with
  | nil => simp [parameter,named,text]
  | singleton => simp at he
  | cons_cons x y xs ih _ =>
    simp only [List.length_cons] at he
    simp [parameter,ih (by omega)]

theorem bram_roundtrip (h : Hash) (xs : Args) (p : Config) (tap : Bool)
    (he : xs.length % 2 = 0) (ht : isequal (timing xs p) (timing xs p) = true) :
    sameBram h (save h false (stateArgs xs tap p)) xs tap p = true := by
  rw [same_bram_iff]
  refine ⟨(save_roundtrip _ _ _ _).mpr ⟨rfl,rfl,rfl⟩,_,_,rfl,?_,ht⟩
  unfold stateArgs
  apply parameter_last
  simp
  omega

theorem saved_default : resolve (callback (double 4) (double 2) (text "off") (text "off")) =
    .ok maskDefaults ∧ resolve [] = .ok ⟨0,0,false,false⟩ := by
  rw [resolve_callback,resolve,defaults_exact.2.1,defaults_exact.2.2.1,
    defaults_exact.2.2.2.1,defaults_exact.2.2.2.2.1]
  exact ⟨rfl,rfl⟩

end Casper.DelayBram.Mask
