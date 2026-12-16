import CasperLean.Blocks.BusRegisterChildren

namespace Casper.Blocks.BusRegister
open Casper.HW

/-- Arguments for the underlying runner generator before
the child checks widths. Negative widths remain visible here. -/
def rawDataParams (ws : List ℤ) : BusExpandP :=
  ⟨false,0,ws,List.replicate ws.length 0,List.replicate ws.length 0⟩

private def rawAt (xs : List ℤ) (q : ℕ) : Except String ℤ :=
  match xs[q]? with
  | some v => pure v
  | none => throw "Index exceeds the number of array elements"

/-- The existing bus_expand validation order, with the generated zero BP/type
vectors. This is a transcription of its loop, not an assumed validation result. -/
private def rawCheck (ws : List ℤ) (q : ℕ) (_ : PUnit) :
    Except String (ForInStep PUnit) := do
  let w ← rawAt ws q
  let bp ← rawAt (List.replicate ws.length 0) q
  let t ← rawAt (List.replicate ws.length 0) q
  if w≤0 then throw "Need non-zero output width!"
  if bp>w then throw "Binary point > output width makes no sense!"
  if t∉[9,2,1,0] then throw "Arithmetic type must be one of 0,1,2,9!"
  if t=2 ∧ (w≠1 ∨ bp≠0) then throw "Division width must be 1 and binary point 0 for Boolean"
  return .yield PUnit.unit

private theorem rawCheck_eq (ws : List ℤ) (q : ℕ) (hq : q<ws.length) (s : PUnit) :
    rawCheck ws q s=
      if ws.getD q 0≤0 then .error "Need non-zero output width!" else .ok (.yield s) := by
  cases s
  by_cases hw : ws[q]'hq≤0
  · simp [rawCheck,rawAt,hq,hw]
    rfl
  · have hb : ¬(0:ℤ)>ws[q]'hq := by omega
    simp [rawCheck,rawAt,hq,hw,hb]
    rfl

private theorem rawLoop_error (ws : List ℤ) (qs : List ℕ)
    (hq : ∀ q∈qs,q<ws.length) (hbad : ∃ q∈qs,ws.getD q 0≤0) :
    forIn qs PUnit.unit (rawCheck ws)=
      (.error "Need non-zero output width!" : Except String PUnit) := by
  induction qs with
  | nil => simp at hbad
  | cons q qs ih =>
    rw [List.forIn_cons,rawCheck_eq ws q (hq q (by simp))]
    by_cases hw : ws.getD q 0≤0
    · rw [ite_eq_left hw]
      rfl
    · have hb : ∃ i∈qs,ws.getD i 0≤0 := by
        obtain ⟨i,hi,hv⟩ := hbad
        rcases List.mem_cons.mp hi with rfl|hi
        · exact False.elim (hw hv)
        · exact ⟨i,hi,hv⟩
      have ht : ∀ i∈qs,i<ws.length := fun i hi => hq i (by simp [hi])
      rw [ite_eq_right hw]
      exact ih ht hb

/-- Counterfactual for the imported runner generator alone. The fixed parent rejects earlier.
The result covers arbitrary vector length and the position of the bad lane. -/
theorem rawData_error (ws : List ℤ) (hbad : ∃ w∈ws,w≤0) :
    busExpand (rawDataParams ws)=.error "Need non-zero output width!" := by
  by_cases h1 : ws.length=1
  · obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp h1
    have hw : w≤0 := by simpa using hbad
    simp [busExpand,rawDataParams,hw,List.forIn_cons]
    rfl
  have hb : ∃ q∈List.range ws.length,ws.getD q 0≤0 := by
    obtain ⟨w,hw,hv⟩ := hbad
    obtain ⟨q,hq,he⟩ := List.mem_iff_getElem.mp hw
    refine ⟨q,List.mem_range.mpr hq,?_⟩
    simpa [List.getElem?_eq_getElem hq,he] using hv
  have hv := rawLoop_error ws (List.range ws.length) (fun q hq => List.mem_range.mp hq) hb
  simp only [busExpand,rawDataParams,Bool.not_false,Bool.false_eq_true,
    List.length_replicate,ne_eq,not_true_eq_false,false_and,false_or,↓reduceIte,
    Int.toNat_natCast,h1]
  change (forIn (List.range ws.length) PUnit.unit (rawCheck ws) >>= _) = _
  rw [hv]
  rfl

/-- Validated integer data vectors agree exactly with the natural-width child
parameters; the conversion occurs only after positivity has been established. -/
theorem rawDataParams_positive (ws : List ℤ) (hw : ∀ w∈ws,0<w) :
    rawDataParams ws=busExpandParams (dataLanes (ws.map Int.toNat)) := by
  have hwidth : ws.map (fun w => max w 0)=ws := by
    calc
      _=ws.map id := by
        apply List.map_congr_left
        intro w hm
        exact max_eq_left (le_of_lt (hw w hm))
      _=ws := List.map_id _
  simp [rawDataParams,busExpandParams,dataLanes,List.map_map,Function.comp_def,hwidth]

theorem rawData_positive_generate (ws : List ℤ) (hn : 0<ws.length)
    (hw : ∀ w∈ws,0<w) :
    busExpand (rawDataParams ws)=.ok (busExpandDrawing (dataLanes (ws.map Int.toNat))) := by
  rw [rawDataParams_positive ws hw]
  apply data_generate
  · simpa using hn
  · intro w hm
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
    exact Int.pos_iff_toNat_pos.mp (hw z hz)

end Casper.Blocks.BusRegister

namespace Casper.Blocks.BusRegister.Mask

/- Evaluated MATLAB arrays in column-major order. Numeric components are
exact represented values after class conversion, including exceptional
floating values. A present imaginary part records complex storage. -/
inductive Class where
  | double | single | int8 | int16 | int32 | int64 | uint8 | uint16 | uint32 | uint64
  | logical | char
  deriving DecidableEq

inductive Component where
  | finite (q : Rat) | posInf | negInf | nan
  deriving DecidableEq

structure Number where
  re : Component
  im : Option Component := none
  deriving DecidableEq

def number (i : ℤ) : Number := ⟨.finite i, none⟩

def components (x : Number) := (x.re, x.im.getD (.finite 0))

inductive Value where
  | array (cls : Class) (rows cols : ℕ) (xs : List Number)
  | cell (rows cols : ℕ) (xs : List Value)

abbrev Args := List (String × Value)

def units (c : Char) : List ℕ :=
  let n := c.toNat
  if n < 0x10000 then [n]
  else [0xd800 + (n-0x10000)/1024, 0xdc00 + (n-0x10000)%1024]

def text (s : String) : Value :=
  let xs := s.toList.flatMap units
  .array .char (if xs.isEmpty then 0 else 1) xs.length (xs.map fun n => number n)

def scalar (n : ℤ) : Value := .array .double 1 1 [number n]
def missing : Value := .array .double 1 1 [⟨.nan,none⟩]
def items (a : Args) : List Value := a.flatMap fun p => [text p.1, p.2]
def row (xs : List Value) : Value := .cell 1 xs.length xs

/-- Each cell is framed by its shape and item count. Typed mode retains
every leaf class, including in defaults and key positions. -/
inductive Token where
  | leaf (cls : Option Class) (r c : ℕ) (data : List (Component × Component))
  | cell (r c count : ℕ)
  deriving DecidableEq

def view (typed : Bool) : Value → List Token
  | .array k r c xs => [.leaf (if typed then some k else none) r c (xs.map components)]
  | .cell r c xs => .cell r c xs.length :: xs.flatMap (view typed)

def hasNaN : Token → Bool
  | .leaf _ _ _ xs => xs.any fun z => decide (z.1 = .nan ∨ z.2 = .nan)
  | .cell .. => false

def isequaln (x y : Value) := decide (view false x = view false y)
def isequal (x y : Value) := isequaln x y && !(view false x).any hasNaN
def sameValues (x y : Value) := decide (view true x = view true y)
def outer : Value → Option Class
  | .array k .. => some k
  | .cell .. => none

theorem utf16 (c : Char) :
    units c = if c.toNat < 65536 then [c.toNat] else
      [55296 + (c.toNat-65536)/1024,56320 + (c.toNat-65536)%1024] := rfl

theorem text_exact (s : String) :
    let xs := s.toList.flatMap units
    text s = .array .char (if xs.isEmpty then 0 else 1) xs.length
      (xs.map fun n => ⟨.finite (n:ℤ),none⟩) := rfl

theorem equal_arrays (a b : Class) (r c u v : ℕ) (xs ys : List Number) :
    isequaln (.array a r c xs) (.array b u v ys) = true ↔
      r = u ∧ c = v ∧ xs.map components = ys.map components := by
  simp [isequaln,view]

theorem typed_arrays (a b : Class) (r c u v : ℕ) (xs ys : List Number) :
    sameValues (.array a r c xs) (.array b u v ys) = true ↔
      a = b ∧ r = u ∧ c = v ∧ xs.map components = ys.map components := by
  simp [sameValues,view]

theorem recursive_cells (typed : Bool) (r c u v : ℕ) (xs ys : List Value) :
    view typed (.cell r c xs) = view typed (.cell u v ys) ↔
      r = u ∧ c = v ∧ xs.length = ys.length ∧
      xs.flatMap (view typed) = ys.flatMap (view typed) := by
  simp [view,and_assoc]

theorem equal_rule (x y : Value) :
    isequal x y = true ↔ view false x = view false y ∧
      ∀ t ∈ view false x, hasNaN t = false := by
  simp [isequal,isequaln]

theorem zero_imaginary (k : Class) (x : Component) :
    sameValues (.array k 1 1 [⟨x,some (.finite 0)⟩]) (.array k 1 1 [⟨x,none⟩]) = true := by
  simp [sameValues,view,components]

theorem comparison_examples :
    isequaln (text "😀") (.array .uint16 1 2 [number 55357,number 56832]) = true ∧
    isequal (text "A") (scalar 65) = true ∧
    isequal (.array .logical 1 1 [number 1]) (.array .uint64 1 1 [number 1]) = true ∧
    isequaln missing missing = true ∧ isequal missing missing = false ∧
    sameValues (row [row [text "A"]]) (row [row [scalar 65]]) = false ∧
    isequaln (row [row [text "A"]]) (row [row [scalar 65]]) = true := by
  simp only [isequal,isequaln,sameValues,row,text,missing,scalar,view,List.flatMap_cons,List.flatMap_nil]
  decide

/-- Only odd positions are keys. Both searches inspect the entire row
when necessary, including entries after a defaults pair. -/
def findPair (k : String) : List Value → Option Value
  | name :: value :: more => if sameValues name (text k) then some value else findPair k more
  | _ => none

theorem findPair_mem (k : String) (xs : List Value) (v : Value)
    (h : findPair k xs = some v) : v ∈ xs := by
  induction xs using findPair.induct k with
  | case1 x y more he => simp [findPair,he] at h; simp [h]
  | case2 x y more he ih =>
    simp only [findPair,ite_eq_right he] at h
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h))
  | case3 xs h' => cases xs with
    | nil => simp [findPair] at h
    | cons x xs => cases xs with
      | nil => simp [findPair] at h
      | cons y ys => exact False.elim (h' x y ys rfl)

def getVar (k : String) (xs : List Value) : Value :=
  match findPair k xs with
  | some v => v
  | none =>
    match _h : findPair "defaults" xs with
    | some (.cell _ _ inner) => getVar k inner
    | _ => missing
termination_by sizeOf xs
decreasing_by
  have hm := List.sizeOf_lt_of_mem (findPair_mem _ _ _ _h)
  simp only [Value.cell.sizeOf_spec] at hm
  omega

theorem direct_first (k : String) (v : Value) (xs : List Value) :
    getVar k (text k :: v :: xs) = v := by
  rw [getVar]
  simp [findPair,sameValues]

theorem scan_pairs (k : String) (pre : Args) (rest : List Value) :
    findPair k (items pre ++ rest) =
      ((pre.find? (fun p => sameValues (text p.1) (text k))).map Prod.snd).or (findPair k rest) := by
  induction pre with
  | nil => rfl
  | cons p ps ih =>
    change findPair k (text p.1 :: p.2 :: (items ps ++ rest)) = _
    rw [findPair,List.find?_cons]
    split <;> simp_all

theorem recurse_defaults (k : String) (xs inner : List Value) (r c : ℕ)
    (miss : findPair k xs = none)
    (found : findPair "defaults" xs = some (.cell r c inner)) :
    getVar k xs = getVar k inner := by
  rw [getVar]
  simp only [miss]
  split <;> grind

theorem lookup_order (k : String) (v : Value) (pre post : List Value)
    (h : findPair k pre = some v) :
    getVar k (pre) = v ∧ getVar k (text k :: v :: post) = v := by
  exact ⟨by rw [getVar,h],direct_first _ _ _⟩

end Casper.Blocks.BusRegister.Mask

namespace Casper.Blocks.BusRegister.Mask

/-- The caller supplies hashcell. The proof permits even a constant function. -/
abbrev Hash := Value → ℕ

structure Cache where
  version : Option Value := none
  state : Option ℕ := none
  snapshot : Option Value := none
  parameters : Option Args := none
  persistent : Bool := false

def key (a : Args) := row (items a)

/-- Store the last assignment to each field, in a lookup table. -/
def fields : Args → Args
  | [] => []
  | p :: rest =>
    if p.1 ∈ rest.map Prod.fst then fields rest else p :: fields rest

theorem last_assignment (pre : Args) (k : String) (v : Value) :
    (fields (pre ++ [(k,v)])).lookup k = some v := by
  induction pre with
  | nil => simp [fields]
  | cons p ps ih =>
    rw [List.cons_append,fields]
    split
    · exact ih
    · rename_i h
      have hk : k ≠ p.1 := by intro he; apply h; simp [he]
      rw [show p = (p.1,p.2) from rfl,List.lookup_cons,beq_eq_false_iff_ne.mpr hk]
      exact ih

theorem unique_fields (a : Args) (h : (a.map Prod.fst).Nodup) : fields a = a := by
  induction a with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rw [fields,ite_eq_right h.1,ih h.2]

def save (hash : Hash) (library : Bool) (a : Args) : Cache :=
  if library then ⟨none,none,none,some (fields a),true⟩
  else ⟨some (scalar 3),some (hash (key a)),some (key a),some (fields a),true⟩

def expire (s : Cache) := {s with state := none}

def sameState (hash : Hash) (s : Cache) (a : Args) : Bool :=
  s.version.any (fun v => isequal v (scalar 3)) &&
  decide (s.state = some (hash (key a))) &&
  s.snapshot.any (fun v => sameValues v (key a))

def fieldMatch (p : Args) (x : String × Value) :=
  (p.lookup x.1).any fun v => decide (outer v = outer x.2) && isequaln v x.2

def sameStateExact (hash : Hash) (s : Cache) (a : Args) : Bool :=
  sameState hash s a && s.parameters.any fun p =>
    decide ((p.map Prod.fst).dedup.length = a.length) && a.all (fieldMatch p)

private theorem any_true {α : Type} (o : Option α) (f : α → Bool) :
    o.any f = true ↔ ∃ v, o = some v ∧ f v = true := by cases o <;> simp

theorem same_state_iff (hash : Hash) (s : Cache) (a : Args) :
    sameState hash s a = true ↔
      (∃ v, s.version = some v ∧ isequal v (.array .double 1 1 [number 3]) = true) ∧
      s.state = some (hash (row (items a))) ∧
      ∃ v, s.snapshot = some v ∧ view true v = view true (row (items a)) := by
  simp only [Bool.and_eq_true,sameState,key,scalar,sameValues,any_true,and_assoc]
  grind

theorem same_state_exact_iff (hash : Hash) (s : Cache) (a : Args) :
    sameStateExact hash s a = true ↔ sameState hash s a = true ∧
      ∃ p, s.parameters = some p ∧ (p.map Prod.fst).dedup.length = a.length ∧
        ∀ x ∈ a, ∃ v, p.lookup x.1 = some v ∧ outer v = outer x.2 ∧
          view false v = view false x.2 := by
  simp only [Bool.and_eq_true,decide_eq_true_eq,sameStateExact,fieldMatch,isequaln,any_true,List.all_eq_true]

theorem collision_refused (hash : Hash) (s : Cache) (a : Args)
    (different : s.snapshot.map (view true) ≠ some (view true (key a))) :
    sameState hash s a = false ∧ sameStateExact hash s a = false := by
  have h : sameState hash s a = false := by
    rw [← Bool.not_eq_true,same_state_iff]
    rintro ⟨_,_,v,hv,he⟩
    exact different (by rw [hv,Option.map_some,he]; rfl)
  exact ⟨h,by simp [sameStateExact,h]⟩

theorem saves (hash : Hash) (a : Args) (s : Cache) :
    save hash false a = ⟨some (scalar 3),some (hash (row (items a))),
        some (row (items a)),some (fields a),true⟩ ∧
    save hash true a = ⟨none,none,none,some (fields a),true⟩ ∧
    expire s = ⟨s.version,none,s.snapshot,s.parameters,s.persistent⟩ ∧
    sameState hash (expire s) a = false ∧ sameState hash (save hash true a) a = false := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩ <;> simp [sameState,save,expire]

theorem saved_state_iff (hash : Hash) (a b : Args) :
    sameState hash (save hash false a) b = true ↔
      hash (key a) = hash (key b) ∧ view true (key a) = view true (key b) := by
  have hv : isequal (scalar 3) (scalar 3) = true := by
    simp only [isequal,isequaln,view,scalar]
    decide
  simp [sameState,save,hv,sameValues]

theorem typed_defaults (k l : Class) (x : Number) (diff : k ≠ l) :
    let a := row [text "w", .array k 1 1 [x]]
    let b := row [text "w", .array l 1 1 [x]]
    sameValues a b = false ∧
      fieldMatch [("defaults",a)] ("defaults",b) = true := by
  simp [row,sameValues,fieldMatch,outer,isequaln,view,diff]

theorem components_exact (re im : Component) :
    components ⟨re,some im⟩ = (re,im) ∧
    components ⟨re,none⟩ = (re,.finite 0) := ⟨rfl,rfl⟩

theorem complex_version (hash : Hash) (s : Cache) (a : Args) :
    let z := Value.array .double 1 1 [⟨.finite 3,some (.finite 1)⟩]
    let w := Value.array .double 1 1 [⟨.finite 3,some (.finite 0)⟩]
    isequal z (scalar 3) = false ∧ isequaln z (scalar 3) = false ∧
    sameValues z (scalar 3) = false ∧
    sameState hash {s with version := some z} a = false ∧
    sameStateExact hash {s with version := some z} a = false ∧
    isequal w (scalar 3) = true ∧ isequaln w (scalar 3) = true ∧
    sameValues w (scalar 3) = true ∧
    sameState hash {save hash false a with version := some w} a = true := by
  intro z w
  have comparisons :
      isequal z (scalar 3) = false ∧ isequaln z (scalar 3) = false ∧
      sameValues z (scalar 3) = false ∧ isequal w (scalar 3) = true ∧
      isequaln w (scalar 3) = true ∧ sameValues w (scalar 3) = true := by
    simp only [isequal,isequaln,sameValues,z,w,scalar,view]
    decide
  obtain ⟨hz,hzn,hzt,hw,hwn,hwt⟩ := comparisons
  refine ⟨hz,hzn,hzt,?_,?_,hw,hwn,hwt,?_⟩
  · simp [sameState,hz]
  · simp [sameStateExact,sameState,hz]
  · simp [sameState,save,hw,sameValues]

end Casper.Blocks.BusRegister.Mask
