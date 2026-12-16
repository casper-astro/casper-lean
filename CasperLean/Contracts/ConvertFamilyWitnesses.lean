/- Callback, validation, link migration, cache lifecycle and boundary cases. -/
import CasperLean.Contracts.ConvertFamilyNumerical
import CasperLean.Contracts.ConvertFamilyProductive
namespace Casper.Convert.Family
open Casper.Fixed Casper.HW

structure Mask where
  bpIn : Value
  width : Value
  bpOut : Value
  quant : Value
  overflow : Value
  latency : Value
  implementation : Value

def callback (m : Mask) : Args :=
  [("bin_pt_in",m.bpIn),("n_bits_out",m.width),("bin_pt_out",m.bpOut),
   ("quantization",m.quant),("overflow",m.overflow),("csp_latency",m.latency),
   ("implementation",m.implementation)]

def libraryMask : Mask :=
  ⟨num 7,num 4,num 3,text "Truncate",text "Wrap",num 4,num 0⟩

def savedLibrary : Cache :=
  {parameters := ("defaults",pack defaults)::callback libraryMask,persistent := true}

theorem callback_order (m : Mask) :
    callback m = [("bin_pt_in",m.bpIn),("n_bits_out",m.width),("bin_pt_out",m.bpOut),
     ("quantization",m.quant),("overflow",m.overflow),("csp_latency",m.latency),
     ("implementation",m.implementation)] := rfl

theorem decoded_userdata (hash : Hash) :
    savedLibrary = ⟨none,none,none,
      [("defaults",.cell [1,2] [text "csp_latency",row .double [realInt 2]]),
       ("bin_pt_in",row .double [realInt 7]),("n_bits_out",row .double [realInt 4]),
       ("bin_pt_out",row .double [realInt 3]),("quantization",text "Truncate"),
       ("overflow",text "Wrap"),("csp_latency",row .double [realInt 4]),
       ("implementation",row .double [realInt 0])],true⟩ ∧
    hit hash savedLibrary (callback libraryMask) = false := ⟨rfl,rfl⟩

def numeric : Value → Bool
  | .array k _ _ _ => k != .char
  | _ => false

/-- For the bounded points, converting integral single, logical and integer
    values to double is exact in range. Out-of-range integers stay outside. -/
def integral : Value → Option ℤ
  | .array k [1,1] [⟨.finite r,.finite i⟩] false =>
    if k ≠ .char ∧ i = 0 ∧ r.den = 1 then some r.num else none
  | _ => none

def empty : Value → Bool
  | .array _ s _ _ | .cell s _ => s.contains 0

inductive Fault where
  | maskType | inputClass | outputClass | inputPoint | outputPoint
  | negativeOutputPoint | fractionalUpscaling | quantization
  | resolveFailed | emptyMaskParam | upgradeLibrary | editableDefinition | unrepresented
  deriving DecidableEq, Repr

def validate (i o : Value) : Except Fault (ℤ × ℤ) := do
  if !numeric i then throw .inputClass
  if !numeric o then throw .outputClass
  let some x := integral i | throw .inputPoint
  if x < -4096 ∨ 4095 < x then throw .inputPoint
  let some y := integral o | throw .outputPoint
  if y < -4096 ∨ 4095 < y then throw .outputPoint
  if y < 0 then throw .negativeOutputPoint
  if x < y then throw .fractionalUpscaling
  return (x,y)

structure Edit where
  raw : String
  evaluated : Bool
  isEdit : Bool
  resolved : Option Value

def evalParam (e : Edit) : Except Fault Value :=
  if e.raw.isEmpty || !e.evaluated || !e.isEdit then .ok (text e.raw)
  else match e.resolved with
    | none => .error .resolveFailed
    | some v => .ok v

def checkEmpty (e : Edit) (v : Value) : Except Fault Unit := do
  if empty v && e.evaluated && !e.raw.isEmpty then
    let actual ← evalParam e
    if !empty actual then throw .emptyMaskParam

def checkAll (ws : String → Edit) : Args → Except Fault Unit
  | [] => .ok ()
  | (k,v)::xs => do checkEmpty (ws k) v; checkAll ws xs

theorem evaluated_edit (e : Edit) (hr : e.raw.isEmpty = false)
    (ha : e.evaluated = true) (he : e.isEdit = true) :
    evalParam e = match e.resolved with
      | none => .error .resolveFailed
      | some v => .ok v := by simp [evalParam,hr,ha,he]

theorem recheck_order (ws : String → Edit) (k : String) (v : Value) (xs : Args) :
    checkAll ws ((k,v)::xs) =
      match checkEmpty (ws k) v with
      | .error e => .error e
      | .ok _ => checkAll ws xs := by
  rw [checkAll]
  cases checkEmpty (ws k) v <;> rfl

def modes : List Quant := [.truncate,.roundInf,.roundEven,.roundZero,.roundOdd,.roundUp,.roundDown]

def choose (i o : ℤ) (raw : Value) : Option Quant :=
  if o = i then some .truncate else modes.find? fun q => sameValues raw (text (quantStr q))

/-- Resource selection compares scalar values with 1 and 2. Unlike the
    binary point checks, these comparisons ignore complex storage. -/
def implementationSelector : Value → ℤ
  | .array _ [1,1] [⟨.finite r,.finite i⟩] _ =>
    if i = 0 ∧ r.den = 1 then r.num else 0
  | _ => 0

theorem selector_scalar (k : Class) (r i : ℚ) (stored : Bool) :
    implementationSelector (.array k [1,1] [⟨.finite r,.finite i⟩] stored) =
      if i = 0 ∧ r.den = 1 then r.num else 0 := rfl

def resolve (i o : ℤ) (a : Args) : Except Fault Configuration := do
  let some q := choose i o (lookup a "quantization") | throw .quantization
  let some n := integral (lookup a "n_bits_out") | throw .unrepresented
  let some l := integral (lookup a "csp_latency") | throw .unrepresented
  let some policy := [SourceOverflow.wrap,.saturate,.error].find?
    (fun opt => sameValues (lookup a "overflow") (text opt.text)) | throw .unrepresented
  if n < 0 ∨ l < 0 then throw .unrepresented
  let impl := implementationSelector (lookup a "implementation")
  return ⟨i,n.toNat,o,q,policy,l.toNat,impl⟩

inductive Link where
  | none | inactive | linked
  deriving DecidableEq, Repr

structure Context where
  maskType : String := "convert"
  library : Bool := false
  locked : Bool := false
  link : Link := .none
  selfModifiable : Bool := false
  old : Paths := {}
  cache : Cache := savedLibrary
  workspace : String → Edit := fun _ => ⟨"",false,false,none⟩

inductive Munge where
  | skip | libraryReturn | disableLink | dumbdown | unmask
  deriving DecidableEq, Repr

def munge (s : Context) (a : Args) (upgrade : Bool) : Munge :=
  if upgrade || !s.selfModifiable || (a.map Prod.fst).contains "munge" then
    if s.library then .libraryReturn
    else if sameValues (getVar "munge" (pack a)) (text "dumbdown") then .dumbdown
    else if sameValues (getVar "munge" (pack a)) (text "unmask") then .unmask
    else .disableLink
  else .skip

def upgradeError (lib locked : Bool) (link : Link) : Option Fault :=
  if lib then
    if locked || link == .linked then some .upgradeLibrary else none
  else if link == .linked then some .editableDefinition else none

inductive Result where
  | stopped (reason : Fault)
  | cached (unchanged : Cache)
  | upgradeFailed (action : Munge) (reason : Fault)
  | redrawn (action : Munge) (upgraded selfModifiable : Bool) (link : Link)
      (drawing : Drawing) (saved : Cache)

def redraw (hash : Hash) (s : Context) (a : Args) (c : Configuration) : Result :=
  let need := needUpgrade c.model s.old
  let action := munge s a need
  let link := if s.library || action == .skip then s.link else .inactive
  match (if need then upgradeError s.library s.locked link else none) with
  | some e => .upgradeFailed action e
  | none => .redrawn action need (s.selfModifiable || (need && s.library)) link
      (draw c s.old) (save hash s.library a)

def afterPoints (hash : Hash) (s : Context) (a : Args) (i o : ℤ) : Result :=
  match checkAll s.workspace (stateArgs a) with
  | .error e => .stopped e
  | .ok _ =>
    if hit hash s.cache a then .cached s.cache else
    match resolve i o a with
    | .error e => .stopped e
    | .ok c => redraw hash s a c

def initializeMask (hash : Hash) (s : Context) (a : Args) : Result :=
  if s.maskType ≠ "convert" then .stopped .maskType
  else match validate (lookup a "bin_pt_in") (lookup a "bin_pt_out") with
    | .error e => .stopped e
    | .ok (i,o) => afterPoints hash s a i o

theorem validation_order (i o : Value) :
    validate i o =
    if numeric i = false then .error .inputClass
    else if numeric o = false then .error .outputClass
    else match integral i with
    | none => .error .inputPoint
    | some x => if x < -4096 ∨ 4095 < x then .error .inputPoint else
      match integral o with
      | none => .error .outputPoint
      | some y => if y < -4096 ∨ 4095 < y then .error .outputPoint
        else if y < 0 then .error .negativeOutputPoint
        else if x < y then .error .fractionalUpscaling else .ok (x,y) := by
  unfold validate
  cases numeric i <;> cases numeric o <;> simp <;> try rfl
  cases integral i <;> simp <;> try rfl
  cases integral o <;> (try split_ifs) <;> rfl

theorem before_cache (hash : Hash) (s : Context) (a : Args) :
    initializeMask hash s a =
    if s.maskType = "convert" then
      match validate (lookup a "bin_pt_in") (lookup a "bin_pt_out") with
      | .ok (i,o) => afterPoints hash s a i o
      | .error e => .stopped e
    else .stopped .maskType := by
  unfold initializeMask
  split_ifs <;> try first | contradiction | rfl
  cases validate _ _ <;> rfl

theorem reject_points (hash : Hash) (s : Context) (a : Args) (hm : s.maskType = "convert")
    (i o : ℤ) (hi : numeric (lookup a "bin_pt_in") = true)
    (ho : numeric (lookup a "bin_pt_out") = true)
    (xi : integral (lookup a "bin_pt_in") = some i) (xo : integral (lookup a "bin_pt_out") = some o)
    (ri : -4096 ≤ i ∧ i ≤ 4095) (ro : -4096 ≤ o ∧ o ≤ 4095) :
    (o < 0 → initializeMask hash s a = .stopped .negativeOutputPoint) ∧
    (0 ≤ o → i < o → initializeMask hash s a = .stopped .fractionalUpscaling) := by
  rw [before_cache,validation_order]
  simp [hm,hi,ho,xi,xo,not_lt.mpr ri.1,not_lt.mpr ri.2,not_lt.mpr ro.1,not_lt.mpr ro.2]
  split_ifs <;> simp_all

theorem cache_order (hash : Hash) (s : Context) (a : Args) (i o : ℤ) :
    afterPoints hash s a i o =
      match checkAll s.workspace (stateArgs a) with
      | .error e => .stopped e
      | .ok _ => if hit hash s.cache a then .cached s.cache else
        match resolve i o a with
        | .error e => .stopped e
        | .ok c => redraw hash s a c := rfl

theorem upgrade_contract (lib locked : Bool) (link : Link) :
    upgradeError lib locked link =
      if lib ∧ (locked ∨ link = .linked) then some .upgradeLibrary
      else if link = .linked then some .editableDefinition else none := by
  cases lib <;> cases locked <;> cases link <;> rfl

theorem redraw_contract (hash : Hash) (s : Context) (a : Args) (c : Configuration) :
    let need := needUpgrade c.model s.old
    let action := munge s a need
    let link := if s.library || action == .skip then s.link else Link.inactive
    redraw hash s a c =
      match (if need then upgradeError s.library s.locked link else none) with
      | some e => .upgradeFailed action e
      | none => .redrawn action need (s.selfModifiable || (need && s.library)) link
          (draw c s.old) (save hash s.library a) := rfl

theorem raw_resolution (r : RawConfiguration) :
    r.resolve =
    if 0 ≤ r.binPtOut ∧ r.binPtOut ≤ r.binPtIn ∧ r.binPtIn ≤ 4095 ∧
      0 ≤ r.nBitsOut ∧ 0 ≤ r.latency then do
      let q ← if r.binPtIn = r.binPtOut then some .truncate else resolveQuantization r.quantization
      let o ← resolveOverflow r.overflow
      pure ⟨r.binPtIn,r.nBitsOut.toNat,r.binPtOut,q,o,r.latency.toNat,r.implementation⟩
    else none := rfl

theorem quantization_menu_complete (q : Quant) :
    resolveQuantization (quantStr q) = some q := by cases q <;> rfl

theorem error_observation_iff (c : Configuration) (ha : Admitted c.model)
    (h : c.overflow = .error) (v : TV) (hv : SliceValid c.model v.ty.w) :
    observe c (some v) = .overflow (unfitted c.model v.ty.w v.bits) ↔
      Overflows c.model v.ty.w v.bits := by
  simp [observe,ha,h,hv]

def overflowParameters (o : SourceOverflow) : Configuration :=
  ⟨0, 2, 0, .truncate, o, 0, 0⟩

/-- The same positive input distinguishes Wrap, Saturate and Error. Error's
hardware word wraps, while its conversion-event observation reports overflow. -/
theorem overflow_witnesses :
    word (overflowParameters .wrap).model 4 3 = 3 ∧
    word (overflowParameters .saturate).model 4 3 = 1 ∧
    word (overflowParameters .error).model 4 3 = 3 ∧
    observe (overflowParameters .error) (some ⟨{ w := 4 }, 3⟩) = .overflow 3 := by
  decide +kernel

def unsignedWitness : ConvertP := ⟨0, 8, 0, .truncate, .wrap, 0⟩

/-- The input raw high bit is interpreted as signed after Concat, even for an
unsigned source value. This preserves the actual defect relative to a promise
of converting the unsigned numeric value15. -/
theorem unsigned_reinterpretation_witness :
    convertValue unsignedWitness (some ⟨{ w := 4 }, 15⟩) =
      some ⟨outputType unsignedWitness, 255⟩ ∧
    (TV.mk (outputType unsignedWitness) 255).val = -1 ∧
    (TV.mk { w := 4 } 15).val = 15 := by
  decide +kernel

def timedParameters (latency : ℕ) : ConvertP := ⟨0, 4, 0, .truncate, .wrap, latency⟩

def twoDifferentInputs : ℕ → Option TV :=
  fun t => some ⟨{ w := 4, arith := .signed }, if t = 0 then 1 else 2⟩

/-- Wrong zero/one latency or startup behavior changes these results. -/
theorem latency_witnesses :
    sample (timedParameters 0) twoDifferentInputs 0 = some ⟨outputType (timedParameters 0),1⟩ ∧
    sample (timedParameters 1) twoDifferentInputs 0 = some ⟨outputType (timedParameters 1),0⟩ ∧
    sample (timedParameters 1) twoDifferentInputs 1 = some ⟨outputType (timedParameters 1),1⟩ ∧
    sample (timedParameters 0) twoDifferentInputs 1 = some ⟨outputType (timedParameters 0),2⟩ := by
  decide +kernel

/-- An older input alone does not guarantee delivery through the repository's
current-input gate. There is no claim that an absent value models a hardware
stall control. -/
theorem missing_current_obstruction :
    let x : ℕ → Option TV := fun t => if t = 0 then some ⟨{ w := 4 }, 1⟩ else none
    sourceEvent 1 1 = some 0 ∧ sample (timedParameters 1) x 1 = none := by
  decide +kernel

theorem unsigned_redraw :
    (draw ⟨0,8,0,.truncate,.wrap,0,0⟩ {}).eval (some ⟨{w := 4},15⟩) =
      some ⟨outputType unsignedWitness,255⟩ := by decide +kernel

theorem choose_order (i o : ℤ) (v : Value) :
    choose i o v = if i = o then some .truncate else
      [Quant.truncate,.roundInf,.roundEven,.roundZero,.roundOdd,.roundUp,.roundDown].find?
        fun q => sameValues v (text (quantStr q)) := by
  unfold choose modes; split_ifs <;> first | rfl | omega

theorem class_validation (k : Class) (s : Shape) (xs : List Scalar) (z : Bool) :
    numeric (.array k s xs z) = decide (k ≠ .char) := by cases k <;> rfl

theorem point_scalar (k : Class) (r i : ℚ) (complex : Bool) :
    integral (.array k [1,1] [⟨.finite r,.finite i⟩] complex) =
      if k ≠ .char ∧ i = 0 ∧ r.den = 1 ∧ complex = false then some r.num else none := by
  cases complex <;> simp [integral]

theorem munge_contract (s : Context) (a : Args) (need : Bool) :
    munge s a need =
    if need ∨ s.selfModifiable = false ∨ "munge" ∈ a.map Prod.fst then
      if s.library then .libraryReturn
      else if sameValues (getVar "munge" (pack a)) (text "dumbdown") then .dumbdown
      else if sameValues (getVar "munge" (pack a)) (text "unmask") then .unmask
      else .disableLink
    else .skip := by simp only [munge,Bool.or_eq_true,Bool.not_eq_true',List.contains_iff_mem,or_assoc]

theorem empty_contract (e : Edit) (v : Value) :
    checkEmpty e v =
    if empty v ∧ e.evaluated ∧ e.raw.isEmpty = false then
      match evalParam e with
      | .error f => .error f
      | .ok actual => if empty actual then .ok () else .error .emptyMaskParam
    else .ok () := by
  simp only [checkEmpty,Bool.and_eq_true,Bool.not_eq_true',and_assoc]
  split
  · cases evalParam e with
    | error => rfl
    | ok a =>
      change (if empty a = false then Except.error Fault.emptyMaskParam else Except.ok ()) = (if empty a then .ok () else .error .emptyMaskParam)
      cases empty a <;> rfl
  · rfl

theorem resolve_contract (i o : ℤ) (a : Args) :
    resolve i o a = (do
      let some q := choose i o (lookup a "quantization") | throw .quantization
      let some n := integral (lookup a "n_bits_out") | throw .unrepresented
      let some l := integral (lookup a "csp_latency") | throw .unrepresented
      let some policy := [SourceOverflow.wrap,.saturate,.error].find?
        (fun opt => sameValues (lookup a "overflow") (text opt.text)) | throw .unrepresented
      if n < 0 ∨ l < 0 then throw .unrepresented
      return ⟨i,n.toNat,o,q,policy,l.toNat,implementationSelector (lookup a "implementation")⟩) := rfl

/-- Observe both adder parameters after resolving the library callback
    with a supplied implementation selector. -/
def resolvedResources (v : Value) : Option (String × Bool) :=
  match resolve 7 3 (callback {libraryMask with implementation := v}) with
  | .error _ => none
  | .ok c => let g := draw c {}
             some (g.resource,g.behavioral)

private theorem library_selection (v : Value) :
    resolve 7 3 (callback {libraryMask with implementation := v}) =
      .ok {libraryDefaults with impl := implementationSelector v} := by
  let a := callback {libraryMask with implementation := v}
  have fields : lookup a "quantization" = text "Truncate" ∧
      lookup a "n_bits_out" = num 4 ∧ lookup a "csp_latency" = num 4 ∧
      lookup a "overflow" = text "Wrap" ∧ lookup a "implementation" = v := by
    simp only [a,lookup,callback,libraryMask,pack,get_var_recursive,List.flatMap_cons,
      List.cons_append,List.nil_append,List.flatMap_nil,findPair,sameValues,text,view]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨hq,hn,hl,ho,hi⟩ := fields
  change resolve 7 3 a = _
  have eq (x : Value) : sameValues x x = true := by simp [sameValues]
  simp only [resolve,hq,hn,hl,ho,hi,choose,modes,List.find?_cons,quantStr,
    SourceOverflow.text,eq]
  rfl

theorem complex_one_dsp48 :
    resolvedResources (.array .double [1,1] [⟨.finite 1,.finite 0⟩] true) =
      some ("DSP48",false) := by
  unfold resolvedResources
  rw [library_selection]
  rfl

theorem complex_two_behavioral :
    resolvedResources (.array .double [1,1] [⟨.finite 2,.finite 0⟩] true) =
      some ("Fabric",true) := by
  unfold resolvedResources
  rw [library_selection]
  rfl

theorem complex_nonreal_fabric :
    resolvedResources (.array .double [1,1] [⟨.finite 1,.finite 1⟩] true) =
      some ("Fabric",false) := by
  unfold resolvedResources
  rw [library_selection]
  rfl

theorem literal_eval (e : Edit) (h : e.raw.isEmpty ∨ e.evaluated = false ∨ e.isEdit = false) :
    evalParam e = .ok (text e.raw) := by
  unfold evalParam
  simp only [Bool.or_eq_true,Bool.not_eq_true',or_assoc,h,↓reduceIte]


theorem lookup_contract (a : Args) (k : String) :
    lookup a k = getVar k (pack (("defaults",.cell [1,2] [text "csp_latency",num 2])::a)) := rfl

theorem explicit_precedence (name : String) (fallback v : Value) (tail : List Value)
    (h : sameValues (text "defaults") (text name) = false) :
    getVar name (.cell [1,4+tail.length] (text "defaults"::fallback::text name::v::tail)) = v := by
  rw [get_var_recursive,skip_value _ _ _ _ h,first_match]

theorem validate_int (x y : ℤ) :
    validate (num x) (num y) =
    if x < -4096 ∨ 4095 < x then .error .inputPoint
    else if y < -4096 ∨ 4095 < y then .error .outputPoint
    else if y < 0 then .error .negativeOutputPoint
    else if x < y then .error .fractionalUpscaling else .ok (x,y) := by
  rw [validation_order]
  simp [num,row,realInt,numeric,integral]

theorem rejection_examples :
    validate (num 0) (num 1) = .error .fractionalUpscaling ∧
    validate (num 0) (num (-2)) = .error .negativeOutputPoint ∧
    validate (num 4096) (num 0) = .error .inputPoint ∧
    validate (num 4095) (num 0) = .ok (4095,0) := by
  simp [validate_int]

theorem implementation_branches (c : Configuration) :
    c.behavioralHDL = decide (c.impl = 2) ∧
    c.hardwareSelection = (if c.impl = 1 then "DSP48" else "Fabric") ∧
    c.pipelined = true := by
  simp [Configuration.behavioralHDL,Configuration.hardwareSelection,Configuration.pipelined,
    Bool.beq_eq_decide_eq]

theorem annotation_contract (g : Drawing) :
    g.annotation = "N_" ++ toString (g.point - 1) ++ " ==> " ++ toString g.width ++ "_" ++
      toString g.outPoint ++ "\n" ++ g.selector.label ++ ", " ++ g.policy.text.toLower ++
      "\nlatency = " ++ toString g.delay := by simp [Drawing.annotation]; rfl


/-- The first two lookups in the actual callback, including its interposed
    width field. Neither defaults nor an arbitrary earlier value can win. -/
theorem point_lookup (m : Mask) :
    lookup (callback m) "bin_pt_in" = m.bpIn ∧
    lookup (callback m) "bin_pt_out" = m.bpOut := by
  have a : sameValues (text "defaults") (text "bin_pt_in") = false := by
    simp only [sameValues,text,view]; decide +kernel
  have b : sameValues (text "defaults") (text "bin_pt_out") = false := by
    simp only [sameValues,text,view]; decide +kernel
  have c : sameValues (text "bin_pt_in") (text "bin_pt_out") = false := by
    simp only [sameValues,text,view]; decide +kernel
  have d : sameValues (text "n_bits_out") (text "bin_pt_out") = false := by
    simp only [sameValues,text,view]; decide +kernel
  have e (v : Value) : sameValues v v = true := by simp [sameValues]
  simp only [lookup,pack,callback,get_var_recursive,List.flatMap_cons,List.cons_append,
    List.nil_append,findPair,a,b,c,d,e,Bool.false_eq_true,↓reduceIte,and_self]

theorem callback_rejection (hash : Hash) (s : Context) (m : Mask)
    (hm : s.maskType = "convert") (i o : ℤ) (hi : m.bpIn = num i) (ho : m.bpOut = num o)
    (ri : -4096 ≤ i ∧ i ≤ 4095) (ro : -4096 ≤ o ∧ o ≤ 4095) :
    (o < 0 → initializeMask hash s (callback m) = .stopped .negativeOutputPoint) ∧
    (0 ≤ o → i < o → initializeMask hash s (callback m) = .stopped .fractionalUpscaling) := by
  rw [before_cache,(point_lookup m).1,(point_lookup m).2,hi,ho,validate_int]
  simp [hm,not_lt.mpr ri.1,not_lt.mpr ri.2,not_lt.mpr ro.1,not_lt.mpr ro.2]
  split_ifs <;> simp_all

theorem overflow_projection :
    [SourceOverflow.wrap,.saturate,.error].map (fun o => (o.text,o.hardware)) =
      [("Wrap",.wrap),("Saturate",.saturate),("Error",.wrap)] := rfl

theorem no_clipping (c : Configuration) (old : Paths) (h : Admitted c.model) :
    let g := draw c old
    let d := chop c.model
    let q := quantizer c.model
    g.point = c.binPtIn+1 ∧ d < g.point.toNat ∧
    g.constant.read g.paths.widen g.point.toNat =
      (if q = .truncate ∨ q = .roundInf then 0 else 2^d-1) := by
  have hd : chop c.model < (c.binPtIn+1).toNat := by
    simp only [Admitted,chop,Configuration.model] at *
    omega
  exact ⟨rfl,hd,bias_exact _ _ _ _ hd.le⟩

theorem stock_parity (c : Configuration) (old : Paths) (h : c.binPtOut = 0)
    (q : c.q = .roundEven ∨ c.q = .roundOdd) (hw : 0 < c.binPtIn) :
    (draw c old).paths.parity = true ∧
    SliceValid c.model c.binPtIn.toNat old := by
  have he : quantizer c.model = c.q := by simp [quantizer,Configuration.model,h,ne_of_lt hw]
  have hd : chop c.model = c.binPtIn.toNat := by simp [chop,Configuration.model,h]
  have hn : 0 < c.binPtIn.toNat := by omega
  constructor
  · change (installed c.model old).parity = true
    unfold installed
    split
    · rfl
    · rename_i miss
      rw [migration_iff,he,hd] at miss
      by_contra ha
      exact miss (.inl ⟨q,hn,h,by simpa using ha⟩)
  · exact ⟨hn,fun _ => .inr ⟨hd,.inr (.inl h)⟩⟩


/-- A normal callback with valid integer points reaches the ordered empty
    recheck with the original (uncast) key. On a miss, every represented
    successful nonlibrary resolution executes the proved circuit. -/
theorem callback_execution (hash : Hash) (s : Context) (m : Mask) (c : Configuration)
    (hm : s.maskType = "convert") (hl : s.library = false)
    (hi : m.bpIn = num c.binPtIn) (ho : m.bpOut = num c.binPtOut) (ha : Admitted c.model)
    (he : checkAll s.workspace (stateArgs (callback m)) = .ok ())
    (hc : hit hash s.cache (callback m) = false)
    (hr : resolve c.binPtIn c.binPtOut (callback m) = .ok c)
    (ins : Streams) (T : ℕ) :
    let need := needUpgrade c.model s.old
    let action := munge s (callback m) need
    initializeMask hash s (callback m) =
      .redrawn action need s.selfModifiable (if action == .skip then s.link else .inactive)
        (draw c s.old) (save hash false (callback m)) ∧
    execute (draw c s.old) ins T = specification c.model s.old ins T := by
  refine ⟨?_,execution_contract c s.old ins T ha⟩
  have hv : validate m.bpIn m.bpOut = .ok (c.binPtIn,c.binPtOut) := by
    simp only [Admitted,Configuration.model] at ha
    rw [hi,ho,validate_int]
    split_ifs <;> first | rfl | omega
  rw [before_cache,(point_lookup m).1,(point_lookup m).2,hv]
  simp only [hm,↓reduceIte,afterPoints,he,hc,Bool.false_eq_true,hr,redraw,hl,
    Bool.false_or,Bool.and_false,Bool.or_false]
  cases h : needUpgrade c.model s.old
  · rfl
  · simp [munge,hl,upgradeError]
    split_ifs <;> first | rfl | contradiction

theorem empty_and_shape (k : Class) (dims : Shape) (xs : List Scalar) (z : Bool)
    (items : List Value) :
    (empty (.array k dims xs z) = true ↔ 0 ∈ dims) ∧
    (empty (.cell dims items) = true ↔ 0 ∈ dims) := by
  simp [empty]

theorem pack_order (a : Args) :
    pack a = .cell [1,2*a.length] (a.flatMap fun pair => [text pair.1,pair.2]) := rfl

theorem version_equality (k : Class) (s : Shape) (xs : List Scalar) (complex : Bool) :
    isequal (.array k s xs complex) (num 3) = true ↔ s = [1,1] ∧ xs = [realInt 3] := by
  rw [num,row,(array_comparisons _ _ _ _ _ _ _ _).2.1]
  simp [Scalar.nan,realInt]
  rintro _ rfl
  simp

end Casper.Convert.Family
