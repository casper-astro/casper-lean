/- Exhaustive resolved configuration and source-interface facts for rcmult. -/
import CasperLean.Blocks.RcmultModel
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

namespace Casper.Rcmult
open Casper.HW

theorem machine_zero_structure (realConfig imagConfig : ChildConfig) :
    (machine 0 realConfig imagConfig).blocks = [] ∧
      (machine 0 realConfig imagConfig).wires = [] := by
  simp [machine]

theorem checked_negative (p : Config) (hp : p.multLatency < 0) :
    checked p = .error "rcmult: negative resolved latency (Lean adapter)" := by
  simp [checked, hp]

theorem checked_nonnegative (p : Config) (hp : 0 ≤ p.multLatency) :
    checked p = .ok (generate p.owned p.multLatency.toNat p.realConfig p.imagConfig) := by
  simp [checked, show ¬p.multLatency < 0 by omega]

theorem checked_zero (p : Config) (hp : p.multLatency = 0) :
    checked p = .ok (generate p.owned 0 p.realConfig p.imagConfig) := by
  simp [checked, hp]

theorem checked_positive (p : Config) (hp : 0 < p.multLatency) :
    0 < p.multLatency.toNat ∧
      (p.multLatency.toNat : ℤ) = p.multLatency ∧
      checked p = .ok (generate p.owned p.multLatency.toNat p.realConfig p.imagConfig) := by
  exact ⟨by omega, Int.toNat_of_nonneg (by omega), checked_nonnegative p (by omega)⟩

/-- All integer latencies, including rejected negatives and successful empty
zero, and every pair of independently resolved child settings are covered. -/
theorem configuration_coverage (p : Config) :
    (p.multLatency < 0 ∧
      checked p = .error "rcmult: negative resolved latency (Lean adapter)") ∨
    (p.multLatency = 0 ∧ p.owned = false ∧ ∃ nl, checked p = .ok nl ∧
      nl.blocks = [] ∧ nl.wires = []) ∨
    (p.multLatency = 0 ∧ p.owned = true ∧
      checked p = .ok (drawing 0 p.realConfig p.imagConfig)) ∨
    (0 < p.multLatency ∧ 0 < p.multLatency.toNat ∧
      (p.multLatency.toNat : ℤ) = p.multLatency ∧
      checked p = .ok (generate p.owned p.multLatency.toNat p.realConfig p.imagConfig)) := by
  by_cases hn : p.multLatency < 0
  · exact Or.inl ⟨hn, checked_negative p hn⟩
  · by_cases hz : p.multLatency = 0
    · cases ho : p.owned with
      | false => exact Or.inr (Or.inl ⟨hz, rfl, machine 0 p.realConfig p.imagConfig,
          by rw [checked_zero p hz, ho]; rfl, machine_zero_structure p.realConfig p.imagConfig⟩)
      | true => exact Or.inr (Or.inr (Or.inl ⟨hz, rfl, by rw [checked_zero p hz, ho]; rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, checked_positive p (by omega)⟩))

/-- The public mask default is the empty drawing, irrespective of the two
latent child choices. No child primitive is instantiated by this branch. -/
theorem mask_default (realConfig imagConfig : ChildConfig) :
    checked {realConfig := realConfig, imagConfig := imagConfig} =
      .ok (machine 0 realConfig imagConfig) := rfl

theorem model_defaults :
    ({} : Config).multLatency = 0 ∧
      checked ({} : Config) = .ok (machine 0 {} {}) := by
  exact ⟨rfl, rfl⟩

theorem resolution_partition (raw : Option ℤ) :
    (raw = none ∧ resolveLatency raw =
      .error "rcmult: missing resolved mult_latency (Lean adapter)") ∨
    (∃ z, raw = some z ∧ resolveLatency raw = .ok z) := by
  cases raw with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some z => exact Or.inr ⟨z, rfl, rfl⟩

/-- Seven nodes and six wires in every positive mode; every child precision,
signedness, quantizer, overflow policy and implementation flag leaves topology fixed. -/
theorem machine_size (L : ℕ) (hL : L ≠ 0) (realConfig imagConfig : ChildConfig) :
    (machine L realConfig imagConfig).blocks.length = 7 ∧
      (machine L realConfig imagConfig).wires.length = 6 := by
  simp [machine, drawing, installed, hL]

theorem machine_nodes (L : ℕ) (hL : L ≠ 0) (realConfig imagConfig : ChildConfig) :
    ((machine L realConfig imagConfig).blocks.map (·.1)) =
      [.d, .sin, .cos, .mult0, .mult1, .real, .imag] := by
  simp [machine, drawing, installed, hL]

/-- Exact input inventory: d, sin, cos. No reset, enable, ready, or valid input. -/
theorem input_ports (L : ℕ) (hL : L ≠ 0) (realConfig imagConfig : ChildConfig) :
    ((machine L realConfig imagConfig).blocks.filterMap fun b =>
      match b.2 with | .inport k => some k | _ => none) = [1, 2, 3] := by
  cases hr : realConfig.precision <;> cases hi : imagConfig.precision <;>
    simp [machine, drawing, installed, hL, primitive, hr, hi]

/-- Exact output inventory: separate real and imaginary words, without packing
or a sideband. The two operands share d and use cos/sin in that order. -/
theorem output_ports (L : ℕ) (hL : L ≠ 0) (realConfig imagConfig : ChildConfig) :
    ((machine L realConfig imagConfig).blocks.filterMap fun b =>
      match b.2 with | .outport k => some k | _ => none) = [1, 2] := by
  cases hr : realConfig.precision <;> cases hi : imagConfig.precision <;>
    simp [machine, drawing, installed, hL, primitive, hr, hi]

theorem named_kinds (L : ℕ) (hL : L ≠ 0) (realConfig imagConfig : ChildConfig) :
    ((machine L realConfig imagConfig).blocks.map fun b =>
      ((machine L realConfig imagConfig).name b.1, b.2.kind)) =
      [("d", "Inport"), ("sin", "Inport"), ("cos", "Inport"),
       ("Mult0", "xbsIndex_r4/Mult"), ("Mult1", "xbsIndex_r4/Mult"),
       ("real", "Outport"), ("imag", "Outport")] := by
  cases hr : realConfig.precision <;> cases hi : imagConfig.precision <;>
    simp [machine, drawing, installed, hL, installedName, nodeName, primitive, hr, hi, Prim.kind]

theorem port_primitives (L : ℕ) (hL : L ≠ 0) (realConfig imagConfig : ChildConfig) :
    (machine L realConfig imagConfig).prim .d = some (.inport 1) ∧
      (machine L realConfig imagConfig).prim .sin = some (.inport 2) ∧
      (machine L realConfig imagConfig).prim .cos = some (.inport 3) ∧
      (machine L realConfig imagConfig).prim .real = some (.outport 1) ∧
      (machine L realConfig imagConfig).prim .imag = some (.outport 2) := by
  simp [machine, drawing, installed, hL, Netlist.prim]

/-- Every driver, including all unused port numbers, is determined without any
data premise. The input d is shared and never exchanged with sine or cosine. -/
theorem drivers (L : ℕ) (hL : L ≠ 0) (realConfig imagConfig : ChildConfig)
    (b : Node) (j : ℕ) :
    (machine L realConfig imagConfig).driver b j =
      if b = .mult0 ∧ j = 2 then some (.cos, 1)
      else if b = .mult1 ∧ j = 2 then some (.sin, 1)
      else if b = .mult1 ∧ j = 1 then some (.d, 1)
      else if b = .mult0 ∧ j = 1 then some (.d, 1)
      else if b = .real ∧ j = 1 then some (.mult0, 1)
      else if b = .imag ∧ j = 1 then some (.mult1, 1)
      else none := by
  cases b <;> by_cases h1 : j = 1 <;> by_cases h2 : j = 2 <;>
    simp [machine, drawing, installed, hL, Netlist.driver, h1, h2]
  all_goals simp_all [eq_comm]

/-- The two executable children have the requested latency, two data operands,
and one result each. They have no stateful control transition or extra ports. -/
theorem child_contract (L : ℕ) (hL : L ≠ 0) (realConfig imagConfig : ChildConfig) :
    (machine L realConfig imagConfig).prim .mult0 = some (primitive realConfig L) ∧
      (machine L realConfig imagConfig).prim .mult1 = some (primitive imagConfig L) ∧
      (primitive realConfig L).kind = "xbsIndex_r4/Mult" ∧
      (primitive imagConfig L).kind = "xbsIndex_r4/Mult" ∧
      (primitive realConfig L).arity = 2 ∧ (primitive imagConfig L).arity = 2 ∧
      (primitive realConfig L).outPorts = 1 ∧ (primitive imagConfig L).outPorts = 1 ∧
      (primitive realConfig L).latency = L ∧ (primitive imagConfig L).latency = L ∧
      (primitive realConfig L).stateful = false ∧
      (primitive imagConfig L).stateful = false := by
  cases hr : realConfig.precision <;> cases hi : imagConfig.precision <;>
    simp [machine, drawing, installed, hL, Netlist.prim, primitive, hr, hi,
      Prim.kind, Prim.arity, Prim.outPorts, Prim.latency, Prim.stateful]

theorem source_assignments :
    sourceAssignedParams =
      [("n_bits", "8"), ("bin_pt", "2"), ("latency", "double(mult_latency)"),
       ("use_rpm", "off"), ("placement_style", "Rectangular shape")] ∧
      sourcePosition .mult0 = "[160 27 210 78]" ∧
      sourcePosition .mult1 = "[160 107 210 158]" := by
  exact ⟨rfl, rfl, rfl⟩

theorem ownership_iff (t m : String) :
    mixerOwned t m = true ↔ t = "block" ∧ m = "mixer" := by simp [mixerOwned]

theorem generate_partition (o : Bool) (L : ℕ) (rc ic : ChildConfig) :
    generate o L rc ic =
      if L = 0 ∧ o = false then Netlist.mk [] [] (fun _ => "") else drawing L rc ic := by
  cases o <;> by_cases h : L = 0 <;> simp [generate,machine,h]

/-- Independent concrete primitive inventory. The two child modes differ in
implementation overrides even when the arithmetic happens to coincide. -/
def expectedMult (L : ℕ) (c : ChildConfig) : Prim :=
  let b := if L = 0 then true else c.behavioral
  let e := if L = 0 then false else c.embedded
  match c.precision with
  | .full => .mult L b e
  | .user a q o => .multUser a 8 2 q o L b e

theorem installed_exact (L : ℕ) (c : ChildConfig) :
    primitive (installed L c) L = expectedMult L c := by
  cases hp : c.precision <;> by_cases h : L = 0 <;> simp [installed,primitive,expectedMult,h,hp]

theorem primitive_parameters (L : ℕ) (c : ChildConfig) :
    (primitive (installed L c) L).params =
      [("latency",toString L)] ++
      (match c.precision with
       | .full => [("precision","Full")]
       | .user a q o => [("precision","User Defined"), ("arith_type",Prim.arithStr a),
           ("n_bits","8"), ("bin_pt","2"), ("quantization",quantStr q), ("overflow",ovfStr o)]) ++
      [("en","off"), ("use_behavioral_HDL", if L = 0 then "on" else Prim.onOff c.behavioral),
       ("use_embedded", if L = 0 then "off" else Prim.onOff c.embedded)] := by
  rw [installed_exact]
  cases h : c.precision <;> by_cases hz : L = 0 <;> simp [expectedMult,h,hz,Prim.params,Prim.onOff]
  all_goals decide

theorem active_blocks (o : Bool) (L : ℕ) (rc ic : ChildConfig) (ha : L ≠ 0 ∨ o = true) :
    (generate o L rc ic).blocks =
      [(.d,.inport 1), (.sin,.inport 2), (.cos,.inport 3),
       (.mult0,expectedMult L rc), (.mult1,expectedMult L ic),
       (.real,.outport 1), (.imag,.outport 2)] := by
  have h : ¬ (L = 0 ∧ o = false) := by grind
  rw [generate_partition, ite_eq_right h, ← installed_exact, ← installed_exact]
  rfl

theorem active_wires (o : Bool) (L : ℕ) (rc ic : ChildConfig) (ha : L ≠ 0 ∨ o = true) :
    (generate o L rc ic).wires =
      [⟨.cos,1,.mult0,2⟩, ⟨.sin,1,.mult1,2⟩, ⟨.d,1,.mult1,1⟩,
       ⟨.d,1,.mult0,1⟩, ⟨.mult0,1,.real,1⟩, ⟨.mult1,1,.imag,1⟩] ∧
    routes o L rc ic = (generate o L rc ic).wires.map (fun w => (w,"autorouting","on")) := by
  have h : ¬ (L = 0 ∧ o = false) := by grind
  unfold routes
  rw [generate_partition, ite_eq_right h]
  exact ⟨rfl,rfl⟩

theorem all_assignments (L : ℕ) :
    assigned (L == 0) = [("n_bits","8"),("bin_pt","2")] ++
      (if L = 0 then [("use_behavioral_HDL","on"),("use_embedded","off")] else []) ++
      [("latency","double(mult_latency)"),("use_rpm","off"),
       ("placement_style","Rectangular shape")] := by simp [assigned]

theorem active_inventory (o : Bool) (L : ℕ) (rc ic : ChildConfig) (ha : L ≠ 0 ∨ o = true) :
    inventory o L rc ic =
      [("d","built-in/Inport",[("Port","1")],.text "[15 33 45 47]"),
       ("sin","built-in/Inport",[("Port","2")],.text "[75 138 105 152]"),
       ("cos","built-in/Inport",[("Port","3")],.text "[75 58 105 72]"),
       (if L = 0 then "Mult0_comb" else "Mult0","xbsIndex_r4/Mult",assigned (L == 0),
        .vector [160,27,210,78]),
       (if L = 0 then "Mult1_comb" else "Mult1","xbsIndex_r4/Mult",assigned (L == 0),
        .vector [160,107,210,158]),
       ("real","built-in/Outport",[("Port","1")],.text "[235 48 265 62]"),
       ("imag","built-in/Outport",[("Port","2")],.text "[235 128 265 142]")] := by
  have h : ¬ (L = 0 ∧ o = false) := by grind
  unfold inventory
  rw [generate_partition, ite_eq_right h]
  cases hr : (installed L rc).precision <;> cases hi : (installed L ic).precision <;>
    simp [drawing, primitive, hr, hi, Prim.kind, installedName, nodeName, settings, placement,
      sourcePosition]

theorem child_defaults :
    ({} : ChildConfig) = ⟨.full,false,true⟩ ∧ ({} : Config) = ⟨0,false,{},{}⟩ := ⟨rfl,rfl⟩

/- MATLAB values after evaluation. Shapes are MATLAB size vectors and elements
are in column-major order. Finite components denote the already represented
values, including rounded floating inputs. Signed zeros share one value. -/
inductive Class
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64
  | logical | char
  deriving DecidableEq

inductive Component
  | finite (q : ℚ)
  | nan | posInf | negInf
  deriving DecidableEq

abbrev Number := Component × Component

mutual
inductive Value
  | array (cls : Class) (shape : List ℕ) (entries : List Number)
  | cell (shape : List ℕ) (entries : Values)
  deriving DecidableEq
inductive Values
  | nil
  | cons (head : Value) (tail : Values)
  deriving DecidableEq
end

def realNumber (q : ℚ) : Number := (.finite q, .finite 0)
def scalar (c : Class) (q : ℚ) : Value := .array c [1,1] [realNumber q]
def logical (b : Bool) := scalar .logical (if b then 1 else 0)
def missing : Value := .array .double [1,1] [(.nan,.finite 0)]

def utf16 (s : String) : List ℕ := s.toList.flatMap fun c =>
  let u := c.toNat
  if u < 0x10000 then [u]
  else [0xD800 + (u - 0x10000) / 1024, 0xDC00 + (u - 0x10000) % 1024]

def text (s : String) : Value :=
  let us := utf16 s
  .array .char (if us.isEmpty then [0,0] else [1,us.length]) (us.map fun u => realNumber u)

def isEmpty : Value → Bool
  | .array _ dims _ | .cell dims _ => dims.contains 0

mutual
def eraseClasses : Value → Value
  | .array _ dims xs => .array .double dims xs
  | .cell dims xs => .cell dims (eraseEntries xs)
def eraseEntries : Values → Values
  | .nil => .nil
  | .cons v vs => .cons (eraseClasses v) (eraseEntries vs)
end

mutual
def hasNaN : Value → Bool
  | .array _ _ xs => xs.any fun x => decide (x.1 = .nan ∨ x.2 = .nan)
  | .cell _ vs => entriesNaN vs
def entriesNaN : Values → Bool
  | .nil => false
  | .cons v vs => hasNaN v || entriesNaN vs
end

def isequaln (v w : Value) : Bool := decide (eraseClasses v = eraseClasses w)
def isequal (v w : Value) : Bool := isequaln v w && !hasNaN v && !hasNaN w
/-- On the canonical value representation strict structural comparison realizes
same_values, including class at every depth and equal corresponding NaNs. -/
def sameValues (v w : Value) : Bool := decide (v = w)

theorem leaf_comparison (c d : Class) (s t : List ℕ) (x y : List Number) :
    (isequaln (.array c s x) (.array d t y) = true ↔ s = t ∧ x = y) ∧
    (isequal (.array c s x) (.array d t y) = true ↔
      s = t ∧ x = y ∧ ∀ a ∈ x, a.1 ≠ .nan ∧ a.2 ≠ .nan) ∧
    (sameValues (.array c s x) (.array d t y) = true ↔
      c = d ∧ s = t ∧ isequaln (.array c s x) (.array d t y) = true) := by
  simp [isequaln,isequal,sameValues,eraseClasses,hasNaN]
  grind

theorem recursive_snapshot (s t : List ℕ) (x y : Value) (xs ys : Values) :
    (sameValues (.cell s (.cons x xs)) (.cell t (.cons y ys)) = true ↔
      s = t ∧ sameValues x y = true ∧ xs = ys) ∧
    (sameValues (.cell s .nil) (.cell t .nil) = true ↔ s = t) := by
  simp [sameValues]

theorem utf16_exact (s : String) :
    utf16 s = s.toList.flatMap (fun c =>
      if c.toNat ≤ 65535 then [c.toNat]
      else [55296 + (c.toNat - 65536) / 1024, 56320 + (c.toNat - 65536) % 1024]) ∧
    text s = .array .char (if utf16 s = [] then [0,0] else [1,(utf16 s).length])
      ((utf16 s).map fun u => realNumber u) := by simp [text,utf16,Nat.lt_succ_iff]

theorem singleton_iff (c d : Class) (s : List ℕ) (r i q : ℚ) :
    (isequal (.array c s [(.finite r,.finite i)]) (scalar d q) = true ↔
       s = [1,1] ∧ r = q ∧ i = 0) ∧
    (sameValues (.array c s [(.finite r,.finite i)]) (scalar d q) = true ↔
       c = d ∧ s = [1,1] ∧ r = q ∧ i = 0) := by
  simp [isequal,isequaln,hasNaN,sameValues,eraseClasses,scalar,realNumber]

theorem empty_shapes (c d : Class) (s t : List ℕ) :
    (isEmpty (.array c s []) = true ↔ 0 ∈ s) ∧
    (isEmpty (.cell t .nil) = true ↔ 0 ∈ t) ∧
    (isequal (.array c s []) (.array d t []) = true ↔ s = t) ∧
    (sameValues (.array c s []) (.array d t []) = true ↔ c = d ∧ s = t) := by
  simp [isEmpty,isequal,isequaln,hasNaN,sameValues,eraseClasses]

theorem equality_examples :
    isequal (text "𝄞") (.array .uint16 [1,2] [realNumber 55348,realNumber 56606]) = true ∧
    isequal (text "A") (scalar .int32 65) = true ∧
    isequal (logical true) (scalar .single 1) = true ∧
    isequal missing missing = false ∧ isequaln missing missing = true ∧
    sameValues missing missing = true ∧
    isequal (.array .double [0,0] []) (.array .double [0,2] []) = false ∧
    isequal (.array .double [2,0] []) (.array .double [0,2] []) = false := by decide

/-- Callers supply well-formed alternating names and values. Recursive
defaults are the actual serialized cells found by first-match lookup. -/
def lookup (name : Value) : Values → Option Value
  | .cons k (.cons v rest) => if name = k then some v else lookup name rest
  | _ => none

theorem lookup_smaller {v n : Value} {xs : Values} (h : lookup n xs = some v) :
    sizeOf v < sizeOf xs := by
  match xs with
  | .nil | .cons _ .nil => simp [lookup] at h
  | .cons k (.cons a tail) =>
    rw [lookup] at h
    split at h
    · cases h; simp; omega
    · have := lookup_smaller h; simp; omega
termination_by sizeOf xs

def getVar (name : String) (xs : Values) : Value :=
  match lookup (text name) xs with
  | some v => v
  | none =>
    match _h : lookup (text "defaults") xs with
    | some (.cell _ ys) => getVar name ys
    | _ => missing
termination_by sizeOf xs
decreasing_by have := lookup_smaller _h; simp at this; omega

def pair (k : String) (v : Value) (xs : Values := .nil) : Values := .cons (text k) (.cons v xs)
def defaults := Value.cell [1,2] (pair "vmc_parameter_version" (scalar .double 1))
def callback (v : Value) := pair "mult_latency" v
def latencyArg (a : Values) := getVar "mult_latency" (pair "defaults" defaults a)
def stateArgs (o : Bool) (a : Values) := pair "defaults" defaults (pair "mixer_owned" (logical o) a)

theorem lookup_first (k : String) (v : Value) (a : Values) :
    getVar k (pair k v a) = v := by rw [getVar]; simp [pair,lookup]

theorem recursive_defaults (k : String) (xs ys : Values) (s : List ℕ)
    (hk : lookup (text k) xs = none)
    (hd : lookup (text "defaults") xs = some (.cell s ys)) :
    getVar k xs = getVar k ys := by rw [getVar]; simp only [hk]; split <;> grind

theorem no_default (k : String) (xs : Values)
    (hk : lookup (text k) xs = none) (hd : lookup (text "defaults") xs = none) :
    getVar k xs = missing := by rw [getVar]; simp [hk,hd]

theorem latency_resolution (a : Values) :
    latencyArg a = (lookup (text "mult_latency") a).getD missing := by
  have h : text "mult_latency" ≠ text "defaults" := by decide
  have absent : getVar "mult_latency" (pair "vmc_parameter_version" (scalar .double 1)) = missing :=
    no_default _ _ (by decide) (by decide)
  unfold latencyArg
  rw [getVar]
  cases ha : lookup (text "mult_latency") a <;>
    simp only [pair,lookup,h,↓reduceIte,ha,defaults,Option.getD]
  exact absent

theorem callback_exact (o : Bool) (v : Value) (a : Values) :
    callback v = .cons (text "mult_latency") (.cons v .nil) ∧
    latencyArg (pair "mult_latency" v a) = v ∧
    latencyArg (pair "latency" v) = missing ∧
    stateArgs o a = .cons (text "defaults")
      (.cons (.cell [1,2] (.cons (text "vmc_parameter_version") (.cons (scalar .double 1) .nil)))
        (.cons (text "mixer_owned") (.cons (scalar .logical (if o then 1 else 0)) a))) := by
  refine ⟨rfl,?_,?_,rfl⟩
  · rw [latency_resolution]; simp [pair,lookup]
  · rw [latency_resolution]; have h : text "mult_latency" ≠ text "latency" := by decide
    simp [pair,lookup,h]

def countValues : Values → ℕ
  | .nil => 0
  | .cons _ tail => countValues tail + 1

def snapshot (a : Values) := Value.cell [1,countValues a] a
abbrev Hash := Values → ℕ

/-- UserData.parameters is a setfield log, distinct from the ordered key. -/
structure Cache where
  version : Option Value := none
  state : Option ℕ := none
  saved : Option Value := none
  parameters : Option Values := none
  persistent : Bool := false

def parameter (name : Value) : Values → Option Value
  | .cons k (.cons v rest) => (parameter name rest).orElse fun _ =>
      if k = name then some v else none
  | _ => none

def save (hash : Hash) (lib : Bool) (a : Values) : Cache :=
  if lib then ⟨none,none,none,some a,true⟩
  else ⟨some (scalar .double 3),some (hash a),some (snapshot a),some a,true⟩

def invalidate (c : Cache) : Cache :=
  if c.parameters.isSome && c.state.isSome then { c with state := none } else c

def sameState (hash : Hash) (c : Cache) (a : Values) : Bool :=
  (c.version.any fun v => isequal v (scalar .double 3)) &&
  decide (c.state = some (hash a)) &&
  (c.saved.any fun v => sameValues v (snapshot a))

theorem version_iff (cls : Class) (dims : List ℕ) (xs : List Number) :
    isequal (.array cls dims xs) (scalar .double 3) = true ↔
      dims = [1,1] ∧ xs = [(.finite 3,.finite 0)] := by
  unfold scalar
  rw [(leaf_comparison cls .double dims [1,1] xs [realNumber 3]).2.1]
  simp [realNumber]
  grind

theorem same_state_iff (hash : Hash) (c : Cache) (a : Values) :
    sameState hash c a = true ↔
      (∃ v, c.version = some v ∧ isequal v (scalar .double 3) = true) ∧
      c.state = some (hash a) ∧ c.saved = some (.cell [1,countValues a] a) := by
  cases hs : c.saved <;> simp [sameState,sameValues,snapshot,Option.any_eq_true,and_assoc,hs]
  intros; exact decide_eq_true_iff

theorem save_exact (hash : Hash) (a : Values) :
    save hash false a = ⟨some (scalar .double 3),some (hash a),
      some (.cell [1,countValues a] a),some a,true⟩ ∧
    save hash true a = ⟨none,none,none,some a,true⟩ := ⟨rfl,rfl⟩

theorem save_roundtrip (hash : Hash) (lib : Bool) (a b : Values) :
    sameState hash (save hash lib a) b = true ↔ lib = false ∧ a = b := by
  have he : isequal (scalar .double 3) (scalar .double 3) = true := by decide
  cases lib <;> simp [same_state_iff,save,snapshot,he]
  grind

theorem collision_miss (hash : Hash) (c : Cache) (a : Values)
    (h : c.saved ≠ some (snapshot a)) : sameState hash c a = false := by
  simp [Bool.eq_false_iff,same_state_iff,show c.saved ≠ some (.cell [1,countValues a] a) from h]

theorem ownership_cache (hash : Hash) (a b : Values) (o p : Bool) :
    sameState hash (save hash false (stateArgs o a)) (stateArgs p b) = true ↔
      o = p ∧ a = b := by
  rw [save_roundtrip]
  cases o <;> cases p <;> simp [stateArgs,pair,logical,scalar,realNumber]

theorem invalidation (hash : Hash) (c : Cache) (a ps : Values) (hp : c.parameters = some ps) :
    invalidate c = {c with state := none} ∧ sameState hash (invalidate c) a = false ∧
    invalidate {c with parameters := none} = {c with parameters := none} := by
  cases c
  rename_i v s snap params persist
  change params = some ps at hp
  cases s <;> simp [invalidate,hp,sameState]

theorem first_read_last_write (a b : Value) :
    latencyArg (pair "mult_latency" a (callback b)) = a ∧
    parameter (text "mult_latency") (pair "mult_latency" a (callback b)) = some b := by
  refine ⟨(callback_exact false a (callback b)).2.1,?_⟩
  simp [parameter,callback,pair]

inductive Check
  | pass | unresolved | emptyMaskParam
  deriving DecidableEq

/-- slResolve's result is external. Only the evaluated edit is present on the
public mask. A blank expression does not invoke slResolve. -/
def inspectEmpty (blank : Bool) (resolved : Option Value) : Check :=
  if blank then .pass else
  match resolved with
  | none => .unresolved
  | some v => if isEmpty v then .pass else .emptyMaskParam

def precheck (probe : Check) : Values → Check
  | .cons k (.cons v rest) =>
    if isEmpty v && decide (k = text "mult_latency") && probe != .pass then probe
    else precheck probe rest
  | _ => .pass

inductive Mode | empty | comb | pipeline
  deriving DecidableEq

def mode (o : Bool) (v : Value) : Mode :=
  if isequal v (scalar .double 0) then (if o then .comb else .empty) else .pipeline

inductive Step
  | mask | parent (owned : Bool) | validate | compare | munge (args : Values)
  | resolve (v : Value) | invalidateState (c : Cache) | deleteLines
  | construct (kind : Mode) | clean | persist (c : Cache)
  | mismatch | failure (err : Check)

def redraw (hash : Hash) (lib o : Bool) (a : Values) (c : Cache) : List Step :=
  let v := latencyArg a
  [.munge a,.resolve v,.invalidateState (invalidate c),.deleteLines] ++
    (match mode o v with
     | .empty => []
     | m => [.construct m]) ++
    [.clean,.persist (save hash lib (stateArgs o a))]

def initTrace (hash : Hash) (lib : Bool) (mask t m : String) (probe : Check)
    (a : Values) (c : Cache) : List Step :=
  if mask ≠ "rcmult" then [.mask,.mismatch] else
  let o := mixerOwned t m
  let key := stateArgs o a
  let status := precheck probe key
  [.mask,.parent o,.validate] ++
    (if status != .pass then [.failure status] else
      .compare :: (if sameState hash c key then [] else redraw hash lib o a c))

theorem empty_guard (v : Value) (b : Bool) (result : Option Value) (p : Check) (o : Bool) :
    inspectEmpty b result = (if b then .pass else match result with
      | none => .unresolved
      | some w => if isEmpty w then .pass else .emptyMaskParam) ∧
    precheck p (stateArgs o (callback v)) = (if isEmpty v then p else .pass) := by
  refine ⟨rfl,?_⟩
  cases p <;> cases v <;>
    simp [stateArgs,callback,defaults,logical,scalar,pair,precheck,isEmpty]

theorem callback_order (hash : Hash) (lib : Bool) (mask t m : String) (p : Check)
    (v : Value) (c : Cache) :
    let o := mixerOwned t m
    let a := callback v
    let k := stateArgs o a
    initTrace hash lib mask t m p a c =
      if mask ≠ "rcmult" then [.mask,.mismatch] else
      [.mask,.parent o,.validate] ++
        (if isEmpty v ∧ p ≠ .pass then [.failure p] else
         if sameState hash c k then [.compare] else
         [.compare,.munge a,.resolve v,.invalidateState (invalidate c),.deleteLines] ++
         (if isequal v (scalar .double 0) then
           if o then [.construct .comb] else []
          else [.construct .pipeline]) ++ [.clean,.persist (save hash lib k)]) := by
  have he := (empty_guard v false none p (mixerOwned t m)).2
  have hr : latencyArg (callback v) = v := (callback_exact false v .nil).2.1
  dsimp only
  unfold initTrace
  split
  · rfl
  · simp only [he,redraw,hr,mode]
    cases p <;> cases isEmpty v <;>
      simp only [Bool.false_eq_true, false_and, true_and, ↓reduceIte]
    all_goals split_ifs <;> first | rfl | grind

theorem zero_modes (o : Bool) (c : Class) (q : ℚ) :
    mode o (scalar c q) =
      if q = 0 then (if o then .comb else .empty) else .pipeline := by
  simp [mode,isequal,isequaln,scalar,realNumber,eraseClasses,hasNaN]

/-- Direct-child lookup in reuse_block. A successful reference comparison
includes the upstream link-status and case normalization. -/
inductive Reuse
  | add | setExisting (h : ℕ) | replace (h : ℕ) | multiple
  deriving DecidableEq

def reuse (parent : String) (hits : List (String × ℕ)) (refMatch : ℕ → Bool)
    (forced : Bool) : Reuse :=
  match ((hits.filter (fun h => h.1 == parent)).map Prod.snd).eraseDups with
  | [] => .add
  | [h] => if refMatch h || forced then .setExisting h else .replace h
  | _ => .multiple

theorem direct_child_reuse (refMatch : ℕ → Bool) (f : Bool) :
    reuse "a" [("b",1)] refMatch f = .add ∧
    reuse "a" [("a",1),("b",2),("a",1)] refMatch f =
      (if refMatch 1 ∨ f then .setExisting 1 else .replace 1) ∧
    reuse "a" [("a",1),("a",2)] refMatch f = .multiple := by
  refine ⟨rfl,?_,rfl⟩
  change (if refMatch 1 || f then Reuse.setExisting 1 else .replace 1) = _
  simp


theorem ordinary_names :
    nodeName .mult0 = "Mult0" ∧ nodeName .mult1 = "Mult1" := ⟨rfl,rfl⟩

theorem recursive_isequal (s t : List ℕ) (v w : Value) (xs ys : Values) :
    (isequaln (.cell s (.cons v xs)) (.cell t (.cons w ys)) = true ↔
      s = t ∧ isequaln v w = true ∧ eraseEntries xs = eraseEntries ys) ∧
    (isequal (.cell s (.cons v xs)) (.cell t (.cons w ys)) = true ↔
      s = t ∧ isequal v w = true ∧ eraseEntries xs = eraseEntries ys ∧
        entriesNaN xs = false ∧ entriesNaN ys = false) := by
  simp [isequal,isequaln,eraseClasses,eraseEntries,hasNaN,entriesNaN]
  grind

theorem serialized_defaults (key : String) (a : Values) (shape : List ℕ)
    (hk : text key ≠ text "defaults") :
    getVar key (pair "defaults" (.cell shape a)) = getVar key a := by
  apply recursive_defaults key _ a shape
  · simp [pair,lookup,hk]
  · simp [pair,lookup]

theorem callback_collision (hash : Hash) (o : Bool) (v w : Value) :
    sameState hash (save hash false (stateArgs o (callback v)))
      (stateArgs o (callback w)) = true ↔ v = w := by
  simp [ownership_cache,callback,pair]

theorem nested_change_miss (hash : Hash) (o : Bool) (c d : Class) (s t : List ℕ)
    (xs : List Number) (change : c ≠ d ∨ s ≠ t) :
    let wrap := fun v => callback (.cell [1,1] (.cons (.cell [1,1] (.cons v .nil)) .nil))
    sameState hash (save hash false (stateArgs o (wrap (.array c s xs))))
      (stateArgs o (wrap (.array d t xs))) = false := by
  simp [Bool.eq_false_iff,callback_collision]
  grind

theorem empty_diagnostics (s : List ℕ) (c : Class) (h : 0 ∈ s) :
    inspectEmpty false (some (.array c s [])) = .pass ∧
    inspectEmpty false (some (.cell s .nil)) = .pass ∧
    inspectEmpty false none = .unresolved ∧ inspectEmpty true none = .pass ∧
    inspectEmpty false (some (scalar .double 0)) = .emptyMaskParam := by
  simp [inspectEmpty,isEmpty,h,scalar]

theorem mask_default_argument :
    latencyArg (callback (scalar .double 0)) = scalar .double 0 ∧
    latencyArg .nil = missing ∧
    latencyArg (pair "defaults" (.cell [1,2] (callback (scalar .double 2)))) = missing := by
  refine ⟨(callback_exact false (scalar .double 0) .nil).2.1,?_,?_⟩
  · rw [latency_resolution]; rfl
  · rw [latency_resolution]
    have h : text "mult_latency" ≠ text "defaults" := by decide
    simp [pair,lookup,h]

/-- The two helper pairs and one edit form six entries in a single row. -/
theorem callback_snapshot (o : Bool) (v : Value) :
    snapshot (stateArgs o (callback v)) = .cell [1,6] (stateArgs o (callback v)) := by
  rfl

/-- An exhausted lookup returns MATLAB's scalar double NaN. -/
theorem missing_double :
    missing = .array .double [1,1] [(.nan,.finite 0)] ∧
    latencyArg .nil = .array .double [1,1] [(.nan,.finite 0)] := by
  exact ⟨rfl, mask_default_argument.2.1⟩

/-- Only the evaluated edit can trigger the probe. Other keys, even with
empty values, leave the remaining name/value pairs to be checked. -/
theorem precheck_skip_other (p : Check) (k v : Value) (rest : Values)
    (hk : k ≠ text "mult_latency") :
    precheck p (.cons k (.cons v rest)) = precheck p rest := by
  simp [precheck, hk]

end Casper.Rcmult

namespace Casper.Rcmult
namespace Simulink
open Casper.Simulink

open Casper.HW

/-- Ports are d, sin, cos. Output zero uses cos, output one uses sin. -/
def inputs (d sin cos : Ty) : Ports := join (single d) (join (single sin) (single cos))

def outputs (rc ic : ChildConfig) (d sin cos : Ty) : Ports :=
  join (single (product rc ⟨d, 0⟩ ⟨cos, 0⟩).ty) (single (product ic ⟨d, 0⟩ ⟨sin, 0⟩).ty)

def encode {d sin cos : Ty} (x : Stream (inputs d sin cos)) (t : Nat) : Bridge.Bank :=
  #[Bridge.history (fun k => (x k).tv (.inl ())) t,
    Bridge.history (fun k => (x k).tv (.inr (.inl ()))) t,
    Bridge.history (fun k => (x k).tv (.inr (.inr ()))) t]

def index : Unit ⊕ Unit → Nat := Sum.elim (fun _ => 0) (fun _ => 1)

/-- Read the marker delay from the installed real multiplier. -/
def delay (n : Netlist Node) : Nat :=
  ((n.prim .mult0).map Prim.latency).getD 0

/-- The active interface includes the mixer-owned combinational drawing. -/
def block (L : Nat) (rc ic : ChildConfig) (d sin cos : Ty) :
    SimulinkBlock (inputs d sin cos) (outputs rc ic d sin cos) :=
  let n := generate true L rc ic
  Bridge.dataBlock (.ok n) encode index (delay n)

theorem spec (L : Nat) (rc ic : ChildConfig) (d sin cos : Ty) :
    Spec (block L rc ic d sin cos) (fun x t =>
      ⟨fun i => Bridge.unpack ((outputs rc ic d sin cos).ty i)
        (Bridge.read ((drawing L rc ic).run (encode x t) t) (index i) t),
       shift L false (pulses x) t⟩) := by
  have timing : delay (generate true L rc ic) = L := by
    by_cases h : L = 0
    · subst L
      exact primitive_latency (installed 0 rc) 0
    · have hp : generate true L rc ic = machine L rc ic := by simp [generate, h]
      rw [hp, delay, (child_contract L h rc ic).1]
      exact primitive_latency rc L
  intro x
  simp only [block, timing]
  rw [generate_partition, ite_eq_right (by simp)]
  rfl

theorem sync (L : Nat) (rc ic : ChildConfig) (d sin cos : Ty) :
    SyncContract (block L rc ic d sin cos) L := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec L rc ic d sin cos x]
  rfl

end Simulink
end Casper.Rcmult
