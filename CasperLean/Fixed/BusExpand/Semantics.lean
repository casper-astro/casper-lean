import CasperLean.Fixed.BusExpand.Graph

namespace Casper.Fixed.BusExpand

structure Word where
  width : Nat
  bits : Nat
  bp : Int
  kind : Kind
  deriving DecidableEq

abbrev Sample := Option Word

def Word.numerator (v : Word) : Int :=
  if v.kind = .signed ∧ 2^(v.width-1) ≤ v.bits then (v.bits : Int) - 2^v.width else v.bits

/-- Field spec in terms of the actual incoming MSB. Underwidth is per field. -/
def field (x : Slot) (input : Sample) : Sample := do
  let v ← input
  if x.offset + x.lane.width ≤ v.width then
    some ⟨x.lane.width, v.bits / 2^(v.width - x.offset - x.lane.width) % 2^x.lane.width,
      x.lane.bp, x.lane.kind⟩
  else none

theorem every_bit (x : Slot) (v y : Word) (h : field x (some v) = some y) :
    x.offset + x.lane.width ≤ v.width ∧ y.width = x.lane.width ∧ y.bp = x.lane.bp ∧
    y.kind = x.lane.kind ∧ y.bits < 2^x.lane.width ∧
    (∀ j < x.lane.width, y.bits.testBit j =
      v.bits.testBit (v.width - x.offset - x.lane.width + j)) ∧
    y.numerator = (if x.lane.kind = .signed ∧ 2^(x.lane.width-1) ≤ y.bits
      then (y.bits : Int) - 2^x.lane.width else y.bits) := by
  simp [field] at h
  obtain ⟨_, rfl⟩ := h
  refine ⟨by assumption,rfl,rfl,rfl,Nat.mod_lt _ (Nat.two_pow_pos _),?_,rfl⟩
  intro j hj
  simp [Nat.testBit_mod_two_pow, hj, Nat.testBit_div_two_pow, Nat.add_comm]

theorem field_present (x : Slot) (v : Word) :
    (field x (some v)).isSome = decide (x.offset + x.lane.width ≤ v.width) := by
  simp [field]
  split <;> simp_all

def sliceSample (width : Nat) (upper : Int) (b : Bool) (input : Sample) : Sample := do
  let v ← input
  let hi := (v.width : Int) + upper
  if 0 ≤ hi - width ∧ hi ≤ v.width then
    some ⟨width, v.bits >>> (hi - width).toNat % 2^width, 0, if b then .boolean else .unsigned⟩
  else none

def castSample (signed : Bool) (bp : Int) (input : Sample) : Sample :=
  input.map fun v => {v with kind := if signed then .signed else .unsigned, bp}

theorem pipeline (x : Slot) (v : Sample) (hv : x.lane.Valid) (hk : x.lane.kept = true) :
    let z := sliceSample x.lane.width (-(x.offset : Int)) (decide (x.lane.kind = .boolean)) v
    (if x.lane.kind = .boolean then z
     else castSample (decide (x.lane.kind = .signed)) x.lane.bp z) = field x v := by
  rcases x with ⟨⟨w,b,k⟩,i,r,o⟩
  cases v with
  | none => cases k <;> rfl
  | some v =>
    have he : (0 ≤ (v.width : Int) + -(o : Int) - w ∧ (v.width : Int) + -(o : Int) ≤ v.width)
        ↔ o + w ≤ v.width := by omega
    have ht : ((v.width : Int) + -(o : Int) - w).toNat = v.width - o - w := by omega
    cases k <;> simp [Lane.Valid, Lane.kept] at hv hk
    all_goals
      simp only [sliceSample, castSample, field, bind, Option.bind_some, he, ht, Nat.shiftRight_eq_div_pow]
      split <;> simp_all

inductive Target where
  | model (port : Nat)
  | workspace (name : String)
  deriving DecidableEq
abbrev Event := Target × Sample
abbrev Signals := Id → Sample

def transform (n : Node) (v : Sample) : Sample :=
  match n with
  | .slice _ w hi b => sliceSample w hi b v
  | .cast _ true sign true bp => castSample sign bp v
  | .gateway _ false | .sink .. | .output .. => v
  | _ => none

def observe (n : Node) (v : Sample) : List Event :=
  match n with
  | .sink _ cfg => [(.workspace cfg.variableName,v)]
  | .output _ _ rank => [(.model rank,v)]
  | _ => []

/-- Topological execution uses the paired physical wire, checking its destination
and both port numbers. Only the source address selects the driving signal. -/
def execute (env : Signals) : List Step → List Event
  | [] => []
  | (n,w)::rest =>
    let connected := w.dst = n.id ∧ w.sourcePort = 1 ∧ w.destPort = 1
    let result := transform n (if connected then env w.src else none)
    observe n result ++ execute (fun i => if i = n.id then result else env i) rest

def cycle (g : Graph) (v : Sample) : List Event :=
  match g.nodes with
  | .input 1 :: ns => execute (fun i => if i = .bus then v else none) (ns.zip g.wires)
  | _ => []

def emit (s : Switches) (x : Slot) (v : Sample) : List Event :=
  (if s.log then [(.workspace (s.stem ++ "_" ++ toString x.block),v)] else []) ++
  (if s.model then [(.model x.rank,v)] else [])

def expected (c : Config) (input : Sample) :=
  (layout c.lanes).flatMap fun x => emit c.switches x (field x input)

set_option maxHeartbeats 1200000 in
theorem execute_path (n : Nat) (s : Switches) (x : Slot) (rest : List Step)
    (k : Sample → List Event) (env : Signals)
    (tail : ∀ d, execute d rest = k (d .bus))
    (hv : x.lane.Valid) (hk : x.lane.kept = true) :
    execute env (requiredPath n s x ++ rest) =
      emit s x (field x (env .bus)) ++ k (env .bus) := by
  rw [← pipeline x (env .bus) hv hk]
  by_cases hb : x.lane.kind = .boolean <;> cases hl : s.log <;> cases hm : s.alsoModel <;>
    simp [requiredPath, destinations, execute, Node.id, observe, transform, emit, Switches.model,
      hb, hl, hm, tail] <;> rfl

theorem execute_all (n : Nat) (s : Switches) (xs : List Slot)
    (h : ∀ x ∈ xs, x.lane.Valid ∧ x.lane.kept = true) (env : Signals) :
    execute env (xs.flatMap (requiredPath n s)) =
      xs.flatMap fun x => emit s x (field x (env .bus)) := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    obtain ⟨hv,hk⟩ := h x (by simp)
    exact execute_path _ _ _ _ (fun v => xs.flatMap fun y => emit s y (field y v)) env
      (ih (fun y hy => h y (by simp [hy]))) hv hk

theorem cycle_exact (c : Config) (h : Legal c.lanes) (v : Sample) :
    cycle (draw c) v = expected c v := by
  rw [graph_exact c h]
  cases he : layout c.lanes with
  | nil => simp [required, expected, he, cycle]
  | cons x xs =>
    have hv (y : Slot) (hy : y ∈ x::xs) : y.lane.Valid ∧ y.lane.kept = true := by
      rw [← he] at hy
      have ht := slots_bounded _ _ _ y hy
      exact ⟨h.1 _ ht.1, ht.2.1⟩
    change execute (fun i => if i = .bus then v else none)
      (((required c).map Prod.fst).zip ((required c).map Prod.snd)) = _
    rw [List.zip_map']
    have hid : (fun a : Step => (a.1,a.2)) = id := rfl
    rw [hid, List.map_id, required, expected, he, execute_all _ _ _ hv]
    rfl

def run (g : Graph) (input : Nat → Sample) (t : Nat) := cycle g (input t)

theorem all_histories (c : Config) (h : Legal c.lanes) (input : Nat → Sample) (t : Nat) :
    run (draw c) input t = expected c (input t) := cycle_exact _ h _

theorem productive (c : Config) (h : Legal c.lanes) (x : Slot) (hx : x ∈ layout c.lanes)
    (v : Word) (hw : total c.lanes ≤ v.width) :
    ∃ y, field x (some v) = some y ∧
      (∀ e ∈ emit c.switches x (some y), e ∈ cycle (draw c) (some v)) ∧
      emit c.switches x (some y) ≠ [] := by
  have hb := (slots_bounded _ _ _ x hx).2.2.1
  have hp : (field x (some v)).isSome = true := by
    rw [field_present, decide_eq_true (by omega)]
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hp
  refine ⟨y,hy,?_,?_⟩
  · intro e he
    rw [cycle_exact c h]
    exact List.mem_flatMap.mpr ⟨x,hx,by rw [hy]; exact he⟩
  · cases hl : c.switches.log <;> simp [emit, Switches.model, hl]

end Casper.Fixed.BusExpand
