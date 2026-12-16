import CasperLean.Fixed.BusDelay.Mask

namespace Casper.Fixed.BusMux
open BusExpand (Class Scalar)
open BusScale (num vector on)

abbrev Value := BusScale.Value
abbrev Args := BusScale.Args

def defaults : Args :=
  [("n_inputs",num 1),("n_bits",vector .double false [.int 8,.int 7,.int 3,.int 4]),
   ("mux_latency",num 0),("cmplx",.text "off"),("misc",.text "off"),("draw_version",num 4)]

def call (n w : Value) (cx m : Bool) (l : Value) : Args :=
  [("n_inputs",n),("n_bits",w),("cmplx",.text (if cx then "on" else "off")),
   ("misc",.text (if m then "on" else "off")),("mux_latency",l)]

def library := call (num 0) (num 8) false false (num 0)

def get (a : Args) (k : String) := ((a ++ defaults).lookup k).getD (.other "missing" [] "")

theorem first_key (pre post : Args) (name : String) (v : Value)
    (h : name ∉ pre.map Prod.fst) : get (pre ++ (name,v)::post) name = v := by
  induction pre with
  | nil => simp [get]
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simpa [get, List.lookup, beq_eq_false_iff_ne.mpr h.1] using ih h.2

theorem mask_call (n w l : Value) (cx m : Bool) :
    call n w cx m l = [("n_inputs",n),("n_bits",w),
      ("cmplx",.text (if cx then "on" else "off")),
      ("misc",.text (if m then "on" else "off")),("mux_latency",l)] := rfl

def count : Value → Option Nat
  | .array _ 1 1 [.int z] => if z < 0 then none else some z.toNat
  | _ => none

theorem count_iff (v : Value) (n : Nat) :
    count v = some n ↔ ∃ c, v = .array c 1 1 [.int n] := by
  unfold count
  split <;> simp <;> grind

def positive : Scalar → Option Nat
  | .int z => if 0 < z then some z.toNat else none
  | _ => none

def widths (v : Value) : Option (List Nat) := do
  let (_,xs) ← BusScale.row v
  if xs.isEmpty then none else xs.mapM positive

theorem positive_iff (xs : List Scalar) (ws : List Nat) :
    xs.mapM positive = some ws ↔ xs = ws.map (fun w : Nat => Scalar.int w) ∧ ∀ w ∈ ws, 0 < w := by
  induction xs generalizing ws with
  | nil => simp; grind
  | cons x xs ih =>
    cases x with
    | other => cases ws <;> simp [List.mapM_cons,positive]
    | int z =>
      by_cases h : 0 < z
      · simp [List.mapM_cons,positive,h,Option.bind_eq_some_iff,ih]
        cases ws <;> simp <;> grind
      · cases ws <;> simp [List.mapM_cons,positive,h] <;> grind

theorem widths_iff (v : Value) (ws : List Nat) :
    widths v = some ws ↔ (∃ c r s, v = .array c r s (ws.map fun w : Nat => .int w) ∧
      (r = 1 ∨ s = 1)) ∧ ws ≠ [] ∧ ∀ w ∈ ws, 0 < w := by
  cases v with
  | array c r s xs =>
    by_cases h : r = 1 ∨ s = 1
    · simp [widths,BusScale.row,h,positive_iff, ← and_assoc]
      have ha : xs = ws.map (fun w : Nat => Scalar.int w) → (xs = [] ↔ ws = []) := by rintro rfl; simp
      grind
    · simp [widths,BusScale.row,h]
  | _ => simp [widths,BusScale.row]

/-- Remaining raw component budget before each subtraction. -/
def within : Nat → List Nat → Bool
  | _, [] => true
  | left, w::ws => if w > left then false else within (left-w) ws

theorem budget (left : Nat) (ws : List Nat) : within left ws = true ↔ ws.sum ≤ left := by
  induction ws generalizing left with
  | nil => simp [within]
  | cons w ws ih => simp [within,ih]; omega

def scaled (cx : Bool) (ws : List Nat) := ws.map fun w => w * (if cx then 2 else 1)

theorem scaled_exact (cx : Bool) (ws : List Nat) :
    scaled cx ws = ws.map (fun w => w * (if cx then 2 else 1)) := rfl

theorem packed_budget (cx : Bool) (ws : List Nat) :
    within (2^53 / if cx then 2 else 1) ws = true ↔ (scaled cx ws).sum ≤ 2^53 := by
  have eq : (scaled cx ws).sum = ws.sum * (if cx then 2 else 1) := by
    induction ws <;> simp_all [scaled,Nat.add_mul]
  rw [budget,eq]
  cases cx <;> simp <;> omega

structure Config where
  n : Nat
  ws : List Nat
  delay : Nat
  misc : Bool
  deriving DecidableEq

def inputs (n len : Nat) := if n = 1 then len else n
def fan (c : Config) := inputs c.n c.ws.length
def lanes (c : Config) := if c.n = 1 then 1 else c.ws.length

def Legal (c : Config) : Prop :=
  0 < c.n ∧ c.n ≤ 1024 ∧ 0 < c.ws.length ∧ c.ws.length ≤ 1024 ∧
    (∀ w ∈ c.ws, 0 < w) ∧ c.ws.sum ≤ 2^53

/-- A failed latency conversion is a downstream primitive issue. The parent
preflight checks counts and widths only. -/
structure Plan where
  n : Nat
  ws : List Nat
  cycles : Option Int
  misc : Bool
  deriving DecidableEq

def describe (c : Config) : Plan := ⟨c.n,c.ws,some c.delay,c.misc⟩

def elaborate (p : Plan) : Option Config := do
  let z ← p.cycles
  if z < 0 then none else some ⟨p.n,p.ws,z.toNat,p.misc⟩

theorem elaborate_iff (p : Plan) (c : Config) :
    elaborate p = some c ↔ describe c = p := by
  rcases p with ⟨n,ws,_|z,m⟩ <;> rcases c with ⟨n',ws',l,m'⟩ <;>
    simp [elaborate,describe] <;> grind

def resolve (a : Args) : Option (Option Plan) := do
  let n ← count (get a "n_inputs")
  if n = 0 then return none
  let ws ← widths (get a "n_bits")
  if ws.length > 1024 then none
  else if inputs n ws.length > 1024 then none
  else
    let cx := on (get a "cmplx")
    if within (2^53 / if cx then 2 else 1) ws then
      return some ⟨n,scaled cx ws,BusDelay.latency (get a "mux_latency"),on (get a "misc")⟩
    else none

theorem default_calls :
    defaults = [("n_inputs",num 1),("n_bits",.array .double 1 4 [.int 8,.int 7,.int 3,.int 4]),
      ("mux_latency",num 0),("cmplx",.text "off"),("misc",.text "off"),("draw_version",num 4)] ∧
    resolve [] = some (some ⟨1,[8,7,3,4],some 0,false⟩) ∧
    library = [("n_inputs",num 0),("n_bits",num 8),("cmplx",.text "off"),
      ("misc",.text "off"),("mux_latency",num 0)] ∧ resolve library = some none :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem empty_iff (a : Args) : resolve a = some none ↔ count (get a "n_inputs") = some 0 := by
  unfold resolve
  cases count (get a "n_inputs") with
  | none => simp
  | some n =>
    cases widths (get a "n_bits") <;> simp <;> grind

def Valid (a : Args) (n : Nat) (ws : List Nat) : Prop :=
  count (get a "n_inputs") = some n ∧ 0 < n ∧ n ≤ 1024 ∧
  widths (get a "n_bits") = some ws ∧ ws.length ≤ 1024 ∧
  (scaled (on (get a "cmplx")) ws).sum ≤ 2^53

theorem active_iff (a : Args) (p : Plan) :
    resolve a = some (some p) ↔ ∃ n ws, Valid a n ws ∧
      p = ⟨n,scaled (on (get a "cmplx")) ws,BusDelay.latency (get a "mux_latency"),
        on (get a "misc")⟩ := by
  unfold resolve
  cases hn : count (get a "n_inputs") with
  | none => simp [Valid,hn]
  | some n =>
    cases hw : widths (get a "n_bits") with
    | none => simp [Valid,hn,hw]
    | some ws =>
      simp only [packed_budget]
      simp [Valid,hn,hw,inputs]
      grind

theorem rejected_iff (a : Args) :
    resolve a = none ↔ count (get a "n_inputs") ≠ some 0 ∧ ¬∃ n ws, Valid a n ws := by
  constructor
  · intro he
    refine ⟨fun h => by rw [(empty_iff a).mpr h] at he; contradiction,?_⟩
    rintro ⟨n,ws,h⟩
    have := (active_iff a _).mpr ⟨n,ws,h,rfl⟩
    rw [he] at this
    contradiction
  · rintro ⟨hn,h⟩
    cases he : resolve a with
    | none => rfl
    | some p =>
      cases p with
      | none => exact False.elim (hn ((empty_iff a).mp he))
      | some p =>
        obtain ⟨n,ws,hv,_⟩ := (active_iff a p).mp he
        exact False.elim (h ⟨n,ws,hv⟩)

theorem resolved_legal (a : Args) (c : Config) (he : resolve a = some (some (describe c))) :
    Legal c := by
  obtain ⟨n,ws,⟨_,hn,hb,hw,hl,hs⟩,hp⟩ := (active_iff a _).mp he
  obtain ⟨_,hne,hpos⟩ := (widths_iff _ _).mp hw
  simp only [describe,Plan.mk.injEq] at hp
  rw [Legal,hp.1,hp.2.1]
  simp only [scaled,List.length_map] at *
  refine ⟨hn,hb,List.length_pos_iff.mpr hne,hl,?_,hs⟩
  simp only [List.forall_mem_map]
  intro w h
  exact Nat.mul_pos (hpos w h) (by split <;> decide)

end Casper.Fixed.BusMux
