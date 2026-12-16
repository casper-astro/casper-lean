import CasperLean.Blocks.DelayTreeResolvedCore

/-! Pure construction operations for the resolved source program. Every check
is structural. No operation receives a stream or a child-correctness premise. -/
namespace Casper.Blocks.DelayTree.Resolved
open Casper.HW

def empty : Netlist Node := ⟨[], [], nodeName⟩

def clearLines (nl : Netlist Node) : Netlist Node := { nl with wires := [] }

theorem empty_wellFormed : WellFormed empty := by
  constructor <;> simp [empty]

theorem empty_keys_nodup : (empty.blocks.map Prod.fst).Nodup := by simp [empty]

theorem clearLines_wellFormed (nl : Netlist Node) (h : WellFormed nl) :
    WellFormed (clearLines nl) := by
  constructor
  · exact h.blocks
  · simp [clearLines]

theorem clearLines_keys_nodup (nl : Netlist Node) (h : (nl.blocks.map Prod.fst).Nodup) :
    ((clearLines nl).blocks.map Prod.fst).Nodup := h

/-- Reuse the first existing name in its existing position; append only when
the name is absent. This also gives a total interpretation of repeated names. -/
def upsertBlocks (n : Node) (p : Prim) : List (Node × Prim) → List (Node × Prim)
  | [] => [(n,p)]
  | b :: bs => if b.1 = n then (n,p) :: bs else b :: upsertBlocks n p bs

def upsert (nl : Netlist Node) (n : Node) (p : Prim) : Netlist Node :=
  { nl with blocks := upsertBlocks n p nl.blocks }

theorem upsertBlocks_mem {n : Node} {p : Prim} {bs : List (Node × Prim)}
    {b : Node × Prim} (h : b ∈ upsertBlocks n p bs) : b = (n,p) ∨ b ∈ bs := by
  induction bs with
  | nil => simpa [upsertBlocks] using h
  | cons a bs ih =>
    by_cases ha : a.1 = n
    · simp only [upsertBlocks, ha, ↓reduceIte, List.mem_cons] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
    · simp only [upsertBlocks, ha, ↓reduceIte, List.mem_cons] at h
      rcases h with h | h
      · exact Or.inr (by simp [h])
      · rcases ih h with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [h])

theorem upsertBlocks_self (n : Node) (p : Prim) (bs : List (Node × Prim)) :
    (n,p) ∈ upsertBlocks n p bs := by
  induction bs with
  | nil => simp [upsertBlocks]
  | cons a bs ih => by_cases ha : a.1 = n <;> simp [upsertBlocks, ha, ih]

theorem upsertBlocks_keys (n : Node) (p : Prim) (bs : List (Node × Prim)) :
    (upsertBlocks n p bs).map Prod.fst =
      if n ∈ bs.map Prod.fst then bs.map Prod.fst else bs.map Prod.fst ++ [n] := by
  induction bs with
  | nil => simp [upsertBlocks]
  | cons a bs ih =>
    by_cases ha : a.1 = n
    · simp [upsertBlocks, ha]
    · by_cases hn : n ∈ bs.map Prod.fst <;>
        simp [upsertBlocks, ha, ih, hn, Ne.symm ha]

theorem upsert_keys_nodup (nl : Netlist Node) (n : Node) (p : Prim)
    (h : (nl.blocks.map Prod.fst).Nodup) :
    ((upsert nl n p).blocks.map Prod.fst).Nodup := by
  rw [upsert, upsertBlocks_keys]
  split_ifs with hn
  · exact h
  · apply List.nodup_append.mpr
    refine ⟨h, by simp, ?_⟩
    intro a ha b hb
    have hb' : b = n := by simpa using hb
    subst b
    intro he
    subst a
    exact hn ha

theorem upsertBlocks_find_self (n : Node) (p : Prim) (bs : List (Node × Prim)) :
    (upsertBlocks n p bs).find? (fun b => b.1 = n) = some (n,p) := by
  induction bs with
  | nil => simp [upsertBlocks]
  | cons a bs ih => by_cases ha : a.1 = n <;> simp [upsertBlocks, ha, ih]

theorem upsert_prim_self (nl : Netlist Node) (n : Node) (p : Prim) :
    (upsert nl n p).prim n = some p := by
  simp [Netlist.prim, upsert, upsertBlocks_find_self]

theorem upsertBlocks_find_other (n m : Node) (p : Prim) (bs : List (Node × Prim))
    (hne : m ≠ n) :
    (upsertBlocks n p bs).find? (fun b => b.1 = m) = bs.find? (fun b => b.1 = m) := by
  induction bs with
  | nil => simp [upsertBlocks, Ne.symm hne]
  | cons a bs ih =>
    by_cases ha : a.1 = n
    · simp [upsertBlocks, ha, Ne.symm hne]
    · by_cases hm : a.1 = m <;> simp [upsertBlocks, ha, hm, ih, hne]

theorem upsert_prim_other (nl : Netlist Node) (n m : Node) (p : Prim) (hne : m ≠ n) :
    (upsert nl n p).prim m = nl.prim m := by
  simp [Netlist.prim, upsert, upsertBlocks_find_other n m p _ hne]

theorem upsert_wellFormed (nl : Netlist Node) (n : Node) (p : Prim)
    (h : WellFormed nl) (hp : Fits n p) : WellFormed (upsert nl n p) := by
  constructor
  · intro m q hm
    rcases upsertBlocks_mem hm with hnew | hold
    · cases hnew; exact hp
    · exact h.blocks m q hold
  · exact h.wires

inductive OperationError
  | missingSource (node : Node)
  | missingDestination (node : Node)
  | invalidSource (node : Node)
  | invalidDestination (node : Node)
  | occupiedDestination (node : Node)
  | invalidCleanupOrder
  deriving DecidableEq, Repr

def isDestination : Node → Bool
  | .input => false
  | _ => true

theorem fits_source_port (n : Node) (p : Prim) (h : Fits n p) :
    isSource n = true ↔ p.outPorts = 1 := by
  cases n with
  -- Closed by evaluation: unfolding the historical `Prim.outPorts` with `simp`
  -- would serialize its lazy equation lemmas from this family module.
  | input => cases h; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | reg c r => obtain ⟨rt,rfl⟩ := h; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | output r => obtain ⟨port,rfl⟩ := h; constructor <;> intro h <;> cases h
  | terminator r => cases h; constructor <;> intro h <;> cases h

theorem fits_destination_port (n : Node) (p : Prim) (h : Fits n p) :
    isDestination n = true ↔ p.arity = 1 := by
  cases n with
  | input => cases h; simp [isDestination, Prim.arity]
  | reg c r => obtain ⟨rt,rfl⟩ := h; simp [isDestination, Prim.arity]
  | output r => obtain ⟨port,rfl⟩ := h; simp [isDestination, Prim.arity]
  | terminator r => cases h; simp [isDestination, Prim.arity]

def appendWire (nl : Netlist Node) (src dst : Node) : Netlist Node :=
  { nl with wires := nl.wires ++ [⟨src,1,dst,1⟩] }

/-- Ordered port-one connection. A failed check leaves the supplied graph
unchanged; the caller retains it as the construction's partial-result graph. -/
def connect (nl : Netlist Node) (src dst : Node) : Except OperationError (Netlist Node) :=
  if (nl.prim src).isSome = true then
    if (nl.prim dst).isSome = true then
      if isSource src = true then
        if isDestination dst = true then
          if nl.driver dst 1 = none then .ok (appendWire nl src dst)
          else .error (.occupiedDestination dst)
        else .error (.invalidDestination dst)
      else .error (.invalidSource src)
    else .error (.missingDestination dst)
  else .error (.missingSource src)

/-- Independent conjunction of the structural admission checks. -/
def Connectable (nl : Netlist Node) (src dst : Node) : Prop :=
  (nl.prim src).isSome = true ∧ (nl.prim dst).isSome = true ∧
    isSource src = true ∧ isDestination dst = true ∧ nl.driver dst 1 = none

/-- An independent ordered rejection judgment: later failures require every
earlier check to have succeeded. It contains no call to the connection function. -/
inductive ConnectionFailure (nl : Netlist Node) (src dst : Node) : OperationError → Prop
  | missingSource (hs : (nl.prim src).isSome ≠ true) :
      ConnectionFailure nl src dst (.missingSource src)
  | missingDestination (hs : (nl.prim src).isSome = true)
      (hd : (nl.prim dst).isSome ≠ true) :
      ConnectionFailure nl src dst (.missingDestination dst)
  | invalidSource (hs : (nl.prim src).isSome = true) (hd : (nl.prim dst).isSome = true)
      (hsrc : isSource src ≠ true) : ConnectionFailure nl src dst (.invalidSource src)
  | invalidDestination (hs : (nl.prim src).isSome = true) (hd : (nl.prim dst).isSome = true)
      (hsrc : isSource src = true) (hdst : isDestination dst ≠ true) :
      ConnectionFailure nl src dst (.invalidDestination dst)
  | occupiedDestination (hs : (nl.prim src).isSome = true) (hd : (nl.prim dst).isSome = true)
      (hsrc : isSource src = true) (hdst : isDestination dst = true)
      (ho : nl.driver dst 1 ≠ none) : ConnectionFailure nl src dst (.occupiedDestination dst)

theorem connect_ok_iff (nl next : Netlist Node) (src dst : Node) :
    connect nl src dst = .ok next ↔ Connectable nl src dst ∧ next = appendWire nl src dst := by
  unfold connect
  split_ifs <;> simp_all [Connectable]
  exact eq_comm

theorem connect_error_sound (nl : Netlist Node) (src dst : Node) (e : OperationError)
    (h : connect nl src dst = .error e) : ConnectionFailure nl src dst e := by
  unfold connect at h
  split_ifs at h with hs hd hsrc hdst ho
  · cases h; exact .occupiedDestination hs hd hsrc hdst ho
  · cases h; exact .invalidDestination hs hd hsrc hdst
  · cases h; exact .invalidSource hs hd hsrc
  · cases h; exact .missingDestination hs hd
  · cases h; exact .missingSource hs

theorem connect_error_complete (nl : Netlist Node) (src dst : Node) (e : OperationError)
    (h : ConnectionFailure nl src dst e) : connect nl src dst = .error e := by
  cases h <;> simp_all [connect]

theorem connect_error_iff (nl : Netlist Node) (src dst : Node) (e : OperationError) :
    connect nl src dst = .error e ↔ ConnectionFailure nl src dst e :=
  ⟨connect_error_sound nl src dst e, connect_error_complete nl src dst e⟩

theorem connect_wellFormed (nl next : Netlist Node) (src dst : Node)
    (h : WellFormed nl) (hc : connect nl src dst = .ok next) : WellFormed next := by
  rcases (connect_ok_iff nl next src dst).mp hc with ⟨hok,rfl⟩
  constructor
  · exact h.blocks
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact h.wires w hw
    · have he : w = ⟨src,1,dst,1⟩ := by simpa using hw
      subst w
      exact ⟨rfl,rfl,hok.2.2.1⟩

theorem connect_missing_source (nl : Netlist Node) (src dst : Node)
    (hs : nl.prim src = none) : connect nl src dst = .error (.missingSource src) := by
  simp [connect, hs]

theorem connect_missing_destination (nl : Netlist Node) (src dst : Node)
    (hs : (nl.prim src).isSome = true) (hd : nl.prim dst = none) :
    connect nl src dst = .error (.missingDestination dst) := by simp [connect, hs, hd]

theorem connect_occupied (nl : Netlist Node) (src dst : Node)
    (hs : (nl.prim src).isSome = true) (hd : (nl.prim dst).isSome = true)
    (hsrc : isSource src = true) (hdst : isDestination dst = true)
    (ho : nl.driver dst 1 ≠ none) :
    connect nl src dst = .error (.occupiedDestination dst) := by
  simp [connect, hs, hd, hsrc, hdst, ho]

theorem connect_driver (nl next : Netlist Node) (src dst : Node)
    (hc : connect nl src dst = .ok next) : next.driver dst 1 = some (src,1) := by
  rcases (connect_ok_iff nl next src dst).mp hc with ⟨hok,rfl⟩
  have hnone : (nl.wires.find? fun w => w.dst = dst ∧ w.dp = 1) = none := by
    have h := hok.2.2.2.2
    simpa [Netlist.driver] using h
  simp only [appendWire, Netlist.driver, List.find?_append, hnone]
  simp

theorem connect_wires (nl next : Netlist Node) (src dst : Node)
    (hc : connect nl src dst = .ok next) : next.wires = nl.wires ++ [⟨src,1,dst,1⟩] := by
  rw [(connect_ok_iff nl next src dst).mp hc |>.2]
  rfl

theorem connect_blocks (nl next : Netlist Node) (src dst : Node)
    (hc : connect nl src dst = .ok next) : next.blocks = nl.blocks := by
  rw [(connect_ok_iff nl next src dst).mp hc |>.2]
  rfl

theorem connect_keys_nodup (nl next : Netlist Node) (src dst : Node)
    (h : (nl.blocks.map Prod.fst).Nodup) (hc : connect nl src dst = .ok next) :
    (next.blocks.map Prod.fst).Nodup := by
  rw [connect_blocks nl next src dst hc]
  exact h

/-- Looking up a supplied cleanup enumeration never synthesizes a primitive. -/
def reorderBlocks (nl : Netlist Node) (order : List Node) : List (Node × Prim) :=
  order.filterMap fun n => nl.blocks.find? (fun b => b.1 = n)

def reorder (nl : Netlist Node) (order : List Node) : Except OperationError (Netlist Node) :=
  if order.Perm (nl.blocks.map Prod.fst) then .ok { nl with blocks := reorderBlocks nl order }
  else .error .invalidCleanupOrder

theorem reorder_ok_iff (nl next : Netlist Node) (order : List Node) :
    reorder nl order = .ok next ↔ order.Perm (nl.blocks.map Prod.fst) ∧
      next = { nl with blocks := reorderBlocks nl order } := by
  unfold reorder
  split_ifs <;> simp_all [eq_comm]

theorem reorderBlocks_mem (nl : Netlist Node) (order : List Node) (b : Node × Prim)
    (hb : b ∈ reorderBlocks nl order) : b ∈ nl.blocks := by
  rcases List.mem_filterMap.mp hb with ⟨n,_,hn⟩
  exact List.mem_of_find?_eq_some hn

theorem reorderBlocks_keys (nl : Netlist Node) (order : List Node)
    (h : ∀ n ∈ order, n ∈ nl.blocks.map Prod.fst) :
    (reorderBlocks nl order).map Prod.fst = order := by
  induction order with
  | nil => simp [reorderBlocks]
  | cons n ns ih =>
    have hn := h n (by simp)
    have htail := ih (fun m hm => h m (by simp [hm]))
    cases he : nl.blocks.find? (fun b => b.1 = n) with
    | none =>
      obtain ⟨b,hb,hbn⟩ := List.mem_map.mp hn
      have hf := List.find?_eq_none.mp he b hb
      simp [hbn] at hf
    | some b =>
      have hp := List.find?_some he
      have hb : b.1 = n := by simpa using hp
      simpa [reorderBlocks, he, hb] using congrArg (n :: ·) htail

theorem reorder_keys (nl next : Netlist Node) (order : List Node)
    (hr : reorder nl order = .ok next) : next.blocks.map Prod.fst = order := by
  rcases (reorder_ok_iff nl next order).mp hr with ⟨hp,rfl⟩
  exact reorderBlocks_keys nl order (fun n hn => hp.mem_iff.mp hn)

theorem reorder_keys_nodup (nl next : Netlist Node) (order : List Node)
    (h : (nl.blocks.map Prod.fst).Nodup) (hr : reorder nl order = .ok next) :
    (next.blocks.map Prod.fst).Nodup := by
  rw [reorder_keys nl next order hr]
  exact ((reorder_ok_iff nl next order).mp hr).1.nodup_iff.mpr h

theorem reorder_wellFormed (nl next : Netlist Node) (order : List Node)
    (h : WellFormed nl) (hr : reorder nl order = .ok next) : WellFormed next := by
  rcases (reorder_ok_iff nl next order).mp hr with ⟨_,rfl⟩
  constructor
  · intro n p hp
    exact h.blocks n p (reorderBlocks_mem nl order (n,p) hp)
  · exact h.wires

theorem remove_wellFormed (nl : Netlist Node) (n : Node) (h : WellFormed nl) :
    WellFormed (nl.remove n) := by
  constructor
  · intro m p hp
    exact h.blocks m p (List.mem_filter.mp hp).1
  · intro w hw
    exact h.wires w (List.mem_filter.mp hw).1

theorem remove_keys_nodup (nl : Netlist Node) (n : Node)
    (h : (nl.blocks.map Prod.fst).Nodup) :
    ((nl.remove n).blocks.map Prod.fst).Nodup := by
  exact List.Nodup.sublist (List.Sublist.map Prod.fst List.filter_sublist) h

/-- This is definitionally the exact step used by `Netlist.clean`. -/
def cleanupStep (nl : Netlist Node) (b : Node × Prim) : Netlist Node :=
  let undriven := (List.range b.2.arity).any fun j => (nl.driver b.1 (j+1)).isNone
  let connected := nl.wires.any fun w => w.src = b.1 ∨ w.dst = b.1
  if b.2.arity + b.2.outPorts = 0 then nl
  else if undriven ∨ ¬ connected then nl.remove b.1 else nl

theorem cleanupStep_wellFormed (nl : Netlist Node) (b : Node × Prim) (h : WellFormed nl) :
    WellFormed (cleanupStep nl b) := by
  unfold cleanupStep
  dsimp only
  split_ifs <;> first | exact h | exact remove_wellFormed nl b.1 h

theorem cleanupFold_wellFormed (bs : List (Node × Prim)) (nl : Netlist Node)
    (h : WellFormed nl) : WellFormed (bs.foldl cleanupStep nl) := by
  induction bs generalizing nl with
  | nil => exact h
  | cons b bs ih =>
    exact ih (cleanupStep nl b) (cleanupStep_wellFormed nl b h)

theorem clean_wellFormed (nl : Netlist Node) (h : WellFormed nl) : WellFormed nl.clean := by
  exact cleanupFold_wellFormed nl.blocks nl h

theorem cleanupStep_keys_nodup (nl : Netlist Node) (b : Node × Prim)
    (h : (nl.blocks.map Prod.fst).Nodup) :
    ((cleanupStep nl b).blocks.map Prod.fst).Nodup := by
  unfold cleanupStep
  dsimp only
  split_ifs <;> first | exact h | exact remove_keys_nodup nl b.1 h

theorem cleanupFold_keys_nodup (bs : List (Node × Prim)) (nl : Netlist Node)
    (h : (nl.blocks.map Prod.fst).Nodup) :
    ((bs.foldl cleanupStep nl).blocks.map Prod.fst).Nodup := by
  induction bs generalizing nl with
  | nil => exact h
  | cons b bs ih =>
    exact ih (cleanupStep nl b) (cleanupStep_keys_nodup nl b h)

theorem clean_keys_nodup (nl : Netlist Node) (h : (nl.blocks.map Prod.fst).Nodup) :
    (nl.clean.blocks.map Prod.fst).Nodup :=
  cleanupFold_keys_nodup nl.blocks nl h

/-- Default cleanup uses the actual block order. An explicit resolved frontend
enumeration is validated before the very same `Netlist.clean` operation. -/
def cleanup (nl : Netlist Node) (order : Option (List Node)) : Except OperationError (Netlist Node) :=
  match order with
  | none => .ok nl.clean
  | some ns => (reorder nl ns).map Netlist.clean

theorem cleanup_ok_iff (nl next : Netlist Node) (order : Option (List Node)) :
    cleanup nl order = .ok next ↔
      match order with
      | none => next = nl.clean
      | some ns => ns.Perm (nl.blocks.map Prod.fst) ∧
          next = ({ nl with blocks := reorderBlocks nl ns } : Netlist Node).clean := by
  cases order with
  | none => simp [cleanup, eq_comm]
  | some ns =>
    by_cases h : ns.Perm (nl.blocks.map Prod.fst) <;>
      simp [cleanup, reorder, h, Except.map, eq_comm]

theorem cleanup_error_iff (nl : Netlist Node) (order : Option (List Node)) (e : OperationError) :
    cleanup nl order = .error e ↔
      ∃ ns, order = some ns ∧ ¬ ns.Perm (nl.blocks.map Prod.fst) ∧ e = .invalidCleanupOrder := by
  cases order with
  | none => simp [cleanup]
  | some ns =>
    by_cases h : ns.Perm (nl.blocks.map Prod.fst) <;>
      simp [cleanup, reorder, h, Except.map, eq_comm]

theorem cleanup_wellFormed (nl next : Netlist Node) (order : Option (List Node))
    (h : WellFormed nl) (hc : cleanup nl order = .ok next) : WellFormed next := by
  cases order with
  | none =>
    simp only [cleanup, Except.ok.injEq] at hc
    subst next
    exact clean_wellFormed nl h
  | some ns =>
    cases he : reorder nl ns with
    | error e => simp [cleanup, he, Except.map] at hc
    | ok pre =>
      simp only [cleanup, he, Except.map, Except.ok.injEq] at hc
      subst next
      exact clean_wellFormed pre (reorder_wellFormed nl pre ns h he)

theorem cleanup_keys_nodup (nl next : Netlist Node) (order : Option (List Node))
    (h : (nl.blocks.map Prod.fst).Nodup) (hc : cleanup nl order = .ok next) :
    (next.blocks.map Prod.fst).Nodup := by
  cases order with
  | none =>
    simp only [cleanup, Except.ok.injEq] at hc
    subst next
    exact clean_keys_nodup nl h
  | some ns =>
    cases he : reorder nl ns with
    | error e => simp [cleanup, he, Except.map] at hc
    | ok pre =>
      simp only [cleanup, he, Except.map, Except.ok.injEq] at hc
      subst next
      exact clean_keys_nodup pre (reorder_keys_nodup nl pre ns h he)

end Casper.Blocks.DelayTree.Resolved
