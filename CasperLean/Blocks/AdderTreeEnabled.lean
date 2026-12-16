import CasperLean.Mathlib
import CasperLean.Core.Netlist
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.RunScheduleLemmas
import CasperLean.Blocks.AdderTreeSource
import CasperLean.Blocks.AdderTreeHistory
import CasperLean.Blocks.AdderTreeFixed

/-!
Enabled (`dvalid_en = 1`) `adder_tree`: stalled examples, the all-count generated
netlist, its exact refinement to `Netlist.run`, and arbitrary-history contracts.
-/

namespace Casper.Blocks.AdderTreeFamily

open Casper.HW Casper.HW.Netlist Casper.Blocks Casper.Fixed

abbrev EStream := Array (Option TV)

def enabledAddStream (L : Nat) (a b enable : EStream) (T : Nat) : EStream :=
  ((Prim.addTree L false "Fabric").enSem #[a, b, enable] T)[0]?.getD #[]

def ordinaryDelayStream (L : Nat) (a : EStream) (T : Nat) : EStream :=
  (runBlockStreams #[] T (.delay L true) [a])[0]?.getD #[]

/-- A missing service bit invalidates the delay until L later advances.
A zero register count is an identity, even if enable is absent. -/
def delaySample (L : Nat) (e a : EStream) (t : Nat) : Option TV :=
  let bit := fun u : Nat => enBit (e[u]?.getD none)
  let high := fun u => (bit u).getD false
  if (List.range t).any (fun u => (bit u).isNone && decide (countFrom high (u+1) t < L))
  then none
  else enabledDelaySpec L ((a[0]?.getD none).map fun v => {v with bits := 0})
    high (fun s => a[s]?.getD none) t

def enDelayS (L : Nat) (e a : EStream) (T : Nat) : EStream :=
  (List.range (T+1)).toArray.map (delaySample L e a)

def delayPrimitive (L : Nat) : Prim :=
  .lib "xbsIndex_r4/Delay" [("latency", toString L), ("reg_retiming", "on"), ("en", "on")] 2 1
    (fun ins T => #[enDelayS L (ins[1]?.getD #[]) (ins[0]?.getD #[]) T])

def enabledThree (L : Nat) (a b c enable : EStream) (T : Nat) : EStream :=
  enabledAddStream L (enabledAddStream L a b enable T)
    (enDelayS L ((List.range (T+1)).toArray.map fun t => enable[t]?.getD none)
      ((List.range (T+1)).toArray.map fun t => c[t]?.getD none) T) enable T

def witnessSigned (bits : Nat) : Option TV :=
  some ⟨{ w := 16, arith := .signed, bp := 0 }, bits⟩

def witnessEnable (bits : Nat) : Option TV :=
  some ⟨{ w := 2, arith := .unsigned, bp := 0 }, bits⟩

def witnessA : EStream := #[witnessSigned 1, witnessSigned 11, witnessSigned 21, witnessSigned 31]
def witnessB : EStream := #[witnessSigned 2, witnessSigned 12, witnessSigned 22, witnessSigned 32]
def witnessC : EStream := #[witnessSigned 3, witnessSigned 103, witnessSigned 203, witnessSigned 303]
def witnessStall : EStream :=
  #[witnessEnable 1, witnessEnable 0, witnessEnable 1, witnessEnable 1]
def witnessSync : EStream :=
  #[witnessEnable 1, witnessEnable 2, witnessEnable 3, witnessEnable 0]

theorem enabled_three_aligned :
    (enabledThree 1 witnessA witnessB witnessC witnessStall 3)[3]?.getD none =
      some ⟨{ w := 18, arith := .signed, bp := 0 }, 6⟩ ∧
    (enDelayS 2 witnessStall witnessSync 3)[3]?.getD none = witnessEnable 1 := by decide +kernel

/-- Constant service selects the next complete frame. -/
theorem enabled_three_all_services :
    (enabledThree 1 witnessA witnessB witnessC
      (Array.replicate 4 (witnessEnable 1)) 3)[3]?.getD none =
        some ⟨{ w := 18, arith := .signed, bp := 0 }, 126⟩ := by decide +kernel

/-- Enable is decoded by its low bit: a nonzero even word does not enable. -/
theorem enabled_even_nonzero_holds :
    (enabledAddStream 1 #[witnessSigned 1, witnessSigned 11]
      #[witnessSigned 2, witnessSigned 12]
      #[witnessEnable 2, witnessEnable 1] 1)[1]?.getD none =
        some ⟨{ w := 17, arith := .signed, bp := 0 }, 0⟩ := by decide

/-- A missing enable poisons the modeled register pipeline. `none` is a
repository optional-value convention, not a physical validity signal. -/
theorem enabled_missing_poison :
    (enabledAddStream 1 #[witnessSigned 1, witnessSigned 11]
      #[witnessSigned 2, witnessSigned 12]
      #[none, witnessEnable 1] 1)[1]?.getD none = none := by decide

theorem enabled_zero_latency_ignores_enable :
    (enabledAddStream 0 #[witnessSigned 1] #[witnessSigned 2] #[none] 0)[0]?.getD none =
      some ⟨{ w := 17, arith := .signed, bp := 0 }, 3⟩ := by decide

/-- The enabled primitive has exactly the data pins plus one trailing enable. -/
theorem enabled_child_arity (L : Nat) (beh : Bool) (hw : String) :
    (Prim.enabled (.addTree L beh hw)).arity = 3 := rfl

theorem enabled_child_kind (L : Nat) (beh : Bool) (hw : String) :
    (Prim.enabled (.addTree L beh hw)).kind = "xbsIndex_r4/AddSub" := rfl

/-! ## Enabled-tree stream evaluator -/

/-- The samples an input array presents on clocks `0..T` (`none` where missing). -/
def sampleArr (T : ℕ) (a : EStream) : EStream :=
  (List.range (T + 1)).toArray.map fun t => a[t]?.getD none

/-- The drawn enabled `AddSub` on whole streams: data pins `a`, `b`, then the enable `en`. -/
def enAddS (L : ℕ) (beh : Bool) (hw : String) (en a b : EStream) (T : ℕ) : EStream :=
  ((Prim.addTree L beh hw).enSem #[a, b, en] T)[0]?.getD #[]

/-- One drawn enabled stage: adjacent operands enter an enabled `AddSub`; an odd last operand
goes through the enabled `Delay`. -/
def evalEnStageStreams (L : ℕ) (beh : Bool) (hw : String) (enS : EStream) (T : ℕ) :
    List EStream → List EStream :=
  pairMap (fun a b => enAddS L beh hw enS a b T) (fun a => enDelayS L enS a T)

/-- The whole drawn enabled tree on the inputs' samples on `0..T`: the first stage uses the
first-stage HDL flag, the later stages `beh`. -/
def evalEnTreeStreams (L : ℕ) (first beh : Bool) (hw : String) (enS : EStream) (T : ℕ)
    (xs : List EStream) : EStream :=
  if 1 < xs.length then
    pairTree (fun a b => enAddS L beh hw (sampleArr T enS) a b T)
      (fun a => enDelayS L (sampleArr T enS) a T) #[]
      (evalEnStageStreams L first hw (sampleArr T enS) T (xs.map (sampleArr T)))
  else (xs.map (sampleArr T)).headD #[]

theorem evalEnStageStreams_length (L : ℕ) (beh : Bool) (hw : String) (enS : EStream) (T : ℕ)
    (xs : List EStream) :
    (evalEnStageStreams L beh hw enS T xs).length = adderStageCount xs.length :=
  pairMap_length _ _ _

/-! ## Operand numbering of the drawn stages -/

/-- Number of operands of all stages (inputs included) from `n` inputs. -/
def adderOps (n : ℕ) : ℕ :=
  if _h : n ≤ 1 then n else n + adderOps (adderStageCount n)
termination_by n
decreasing_by exact adderStageCount_lt n (by omega)

theorem adderOps_of_le {n : ℕ} (h : n ≤ 1) : adderOps n = n := by
  rw [adderOps]; simp [h]

theorem adderOps_of_lt {n : ℕ} (h : 1 < n) : adderOps n = n + adderOps (adderStageCount n) := by
  rw [adderOps]; simp [show ¬ n ≤ 1 by omega]

theorem le_adderOps (n : ℕ) : n ≤ adderOps n := by
  by_cases h : n ≤ 1
  · rw [adderOps_of_le h]
  · rw [adderOps_of_lt (by omega)]; omega

/-- Operand `o` (inputs are `0..n-1`, then the stage outputs in counter order): whether it is an
`AddSub` output, and its left source operand. -/
def nodeInfo (n o : ℕ) : Option (Bool × ℕ) :=
  if _h : n ≤ 1 then none
  else if o < n then none
  else if o < n + adderStageCount n then some (decide (o - n < n / 2), 2 * (o - n))
  else (nodeInfo (adderStageCount n) (o - n)).map fun p => (p.1, p.2 + n)
termination_by n
decreasing_by exact adderStageCount_lt n (by omega)

theorem nodeInfo_of_le {n : ℕ} (o : ℕ) (h : n ≤ 1) : nodeInfo n o = none := by
  rw [nodeInfo]; simp [h]

theorem nodeInfo_of_lt {n : ℕ} (o : ℕ) (h : 1 < n) : nodeInfo n o =
    if o < n then none
    else if o < n + adderStageCount n then some (decide (o - n < n / 2), 2 * (o - n))
    else (nodeInfo (adderStageCount n) (o - n)).map fun p => (p.1, p.2 + n) := by
  rw [nodeInfo]; simp [show ¬ n ≤ 1 by omega]

theorem nodeInfo_spec (n : ℕ) : ∀ o b l, nodeInfo n o = some (b, l) →
    n ≤ o ∧ o < adderOps n ∧ l < o ∧ (b = true → l + 1 < o) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro o b l h
    by_cases h1 : n ≤ 1
    · rw [nodeInfo_of_le o h1] at h; cases h
    have hm := adderStageCount_lt n (by omega)
    have hle := le_adderOps (adderStageCount n)
    rw [nodeInfo_of_lt o (by omega)] at h
    rw [adderOps_of_lt (by omega)]
    split_ifs at h with ho1 ho2
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold adderStageCount at *
      refine ⟨by omega, by omega, by omega, fun hb => ?_⟩
      simp only [decide_eq_true_eq] at hb
      omega
    · obtain ⟨⟨b', l'⟩, h', he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨a1, a2, a3, a4⟩ := ih _ hm (o - n) b' l' h'
      exact ⟨by omega, by omega, by omega, fun hb => by have := a4 hb; omega⟩

theorem nodeInfo_exists (n : ℕ) : ∀ o, n ≤ o → o < adderOps n → ∃ b l, nodeInfo n o = some (b, l) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro o h1 h2
    by_cases hn : n ≤ 1
    · rw [adderOps_of_le hn] at h2; omega
    have hm := adderStageCount_lt n (by omega)
    rw [adderOps_of_lt (by omega)] at h2
    rw [nodeInfo_of_lt o (by omega)]
    split_ifs with ho1 ho2
    · omega
    · exact ⟨_, _, rfl⟩
    · obtain ⟨b, l, h⟩ := ih _ hm (o - n) (by omega)
        (by unfold adderStageCount at *; omega)
      exact ⟨b, l + n, by rw [h]; rfl⟩

/-! ## All operand streams of the drawn enabled stages -/

/-- The operand streams of every stage, inputs first, in the drawn counter order. -/
def allOps (L : ℕ) (beh : Bool) (hw : String) (e : EStream) (T : ℕ) (f : Bool)
    (xs : List EStream) : List EStream :=
  if _h : 1 < xs.length then xs ++ allOps L beh hw e T beh (evalEnStageStreams L f hw e T xs)
  else xs
termination_by xs.length
decreasing_by
  rw [evalEnStageStreams_length]
  exact adderStageCount_lt _ _h

theorem allOps_of_lt (L : ℕ) (beh : Bool) (hw : String) (e : EStream) (T : ℕ) (f : Bool)
    (xs : List EStream) (h : 1 < xs.length) :
    allOps L beh hw e T f xs = xs ++ allOps L beh hw e T beh (evalEnStageStreams L f hw e T xs) := by
  rw [allOps]; simp [h]

theorem allOps_of_le (L : ℕ) (beh : Bool) (hw : String) (e : EStream) (T : ℕ) (f : Bool)
    (xs : List EStream) (h : ¬ 1 < xs.length) : allOps L beh hw e T f xs = xs := by
  rw [allOps]; simp [h]

theorem allOps_length (L : ℕ) (beh : Bool) (hw : String) (e : EStream) (T : ℕ) (f : Bool)
    (xs : List EStream) : (allOps L beh hw e T f xs).length = adderOps xs.length := by
  by_cases h : 1 < xs.length
  · rw [allOps_of_lt L beh hw e T f xs h, List.length_append,
      allOps_length L beh hw e T beh (evalEnStageStreams L f hw e T xs),
      evalEnStageStreams_length, adderOps_of_lt h]
  · rw [allOps_of_le L beh hw e T f xs h, adderOps_of_le (by omega)]
termination_by xs.length
decreasing_by
  rw [evalEnStageStreams_length]
  exact adderStageCount_lt _ h

theorem allOps_getD_lt (L : ℕ) (beh : Bool) (hw : String) (e : EStream) (T : ℕ) (f : Bool)
    (xs : List EStream) (o : ℕ) (ho : o < xs.length) :
    (allOps L beh hw e T f xs).getD o #[] = xs.getD o #[] := by
  by_cases h : 1 < xs.length
  · rw [allOps_of_lt L beh hw e T f xs h, List.getD_append _ _ _ _ ho]
  · rw [allOps_of_le L beh hw e T f xs h]

/-- Every stage operand is the drawn primitive applied to its source operands. -/
theorem allOps_node (L : ℕ) (beh : Bool) (hw : String) (e : EStream) (T : ℕ) (f : Bool)
    (xs : List EStream) (o : ℕ) (b : Bool) (l : ℕ) (hi : nodeInfo xs.length o = some (b, l)) :
    (allOps L beh hw e T f xs).getD o #[] =
      if b then enAddS L (if o < xs.length + adderStageCount xs.length then f else beh) hw e
        ((allOps L beh hw e T f xs).getD l #[]) ((allOps L beh hw e T f xs).getD (l + 1) #[]) T
      else enDelayS L e ((allOps L beh hw e T f xs).getD l #[]) T := by
  have h1 : 1 < xs.length := by
    by_contra hc
    rw [nodeInfo_of_le o (by omega)] at hi
    cases hi
  have hspec := nodeInfo_spec _ o b l hi
  rw [nodeInfo_of_lt o h1] at hi
  set ys := evalEnStageStreams L f hw e T xs with hys
  have hylen : ys.length = adderStageCount xs.length := evalEnStageStreams_length _ _ _ _ _ _
  rw [allOps_of_lt L beh hw e T f xs h1]
  split_ifs at hi with ho1 ho2
  · simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    simp only [ho2, ↓reduceIte]
    unfold adderStageCount at ho2 hylen
    have hq : o - xs.length < ys.length := by omega
    rw [List.getD_append_right _ _ _ _ (by omega),
      allOps_getD_lt L beh hw e T beh ys _ hq]
    have hst := pairMap_getD (fun a b => enAddS L f hw e a b T)
      (fun a => enDelayS L e a T) #[] xs (o - xs.length)
      (by unfold adderStageCount; omega)
    simp only [hys, evalEnStageStreams]
    rw [hst]
    by_cases hb : o - xs.length < xs.length / 2
    · simp only [hb, ↓reduceIte, decide_true]
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
    · simp only [hb, ↓reduceIte, decide_false, Bool.false_eq_true]
      rw [List.getD_append _ _ _ _ (by omega)]
  · obtain ⟨⟨b', l'⟩, h', he⟩ := Option.map_eq_some_iff.mp hi
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hl' := nodeInfo_spec _ _ b' l' h'
    rw [← hylen] at h'
    have ih := allOps_node L beh hw e T beh ys (o - xs.length) b' l' h'
    rw [List.getD_append_right _ _ _ _ (by omega), ih,
      List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
    simp only [ite_self, show ¬ o < xs.length + adderStageCount xs.length by omega, ↓reduceIte,
      show l' + xs.length - xs.length = l' by omega,
      show l' + xs.length + 1 - xs.length = l' + 1 by omega, ← hys]
termination_by xs.length
decreasing_by
  rw [evalEnStageStreams_length]
  exact adderStageCount_lt _ h1

/-- The last operand is the root of the drawn tree. -/
theorem allOps_root (L : ℕ) (beh : Bool) (hw : String) (e : EStream) (T : ℕ) (f : Bool)
    (xs : List EStream) (hn : 0 < xs.length) :
    (allOps L beh hw e T f xs).getD (adderOps xs.length - 1) #[] =
      if 1 < xs.length then
        pairTree (fun a b => enAddS L beh hw e a b T) (fun a => enDelayS L e a T) #[]
          (evalEnStageStreams L f hw e T xs)
      else xs.headD #[] := by
  by_cases h1 : 1 < xs.length
  · set ys := evalEnStageStreams L f hw e T xs with hys
    have hylen : ys.length = adderStageCount xs.length := evalEnStageStreams_length _ _ _ _ _ _
    have hypos : 0 < ys.length := by rw [hylen]; exact adderStageCount_pos _ hn
    have hge := le_adderOps ys.length
    rw [allOps_of_lt L beh hw e T f xs h1, adderOps_of_lt h1, ← hylen,
      List.getD_append_right _ _ _ _ (by omega),
      show xs.length + adderOps ys.length - 1 - xs.length = adderOps ys.length - 1 by omega,
      allOps_root L beh hw e T beh ys hypos]
    simp only [h1, ↓reduceIte]
    by_cases h2 : 1 < ys.length
    · simp only [h2, ↓reduceIte]
      rw [pairTree_step _ _ _ ys h2]
      rfl
    · simp only [h2, ↓reduceIte]
      rw [pairTree_of_not _ _ _ ys h2]
  · have h1' : xs.length = 1 := by omega
    simp only [allOps_of_le L beh hw e T f xs h1, h1, ↓reduceIte]
    rw [h1', adderOps_of_le le_rfl]
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1'
    rfl
termination_by xs.length
decreasing_by
  rw [evalEnStageStreams_length]
  exact adderStageCount_lt _ h1

/-! ## The all-count enabled generated netlist (`dvalid_en = 1`, `floating_point = 0`) -/

inductive AddEnV | dvIn | sync | syncDelay | syncOut | din (i : ℕ) | dout | addr (k : ℕ) | dly (k : ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Every enabled count retains dv_in, including the singleton. -/
def enHdr (_N : ℕ) : ℕ := 1

/-- Number of drawn blocks. -/
def enSize (N : ℕ) : ℕ := enHdr N + 3 + adderOps N + 1

def isAdderOp (N o : ℕ) : Bool := match nodeInfo N o with | some (b, _) => b | none => false

def leftOp (N o : ℕ) : ℕ := match nodeInfo N o with | some (_, l) => l | none => 0

/-- `adder_tree_init`'s `hw_selection`, `use_behavioral_HDL` of later stages, and the
first-stage HDL flag, from the implementation mask string. -/
def enHw (impl : String) : String := if impl = "Behavioral" then "Fabric" else impl
def enBeh (impl : String) : Bool := decide (impl = "Behavioral")
def enFirst (first : Bool) (impl : String) : Bool := if impl = "on" then true else first

/-- Block identity at position `k`: `dv_in` (when drawn), `sync`, `sync_delay`, `sync_out`,
`din1..dinN`, the stage blocks in counter order, and `dout` last. -/
def enId (N k : ℕ) : AddEnV :=
  if k < enHdr N then .dvIn
  else if k = enHdr N then .sync
  else if k = enHdr N + 1 then .syncDelay
  else if k = enHdr N + 2 then .syncOut
  else if k < enHdr N + 3 + N then .din (k - (enHdr N + 3) + 1)
  else if k < enHdr N + 3 + adderOps N then
    (if isAdderOp N (k - (enHdr N + 3)) then AddEnV.addr (k - (enHdr N + 3) - N + 1)
      else AddEnV.dly (k - (enHdr N + 3) - N + 1))
  else .dout

/-- Normalized execution. For a zero-register stage we keep an identity
pipeline with an ignored enable. Physical bypass and terminator are in the draw graph. -/
def enPrim (N L : ℕ) (first : Bool) (impl : String) (k : ℕ) : Prim :=
  if k < enHdr N then .inport 1
  else if k = enHdr N then .inport (enHdr N + 1)
  else if k = enHdr N + 1 then delayPrimitive (ceilLog2 N * L)
  else if k = enHdr N + 2 then .outport 1
  else if k < enHdr N + 3 + N then .inport (k - (enHdr N + 3) + enHdr N + 2)
  else if k < enHdr N + 3 + adderOps N then
    (if isAdderOp N (k - (enHdr N + 3)) then
      Prim.enabled (.addTree L (if k - (enHdr N + 3) < N + adderStageCount N then
        enFirst first impl else enBeh impl) (enHw impl))
    else delayPrimitive L)
  else .outport 2

/-- Positions of the blocks driving pins `1, 2, ...` of block `k`. -/
def enSrcs (N k : ℕ) : List ℕ :=
  if k < enHdr N then []
  else if k = enHdr N then []
  else if k = enHdr N + 1 then [enHdr N, 0]
  else if k = enHdr N + 2 then [enHdr N + 1]
  else if k < enHdr N + 3 + N then []
  else if k < enHdr N + 3 + adderOps N then
    (if isAdderOp N (k - (enHdr N + 3)) then
      [enHdr N + 3 + leftOp N (k - (enHdr N + 3)), enHdr N + 3 + leftOp N (k - (enHdr N + 3)) + 1, 0]
    else [enHdr N + 3 + leftOp N (k - (enHdr N + 3)), 0])
  else [enHdr N + 3 + adderOps N - 1]

def enWires (N k : ℕ) : List (Wire AddEnV) :=
  (List.range (enSrcs N k).length).map fun j => ⟨enId N ((enSrcs N k).getD j 0), 1, enId N k, j + 1⟩

def enName : AddEnV → String
  | .dvIn => "dv_in" | .sync => "sync" | .syncDelay => "sync_delay" | .syncOut => "sync_out"
  | .din i => "din" ++ toString i | .dout => "dout"
  | .addr k => "addr" ++ toString k | .dly k => "dly" ++ toString k

/-- `adder_tree_init.m` with `dvalid_en = 1`, `floating_point = 0`, after `clean_blocks`. -/
def adderTreeEnabledNetlist (N L : ℕ) (first : Bool) (impl : String) : Netlist AddEnV where
  blocks := (List.range (enSize N)).map fun k => (enId N k, enPrim N L first impl k)
  wires := (List.range (enSize N)).flatMap (enWires N)
  name := enName

/-! ### Block regions -/

theorem enHdr_le (N : ℕ) : enHdr N ≤ 1 := le_rfl

theorem enHdr_pos {N : ℕ} (_h : 2 ≤ N) : enHdr N = 1 := rfl

theorem enHdr_one : enHdr 1 = 1 := rfl

theorem enHdr_lt {N k : ℕ} (h : k < enHdr N) : k = 0 := by unfold enHdr at h; omega

theorem nodeInfo_some {N o : ℕ} (h1 : N ≤ o) (h2 : o < adderOps N) :
    ∃ b l, nodeInfo N o = some (b, l) ∧ isAdderOp N o = b ∧ leftOp N o = l := by
  obtain ⟨b, l, h⟩ := nodeInfo_exists N o h1 h2
  exact ⟨b, l, h, by simp [isAdderOp, h], by simp [leftOp, h]⟩

theorem nodeInfo_two {N o : ℕ} {b : Bool} {l : ℕ} (h : nodeInfo N o = some (b, l)) : 2 ≤ N := by
  by_contra hc
  rw [nodeInfo_of_le o (by omega)] at h
  cases h

/-- The seven regions of block positions. -/
inductive EnRegion (N k : ℕ) : Prop
  | dv (h : k < enHdr N)
  | sync (h : k = enHdr N)
  | syncDelay (h : k = enHdr N + 1)
  | syncOut (h : k = enHdr N + 2)
  | din (o : ℕ) (ho : o < N) (h : k = enHdr N + 3 + o)
  | node (o : ℕ) (b : Bool) (l : ℕ) (hN : N ≤ o) (ho : o < adderOps N)
      (hi : nodeInfo N o = some (b, l)) (h : k = enHdr N + 3 + o)
  | dout (h : k = enHdr N + 3 + adderOps N)

theorem enRegion (N k : ℕ) (hk : k < enSize N) : EnRegion N k  := by
  unfold enSize at hk
  by_cases h0 : k < enHdr N
  · exact .dv h0
  by_cases h1 : k = enHdr N
  · exact .sync h1
  by_cases h2 : k = enHdr N + 1
  · exact .syncDelay h2
  by_cases h3 : k = enHdr N + 2
  · exact .syncOut h3
  by_cases h4 : k < enHdr N + 3 + N
  · exact .din (k - (enHdr N + 3)) (by omega) (by omega)
  by_cases h5 : k < enHdr N + 3 + adderOps N
  · obtain ⟨b, l, hi, -, -⟩ := nodeInfo_some (N := N) (o := k - (enHdr N + 3)) (by omega) (by omega)
    exact .node (k - (enHdr N + 3)) b l (by omega) (by omega) hi (by omega)
  · exact .dout (by omega)

section Regions
variable (N L : ℕ) (first : Bool) (impl : String)

theorem enId_dv {k : ℕ} (h : k < enHdr N) : enId N k = .dvIn := by
  unfold enId; split_ifs; rfl
theorem enId_sync : enId N (enHdr N) = .sync := by
  unfold enId; split_ifs <;> first | rfl | omega
theorem enId_syncDelay : enId N (enHdr N + 1) = .syncDelay := by
  unfold enId; split_ifs <;> first | rfl | omega
theorem enId_syncOut : enId N (enHdr N + 2) = .syncOut := by
  unfold enId; split_ifs <;> first | rfl | omega
theorem enId_din {o : ℕ} (ho : o < N) : enId N (enHdr N + 3 + o) = .din (o + 1) := by
  unfold enId; split_ifs <;> first | omega | (congr 1; omega)
theorem enId_node {o : ℕ} (h1 : N ≤ o) (h2 : o < adderOps N) :
    enId N (enHdr N + 3 + o) =
      if isAdderOp N o then .addr (o - N + 1) else .dly (o - N + 1) := by
  unfold enId; split_ifs <;> first | omega | (congr 1; omega) | simp_all
theorem enId_dout : enId N (enHdr N + 3 + adderOps N) = .dout := by
  have := le_adderOps N
  unfold enId; split_ifs <;> first | rfl | omega

theorem enPrim_dv {k : ℕ} (h : k < enHdr N) : enPrim N L first impl k = .inport 1 := by
  unfold enPrim; split_ifs; rfl
theorem enPrim_sync : enPrim N L first impl (enHdr N) = .inport (enHdr N + 1) := by
  unfold enPrim; split_ifs <;> first | rfl | omega
theorem enPrim_syncDelay :
    enPrim N L first impl (enHdr N + 1) = delayPrimitive (ceilLog2 N * L) := by
  unfold enPrim; split_ifs <;> first | rfl | omega
theorem enPrim_syncOut : enPrim N L first impl (enHdr N + 2) = .outport 1 := by
  unfold enPrim; split_ifs <;> first | rfl | omega
theorem enPrim_din {o : ℕ} (ho : o < N) :
    enPrim N L first impl (enHdr N + 3 + o) = .inport (o + enHdr N + 2) := by
  unfold enPrim; split_ifs <;> first | omega | (congr 1; omega)
theorem enPrim_node {o : ℕ} (h1 : N ≤ o) (h2 : o < adderOps N) :
    enPrim N L first impl (enHdr N + 3 + o) =
      if isAdderOp N o then
        Prim.enabled (.addTree L (if o < N + adderStageCount N then enFirst first impl
          else enBeh impl) (enHw impl))
      else delayPrimitive L := by
  unfold enPrim; split_ifs <;> first | rfl | omega | simp_all
theorem enPrim_dout : enPrim N L first impl (enHdr N + 3 + adderOps N) = .outport 2 := by
  have := le_adderOps N
  unfold enPrim; split_ifs <;> first | rfl | omega

theorem enSrcs_dv {k : ℕ} (h : k < enHdr N) : enSrcs N k = [] := by
  unfold enSrcs; split_ifs; rfl
theorem enSrcs_sync : enSrcs N (enHdr N) = [] := by
  unfold enSrcs; split_ifs <;> first | rfl | omega
theorem enSrcs_syncDelay : enSrcs N (enHdr N + 1) = [enHdr N, 0] := by
  unfold enSrcs; split_ifs <;> first | rfl | omega
theorem enSrcs_syncOut : enSrcs N (enHdr N + 2) = [enHdr N + 1] := by
  unfold enSrcs; split_ifs <;> first | rfl | omega
theorem enSrcs_din {o : ℕ} (ho : o < N) : enSrcs N (enHdr N + 3 + o) = [] := by
  unfold enSrcs; split_ifs <;> first | rfl | omega
theorem enSrcs_node {o : ℕ} (h1 : N ≤ o) (h2 : o < adderOps N) :
    enSrcs N (enHdr N + 3 + o) =
      if isAdderOp N o then [enHdr N + 3 + leftOp N o, enHdr N + 3 + leftOp N o + 1, 0]
      else [enHdr N + 3 + leftOp N o, 0] := by
  unfold enSrcs; split_ifs <;> first | omega | simp_all
theorem enSrcs_dout : enSrcs N (enHdr N + 3 + adderOps N) = [enHdr N + 3 + adderOps N - 1] := by
  have := le_adderOps N
  unfold enSrcs; split_ifs <;> first | rfl | omega

end Regions

/-! ### Structural facts -/

/-- Position of a block identity (a left inverse of `enId`). -/
def enPos (N : ℕ) : AddEnV → ℕ
  | .dvIn => 0
  | .sync => enHdr N
  | .syncDelay => enHdr N + 1
  | .syncOut => enHdr N + 2
  | .din i => enHdr N + 3 + (i - 1)
  | .addr c => enHdr N + 3 + N + c - 1
  | .dly c => enHdr N + 3 + N + c - 1
  | .dout => enHdr N + 3 + adderOps N

theorem enPos_enId (N : ℕ) {k : ℕ} (hk : k < enSize N) : enPos N (enId N k) = k := by
  rcases enRegion N k hk with ha | rfl | rfl | rfl | ⟨o, ho, rfl⟩ | ⟨o, b, l, hN, ho, hi, rfl⟩ | rfl
  · rw [enId_dv N ha]; have := enHdr_lt ha; simp [enPos]; omega
  · rw [enId_sync]; rfl
  · rw [enId_syncDelay]; rfl
  · rw [enId_syncOut]; rfl
  · rw [enId_din N ho]; simp [enPos]
  · rw [enId_node N hN ho]; split_ifs <;> simp only [enPos] <;> omega
  · rw [enId_dout]; rfl

theorem enId_inj (N : ℕ) {k1 k2 : ℕ} (h1 : k1 < enSize N) (h2 : k2 < enSize N)
    (h : enId N k1 = enId N k2) : k1 = k2 := by
  rw [← enPos_enId N h1, ← enPos_enId N h2, h]

theorem enPrim_arity (N L : ℕ) (first : Bool) (impl : String) {k : ℕ} (hk : k < enSize N) :
    (enPrim N L first impl k).arity = (enSrcs N k).length := by
  rcases enRegion N k hk with ha | rfl | rfl | rfl | ⟨o, ho, rfl⟩ | ⟨o, b, l, hN, ho, hi, rfl⟩ | rfl
  · simp [enPrim_dv N L first impl ha, enSrcs_dv N ha, Prim.arity]
  · simp [enPrim_sync, enSrcs_sync, Prim.arity]
  · simp [enPrim_syncDelay, enSrcs_syncDelay, delayPrimitive, Prim.arity]
  · simp [enPrim_syncOut, enSrcs_syncOut, Prim.arity]
  · simp [enPrim_din N L first impl ho, enSrcs_din N ho, Prim.arity]
  · rw [enPrim_node N L first impl hN ho, enSrcs_node N hN ho]
    split_ifs <;> rfl
  · simp [enPrim_dout, enSrcs_dout, Prim.arity]

/-- Every source of a block lies strictly before it. -/
theorem enSrcs_lt (N : ℕ) (hN : 0 < N) {k : ℕ} (hk : k < enSize N) :
    ∀ s ∈ enSrcs N k, s < k := by
  rcases enRegion N k hk with ha | rfl | rfl | rfl | ⟨o, ho, rfl⟩ | ⟨o, b, l, hN', ho, hi, rfl⟩ | rfl
  · simp [enSrcs_dv N ha]
  · simp [enSrcs_sync]
  · simp [enSrcs_syncDelay]
  · simp [enSrcs_syncOut]
  · simp [enSrcs_din N ho]
  · obtain ⟨b', l', hi', hb, hl⟩ := nodeInfo_some hN' ho
    rw [hi] at hi'
    simp only [Option.some.injEq, Prod.mk.injEq] at hi'
    obtain ⟨rfl, rfl⟩ := hi'
    have hs := nodeInfo_spec N o b l hi
    rw [enSrcs_node N hN' ho, hb, hl]
    cases b
    · simp; omega
    · simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      have := hs.2.2.2 rfl
      rintro s (rfl | rfl | rfl) <;> omega
  · simp [enSrcs_dout]

theorem enSrcs_bound (N : ℕ) (hN : 0 < N) {k : ℕ} (hk : k < enSize N) :
    ∀ s ∈ enSrcs N k, s < enSize N := fun s hs => by
  have := enSrcs_lt N hN hk s hs; omega

theorem find?_unique {α : Type} (l : List α) (p : α → Bool) (a : α) (ha : a ∈ l) (hp : p a = true)
    (hu : ∀ x ∈ l, p x = true → x = a) : l.find? p = some a := by
  cases hf : l.find? p with
  | none => exact absurd hp ((List.find?_eq_none.mp hf) a ha)
  | some x => exact congrArg some (hu x (List.mem_of_find?_eq_some hf) (List.find?_some hf))

theorem enNetlist_blocks (N L : ℕ) (first : Bool) (impl : String) :
    (adderTreeEnabledNetlist N L first impl).blocks =
      (List.range (enSize N)).map fun k => (enId N k, enPrim N L first impl k) := rfl

theorem enNetlist_length (N L : ℕ) (first : Bool) (impl : String) :
    (adderTreeEnabledNetlist N L first impl).blocks.length = enSize N := by
  simp [enNetlist_blocks]

theorem enNetlist_prim (N L : ℕ) (first : Bool) (impl : String) {k : ℕ} (hk : k < enSize N) :
    (adderTreeEnabledNetlist N L first impl).prim (enId N k) = some (enPrim N L first impl k) := by
  unfold Netlist.prim
  rw [enNetlist_blocks, find?_unique _ _ (enId N k, enPrim N L first impl k)]
  · rfl
  · simp only [List.mem_map, List.mem_range]; exact ⟨k, hk, rfl⟩
  · simp
  · intro x hx hp
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨k', hk', rfl⟩ := hx
    simp only [decide_eq_true_eq] at hp
    rw [enId_inj N hk' hk hp]

theorem enNetlist_prim_none (N L : ℕ) (first : Bool) (impl : String) (b : AddEnV)
    (hb : ∀ k < enSize N, enId N k ≠ b) : (adderTreeEnabledNetlist N L first impl).prim b = none := by
  unfold Netlist.prim
  rw [enNetlist_blocks]
  have : List.find? (fun x => decide (x.1 = b))
      ((List.range (enSize N)).map fun k => (enId N k, enPrim N L first impl k)) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    simpa using hb k hk
  rw [this]; rfl

theorem enNetlist_findIdx (N L : ℕ) (first : Bool) (impl : String) {s : ℕ} (hs : s < enSize N) :
    (adderTreeEnabledNetlist N L first impl).blocks.toArray.findIdx? (·.1 = enId N s) = some s := by
  rw [List.findIdx?_toArray, List.findIdx?_eq_some_iff_getElem]
  refine ⟨by simpa [enNetlist_length] using hs, by simp [enNetlist_blocks], ?_⟩
  intro j hj
  simp only [enNetlist_blocks, List.getElem_map, List.getElem_range, decide_eq_true_eq]
  intro he
  have := enId_inj N (by omega) hs he
  omega

theorem enNetlist_driver (N L : ℕ) (first : Bool) (impl : String) {k j : ℕ}
    (hk : k < enSize N) (hj : j < (enSrcs N k).length) :
    (adderTreeEnabledNetlist N L first impl).driver (enId N k) (j + 1) =
      some (enId N ((enSrcs N k).getD j 0), 1) := by
  unfold Netlist.driver
  rw [find?_unique _ _ ⟨enId N ((enSrcs N k).getD j 0), 1, enId N k, j + 1⟩]
  · rfl
  · simp only [adderTreeEnabledNetlist, List.mem_flatMap, List.mem_range]
    exact ⟨k, hk, by simp only [enWires, List.mem_map, List.mem_range]; exact ⟨j, hj, rfl⟩⟩
  · simp
  · intro w hw hp
    simp only [adderTreeEnabledNetlist, List.mem_flatMap, List.mem_range, enWires, List.mem_map]
      at hw
    obtain ⟨k', hk', j', hj', rfl⟩ := hw
    simp only [decide_eq_true_eq] at hp
    obtain ⟨h1, h2⟩ := hp
    have := enId_inj N hk' hk h1
    subst this
    have : j' = j := by omega
    subst this
    rfl

/-- The driver table the runner compiles. -/
theorem enNetlist_runDrivers (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N) {k : ℕ}
    (hk : k < enSize N) :
    (runDrivers (adderTreeEnabledNetlist N L first impl))[k]! =
      ((List.range (enSrcs N k).length).map fun j => some ((enSrcs N k).getD j 0, 1)).toArray := by
  have hk' : k < (adderTreeEnabledNetlist N L first impl).blocks.toArray.size := by
    simpa [enNetlist_length] using hk
  unfold runDrivers
  rw [getElem!_pos _ _ (by simpa using hk')]
  simp only [Array.getElem_map, List.getElem_toArray, enNetlist_blocks, List.getElem_map,
    List.getElem_range]
  rw [enPrim_arity N L first impl hk]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [enNetlist_driver N L first impl hk hj]
  have hs : (enSrcs N k).getD j 0 < enSize N := by
    apply enSrcs_bound N hN hk
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [← enNetlist_blocks N L first impl] at *
  rw [enNetlist_findIdx N L first impl hs]
  rfl

theorem enNetlist_runPrim (N L : ℕ) (first : Bool) (impl : String) {k : ℕ} (hk : k < enSize N) :
    runPrim (adderTreeEnabledNetlist N L first impl) k = enPrim N L first impl k := by
  unfold runPrim
  simp [enNetlist_blocks, hk]

theorem adderTreeEnabledNetlist_topological (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N) :
    RunTopological (adderTreeEnabledNetlist N L first impl) := by
  intro i hi j hj s q hd
  rw [enNetlist_length] at hi
  rw [enNetlist_runPrim N L first impl hi, enPrim_arity N L first impl hi] at hj
  rw [enNetlist_runDrivers N L first impl hN hi] at hd
  simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some, Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨rfl, -⟩ := hd
  apply enSrcs_lt N hN hi
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

/-! ## Exact refinement to `Netlist.run` -/

/-- The enable samples the drawn `AddSub`s read (`dv_in`, input 1). -/
def enEnable (ins : Array EStream) (T : ℕ) : EStream := sampleArr T (ins[0]?.getD #[])

/-- The data input arrays `din1..dinN` (inputs `3..N+2` for all counts). -/
def dinInputs (N : ℕ) (ins : Array EStream) : List EStream :=
  (List.range N).map fun i => ins[i + enHdr N + 1]?.getD #[]

/-- The `sync` samples (input 2). -/
def syncInput (N : ℕ) (ins : Array EStream) (u : ℕ) : Option TV :=
  (ins[enHdr N]?.bind (·[u]?)).getD none

/-- All operand streams of the drawn tree on the actual inputs. -/
def enOps (N L : ℕ) (first : Bool) (impl : String) (ins : Array EStream) (T : ℕ) : List EStream :=
  allOps L (enBeh impl) (enHw impl) (enEnable ins T) T (enFirst first impl)
    ((dinInputs N ins).map (sampleArr T))

/-- The stream on the output port of block `k`. -/
def enStream (N L : ℕ) (first : Bool) (impl : String) (ins : Array EStream) (T k : ℕ) : EStream :=
  if k < enHdr N then enEnable ins T
  else if k = enHdr N then sampleArr T (ins[enHdr N]?.getD #[])
  else if k = enHdr N + 1 ∨ k = enHdr N + 2 then
    enDelayS (ceilLog2 N * L) (enEnable ins T) (sampleArr T (ins[enHdr N]?.getD #[])) T
  else if k < enHdr N + 3 + adderOps N then (enOps N L first impl ins T).getD (k - (enHdr N + 3)) #[]
  else (enOps N L first impl ins T).getD (adderOps N - 1) #[]

def enTable (N L : ℕ) (first : Bool) (impl : String) (ins : Array EStream) (T : ℕ) :
    Array (Array EStream) :=
  (List.range (enSize N)).toArray.map fun k => #[enStream N L first impl ins T k]

section Streams
variable (N L : ℕ) (first : Bool) (impl : String) (ins : Array EStream) (T : ℕ)

theorem enStream_dv {k : ℕ} (h : k < enHdr N) : enStream N L first impl ins T k = enEnable ins T := by
  unfold enStream; split_ifs; rfl
theorem enStream_sync : enStream N L first impl ins T (enHdr N) = sampleArr T (ins[enHdr N]?.getD #[]) := by
  unfold enStream; split_ifs <;> first | rfl | omega
theorem enStream_syncDelay : enStream N L first impl ins T (enHdr N + 1) =
    enDelayS (ceilLog2 N * L) (enEnable ins T) (sampleArr T (ins[enHdr N]?.getD #[])) T := by
  unfold enStream; split_ifs <;> first | rfl | omega
theorem enStream_syncOut : enStream N L first impl ins T (enHdr N + 2) =
    enDelayS (ceilLog2 N * L) (enEnable ins T) (sampleArr T (ins[enHdr N]?.getD #[])) T := by
  unfold enStream; split_ifs <;> first | rfl | omega
theorem enStream_op {o : ℕ} (ho : o < adderOps N) :
    enStream N L first impl ins T (enHdr N + 3 + o) = (enOps N L first impl ins T).getD o #[] := by
  unfold enStream; split_ifs <;> first | omega | (congr 1; omega)
theorem enStream_dout : enStream N L first impl ins T (enHdr N + 3 + adderOps N) =
    (enOps N L first impl ins T).getD (adderOps N - 1) #[] := by
  unfold enStream; split_ifs <;> first | rfl | omega

end Streams

theorem bind_getD_eq (o : Option EStream) (t : ℕ) :
    (o.bind (·[t]?)).getD none = ((o.getD #[])[t]?).getD none := by
  cases o <;> rfl

theorem sampleArr_get (T : ℕ) (a : EStream) {t : ℕ} (ht : t ≤ T) :
    (sampleArr T a)[t]?.getD none = a[t]?.getD none := by
  simp [sampleArr, show t < T + 1 by omega]

theorem runBlockStreams_inport' (ins : Array EStream) (T n : ℕ) :
    runBlockStreams ins T (.inport n) [] = #[sampleArr T (ins[n - 1]?.getD #[])] := by
  simp only [runBlockStreams, sampleArr, bind_getD_eq]

theorem runBlockStreams_delay' (ins : Array EStream) (T L : ℕ) (r : Bool) (a : EStream) :
    runBlockStreams ins T (.delay L r) [a] = #[ordinaryDelayStream L a T] := by
  simp [runBlockStreams, ordinaryDelayStream]

theorem runDelay (ins : Array EStream) (T L : ℕ) (a e : EStream) :
    runBlockStreams ins T (delayPrimitive L) [a,e] = #[enDelayS L e a T] := by
  simp [runBlockStreams, delayPrimitive]

theorem runBlockStreams_outport' (ins : Array EStream) (T n : ℕ) (a : EStream) :
    runBlockStreams ins T (.outport n) [a] = #[a] := by
  simp [runBlockStreams]

theorem runBlockStreams_enabled' (ins : Array EStream) (T L : ℕ) (beh : Bool) (hw : String)
    (a b e : EStream) :
    runBlockStreams ins T (Prim.enabled (.addTree L beh hw)) [a, b, e] = #[enAddS L beh hw e a b T] := by
  simp [runBlockStreams, Prim.enabled, enAddS, enSem_eq_enFold]

theorem enTable_size (N L : ℕ) (first : Bool) (impl : String) (ins : Array EStream) (T : ℕ) :
    (enTable N L first impl ins T).size = enSize N := by simp [enTable]

theorem enTable_get (N L : ℕ) (first : Bool) (impl : String) (ins : Array EStream) (T : ℕ)
    {k : ℕ} (hk : k < enSize N) :
    (enTable N L first impl ins T)[k]? = some #[enStream N L first impl ins T k] := by
  simp [enTable, hk]

theorem mapM_some_of {α β : Type} (l : List α) (f : α → Option β) (g : α → β)
    (h : ∀ a ∈ l, f a = some (g a)) : l.mapM f = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]
    rfl

theorem map_range_getD {α : Type} (l : List ℕ) (g : ℕ → α) :
    (List.range l.length).map (fun j => g (l.getD j 0)) = l.map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem?_eq_getElem (show i < l.length by simpa using h1)]

theorem enRunInputs (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N) (ins : Array EStream)
    (T : ℕ) {k : ℕ} (hk : k < enSize N) :
    runInputs (adderTreeEnabledNetlist N L first impl) T ((enTable N L first impl ins T).map some) k =
      some ((enSrcs N k).map (enStream N L first impl ins T)) := by
  unfold runInputs
  rw [enNetlist_runPrim N L first impl hk, enPrim_arity N L first impl hk,
    enNetlist_runDrivers N L first impl hN hk,
    ← map_range_getD (enSrcs N k) (enStream N L first impl ins T)]
  apply mapM_some_of
  intro j hj
  rw [List.mem_range] at hj
  have hs : (enSrcs N k).getD j 0 < enSize N := by
    apply enSrcs_bound N hN hk
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some]
  have hget : ((enTable N L first impl ins T).map some)[(enSrcs N k).getD j 0]! =
      some #[enStream N L first impl ins T ((enSrcs N k).getD j 0)] := by
    rw [getElem!_pos _ _ (by simpa [enTable_size] using hs)]
    simp [enTable]
  rw [hget]
  rfl

theorem enRunEquations (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N) (ins : Array EStream)
    (T : ℕ) : RunEquations (adderTreeEnabledNetlist N L first impl) ins T
      (enTable N L first impl ins T) := by
  intro k hk
  have hk' : k < enSize N := by simpa [enTable_size] using hk
  refine ⟨_, enRunInputs N L first impl hN ins T hk', ?_⟩
  have hget : (enTable N L first impl ins T)[k] = #[enStream N L first impl ins T k] := by
    have := enTable_get N L first impl ins T hk'
    rw [Array.getElem?_eq_getElem hk] at this
    exact Option.some.inj this
  rw [hget, enNetlist_runPrim N L first impl hk']
  rcases enRegion N k hk' with ha | rfl | rfl | rfl | ⟨o, ho, rfl⟩ | ⟨o, b, l, hN', ho, hi, rfl⟩ | rfl
  · obtain rfl := enHdr_lt ha
    rw [enPrim_dv N L first impl ha, enSrcs_dv N ha, enStream_dv N L first impl ins T ha]
    simp [runBlockStreams_inport', enEnable]
  · rw [enPrim_sync, enSrcs_sync, enStream_sync]
    simp [runBlockStreams_inport']
  · rw [enPrim_syncDelay, enSrcs_syncDelay, enStream_syncDelay]
    simp [runDelay, enStream_sync, enStream_dv N L first impl ins T (k := 0) (by exact Nat.zero_lt_one)]
  · rw [enPrim_syncOut, enSrcs_syncOut, enStream_syncOut]
    simp [runBlockStreams_outport', enStream_syncDelay]
  · rw [enPrim_din N L first impl ho, enSrcs_din N ho,
      enStream_op N L first impl ins T (by have := le_adderOps N; omega), enOps,
      allOps_getD_lt _ _ _ _ _ _ _ _ (by simp [dinInputs]; omega)]
    simp [runBlockStreams_inport', dinInputs, ho, show o + enHdr N + 2 - 1 = o + enHdr N + 1 by omega]
  · obtain ⟨b', l', hi', hb, hl⟩ := nodeInfo_some hN' ho
    rw [hi] at hi'
    simp only [Option.some.injEq, Prod.mk.injEq] at hi'
    obtain ⟨rfl, rfl⟩ := hi'
    have hs := nodeInfo_spec N o b l hi
    have hlen : ((dinInputs N ins).map (sampleArr T)).length = N := by simp [dinInputs]
    have hnode := allOps_node L (enBeh impl) (enHw impl) (enEnable ins T) T (enFirst first impl)
      ((dinInputs N ins).map (sampleArr T)) o b l (by rw [hlen]; exact hi)
    rw [hlen] at hnode
    rw [enPrim_node N L first impl hN' ho, enSrcs_node N hN' ho, hb, hl,
      enStream_op N L first impl ins T ho, enOps, hnode]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
        runDelay]
      rw [enStream_op N L first impl ins T (by omega), enStream_dv N L first impl ins T (k := 0) Nat.zero_lt_one, enOps]
    · simp only [↓reduceIte, List.map_cons, List.map_nil, runBlockStreams_enabled']
      have h2 := nodeInfo_two hi
      rw [show enHdr N + 3 + l + 1 = enHdr N + 3 + (l + 1) by omega,
        enStream_op N L first impl ins T (o := l) (by omega),
        enStream_op N L first impl ins T (o := l + 1) (by omega),
        enStream_dv N L first impl ins T (by rw [enHdr_pos h2]; omega), enOps]
  · rw [enPrim_dout, enSrcs_dout, enStream_dout]
    have h1 : 0 < adderOps N := by have := le_adderOps N; omega
    simp only [List.map_cons, List.map_nil, runBlockStreams_outport']
    rw [show enHdr N + 3 + adderOps N - 1 = enHdr N + 3 + (adderOps N - 1) by omega,
      enStream_op N L first impl ins T (by omega)]

theorem enRunSchedule (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N) (ins : Array EStream)
    (T : ℕ) : runSchedule (adderTreeEnabledNetlist N L first impl) ins T =
      (enTable N L first impl ins T).map some := by
  set nl := adderTreeEnabledNetlist N L first impl
  have hs : (enTable N L first impl ins T).size = nl.blocks.length := by
    rw [enTable_size, enNetlist_length]
  have hn : 0 < nl.blocks.length := by rw [enNetlist_length]; unfold enSize; omega
  let states := fun k => if k = 0 then Array.replicate nl.blocks.length none
    else (enTable N L first impl ins T).map some
  have hscan := runScan_of_topological nl ins T _ hs
    (adderTreeEnabledNetlist_topological N L first impl hN) (enRunEquations N L first impl hN ins T) hn
  have hh := runSchedule_of_scans nl ins T 1 states (by omega) (by simp [states])
    (by
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      simpa [states] using hscan)
    (by simp [states, hs])
    (by intro i hi; simp [states, show i < (enTable N L first impl ins T).size by omega])
  simpa [states] using hh

def enIsOut (k : ℕ) (p : Prim) : Bool := match p with
  | .outport m => m = k
  | _ => false

theorem enOutNum_le (N L : ℕ) (first : Bool) (impl : String) {k : ℕ} (hk : k < enSize N) :
    atrOutNum (enPrim N L first impl k) ≤ 2 ∧
      (enIsOut 1 (enPrim N L first impl k) = true ↔ k = enHdr N + 2) ∧
      (enIsOut 2 (enPrim N L first impl k) = true ↔ k = enHdr N + 3 + adderOps N) := by
  have hle := le_adderOps N
  rcases enRegion N k hk with ha | rfl | rfl | rfl | ⟨o, ho, rfl⟩ | ⟨o, b, l, hN', ho, hi, rfl⟩ | rfl
  · rw [enPrim_dv N L first impl ha]; simp [atrOutNum, enIsOut]; omega
  · rw [enPrim_sync]; simp [atrOutNum, enIsOut]; omega
  · rw [enPrim_syncDelay]; simp [delayPrimitive, atrOutNum, enIsOut]; omega
  · rw [enPrim_syncOut]; simp [atrOutNum, enIsOut]; omega
  · rw [enPrim_din N L first impl ho]; simp [atrOutNum, enIsOut]; omega
  · rw [enPrim_node N L first impl hN' ho]
    split_ifs <;> simp [delayPrimitive, atrOutNum, enIsOut, Prim.enabled] <;> omega
  · rw [enPrim_dout]; simp [atrOutNum, enIsOut]; omega

theorem foldl_max_eq (l : List ℕ) (c : ℕ) (h1 : ∀ x ∈ l, x ≤ c) (h2 : c ∈ l) :
    l.foldl max 0 = c := by
  have key : ∀ (l : List ℕ) (a : ℕ), a ≤ c → (∀ x ∈ l, x ≤ c) →
      l.foldl max a ≤ c ∧ (c ∈ l → l.foldl max a = c) ∧ (a = c → l.foldl max a = c) := by
    intro l
    induction l with
    | nil => intro a ha _; simp [ha]
    | cons x l ih =>
      intro a ha hl
      have hx := hl x (by simp)
      obtain ⟨i1, i2, i3⟩ := ih (max a x) (max_le ha hx) (fun y hy => hl y (by simp [hy]))
      refine ⟨i1, fun hm => ?_, fun hac => i3 (by omega)⟩
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact i3 (by omega)
      · exact i2 hm
  exact (key l 0 (Nat.zero_le _) h1).2.1 h2

theorem enNetlist_collect (N L : ℕ) (first : Bool) (impl : String) (T : ℕ) (st : RunState) :
    runCollect (adderTreeEnabledNetlist N L first impl) T st =
      #[((st[enHdr N + 2]!).bind (·[0]?)).getD (Array.replicate (T + 1) none),
        ((st[enHdr N + 3 + adderOps N]!).bind (·[0]?)).getD (Array.replicate (T + 1) none)] := by
  set nl := adderTreeEnabledNetlist N L first impl
  have hprims : nl.blocks.toArray.map Prod.snd =
      ((List.range (enSize N)).map (enPrim N L first impl)).toArray := by
    simp [nl, enNetlist_blocks, List.map_toArray, Function.comp_def]
  have hc : (((nl.blocks.toArray.map Prod.snd).toList.map atrOutNum).foldl max 0) = 2 := by
    rw [hprims]
    apply foldl_max_eq
    · intro x hx
      simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      exact (enOutNum_le N L first impl hk).1
    · simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply]
      refine ⟨enHdr N + 3 + adderOps N, by unfold enSize; omega, ?_⟩
      rw [enPrim_dout]; rfl
  have hfind (m : ℕ) (hm : m = 1 ∨ m = 2) :
      (nl.blocks.toArray.map Prod.snd).findIdx? (enIsOut m) =
        some (if m = 1 then enHdr N + 2 else enHdr N + 3 + adderOps N) := by
    rw [hprims, List.findIdx?_toArray, List.findIdx?_eq_some_iff_getElem]
    have hle := le_adderOps N
    have hlt : (if m = 1 then enHdr N + 2 else enHdr N + 3 + adderOps N) < enSize N := by
      unfold enSize; split_ifs <;> omega
    refine ⟨by simpa using hlt, ?_, ?_⟩
    · simp only [List.getElem_map, List.getElem_range]
      have := enOutNum_le N L first impl hlt
      rcases hm with rfl | rfl
      · simpa using this.2.1
      · simpa using this.2.2
    · intro j hj
      simp only [List.getElem_map, List.getElem_range]
      have := enOutNum_le N L first impl (show j < enSize N by omega)
      rcases hm with rfl | rfl
      · simp only [↓reduceIte] at hj; rw [this.2.1]; omega
      · simp only [show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at hj; rw [this.2.2]; omega
  unfold runCollect
  change ((List.range ((((nl.blocks.toArray.map Prod.snd).toList.map atrOutNum).foldl max 0))).toArray.map _) = _
  rw [hc, List.map_toArray]
  simp only [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil]
  change #[
    (match (nl.blocks.toArray.map Prod.snd).findIdx? (enIsOut 1) with
      | some i => ((st[i]!).bind (·[0]?)).getD (Array.replicate (T + 1) none)
      | none => _),
    (match (nl.blocks.toArray.map Prod.snd).findIdx? (enIsOut 2) with
      | some i => ((st[i]!).bind (·[0]?)).getD (Array.replicate (T + 1) none)
      | none => _)] = _
  rw [hfind 1 (Or.inl rfl), hfind 2 (Or.inr rfl)]
  rfl

/-- The actual `Netlist.run` of the generated enabled netlist, exactly. -/
theorem adderTreeEnabledNetlist_run_eq (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (ins : Array EStream) (T : ℕ) :
    (adderTreeEnabledNetlist N L first impl).run ins T =
      #[enDelayS (ceilLog2 N * L) (enEnable ins T) (sampleArr T (ins[enHdr N]?.getD #[])) T,
        evalEnTreeStreams L (enFirst first impl) (enBeh impl) (enHw impl) (ins[0]?.getD #[]) T
          (dinInputs N ins)] := by
  rw [run_eq_schedule, enRunSchedule N L first impl hN ins T, enNetlist_collect]
  have hle := le_adderOps N
  have h1 : enHdr N + 2 < enSize N := by unfold enSize; omega
  have h2 : enHdr N + 3 + adderOps N < enSize N := by unfold enSize; omega
  have g1 : ((enTable N L first impl ins T).map some)[enHdr N + 2]! =
      some #[enStream N L first impl ins T (enHdr N + 2)] := by
    rw [getElem!_pos _ _ (by simpa [enTable_size] using h1)]; simp [enTable]
  have g2 : ((enTable N L first impl ins T).map some)[enHdr N + 3 + adderOps N]! =
      some #[enStream N L first impl ins T (enHdr N + 3 + adderOps N)] := by
    rw [getElem!_pos _ _ (by simpa [enTable_size] using h2)]; simp [enTable]
  rw [g1, g2, enStream_syncOut, enStream_dout, enOps]
  have hlen : ((dinInputs N ins).map (sampleArr T)).length = N := by simp [dinInputs]
  have hroot := allOps_root L (enBeh impl) (enHw impl) (enEnable ins T) T (enFirst first impl)
    ((dinInputs N ins).map (sampleArr T)) (by rw [hlen]; exact hN)
  rw [hlen] at hroot
  simp only [Option.bind_some, Array.getElem?_singleton]
  rw [hroot]
  simp only [evalEnTreeStreams, enEnable, dinInputs, List.length_map, List.length_range, ite_true,
    Option.getD_some]

/-- **Refinement of the actual `Netlist.run`** for every `N ≥ 1`, latency and input history. -/
theorem adderTreeEnabledNetlist_run_refine (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (ins : Array EStream) (T : ℕ) :
    ((adderTreeEnabledNetlist N L first impl).run ins T).size = 2 ∧
    (∀ t ≤ T, (((adderTreeEnabledNetlist N L first impl).run ins T)[0]?.bind (·[t]?)).getD none =
      delaySample (ceilLog2 N * L) (enEnable ins T) (sampleArr T (ins[enHdr N]?.getD #[])) t) ∧
    (∀ t ≤ T, (((adderTreeEnabledNetlist N L first impl).run ins T)[1]?.bind (·[t]?)).getD none =
      (evalEnTreeStreams L (enFirst first impl) (enBeh impl) (enHw impl) (ins[0]?.getD #[]) T
        (dinInputs N ins))[t]?.getD none) := by
  rw [adderTreeEnabledNetlist_run_eq N L first impl hN ins T]
  refine ⟨rfl, fun t ht => ?_, fun t _ => rfl⟩
  simp [enDelayS, show t < T + 1 by omega]

/-! ## Per-leaf origin clocks -/

/-- The stage kinds lane `i` of an `N`-input tree passes through, root first (`true`: enabled
`AddSub`, `false`: enabled odd-tail `Delay`), read off the drawn pairing. -/
def lanePath (N i : ℕ) : List Bool :=
  if _h : N ≤ 1 then [] else lanePath (adderStageCount N) (i / 2) ++ [decide (i / 2 < N / 2)]
termination_by N
decreasing_by exact adderStageCount_lt N (by omega)

/-- One stage's origin map: enabled `AddSub` or enabled `Delay` of latency `L`. -/
def pathStep (L : ℕ) (en : ℕ → Bool) (_b : Bool) : ℕ → Option ℕ :=
  enabledOriginStep L en

/-- Compose stage origin maps, root first. -/
def runPath (L : ℕ) (en : ℕ → Bool) : List Bool → ℕ → Option ℕ
  | [], t => some t
  | b :: p, t => (pathStep L en b t).bind (runPath L en p)

def leafClockN (N L : ℕ) (en : ℕ → Bool) (i t : ℕ) : Option ℕ := runPath L en (lanePath N i) t

/-- The input clock from which leaf `i` contributes to `dout` at clock `t` (`none`: that path
still shows its power-up zero). Pure: independent of all payload values. -/
def leafClock (N L : ℕ) (en : ℕ → Bool) (i : Fin N) (t : ℕ) : Option ℕ := leafClockN N L en i.val t

theorem lanePath_of_le {N : ℕ} (i : ℕ) (h : N ≤ 1) : lanePath N i = [] := by
  rw [lanePath]; simp [h]

theorem lanePath_of_lt {N : ℕ} (i : ℕ) (h : 1 < N) :
    lanePath N i = lanePath (adderStageCount N) (i / 2) ++ [decide (i / 2 < N / 2)] := by
  rw [lanePath]; simp [show ¬ N ≤ 1 by omega]

theorem runPath_append (L : ℕ) (en : ℕ → Bool) (p q : List Bool) (t : ℕ) :
    runPath L en (p ++ q) t = (runPath L en p t).bind (runPath L en q) := by
  induction p generalizing t with
  | nil => rfl
  | cons b p ih =>
    simp only [List.cons_append, runPath, Option.bind_assoc]
    congr 1
    funext u
    exact ih u

theorem leafClockN_of_lt {N : ℕ} (L : ℕ) (en : ℕ → Bool) (i t : ℕ) (h : 1 < N) :
    leafClockN N L en i t =
      (leafClockN (adderStageCount N) L en (i / 2) t).bind (pathStep L en (decide (i / 2 < N / 2))) := by
  unfold leafClockN
  rw [lanePath_of_lt i h, runPath_append]
  congr 1
  funext u
  simp only [runPath]
  cases pathStep L en _ u <;> rfl

theorem leafClockN_of_le {N : ℕ} (L : ℕ) (en : ℕ → Bool) (i t : ℕ) (h : N ≤ 1) :
    leafClockN N L en i t = some t := by
  unfold leafClockN; rw [lanePath_of_le i h]; rfl

theorem ceilLog2_of_le {n : ℕ} (h : n ≤ 1) : ceilLog2 n = 0 := by simp [ceilLog2, h]

theorem ceilLog2_stage {n : ℕ} (h : 1 < n) : ceilLog2 n = ceilLog2 (adderStageCount n) + 1 :=
  ceilLog2_half n h

theorem lanePath_length (N i : ℕ) : (lanePath N i).length = ceilLog2 N := by
  induction N using Nat.strong_induction_on generalizing i with
  | _ N ih =>
    by_cases h : N ≤ 1
    · rw [lanePath_of_le i h, ceilLog2_of_le h]; rfl
    · rw [lanePath_of_lt i (by omega), List.length_append,
        ih (adderStageCount N) (adderStageCount_lt N (by omega)) (i / 2),
        ceilLog2_stage (n := N) (by omega)]
      rfl

theorem lanePath_zero (N : ℕ) : lanePath N 0 = List.replicate (ceilLog2 N) true := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases h : N ≤ 1
    · rw [lanePath_of_le 0 h, ceilLog2_of_le h]; rfl
    · rw [lanePath_of_lt 0 (by omega), Nat.zero_div,
        ih (adderStageCount N) (adderStageCount_lt N (by omega)),
        ceilLog2_stage (n := N) (by omega), List.replicate_succ']
      simp only [List.append_cancel_left_eq, List.cons.injEq, decide_eq_true_eq, and_true]
      omega

theorem adderStageCount_pow2 (k : ℕ) : adderStageCount (2 ^ (k + 1)) = 2 ^ k := by
  unfold adderStageCount
  rw [pow_succ]
  omega

theorem lanePath_pow2 (k : ℕ) : ∀ i < 2 ^ k, lanePath (2 ^ k) i = List.replicate k true := by
  induction k with
  | zero => intro i _; exact lanePath_of_le i (by simp)
  | succ k ih =>
    intro i hi
    have h2 : 1 < 2 ^ (k + 1) := Nat.one_lt_two_pow (by omega)
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    rw [lanePath_of_lt i h2, adderStageCount_pow2, ih (i / 2) (by omega), List.replicate_succ']
    simp only [List.append_cancel_left_eq, List.cons.injEq, decide_eq_true_eq, and_true]
    omega

theorem not_pow2_two {N : ℕ} (hN : 0 < N) (hnp : ∀ k, N ≠ 2 ^ k) : 2 ≤ N := by
  by_contra h
  exact hnp 0 (by simp; omega)

theorem lanePath_last_false (N : ℕ) (hN : 0 < N) (hnp : ∀ k, N ≠ 2 ^ k) :
    false ∈ lanePath N (N - 1) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    have h2 := not_pow2_two hN hnp
    rw [lanePath_of_lt _ (by omega), List.mem_append]
    by_cases hodd : N % 2 = 1
    · right
      simp only [List.mem_singleton]
      rw [eq_comm, decide_eq_false_iff_not]
      omega
    · left
      have hm : adderStageCount N = N / 2 := by unfold adderStageCount; omega
      have := ih (adderStageCount N) (adderStageCount_lt N (by omega))
        (adderStageCount_pos N hN) (fun k hk => hnp (k + 1) (by rw [pow_succ]; omega))
      rw [show (N - 1) / 2 = adderStageCount N - 1 by omega]
      exact this

theorem clockOriginStep_compose (a b t : ℕ) :
    (clockOriginStep a t).bind (clockOriginStep b) = clockOriginStep (a + b) t := by
  unfold clockOriginStep
  by_cases ha : a ≤ t
  · by_cases hb : b ≤ t - a
    · simp [ha, hb, show a + b ≤ t by omega, Nat.sub_sub]
    · simp [ha, hb, show ¬ a + b ≤ t by omega]
  · simp [ha, show ¬ a + b ≤ t by omega]

theorem runPath_replicate (L : ℕ) (en : ℕ → Bool) (a t : ℕ) :
    runPath L en (List.replicate a true) t = enabledOriginStep (a * L) en t := by
  induction a generalizing t with
  | zero => simp [runPath]
  | succ a ih =>
    simp only [List.replicate_succ, runPath, pathStep]
    rw [show runPath L en (List.replicate a true) = enabledOriginStep (a * L) en from
      funext ih, enabledOriginStep_compose, show L + a * L = (a + 1) * L by ring]

theorem eventTimes_congr {en en' : ℕ → Bool} {t : ℕ} (h : ∀ u < t, en u = en' u) :
    eventTimes en t = eventTimes en' t := by
  unfold eventTimes
  congr 1
  apply List.filter_congr
  intro u hu
  exact h u (List.mem_range.mp hu)

theorem enabledOriginStep_of_true (L : ℕ) {en : ℕ → Bool} {t : ℕ} (h : ∀ u < t, en u = true) :
    enabledOriginStep L en t = clockOriginStep L t := by
  rw [← enabledOriginStep_all_true L t]
  unfold enabledOriginStep
  rw [eventTimes_congr h]

theorem runPath_of_true (L : ℕ) (en : ℕ → Bool) (p : List Bool) :
    ∀ t, (∀ u < t, en u = true) → runPath L en p t = clockOriginStep (p.length * L) t := by
  induction p with
  | nil => intro t _; simp [runPath, clockOriginStep]
  | cons b p ih =>
    intro t ht
    have hs : pathStep L en b t = clockOriginStep L t := enabledOriginStep_of_true L ht
    simp only [runPath, hs]
    unfold clockOriginStep
    by_cases hL : L ≤ t
    · simp only [hL, ↓reduceIte, Option.bind_some]
      rw [ih (t - L) (fun u hu => ht u (by omega))]
      unfold clockOriginStep
      simp only [List.length_cons]
      have e : (p.length + 1) * L = p.length * L + L := by ring
      rw [e]
      by_cases h2 : p.length * L ≤ t - L
      · simp only [h2, ↓reduceIte, show p.length * L + L ≤ t by omega, Option.some.injEq]
        omega
      · simp only [h2, ↓reduceIte, show ¬ p.length * L + L ≤ t by omega]
    · simp only [hL, ↓reduceIte, Option.bind_none, List.length_cons]
      have e : (p.length + 1) * L = p.length * L + L := by ring
      simp [e, show ¬ p.length * L + L ≤ t by omega]

theorem runPath_zero_latency (en : ℕ → Bool) (p : List Bool) (t : ℕ) : runPath 0 en p t = some t := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    have hs : pathStep 0 en b t = some t := by rfl
    simp only [runPath, hs, Option.bind_some, ih]

theorem pathStep_monotone (L : ℕ) (en : ℕ → Bool) (b : Bool) {t1 t2 s1 s2 : ℕ} (ht : t1 ≤ t2)
    (h1 : pathStep L en b t1 = some s1) (h2 : pathStep L en b t2 = some s2) : s1 ≤ s2 := by
  exact enabledOriginStep_monotone en ht h1 h2

theorem runPath_monotone (L : ℕ) (en : ℕ → Bool) (p : List Bool) :
    ∀ {t1 t2 s1 s2 : ℕ}, t1 ≤ t2 → runPath L en p t1 = some s1 → runPath L en p t2 = some s2 →
      s1 ≤ s2 := by
  induction p with
  | nil => intro t1 t2 s1 s2 ht h1 h2; simp only [runPath, Option.some.injEq] at h1 h2; omega
  | cons b p ih =>
    intro t1 t2 s1 s2 ht h1 h2
    simp only [runPath, Option.bind_eq_some_iff] at h1 h2
    obtain ⟨u1, hu1, hs1⟩ := h1
    obtain ⟨u2, hu2, hs2⟩ := h2
    exact ih (pathStep_monotone L en b ht hu1 hu2) hs1 hs2

/-! ### Key pure properties of `leafClock` -/

theorem leafClock_one (L : ℕ) (en : ℕ → Bool) (i : Fin 1) (t : ℕ) : leafClock 1 L en i t = some t :=
  leafClockN_of_le L en _ t le_rfl

/-- Every leaf of a power-of-two tree reads the same coherent frame. -/
theorem leafClock_pow2 (k L : ℕ) (en : ℕ → Bool) (i : Fin (2 ^ k)) (t : ℕ) :
    leafClock (2 ^ k) L en i t = enabledOriginStep (k * L) en t := by
  unfold leafClock leafClockN
  rw [lanePath_pow2 k i.val i.isLt, runPath_replicate]

theorem leafClock_all_true (N L : ℕ) (i : Fin N) (t : ℕ) :
    leafClock N L (fun _ => true) i t = clockOriginStep (ceilLog2 N * L) t := by
  unfold leafClock leafClockN
  rw [runPath_of_true L _ _ t (fun _ _ => rfl), lanePath_length]

theorem leafClock_zero_latency (N : ℕ) (en : ℕ → Bool) (i : Fin N) (t : ℕ) :
    leafClock N 0 en i t = some t := runPath_zero_latency en _ t

theorem leafClock_monotone (N L : ℕ) (en : ℕ → Bool) (i : Fin N) {t1 t2 s1 s2 : ℕ} (ht : t1 ≤ t2)
    (h1 : leafClock N L en i t1 = some s1) (h2 : leafClock N L en i t2 = some s2) : s1 ≤ s2 :=
  runPath_monotone L en _ ht h1 h2

/-- Lane `0` always takes the left child of an enabled `AddSub`. -/
theorem leafClock_zero (N L : ℕ) (en : ℕ → Bool) (hN : 0 < N) (t : ℕ) :
    leafClock N L en ⟨0, hN⟩ t = enabledOriginStep (ceilLog2 N * L) en t := by
  unfold leafClock leafClockN
  rw [lanePath_zero, runPath_replicate]

theorem exists_first_false (p : List Bool) (h : false ∈ p) :
    ∃ a rest, p = List.replicate a true ++ false :: rest := by
  induction p with
  | nil => simp at h
  | cons b p ih =>
    cases b
    · exact ⟨0, p, rfl⟩
    · obtain ⟨a, rest, rfl⟩ := ih (by simpa using h)
      exact ⟨a + 1, rest, rfl⟩

/-- Enabled events in a fully enabled window `[s, t)` are `t-1, t-2, ...`; older positions are
the history before `s`. -/
theorem eventTimes_window (en : ℕ → Bool) (s : ℕ) : ∀ t, (∀ u, s ≤ u → u < t → en u = true) →
    (∀ k, k < t - s → (eventTimes en t)[k]? = some (t - 1 - k)) ∧
    (s ≤ t → ∀ k, t - s ≤ k → (eventTimes en t)[k]? = (eventTimes en s)[k - (t - s)]?) := by
  intro t
  induction t with
  | zero => intro _; exact ⟨fun k hk => by omega, fun hs k _ => by simp [show s = 0 by omega]⟩
  | succ t ih =>
    intro hw
    obtain ⟨ih1, ih2⟩ := ih (fun u h1 h2 => hw u h1 (by omega))
    by_cases hst : s ≤ t
    · have het : en t = true := hw t hst (by omega)
      rw [eventTimes_succ, het]
      simp only [↓reduceIte]
      refine ⟨fun k hk => ?_, fun _ k hk => ?_⟩
      · cases k with
        | zero => simp
        | succ k =>
          rw [List.getElem?_cons_succ, ih1 k (by omega)]
          congr 1; omega
      · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [List.getElem?_cons_succ, ih2 hst k (by omega),
          show k + 1 - (t + 1 - s) = k - (t - s) by omega]
    · refine ⟨fun k hk => by omega, fun hs' k _ => ?_⟩
      have hs : s = t + 1 := by omega
      subst hs
      simp

theorem leafClock_aligned (N L : ℕ) (en : ℕ → Bool) (i : Fin N) (t : ℕ) :
    leafClock N L en i t = enabledOriginStep (ceilLog2 N * L) en t := by
  have h (p : List Bool) : ∀ u, runPath L en p u = enabledOriginStep (p.length * L) en u := by
    induction p with
    | nil => simp [runPath]
    | cons b p ih =>
      intro u
      rw [runPath, pathStep, funext ih, enabledOriginStep_compose, List.length_cons]
      congr 1
      ring
  unfold leafClock leafClockN
  rw [h, lanePath_length]

/-! ## Exact fixed-point semantics on arbitrary enable histories -/

/-- The aligned value an origin selects (`0` while the path shows its power-up zero). -/
def originVal (o : Option ℕ) (g : ℕ → ℤ) : ℤ := match o with
  | some s => g s
  | none => 0

def gAdd (L : ℕ) (en : ℕ → Bool) (ga gb : ℕ → ℤ) (t : ℕ) : ℤ :=
  originVal (enabledOriginStep L en t) fun s => ga s + gb s

def gDly (L : ℕ) (en : ℕ → Bool) (g : ℕ → ℤ) (t : ℕ) : ℤ := originVal (enabledOriginStep L en t) g

/-- On clocks `0..T`, `a` carries fitted words of type `ty` whose values aligned to the binary
point `B` are `g`. -/
def EnLaneOk (T : ℕ) (B : ℤ) (ty : Ty) (g : ℕ → ℤ) (a : EStream) : Prop :=
  ty.bp ≤ B ∧ ∀ t ≤ T, ∃ v, a[t]?.getD none = some v ∧ v.ty = ty ∧ FixedFitted v ∧
    v.val * 2 ^ (B - ty.bp).toNat = g t

theorem enabledOriginStep_le {L : ℕ} {en : ℕ → Bool} {t s : ℕ}
    (h : enabledOriginStep L en t = some s) : s ≤ t := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp only [enabledOriginStep_zero, Option.some.injEq] at h; omega
  · exact (enabledOriginStep_lt hL en h).1.le

theorem ordinaryDelayStream_sample (L : ℕ) (a : EStream) (T : ℕ) {t : ℕ} (ht : t ≤ T) :
    (ordinaryDelayStream L a T)[t]?.getD none = optDelayStep L (fun u => a[u]?.getD none) t := by
  rw [ordinaryDelayStream, ← bind_getD_eq]
  exact runBlockStreams_delay_opt #[] T L true a _ (fun _ _ => rfl) t ht

theorem enLane_add (L : ℕ) (beh : Bool) (hw : String) (e : EStream) (T : ℕ) (en : ℕ → Bool)
    (hen : L = 0 ∨ ∀ u < T, enBit (e[u]?.getD none) = some (en u)) {B : ℤ} {ta tb : Ty}
    {ga gb : ℕ → ℤ} {a b : EStream} (ha : EnLaneOk T B ta ga a) (hb : EnLaneOk T B tb gb b) :
    EnLaneOk T B (addFullTy ta tb) (gAdd L en ga gb) (enAddS L beh hw e a b T) := by
  have key : ∀ u ≤ T, ∃ va vb, addTreeAt a b u = some (Prim.addFullEval false va vb) ∧
      (Prim.addFullEval false va vb).ty = addFullTy ta tb ∧
      (Prim.addFullEval false va vb).val * 2 ^ (B - (addFullTy ta tb).bp).toNat = ga u + gb u := by
    intro u hu
    obtain ⟨va, hva, htya, hfa, hga⟩ := ha.2 u hu
    obtain ⟨vb, hvb, htyb, hfb, hgb⟩ := hb.2 u hu
    refine ⟨va, vb, by simp [addTreeAt, hva, hvb], by rw [addFullEval_ty, htya, htyb], ?_⟩
    have hs := addFullEval_scaled_sum va vb B (by rw [htya, htyb]; exact max_le ha.1 hb.1) hfa hfb
    rw [addFullEval_ty, htya, htyb] at hs
    rw [hs, ← hga, ← hgb]
  refine ⟨by rw [addFullTy_bp]; exact max_le ha.1 hb.1, fun t ht => ?_⟩
  rw [enAddS, ← bind_getD_eq]
  rcases hen with rfl | hen
  · rw [prim_enSem_zero_latency _ _ rfl ht, addTree_primAt]
    obtain ⟨va, vb, hat, hty, hval⟩ := key t ht
    exact ⟨_, hat, hty, addFullEval_fitted_any _ _, by rw [hval]; simp [gAdd, originVal]⟩
  · rw [addTree_enSem_eq_enabledDelaySpec L beh hw a b e T en hen ht]
    unfold gAdd
    cases ho : enabledOriginStep L en t with
    | some s =>
      obtain ⟨va, vb, hat, hty, hval⟩ := key s (by have := enabledOriginStep_le ho; omega)
      exact ⟨_, by simp only [enabledDelaySpec, ho, hat], hty, addFullEval_fitted_any _ _, hval⟩
    | none =>
      obtain ⟨va, vb, hat, hty, -⟩ := key 0 (Nat.zero_le _)
      refine ⟨{ Prim.addFullEval false va vb with bits := 0 },
        by simp only [enabledDelaySpec, ho, hat, Option.map_some], hty,
        (addFullEval_fitted_any va vb).zero_fitted.1, ?_⟩
      rw [(addFullEval_fitted_any va vb).zero_fitted.2]
      simp [originVal]

theorem delaySample_defined (L t : ℕ) (e a : EStream) (en : ℕ → Bool)
    (hen : L = 0 ∨ ∀ u < t, enBit (e[u]?.getD none) = some (en u)) :
    delaySample L e a t = enabledDelaySpec L ((a[0]?.getD none).map fun v => {v with bits := 0})
      en (fun s => a[s]?.getD none) t := by
  rcases hen with rfl | hen
  · simp [delaySample, enabledDelaySpec]
  let high := fun u : Nat => (enBit (e[u]?.getD none)).getD false
  have he : eventTimes high t = eventTimes en t := eventTimes_congr (by
    intro u hu; simp [high, hen u hu])
  have hn : ((List.range t).any (fun u => (enBit (e[u]?.getD none)).isNone &&
      decide (countFrom high (u+1) t < L))) = false := by
    rw [List.any_eq_false]
    intro u hu
    simp [hen u (List.mem_range.mp hu)]
  unfold delaySample
  dsimp only
  rw [hn]
  dsimp only [high] at he
  simp only [Bool.false_eq_true, ↓reduceIte, enabledDelaySpec, enabledOriginStep, he]

theorem enLane_dly (L T : ℕ) (e : EStream) (en : ℕ → Bool)
    (hen : L = 0 ∨ ∀ u < T, enBit (e[u]?.getD none) = some (en u))
    {B : ℤ} {ty : Ty} {g : ℕ → ℤ} {a : EStream}
    (h : EnLaneOk T B ty g a) : EnLaneOk T B ty (gDly L en g) (enDelayS L e a T) := by
  refine ⟨h.1, fun t ht => ?_⟩
  have h' : L = 0 ∨ ∀ u < t, enBit (e[u]?.getD none) = some (en u) :=
    hen.imp_right (fun H u hu => H u (by omega))
  simp only [enDelayS, Array.getElem?_map, List.getElem?_toArray,
    List.getElem?_range (show t < T+1 by omega), Option.map_some, Option.getD_some,
    delaySample_defined L t e a en h', enabledDelaySpec, gDly, originVal]
  cases ho : enabledOriginStep L en t with
  | some s => exact h.2 s (by have := enabledOriginStep_le ho; omega)
  | none =>
    obtain ⟨v, hv, hty, hf, -⟩ := h.2 0 (Nat.zero_le _)
    exact ⟨{v with bits := 0}, by rw [hv]; rfl, hty, hf.zero_fitted.1,
      by rw [hf.zero_fitted.2]; simp⟩

/-- A lane of the enabled tree: its type, aligned signal, and actual stream. -/
abbrev EnLane := Ty × (ℕ → ℤ) × EStream

def enLaneAdd (L : ℕ) (beh : Bool) (hw : String) (e : EStream) (T : ℕ) (en : ℕ → Bool)
    (x y : EnLane) : EnLane :=
  (addFullTy x.1 y.1, gAdd L en x.2.1 y.2.1, enAddS L beh hw e x.2.2 y.2.2 T)

def enLaneDly (L T : ℕ) (e : EStream) (en : ℕ → Bool) (x : EnLane) : EnLane :=
  (x.1, gDly L en x.2.1, enDelayS L e x.2.2 T)

def enLaneD : EnLane := ({ w := 0 }, fun _ => 0, #[])

def enLaneTree (L : ℕ) (first beh : Bool) (hw : String) (e : EStream) (T : ℕ) (en : ℕ → Bool)
    (zs : List EnLane) : EnLane :=
  if 1 < zs.length then
    pairTree (enLaneAdd L beh hw e T en) (enLaneDly L T e en) enLaneD
      (pairMap (enLaneAdd L first hw e T en) (enLaneDly L T e en) zs)
  else zs.headD enLaneD

theorem enLaneTree_ok (L : ℕ) (first beh : Bool) (hw : String) (e : EStream) (T : ℕ)
    (en : ℕ → Bool) (B : ℤ) (zs : List EnLane) (hn : 0 < zs.length)
    (hen : 1 < zs.length → L = 0 ∨ ∀ u < T, enBit (e[u]?.getD none) = some (en u))
    (h : ∀ z ∈ zs, EnLaneOk T B z.1 z.2.1 z.2.2) :
    EnLaneOk T B (enLaneTree L first beh hw e T en zs).1 (enLaneTree L first beh hw e T en zs).2.1
      (enLaneTree L first beh hw e T en zs).2.2 := by
  unfold enLaneTree
  split_ifs with h1
  · have hen' := hen h1
    let P : EnLane → Prop := fun z => EnLaneOk T B z.1 z.2.1 z.2.2
    have hadd : ∀ (f : Bool) (a b : EnLane), P a → P b → P (enLaneAdd L f hw e T en a b) :=
      fun f a b ha hb => enLane_add L f hw e T en hen' ha hb
    have hdly : ∀ a : EnLane, P a → P (enLaneDly L T e en a) := fun a ha => enLane_dly L T e en hen' ha
    exact pairTree_forall _ _ _ P (hadd beh) hdly _
      (by rw [pairMap_length]; exact adderStageCount_pos _ hn)
      (pairMap_forall _ _ P P (hadd first) hdly zs h)
  · obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp (by omega : zs.length = 1)
    exact h z (by simp)

theorem enLaneTree_stream (L : ℕ) (first beh : Bool) (hw : String) (e : EStream) (T : ℕ)
    (en : ℕ → Bool) (zs : List EnLane) :
    (enLaneTree L first beh hw e T en zs).2.2 =
      if 1 < zs.length then
        pairTree (fun a b => enAddS L beh hw e a b T) (fun a => enDelayS L e a T) #[]
          (evalEnStageStreams L first hw e T (zs.map (·.2.2)))
      else (zs.map (·.2.2)).headD #[] := by
  unfold enLaneTree
  split_ifs with h1
  · rw [pairTree_map (enLaneAdd L beh hw e T en) (enLaneDly L T e en)
      (fun a b => enAddS L beh hw e a b T) (fun a => enDelayS L e a T)
      (fun z : EnLane => z.2.2) (fun _ _ => rfl) (fun _ => rfl) enLaneD #[] rfl,
      pairMap_map (enLaneAdd L first hw e T en) (enLaneDly L T e en) (fun a b => enAddS L first hw e a b T) (fun a => enDelayS L e a T)
      (fun z : EnLane => z.2.2) (fun _ _ => rfl) (fun _ => rfl)]
    rfl
  · cases zs <;> rfl

theorem enLaneTree_ty (L : ℕ) (first beh : Bool) (hw : String) (e : EStream) (T : ℕ)
    (en : ℕ → Bool) (zs : List EnLane) (hn : 0 < zs.length) :
    (enLaneTree L first beh hw e T en zs).1 = treeFixedTyList (zs.map (·.1)) := by
  unfold enLaneTree treeFixedTyList
  split_ifs with h1
  · rw [pairTree_map (enLaneAdd L beh hw e T en) (enLaneDly L T e en) addFullTy id
      (fun z : EnLane => z.1) (fun _ _ => rfl) (fun _ => rfl) enLaneD { w := 0 } rfl,
      pairMap_map (enLaneAdd L first hw e T en) (enLaneDly L T e en) addFullTy id (fun z : EnLane => z.1) (fun _ _ => rfl) (fun _ => rfl),
      pairTree_step addFullTy id { w := 0 } (zs.map (·.1)) (by simpa using h1)]
  · obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp (by omega : zs.length = 1)
    simp [pairTree_single]

theorem enLaneTree_sig (L : ℕ) (first beh : Bool) (hw : String) (e : EStream) (T : ℕ)
    (en : ℕ → Bool) (zs : List EnLane) (hn : 0 < zs.length) :
    (enLaneTree L first beh hw e T en zs).2.1 =
      pairTree (gAdd L en) (gDly L en) (fun _ => 0) (zs.map (·.2.1)) := by
  unfold enLaneTree
  split_ifs with h1
  · rw [pairTree_map (enLaneAdd L beh hw e T en) (enLaneDly L T e en) (gAdd L en) (gDly L en)
      (fun z : EnLane => z.2.1) (fun _ _ => rfl) (fun _ => rfl) enLaneD (fun _ => 0) rfl,
      pairMap_map (enLaneAdd L first hw e T en) (enLaneDly L T e en) (gAdd L en) (gDly L en) (fun z : EnLane => z.2.1) (fun _ _ => rfl) (fun _ => rfl),
      pairTree_step (gAdd L en) (gDly L en) (fun _ => 0) (zs.map (·.2.1)) (by simpa using h1)]
  · obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp (by omega : zs.length = 1)
    simp [pairTree_single]

/-! ### Signals of the tree are sums of per-leaf origins -/

theorem pairMap_range {α : Type} (f : α → α → α) (g : α → α) (N : ℕ) (G : ℕ → α) :
    pairMap f g ((List.range N).map G) = (List.range (adderStageCount N)).map fun q =>
      if q < N / 2 then f (G (2 * q)) (G (2 * q + 1)) else g (G (2 * q)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rfl
  apply List.ext_getElem
  · simp [pairMap_length]
  · intro n h1 h2
    have hn : n < adderStageCount ((List.range N).map G).length := by
      simpa [pairMap_length] using h1
    have hd := pairMap_getD f g (G 0) ((List.range N).map G) n hn
    rw [List.getD_eq_getElem _ _ h1] at hd
    rw [hd]
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    have hn' : n < adderStageCount N := by simpa using hn
    unfold adderStageCount at hn'
    split_ifs with hq
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
      simp
    · rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp

theorem originVal_bind (o : Option ℕ) (f : ℕ → Option ℕ) (g : ℕ → ℤ) :
    originVal (o.bind f) g = originVal o (fun s => originVal (f s) g) := by
  cases o <;> rfl

theorem originVal_add (o : Option ℕ) (g h : ℕ → ℤ) :
    originVal o (fun s => g s + h s) = originVal o g + originVal o h := by
  cases o <;> simp [originVal]

theorem pairTree_gsum (L : ℕ) (en : ℕ → Bool) (N : ℕ) (hN : 0 < N) (gs : ℕ → ℕ → ℤ) (t : ℕ) :
    pairTree (gAdd L en) (gDly L en) (fun _ => 0) ((List.range N).map gs) t =
      ((List.range N).map fun i => originVal (leafClockN N L en i t) (gs i)).sum := by
  induction N using Nat.strong_induction_on generalizing gs with
  | _ N ih =>
    by_cases h1 : 1 < N
    · have hm := adderStageCount_lt N h1
      rw [pairTree_step _ _ _ _ (by simpa using h1), pairMap_range,
        ih _ hm (adderStageCount_pos N hN)]
      have hsum := pairMap_sum (fun a b : ℤ => a + b) id id (fun _ _ => rfl) (fun _ => rfl)
        ((List.range N).map fun i => originVal (leafClockN N L en i t) (gs i))
      simp only [List.map_id] at hsum
      rw [← hsum, pairMap_range]
      congr 1
      apply List.map_congr_left
      intro q hq
      rw [List.mem_range] at hq
      simp only [id]
      rw [leafClockN_of_lt L en (2 * q) t h1, leafClockN_of_lt L en (2 * q + 1) t h1,
        show 2 * q / 2 = q by omega, show (2 * q + 1) / 2 = q by omega]
      split_ifs with hq2
      · simp only [pathStep, originVal_bind, ← originVal_add]
        rfl
      · simp only [pathStep, originVal_bind]
        rfl
    · obtain rfl : N = 1 := by omega
      simp [pairTree_single, leafClockN_of_le L en 0 t le_rfl, originVal]

/-! ### The all-count contract -/

/-- Exact decoded `dout` value: each lane contributes the payload of its own origin clock. -/
def enabledMixedSum (N L : ℕ) (tys : Fin N → Ty) (en : ℕ → Bool) (x : Fin N → ℕ → ℕ) (t : ℕ) : ℤ :=
  ∑ i : Fin N, match leafClock N L en i t with
    | none => 0
    | some s => (⟨tys i, x i s⟩ : TV).val * 2 ^ (maxBp tys - (tys i).bp).toNat

/-- The specified `dout` word: `enabledMixedSum` in the tree type. -/
def enabledWord (N L : ℕ) (tys : Fin N → Ty) (en : ℕ → Bool) (x : Fin N → ℕ → ℕ) (t : ℕ) : TV :=
  ⟨treeFixedTy tys, toBits (treeFixedTy tys).w (enabledMixedSum N L tys en x t)⟩

/-- Independent specification of the enabled tree's outputs on cycles `0..T`. -/
structure EnabledAllCountContract (N L : ℕ) (tys : Fin N → Ty) (syncTy : Ty) (sync : ℕ → ℕ)
    (en : ℕ → Bool) (x : Fin N → ℕ → ℕ) (T : ℕ) (streams : Array EStream) : Prop where
  size : streams.size = 2
  /-- `sync_out` is the sync word delayed by the total latency in enabled cycles. -/
  sync_out : ∀ t ≤ T, (streams[0]?.bind (·[t]?)).getD none =
    some ⟨syncTy, enabledDelaySpec (ceilLog2 N * L) 0 en sync t⟩
  /-- `dout` is the specified full-precision word. -/
  dout : ∀ t ≤ T, (streams[1]?.bind (·[t]?)).getD none = some (enabledWord N L tys en x t)
  dout_fitted : ∀ t ≤ T, FixedFitted (enabledWord N L tys en x t)
  /-- Decoding gives the exact coherent sum (no overflow). -/
  dout_val : ∀ t ≤ T, (enabledWord N L tys en x t).val = enabledMixedSum N L tys en x t
  dout_arith : ∀ t, (enabledWord N L tys en x t).ty.arith =
    if ∃ i : Fin N, (tys i).arith = .signed then .signed else .unsigned
  dout_bp : ∀ t, (enabledWord N L tys en x t).ty.bp = maxBp tys

def finExt {α : Type} (N : ℕ) (f : Fin N → α) (d : α) (i : ℕ) : α :=
  if h : i < N then f ⟨i, h⟩ else d

theorem map_range_finExt {α : Type} (N : ℕ) (f : Fin N → α) (d : α) :
    (List.range N).map (finExt N f d) = List.ofFn f := by
  rw [← ofFn_val_eq_map_range]
  congr 1
  funext i
  simp [finExt]

theorem sum_fin_eq_range (N : ℕ) (F : ℕ → ℤ) : ∑ i : Fin N, F i.val = ((List.range N).map F).sum := by
  rw [← List.sum_ofFn, ofFn_val_eq_map_range]

/-- The enabled-tree `dout` sample of the actual run, for any input types and enable history. -/
theorem enabled_dout_exact (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (tys : Fin N → Ty) (en : ℕ → Bool) (x : Fin N → ℕ → ℕ) (T : ℕ) (ins : Array EStream)
    (hfit : ∀ i, ∀ t ≤ T, FixedFitted ⟨tys i, x i t⟩)
    (hen : 2 ≤ N → 0 < L → ∀ u < T, enBit ((ins[0]?.bind (·[u]?)).getD none) = some (en u))
    (hx : ∀ i : Fin N, ∀ t ≤ T,
      (ins[i.val + enHdr N + 1]?.bind (·[t]?)).getD none = some ⟨tys i, x i t⟩)
    (t : ℕ) (ht : t ≤ T) :
    (((adderTreeEnabledNetlist N L first impl).run ins T)[1]?.bind (·[t]?)).getD none =
      some (enabledWord N L tys en x t) ∧
    FixedFitted (enabledWord N L tys en x t) ∧
    (enabledWord N L tys en x t).val = enabledMixedSum N L tys en x t := by
  let B := maxBp tys
  let g : Fin N → ℕ → ℤ := fun i s => (⟨tys i, x i s⟩ : TV).val * 2 ^ (B - (tys i).bp).toNat
  let lane : Fin N → EnLane := fun i =>
    (tys i, g i, sampleArr T (ins[i.val + enHdr N + 1]?.getD #[]))
  let zs : List EnLane := (List.range N).map (finExt N lane enLaneD)
  have hzs : zs = List.ofFn lane := map_range_finExt N lane enLaneD
  have hlen : zs.length = N := by simp [zs]
  let e := enEnable ins T
  have hok := enLaneTree_ok L (enFirst first impl) (enBeh impl) (enHw impl) e T en B zs
    (by omega)
    (by
      intro h1
      rcases Nat.eq_zero_or_pos L with hL | hL
      · exact Or.inl hL
      · right
        intro u hu
        rw [show e = sampleArr T (ins[0]?.getD #[]) from rfl, sampleArr_get T _ (by omega),
          ← bind_getD_eq]
        exact hen (by omega) hL u hu)
    (by
      rw [hzs]
      intro z hz
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      refine ⟨le_maxBp tys i, fun u hu => ⟨_, ?_, rfl, hfit i u hu, rfl⟩⟩
      simp only [lane]
      rw [sampleArr_get T _ hu, ← bind_getD_eq, hx i u hu])
  set root := enLaneTree L (enFirst first impl) (enBeh impl) (enHw impl) e T en zs with hroot
  have hstr : root.2.2 = evalEnTreeStreams L (enFirst first impl) (enBeh impl) (enHw impl)
      (ins[0]?.getD #[]) T (dinInputs N ins) := by
    rw [hroot, enLaneTree_stream]
    have hm : zs.map (·.2.2) = (dinInputs N ins).map (sampleArr T) := by
      simp only [zs, dinInputs, List.map_map]
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      simp [finExt, hi, lane]
    rw [hm, hlen]
    simp [evalEnTreeStreams, dinInputs, e, enEnable]
  have hty : root.1 = treeFixedTy tys := by
    rw [hroot, enLaneTree_ty _ _ _ _ _ _ _ _ (by omega), hzs]
    simp [treeFixedTy, List.map_ofFn, Function.comp_def, lane]
  have hsig : root.2.1 t = enabledMixedSum N L tys en x t := by
    rw [hroot, enLaneTree_sig _ _ _ _ _ _ _ _ (by omega)]
    have hgm : zs.map (·.2.1) = (List.range N).map (finExt N g (fun _ => 0)) := by
      simp only [zs, List.map_map]
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      simp [finExt, hi, lane]
    rw [hgm, pairTree_gsum L en N hN, enabledMixedSum, ← sum_fin_eq_range]
    apply Finset.sum_congr rfl
    intro i _
    simp only [finExt, i.isLt, ↓reduceDIte, Fin.eta, leafClock]
    cases leafClockN N L en i.val t <;> rfl
  obtain ⟨v, hv, hvty, hvfit, hval⟩ := hok.2 t ht
  rw [hty, treeFixedTy_bp tys hN] at hval
  simp only [B, sub_self, Int.toNat_zero, pow_zero, mul_one] at hval
  rw [hsig] at hval
  have hw : v = enabledWord N L tys en x t := by
    rw [hvfit.eq_toBits_val, hval, hvty, hty]
    rfl
  rw [adderTreeEnabledNetlist_run_eq N L first impl hN ins T]
  refine ⟨?_, hw ▸ hvfit, by rw [← hw]; exact hval⟩
  simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.bind_some]
  rw [← hstr, hv, hw]

theorem enabled_sync_exact (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N) (syncTy : Ty)
    (sync : ℕ → ℕ) (T : ℕ) (ins : Array EStream)
    (hsync : ∀ t ≤ T, syncInput N ins t = some ⟨syncTy, sync t⟩) (en : ℕ → Bool)
    (hen : 2 ≤ N → 0 < L → ∀ u < T, enBit ((ins[0]?.bind (·[u]?)).getD none) = some (en u))
    (t : ℕ) (ht : t ≤ T) :
    (((adderTreeEnabledNetlist N L first impl).run ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨syncTy, enabledDelaySpec (ceilLog2 N * L) 0 en sync t⟩ := by
  rw [(adderTreeEnabledNetlist_run_refine N L first impl hN ins T).2.1 t ht]
  have he : ceilLog2 N * L = 0 ∨ ∀ u < t, enBit ((enEnable ins T)[u]?.getD none) = some (en u) := by
    by_cases hn : N ≤ 1
    · left; rw [ceilLog2_of_le hn, Nat.zero_mul]
    by_cases hl : L = 0
    · left; simp [hl]
    right
    intro u hu
    rw [enEnable, sampleArr_get T _ (by omega), ← bind_getD_eq]
    exact hen (by omega) (by omega) u (by omega)
  have hs (u : ℕ) (hu : u ≤ T) :
      (sampleArr T (ins[enHdr N]?.getD #[]))[u]?.getD none = some ⟨syncTy, sync u⟩ := by
    rw [sampleArr_get T _ hu, ← bind_getD_eq]; exact hsync u hu
  rw [delaySample_defined _ _ _ _ en he, hs 0 (Nat.zero_le _)]
  unfold enabledDelaySpec
  cases ho : enabledOriginStep (ceilLog2 N * L) en t with
  | none => rfl
  | some s => exact hs s (by have := enabledOriginStep_le ho; omega)

/-- **Master all-count enabled contract on the actual `Netlist.run`.** -/
theorem enabled_all_count_run_contract (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (tys : Fin N → Ty) (syncTy : Ty) (sync : ℕ → ℕ) (en : ℕ → Bool) (x : Fin N → ℕ → ℕ) (T : ℕ)
    (ins : Array EStream) (hfit : ∀ i, ∀ t ≤ T, FixedFitted ⟨tys i, x i t⟩)
    (hsync : ∀ t ≤ T, syncInput N ins t = some ⟨syncTy, sync t⟩)
    (hen : 2 ≤ N → 0 < L → ∀ u < T, enBit ((ins[0]?.bind (·[u]?)).getD none) = some (en u))
    (hx : ∀ i : Fin N, ∀ t ≤ T,
      (ins[i.val + enHdr N + 1]?.bind (·[t]?)).getD none = some ⟨tys i, x i t⟩) :
    EnabledAllCountContract N L tys syncTy sync en x T
      ((adderTreeEnabledNetlist N L first impl).run ins T) where
  size := (adderTreeEnabledNetlist_run_refine N L first impl hN ins T).1
  sync_out t ht := enabled_sync_exact N L first impl hN syncTy sync T ins hsync en hen t ht
  dout t ht := (enabled_dout_exact N L first impl hN tys en x T ins hfit hen hx t ht).1
  dout_fitted t ht := (enabled_dout_exact N L first impl hN tys en x T ins hfit hen hx t ht).2.1
  dout_val t ht := (enabled_dout_exact N L first impl hN tys en x T ins hfit hen hx t ht).2.2
  dout_arith _ := treeFixedTy_arith tys hN
  dout_bp _ := treeFixedTy_bp tys hN

/-! ## Power-of-two trees: coherence, identity/order, progress, clock alignment -/

theorem ceilLog2_pow2 (k : ℕ) : ceilLog2 (2 ^ k) = k := by
  apply le_antisymm ((ceilLog2_le_iff _ _).mpr le_rfl)
  by_contra h
  have h1 := (ceilLog2_le_iff (2 ^ k) (k - 1)).mp (by omega)
  have h2 : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-- The coherent frame value of a power-of-two tree at clock `t` (startup zero while `none`). -/
def pow2FrameVal (k L : ℕ) (tys : Fin (2 ^ k) → Ty) (en : ℕ → Bool) (x : Fin (2 ^ k) → ℕ → ℕ)
    (t : ℕ) : ℤ :=
  match enabledOriginStep (k * L) en t with
  | none => 0
  | some s => generalFrameSum (2 ^ k) tys x s

theorem enabledMixedSum_pow2 (k L : ℕ) (tys : Fin (2 ^ k) → Ty) (en : ℕ → Bool)
    (x : Fin (2 ^ k) → ℕ → ℕ) (t : ℕ) :
    enabledMixedSum (2 ^ k) L tys en x t = pow2FrameVal k L tys en x t := by
  unfold enabledMixedSum pow2FrameVal generalFrameSum
  simp only [leafClock_pow2]
  cases enabledOriginStep (k * L) en t <;> simp

/-- **Coherent power-of-two contract on the actual run.** -/
theorem enabled_pow2_coherent_contract (k L : ℕ) (first : Bool) (impl : String)
    (tys : Fin (2 ^ k) → Ty) (syncTy : Ty) (sync : ℕ → ℕ) (en : ℕ → Bool)
    (x : Fin (2 ^ k) → ℕ → ℕ) (T : ℕ) (ins : Array EStream)
    (hfit : ∀ i, ∀ t ≤ T, FixedFitted ⟨tys i, x i t⟩)
    (hsync : ∀ t ≤ T, syncInput (2 ^ k) ins t = some ⟨syncTy, sync t⟩)
    (hen : 2 ≤ 2 ^ k → 0 < L → ∀ u < T, enBit ((ins[0]?.bind (·[u]?)).getD none) = some (en u))
    (hx : ∀ i : Fin (2 ^ k), ∀ t ≤ T,
      (ins[i.val + enHdr (2 ^ k) + 1]?.bind (·[t]?)).getD none = some ⟨tys i, x i t⟩)
    (t : ℕ) (ht : t ≤ T) :
    (((adderTreeEnabledNetlist (2 ^ k) L first impl).run ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨treeFixedTy tys, toBits (treeFixedTy tys).w (pow2FrameVal k L tys en x t)⟩ ∧
    (⟨treeFixedTy tys, toBits (treeFixedTy tys).w (pow2FrameVal k L tys en x t)⟩ : TV).val =
      pow2FrameVal k L tys en x t ∧
    (((adderTreeEnabledNetlist (2 ^ k) L first impl).run ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨syncTy, enabledDelaySpec (k * L) 0 en sync t⟩ := by
  have c := enabled_all_count_run_contract (2 ^ k) L first impl (Nat.two_pow_pos k) tys syncTy sync
    en x T ins hfit hsync hen hx
  have hd := c.dout t ht
  have hv := c.dout_val t ht
  have hs := c.sync_out t ht
  simp only [enabledWord, enabledMixedSum_pow2] at hd hv
  rw [ceilLog2_pow2] at hs
  exact ⟨hd, hv, hs⟩

/-- **Identity / order of the ghost origin of a power-of-two tree.** The origin is one frame for all
lanes and every payload, monotone, strictly advancing with the enable, and distinct cycles
separated by an advance never deliver the same `(lane, clock)` pair. -/
theorem enabled_pow2_identity_order (k L : ℕ) (en : ℕ → Bool) :
    (∀ (i : Fin (2 ^ k)) t, leafClock (2 ^ k) L en i t = enabledOriginStep (k * L) en t) ∧
    (∀ (tys : Fin (2 ^ k) → Ty) (x : Fin (2 ^ k) → ℕ → ℕ) t,
      enabledMixedSum (2 ^ k) L tys en x t = pow2FrameVal k L tys en x t) ∧
    (∀ {t1 t2 s1 s2 : ℕ}, t1 ≤ t2 → enabledOriginStep (k * L) en t1 = some s1 →
      enabledOriginStep (k * L) en t2 = some s2 → s1 ≤ s2) ∧
    (0 < k * L → ∀ {t1 t2 s1 s2 : ℕ}, enabledOriginStep (k * L) en t1 = some s1 →
      enabledOriginStep (k * L) en t2 = some s2 →
      (eventTimes en t1).length < (eventTimes en t2).length →
      s1 < s2 ∧ ∀ i j : Fin (2 ^ k), (i, s1) ≠ (j, s2)) ∧
    (∀ t s, enabledOriginStep (k * L) en t = some s → ∀ s', s' < t →
      enabledOriginStep (k * L) en t = some s' → s' = s) := by
  refine ⟨leafClock_pow2 k L en, fun tys x t => enabledMixedSum_pow2 k L tys en x t, fun ht h1 h2 =>
    enabledOriginStep_monotone en ht h1 h2, fun hpos t1 t2 s1 s2 h1 h2 hlen => ?_,
    fun t s h s' _ h' => by rw [h] at h'; exact (Option.some.inj h').symm⟩
  have hlt := enabledOriginStep_strict_on_advance hpos en h1 h2 hlen
  exact ⟨hlt, fun i j he => by simp only [Prod.mk.injEq] at he; omega⟩

/-- **Progress of a power-of-two tree on the actual run.** Every enabled frame with enough later
service is delivered intact on `dout`. -/
theorem enabled_pow2_progress (k L : ℕ) (first : Bool) (impl : String)
    (tys : Fin (2 ^ k) → Ty) (syncTy : Ty) (sync : ℕ → ℕ) (en : ℕ → Bool)
    (x : Fin (2 ^ k) → ℕ → ℕ) (T : ℕ) (ins : Array EStream)
    (hfit : ∀ i, ∀ t ≤ T, FixedFitted ⟨tys i, x i t⟩)
    (hsync : ∀ t ≤ T, syncInput (2 ^ k) ins t = some ⟨syncTy, sync t⟩)
    (hen : 2 ≤ 2 ^ k → 0 < L → ∀ u < T, enBit ((ins[0]?.bind (·[u]?)).getD none) = some (en u))
    (hx : ∀ i : Fin (2 ^ k), ∀ t ≤ T,
      (ins[i.val + enHdr (2 ^ k) + 1]?.bind (·[t]?)).getD none = some ⟨tys i, x i t⟩)
    (s : ℕ)
    (hserv : (0 < k * L ∧ en s = true ∧
        k * L ≤ ((List.range T).filter (fun u => decide (s ≤ u) && en u)).length) ∨
      (k * L = 0 ∧ s ≤ T)) :
    ∃ t ≤ T, enabledOriginStep (k * L) en t = some s ∧
      (((adderTreeEnabledNetlist (2 ^ k) L first impl).run ins T)[1]?.bind (·[t]?)).getD none =
        some ⟨treeFixedTy tys, toBits (treeFixedTy tys).w (generalFrameSum (2 ^ k) tys x s)⟩ ∧
      (⟨treeFixedTy tys, toBits (treeFixedTy tys).w (generalFrameSum (2 ^ k) tys x s)⟩ : TV).val =
        generalFrameSum (2 ^ k) tys x s := by
  obtain ⟨t, htT, ho⟩ : ∃ t ≤ T, enabledOriginStep (k * L) en t = some s := by
    rcases hserv with ⟨hpos, hs, hT⟩ | ⟨h0, hs⟩
    · exact enabledOriginStep_progress hpos en hs T hT
    · exact ⟨s, hs, by rw [h0]; rfl⟩
  have c := enabled_pow2_coherent_contract k L first impl tys syncTy sync en x T ins hfit hsync hen
    hx t htT
  have hf : pow2FrameVal k L tys en x t = generalFrameSum (2 ^ k) tys x s := by
    simp [pow2FrameVal, ho]
  rw [hf] at c
  exact ⟨t, htT, ho, c.1, c.2.1⟩


/-- Inputs laid out on the physical ports: `dv_in` carries `en` (when drawn), then `sync`, then
`din1..dinN`. -/
def enInputs (N T : ℕ) (en : ℕ → Bool) (sy : ℕ → Option TV) (d : ℕ → ℕ → Option TV) :
    Array EStream :=
  (List.range (N + 2)).toArray.map fun k => (List.range (T + 1)).toArray.map fun t =>
    if k < enHdr N then some ⟨{ w := 1 }, if en t then 1 else 0⟩
    else if k = enHdr N then sy t
    else d (k - enHdr N - 1) t

theorem enInputs_sample (N T : ℕ) (en : ℕ → Bool) (sy : ℕ → Option TV) (d : ℕ → ℕ → Option TV)
    {k t : ℕ} (hk : k < N + 2) (ht : t ≤ T) :
    ((enInputs N T en sy d)[k]?.bind (·[t]?)).getD none =
      if k < enHdr N then some ⟨{ w := 1 }, if en t then 1 else 0⟩
      else if k = enHdr N then sy t
      else d (k - enHdr N - 1) t := by
  simp [enInputs, hk, show t < T + 1 by omega]

theorem enInputs_hyps (N T : ℕ) (en : ℕ → Bool) (sy : ℕ → Option TV) (d : ℕ → ℕ → Option TV) :
    (2 ≤ N → ∀ u ≤ T, enBit (((enInputs N T en sy d)[0]?.bind (·[u]?)).getD none) = some (en u)) ∧
    (∀ t ≤ T, syncInput N (enInputs N T en sy d) t = sy t) ∧
    (∀ i < N, ∀ t ≤ T, ((enInputs N T en sy d)[i + enHdr N + 1]?.bind (·[t]?)).getD none = d i t) := by
  have hh := enHdr_le N
  refine ⟨fun h2 u hu => ?_, fun t ht => ?_, fun i hi t ht => ?_⟩
  · rw [enInputs_sample N T en sy d (by omega) hu]
    simp only [show 0 < enHdr N by rw [enHdr_pos h2]; omega, ↓reduceIte]
    cases en u <;> rfl
  · rw [syncInput, enInputs_sample N T en sy d (by omega) ht]
    simp
  · rw [enInputs_sample N T en sy d (by omega) ht]
    simp only [show ¬ i + enHdr N + 1 < enHdr N by omega, show i + enHdr N + 1 ≠ enHdr N by omega,
      ↓reduceIte, show i + enHdr N + 1 - enHdr N - 1 = i by omega]

theorem fixed_frame_aligned (N L : ℕ) (tys : Fin N → Ty) (en : ℕ → Bool)
    (x : Fin N → ℕ → ℕ) (t : ℕ) :
    enabledMixedSum N L tys en x t =
      enabledDelaySpec (ceilLog2 N * L) 0 en (generalFrameSum N tys x) t := by
  unfold enabledMixedSum enabledDelaySpec generalFrameSum
  simp only [leafClock_aligned]
  cases enabledOriginStep (ceilLog2 N * L) en t <;> simp

/-! ## Constant enable, zero latency, missing enable, productivity -/

theorem enabledMixedSum_all_true (N L : ℕ) (tys : Fin N → Ty) (x : Fin N → ℕ → ℕ) (t : ℕ) :
    enabledMixedSum N L tys (fun _ => true) x t =
      if ceilLog2 N * L ≤ t then generalFrameSum N tys x (t - ceilLog2 N * L) else 0 := by
  unfold enabledMixedSum generalFrameSum
  simp only [leafClock_all_true, clockOriginStep]
  split_ifs <;> simp

theorem enabledWord_all_true (N L : ℕ) (tys : Fin N → Ty) (x : Fin N → ℕ → ℕ) (t : ℕ) :
    enabledWord N L tys (fun _ => true) x t = generalFixedWord N L tys x t := by
  simp only [enabledWord, generalFixedWord, enabledMixedSum_all_true]

/-- **A constantly high enable gives exactly the disabled tree's word, aligned with `sync_out`.** -/
theorem enabled_all_true_matches_disabled (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (tys : Fin N → Ty) (x : Fin N → ℕ → ℕ) (T : ℕ) (ins : Array EStream)
    (hfit : ∀ i, ∀ t ≤ T, FixedFitted ⟨tys i, x i t⟩)
    (hen : 2 ≤ N → 0 < L → ∀ u < T, enBit ((ins[0]?.bind (·[u]?)).getD none) = some true)
    (hx : ∀ i : Fin N, ∀ t ≤ T,
      (ins[i.val + enHdr N + 1]?.bind (·[t]?)).getD none = some ⟨tys i, x i t⟩)
    (t : ℕ) (ht : t ≤ T) :
    (((adderTreeEnabledNetlist N L first impl).run ins T)[1]?.bind (·[t]?)).getD none =
      some (generalFixedWord N L tys x t) := by
  rw [(enabled_dout_exact N L first impl hN tys (fun _ => true) x T ins hfit hen hx t ht).1,
    enabledWord_all_true]

/-- **Zero latency ignores `dv_in` entirely** (any value, even missing). -/
theorem enabled_zero_latency_all_count (N : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (tys : Fin N → Ty) (x : Fin N → ℕ → ℕ) (T : ℕ) (ins : Array EStream)
    (hfit : ∀ i, ∀ t ≤ T, FixedFitted ⟨tys i, x i t⟩)
    (hx : ∀ i : Fin N, ∀ t ≤ T,
      (ins[i.val + enHdr N + 1]?.bind (·[t]?)).getD none = some ⟨tys i, x i t⟩)
    (t : ℕ) (ht : t ≤ T) :
    (((adderTreeEnabledNetlist N 0 first impl).run ins T)[1]?.bind (·[t]?)).getD none =
      some (generalFixedWord N 0 tys x t) := by
  rw [(enabled_dout_exact N 0 first impl hN tys (fun _ => true) x T ins hfit
    (fun _ h => absurd h (lt_irrefl 0)) hx t ht).1, enabledWord_all_true]

theorem pairTree_enAdd_root (L : ℕ) (beh : Bool) (hw : String) (e : EStream) (T : ℕ)
    (zs : List EStream) (h : 1 < zs.length ∨ ∃ fl a b, zs.headD #[] = enAddS L fl hw e a b T) :
    ∃ fl a b, pairTree (fun a b => enAddS L beh hw e a b T) (fun a => enDelayS L e a T) #[]
      zs = enAddS L fl hw e a b T := by
  by_cases h1 : 1 < zs.length
  · rw [pairTree_step _ _ _ zs h1]
    apply pairTree_enAdd_root L beh hw e T
    right
    match zs, h1 with
    | a :: b :: rest, _ => exact ⟨beh, a, b, rfl⟩
  · rw [pairTree_of_not _ _ _ zs h1]
    exact h.resolve_left h1
termination_by zs.length
decreasing_by rw [pairMap_length]; exact adderStageCount_lt _ h1

/-- **A missing `dv_in` sample poisons `dout`** for every `N ≥ 2` and positive latency. -/
theorem enabled_missing_dv_poisons_all_count (N L : ℕ) (first : Bool) (impl : String) (h2 : 2 ≤ N)
    (hL : 0 < L) (ins : Array EStream) (T : ℕ) (hT : 1 ≤ T)
    (hdv : (ins[0]?.bind (·[0]?)).getD none = none) :
    (((adderTreeEnabledNetlist N L first impl).run ins T)[1]?.bind (·[1]?)).getD none = none := by
  rw [(adderTreeEnabledNetlist_run_refine N L first impl (by omega) ins T).2.2 1 hT]
  have hlen : 1 < (dinInputs N ins).length := by simp only [dinInputs, List.length_map, List.length_range]; omega
  simp only [evalEnTreeStreams, hlen, ↓reduceIte]
  obtain ⟨x, y, rest, hxs⟩ : ∃ x y rest, (dinInputs N ins).map (sampleArr T) = x :: y :: rest := by
    have hl : 1 < ((dinInputs N ins).map (sampleArr T)).length := by rw [List.length_map]; exact hlen
    rcases hm : (dinInputs N ins).map (sampleArr T) with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · rw [hm] at hl; simp at hl
    · rw [hm] at hl; simp at hl
    · exact ⟨x, y, rest, rfl⟩
  obtain ⟨fl, a, b, hroot⟩ := pairTree_enAdd_root L (enBeh impl) (enHw impl)
    (sampleArr T (ins[0]?.getD #[])) T
    (evalEnStageStreams L (enFirst first impl) (enHw impl) (sampleArr T (ins[0]?.getD #[])) T
      ((dinInputs N ins).map (sampleArr T)))
    (by
      right
      rw [hxs]
      exact ⟨enFirst first impl, x, y, rfl⟩)
  rw [hroot, enAddS, ← bind_getD_eq]
  apply prim_enSem_missing_en_poisons (Prim.addTree L fl (enHw impl)) _ (u := 0) (t := 1) hL
    Nat.zero_lt_one hT
  · rw [addTree_primEn, sampleArr_get T _ (Nat.zero_le _), ← bind_getD_eq, hdv]
    rfl
  · simp [show (Prim.addTree L fl (enHw impl)).latency = L from rfl, hL]

def unitInputs (N T w : ℕ) (bp : ℤ) : Array EStream :=
  enInputs N T (fun _ => true) (fun _ => some ⟨{ w := 1 }, 0⟩)
    (fun _ _ => some ⟨{ w := w, arith := .unsigned, bp := bp }, 1⟩)

private theorem toBits_of_lt' (n : ℕ) (m : ℕ) (h : m < 2 ^ n) : toBits n (m : ℤ) = m := by
  have h' : (m : ℤ) < 2 ^ n := by exact_mod_cast h
  simp [toBits, Int.emod_eq_of_lt (by positivity) h']

/-- **Productive for every size and format.** Constant enable and unit `UFix_w_bp` inputs deliver
the nonzero word `N` at the first full-pipeline cycle on the actual enabled netlist. -/
theorem enabled_productive_witness (N L w : ℕ) (bp : ℤ) (first : Bool) (impl : String)
    (hN : 0 < N) (hw : 0 < w) :
    (((adderTreeEnabledNetlist N L first impl).run (unitInputs N (ceilLog2 N * L) w bp)
        (ceilLog2 N * L))[1]?.bind (·[ceilLog2 N * L]?)).getD none =
      some ⟨{ w := w + ceilLog2 N, arith := .unsigned, bp := bp }, N⟩ ∧
    (⟨{ w := w + ceilLog2 N, arith := .unsigned, bp := bp }, N⟩ : TV).val = N ∧
    (⟨{ w := w + ceilLog2 N, arith := .unsigned, bp := bp }, N⟩ : TV).val ≠ 0 := by
  set t := ceilLog2 N * L
  let tys : Fin N → Ty := fun _ => { w := w, arith := .unsigned, bp := bp }
  obtain ⟨hE, -, hD⟩ := enInputs_hyps N t (fun _ => true) (fun _ => some ⟨{ w := 1 }, 0⟩)
    (fun _ _ => some ⟨{ w := w, arith := .unsigned, bp := bp }, 1⟩)
  have hd := enabled_all_true_matches_disabled N L first impl hN tys (fun _ _ => 1) t
    (unitInputs N t w bp) (fun _ _ _ => ⟨fun h => (by cases h), Nat.one_lt_two_pow hw.ne'⟩)
    (fun h2 _ u hu => hE h2 u (by omega)) (fun i u hu => hD i i.isLt u hu) t le_rfl
  have hsum : generalFrameSum N tys (fun _ _ => 1) 0 = N := by
    simp [generalFrameSum, tys, maxBp_uniform tys bp hN (fun _ => rfl), TV.val, ofBits]
  have hNlt : N < 2 ^ (w + ceilLog2 N) := by
    have h1 : N ≤ 2 ^ ceilLog2 N := (ceilLog2_le_iff N (ceilLog2 N)).mp le_rfl
    have h2 : 2 ^ ceilLog2 N < 2 ^ (w + ceilLog2 N) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hvval : (⟨{ w := w + ceilLog2 N, arith := .unsigned, bp := bp }, N⟩ : TV).val = N := by
    simp [TV.val, ofBits]
  refine ⟨?_, hvval, by rw [hvval]; exact_mod_cast hN.ne'⟩
  rw [hd, generalFixedWord, treeFixedTy_uniform_unsigned tys w bp hN (fun _ => rfl)]
  simp only [show ceilLog2 N * L ≤ t from le_rfl, ↓reduceIte, show t - ceilLog2 N * L = 0 from Nat.sub_self _,
    hsum, toBits_of_lt' _ _ hNlt]

/-! ## The concrete three-lane example is the actual run -/

theorem arr_ext_of_sample (T : ℕ) {xs ys : EStream} (hx : xs.size = T + 1) (hy : ys.size = T + 1)
    (h : ∀ t ≤ T, xs[t]?.getD none = ys[t]?.getD none) : xs = ys := by
  apply Array.ext (by omega)
  intro i h1 h2
  have := h i (by omega)
  rw [Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2] at this
  simpa using this

theorem ordinaryDelayStream_size (L : ℕ) (a : EStream) (T : ℕ) :
    (ordinaryDelayStream L a T).size = T + 1 := by
  simp [ordinaryDelayStream, runBlockStreams]

theorem ordinaryDelayStream_congr (L T : ℕ) {a a' : EStream}
    (h : ∀ t ≤ T, a[t]?.getD none = a'[t]?.getD none) :
    ordinaryDelayStream L a T = ordinaryDelayStream L a' T := by
  apply arr_ext_of_sample T (ordinaryDelayStream_size _ _ _) (ordinaryDelayStream_size _ _ _)
  intro t ht
  rw [ordinaryDelayStream_sample L a T ht, ordinaryDelayStream_sample L a' T ht]
  simp only [optDelayStep, h t ht, h (t - L) (by omega)]

theorem enAddS_congr (L : ℕ) (beh : Bool) (hw : String) (T : ℕ) {e a b e' a' b' : EStream}
    (ha : ∀ t ≤ T, a[t]?.getD none = a'[t]?.getD none)
    (hb : ∀ t ≤ T, b[t]?.getD none = b'[t]?.getD none)
    (he : ∀ t ≤ T, e[t]?.getD none = e'[t]?.getD none) :
    enAddS L beh hw e a b T = enAddS L beh hw e' a' b' T := by
  set p := Prim.addTree L beh hw
  have hA : ∀ t ≤ T, primAt p #[a, b, e] t = primAt p #[a', b', e'] t := by
    intro t ht
    rw [addTree_primAt, addTree_primAt]
    unfold addTreeAt
    rw [ha t ht, hb t ht]
  have hE : ∀ t ≤ T, primEn p #[a, b, e] t = primEn p #[a', b', e'] t := by
    intro t ht
    rw [addTree_primEn, addTree_primEn, he t ht]
  have hF : ∀ n ≤ T + 1, enFold p #[a, b, e] n = enFold p #[a', b', e'] n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [enFold_succ, enFold_succ, ih (by omega)]
      unfold enStep enNext enPipe primFill
      rw [hA n (by omega), hA 0 (by omega), hE n (by omega)]
  unfold enAddS
  rw [enSem_eq_enFold, enSem_eq_enFold, hF (T + 1) le_rfl]

/-- **The concrete `enabledThree` composition is output 1 of the actual all-count `Netlist.run`**
for `N = 3` (first-stage HDL off, `Fabric`), on every input history. -/
theorem enabledThree_eq_netlist_run (L : ℕ) (en sync a b c : EStream) (T : ℕ) :
    ((adderTreeEnabledNetlist 3 L false "Fabric").run #[en, sync, a, b, c] T)[1]? =
      some (enabledThree L a b c en T) := by
  rw [adderTreeEnabledNetlist_run_eq 3 L false "Fabric" (by norm_num)]
  have hd : dinInputs 3 #[en, sync, a, b, c] = [a, b, c] := by
    simp [dinInputs, enHdr, List.range_succ]
  have hf : enFirst false "Fabric" = false := by decide
  have hb : enBeh "Fabric" = false := by decide
  have hw : enHw "Fabric" = "Fabric" := by decide
  simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_cons_zero, hd, hf, hb, hw,
    Option.some.injEq]
  have hS (x : EStream) : ∀ t ≤ T, (sampleArr T x)[t]?.getD none = x[t]?.getD none :=
    fun t ht => sampleArr_get T x ht
  have hR (x : EStream) : ∀ t ≤ T, x[t]?.getD none = x[t]?.getD none := fun _ _ => rfl
  unfold evalEnTreeStreams
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, evalEnStageStreams,
    pairMap, Option.getD_some, show 1 < 0 + 1 + 1 + 1 from by norm_num, ↓reduceIte]
  rw [pairTree_step _ _ _ _ (by simp)]
  simp only [pairMap, pairTree_single]
  change _ = enAddS L false "Fabric" en (enAddS L false "Fabric" en a b T)
    (enDelayS L (sampleArr T en) (sampleArr T c) T) T
  rw [
    enAddS_congr L false "Fabric" T (hS a) (hS b) (hS en)]
  exact enAddS_congr L false "Fabric" T (hR _) (hR _) (hS en)

/-! ## Physical ports -/

/-- **Exact physical port numbering** of the generated enabled netlist. -/
theorem adderTreeEnabledNetlist_ports (N L : ℕ) (first : Bool) (impl : String) :
      (adderTreeEnabledNetlist N L first impl).prim .dvIn = some (.inport 1) ∧
      (adderTreeEnabledNetlist N L first impl).prim .sync = some (.inport 2) ∧
      (∀ i < N, (adderTreeEnabledNetlist N L first impl).prim (.din (i + 1)) =
        some (.inport (i + 3))) ∧
      (adderTreeEnabledNetlist N L first impl).prim .syncOut = some (.outport 1) ∧
      (adderTreeEnabledNetlist N L first impl).prim .dout = some (.outport 2) := by
  have hle := le_adderOps N
  have hs (k : ℕ) (hk : k < enHdr N + 3 + adderOps N + 1) : k < enSize N := hk
  have hh : enHdr N = 1 := rfl
  refine ⟨?_, ?_, fun i hi => ?_, ?_, ?_⟩
  · rw [← enId_dv N (k := 0) (by omega), enNetlist_prim N L first impl (hs 0 (by omega)),
      enPrim_dv N L first impl (by omega)]
  · rw [← enId_sync N, enNetlist_prim N L first impl (hs _ (by omega)), enPrim_sync, hh]
  · rw [← enId_din N hi, enNetlist_prim N L first impl (hs _ (by omega)), enPrim_din N L first impl hi,
      hh]
  · rw [← enId_syncOut N, enNetlist_prim N L first impl (hs _ (by omega)), enPrim_syncOut]
  · rw [← enId_dout N, enNetlist_prim N L first impl (hs _ (by omega)), enPrim_dout]

/-- The block a resolved Simulink port names. -/
def portBlock : PortId → AddEnV
  | .sync => .sync
  | .dvIn => .dvIn
  | .din i => .din (i + 1)
  | .syncOut => .syncOut
  | .dout => .dout

/-- The inport numbers agree position by position with Simulink's resolved port table for
`dvalid_en = 1` (`resolved_inports_fresh_enabled_multi` / `_one`), and the outports with
`resolved_outports_always`. -/
theorem adderTreeEnabledNetlist_ports_resolved (N L : ℕ) (first : Bool) (impl : String)
    (_hN : 0 < N) (p : SourceConfig) (hd : p.dvalidEn = true) :
    (∀ k (hk : k < (simulinkResolveInports [] p N).length),
      (adderTreeEnabledNetlist N L first impl).prim (portBlock (simulinkResolveInports [] p N)[k]) =
        some (.inport (k + 1))) ∧
    (∀ k (hk : k < (simulinkResolveOutports []).length),
      (adderTreeEnabledNetlist N L first impl).prim (portBlock (simulinkResolveOutports [])[k]) =
        some (.outport (k + 1))) := by
  obtain ⟨h1, h2', h3, hso, hdo⟩ := adderTreeEnabledNetlist_ports N L first impl
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have hr := enabled_inputs_all [] p hd N
    simp only [hr] at hk ⊢
    match k, hk with
    | 0, _ => exact h1
    | 1, _ => exact h2'
    | j + 2, hj =>
      simp only [List.length_cons, dinPorts, List.length_map, List.length_range] at hj
      simp only [List.getElem_cons_succ, dinPorts, List.getElem_map, List.getElem_range, portBlock]
      rw [h3 j (by omega)]
  · have hr := resolved_outports_always.1
    simp only [hr] at hk ⊢
    match k, hk with
    | 0, _ => exact hso
    | 1, _ => exact hdo
end Casper.Blocks.AdderTreeFamily
