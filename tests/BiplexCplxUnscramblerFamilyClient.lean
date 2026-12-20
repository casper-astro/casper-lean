import CasperLean.Candidates

namespace Casper.BiplexCplxUnscrambler.Client

example : libraryDefaults.fftSize = 0 ∧ libraryDefaults.bramLatency = 3 ∧
    initializerDefaults.fftSize = 2 ∧ initializerDefaults.bramLatency = 2 :=
  defaults_distinguished

example : initializerDefaults = ⟨2, 2, 8, "off"⟩ ∧ libraryDefaults = ⟨0, 3, 8, "off"⟩ :=
  defaults_exact

example (env : List String → Mask.Context) (skip : List (List String)) :
    childrenOK env skip [] = true :=
  children_done env skip

open Mask

example (k : Kind) (z : Bool) (d e : List Nat) (xs : List Number) (ys : List Value) :
    sameValues (.array k z d xs) (.cell e ys) = false ∧
    sameValues (.cell e ys) (.array k z d xs) = false :=
  mixed_comparison true true k z d e xs ys

example (v : Value) :
    getVar "x" [("unrelated", num 0), ("defaults", packed [("x", v)])] = v := by
  change lookup "x" [text "unrelated", num 0, text "defaults", .cell [1,2] [text "x", v]] = v
  rw [lookup_skip "x" _ _ _ rfl rfl, serialized_defaults "x" _ _ _ rfl]
  exact first_match _ _ _ rfl

section
open Casper.Blocks Casper.HW Graph

-- Use the proved orders for the default straight and crossed maps when
-- evaluating the fresh callback sequence in the kernel.
private theorem straight_order : computeOrder [0,1,2,3] = some 1 :=
  bcuMap_computeOrder (normalized initializerDefaults true) false (by decide)

private theorem crossed_order : computeOrder [2,3,0,1] = some 2 :=
  bcuMap_computeOrder (normalized initializerDefaults true) true (by decide)

-- Reduce successful validation guards before unfolding the option monad.
private theorem guard_true [Decidable True] : (guard True : Option Unit) = some () := by
  simp [guard]

attribute [local cbv_eval] straight_order crossed_order guard_true

/- The default active drawing succeeds from empty caches, including every
generated child callback. No cache hit or callback premise is needed. -/
example (ins : Array BcuStream) (T : Nat) :
    let ctx : Context := {hash := fun _ => 0}
    let p := normalized initializerDefaults true
    initializeDrawing ctx [] (fun _ => ctx) true false ins T =
      (⟨.active, saveState ctx.hash false ctx.old none (parentKey []), some initializerDefaults⟩,
       generated p false, some (Storage.run p false ins T)) := by
  intro ctx p
  apply completed_drawing
  · rfl
  · cbv
  · decide
  · decide
  · decide
end

example (r : RawParameters) (d : Bool) (hf : 0 < r.fftSize) (hb : 0 ≤ r.bramLatency) (hc : childFits r) :
    resolve r d = .active (normalized r d) := positive_resolves r d hf hb hc

example (s : Nat) : Function.Bijective (@routeEvent s) := routeEvent_bijective s

example (p : Casper.Blocks.BiplexCplxUnscramblerP) (bram : Bool) :
    Storage.validDelay p bram false = Storage.validDelay p bram true :=
  Storage.latency_alignment p bram

example (d : Bool) :
    Storage.latency (normalized ⟨1, 2, -1075, "on"⟩ d) true = 2 :=
  (size_one_storage_modes ⟨1, 2, -1075, "on"⟩ d rfl).2

example (r : RawParameters) (d bram : Bool)
    (ins : Array Casper.Blocks.BcuStream) (T : Nat) (ty : Casper.HW.Ty)
    (rst en : Nat → Bool) (x y : Nat → Nat)
    (hf : 0 < r.fftSize) (hb : 0 ≤ r.bramLatency) (hc : childFits r)
    (H : InputPrefix (normalized r d) ins T ty rst en x y) :
    ∃ outs : Array Casper.Blocks.BcuStream,
      executeWithStorage r d bram ins T = some outs ∧
      outs.size = (if (normalized r d).async then 4 else 3) := by
  obtain ⟨outs, hexecute, hsize, _⟩ :=
    full_contract_with_storage r d bram ins T ty rst en x y hf hb hc H 0 (Nat.zero_le T)
  exact ⟨outs, hexecute, hsize⟩

open Casper.Blocks Casper.HW Casper.FFT Storage

example (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (bram : Bool) (ins : Array BcuStream) (T marker frame : Nat)
    (ty : Ty) (rst en : Nat → Bool) (x y : Nat → Nat)
    (H : InputPrefix p ins T ty rst en x y)
    (hr : ∀ u, marker≤u → u≤T → rst u=syncImpulse marker u) (S : Service p en marker T)
    (j : Fin (2^p.FFTSize)) (q : Bool)
    (ht : outputFrameStart p bram marker+frame*2^p.FFTSize+j.val≤T) :
    ((run p bram ins T)[if q then 1 else 0]?.bind
      (·[outputFrameStart p bram marker+frame*2^p.FFTSize+j.val]?)).getD none=
      some ⟨ty,biplexUnscramblePure (p.FFTSize-1) (bcuInputFrame p marker frame x y) j.val q⟩ :=
  serviced_frame_contract p hn bram ins T marker frame ty rst en x y H hr S j q ht

example (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize) (ha : p.async = true)
    (bram : Bool) (rst en : Nat → Bool) (t : Nat) :
    outputSync p hn bram rst en t = true → outputValid p bram en t = true :=
  outputSync_implies_valid p hn ha bram rst en t

-- Two idle clocks coincide with the held reorder marker. The output barrel
-- sees exactly one valid marker when service resumes.
example :
    let p : BiplexCplxUnscramblerP := { async := true }
    let en := fun t : Nat => !(t == 4 || t == 5)
    let rst := fun t : Nat => t == 0
    ([10, 11, 12, 13] : List Nat).map (fun t =>
      (childSync p (by decide) false false rst en (t-1),
       outputValid p false en t, outputSync p (by decide) false rst en t)) =
      [(true, false, false), (true, false, false), (true, true, true), (false, true, false)] := by
  decide +kernel

end Casper.BiplexCplxUnscrambler.Client
