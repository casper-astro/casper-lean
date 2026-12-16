import CasperLean.Candidates

/- External client elaborates applications of principal proofs with explicit
expected result types. No new theorem declarations are introduced by this file. -/
open Casper.HW Casper.Blocks

section
variable (D : Nat) (async : Bool) (ins : Array (Array (Option TV))) (T : Nat)
#check (delaySlrFull_run D async ins T :
  (delaySlrFull D async).run ins T =
    if D = 0 then #[]
    else #[(List.range (T + 1)).toArray.map (delaySlrSpec D async ins)])

variable (p : DelaySlrP) (fuel : Nat)
#check (delaySlrChecked_sem p fuel ins T :
  Netlist.sem fuel (delaySlrChecked p) ins T =
    if p.delayLen < 0 then #[]
    else if p.delayLen = 0 then #[]
    else #[(List.range (T + 1)).toArray.map (delaySlrSpec p.delayLen.toNat p.async ins)])

#check (delaySlrFull_zero true ins T : (delaySlrFull 0 true).run ins T = #[])
#check (delaySlrChecked_negative {delayLen := -1, async := true} (by decide) :
  delaySlrChecked {delayLen := -1, async := true} =
    .error "delay_slr: negative resolved latency")

variable (U t : Nat) (hT : t ≤ T) (hU : t ≤ U)
#check (delaySlrFull_prefix_consistent D async ins T U t hT hU :
  delayEnInput ((delaySlrFull D async).run ins T) 0 t =
    delayEnInput ((delaySlrFull D async).run ins U) 0 t)

variable (hD : 0 < D)
#check (delaySlrFull_state_output D hD ins T t hT :
  delayEnInput ((delaySlrFull D true).run ins T) 0 t =
    (delaySlrState D ins T t).getD (D-1) none)

variable (n : Nat)
#check (delaySlrOrigin_async_iff D hD ins t n :
  delaySlrOrigin D true ins t = some n ↔
    n < t ∧ delayEnEnabled ins n = true ∧
      enabledCount (delayEnEnabled ins) t =
        enabledCount (delayEnEnabled ins) (n+1)+(D-1))

variable (hnT : n+1 ≤ T) (hen : delayEnEnabled ins n = true)
  (hservice : enabledCount (delayEnEnabled ins) (n+1)+(D-1) ≤
    enabledCount (delayEnEnabled ins) T)
#check (delaySlrFull_event_progress D hD ins T n hnT hen hservice :
  ∃ u, n < u ∧ u ≤ T ∧ delaySlrOrigin D true ins u = some n ∧
    delayEnInput ((delaySlrFull D true).run ins T) 0 u = delayEnInput ins 0 n)

variable (data control : Nat → Option TV)
#check (delaySlrFull_stream_prefix D async data control T U t hT hU :
  delayEnInput ((delaySlrFull D async).run (delaySlrStreamInputs data control T) T) 0 t =
    delayEnInput ((delaySlrFull D async).run (delaySlrStreamInputs data control U) U) 0 t)

variable (htDelivery : n+D ≤ T) (now : TV)
  (hnow : delayEnInput ins 0 (n+D) = some now)
#check ((delaySlrFull_sync_decoded_delivery D hD ins T n htDelivery now hnow).2.2 :
  (delayEnInput ((delaySlrFull D false).run ins T) 0 (n+D)).map delaySlrDecode =
    (delayEnInput ins 0 n).map delaySlrDecode)
end

section
open Casper.Blocks.DelaySlr
variable (w : Workspace) (hash : Hash) (old : Cache) (xs ys args : Args)
variable (hx : sameState w hash old xs = .ok true) (hy : sameState w hash old ys = .ok true)
#check (collision_free w hash old xs ys hx hy : xs = ys)
#check ((saved_hit_iff hash xs ys args).1 :
  hit hash (record false hash (row xs) args) ys = true ↔ xs = ys)
variable (q : ℚ) (valid : validate w xs = none) (even : args.length % 2 = 0)
#check (signed64_snapshot q :
  isequaln (scalar .uint64 q) (scalar .int64 q) = true ∧
  sameValues (row [scalar .uint64 q]) (row [scalar .int64 q]) = false)
#check (infinity_sign :
  let neg := Value.array .double [1,1] [(.negInf,.finite 0)]
  let pos := Value.array .double [1,1] [(.posInf,.finite 0)]
  isequal neg pos = false ∧ isequaln neg pos = false ∧
    sameValues (row [neg]) (row [pos]) = false)
#check (isequaln_self (row args) : isequaln (row args) (row args) = true)
#check (nested_nan :
  isequal (row [row [nan]]) (row [row [nan]]) = false ∧
  isequaln (row [row [nan]]) (row [row [nan]]) = true)
#check (record_no_extras false hash (row xs) args :
  ({} : Cache).extras = false ∧ (record false hash (row xs) args).extras = false)
#check (record_self false hash (row xs) args :
  let fresh := record false hash (row xs) args
  equalRecord fresh fresh = true ∧ classesMatch fresh fresh = true)
#check (repeat_separate_save w hash xs args valid even :
  saveState w false hash (record false hash (row xs) args) (row xs :: args) = .unchanged)
#check (repeat_separate_save w hash xs [chars "DelayLen",row [row [nan]]] valid rfl :
  saveState w false hash (record false hash (row xs) [chars "DelayLen",row [row [nan]]])
    [row xs,chars "DelayLen",row [row [nan]]] = .unchanged)
#check (attribution.2.1 :
  exiting = Event.log "exiting delay_slr_init" ["trace","delay_slr_init_debug"])
#check (routing 1 true).2.2
#check (inventory 1 false).2
variable (c : Context) (D : Nat) (b : Bool) (hm : c.maskType = "delay_slr")
  (hv : validate c.w (keyArgs args) = none) (hc : hit c.hash c.old (keyArgs args) = false)
  (hr : resolved args = .ok (D,b)) (ha : (runRequests c 0 (requests D b)).2 = true)
  (hi : c.interrupted = false) (he : (keyArgs args).length % 2 = 0)
#check (congrArg Result.outcome (redraw_success c args D b hm hv hc hr ha hi he) :
  (initBlock c args).outcome = Outcome.drawn (delaySlrFull D b))
end
