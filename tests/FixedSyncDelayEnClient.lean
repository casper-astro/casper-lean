import CasperLean.Candidates

namespace FixedSyncDelayEnClient
open Casper.Fixed.SyncDelayEn
open Casper.Fixed.SyncDelay (Stream)

example (c : Config) (x : Stream) (hx : Legal c x) (t : Nat) :
    clock (generate c) c (run c x t) (x t) = (run c x (t+1), .bit (contract c x t)) :=
  (complete_contract c x hx t).2.2.2.2

example (x : Stream) (t : Nat) :
    output (fixed .integer 0) x t = .bit (x t).sync := (fixed_zero .integer x t).1

example (x : Stream) (t : Nat) :
    output (fixed .floating 1) x (t+1) = .bit ((x t).sync && (x t).en) :=
  fixed_one .floating x t

example (d : Nat) (hd : 0 < d) (x : Stream) (t : Nat) (he : (x t).en = false) :
    output (fixed .integer d) x (t+1) = .bit false := (fixed_stall .integer d hd x t he).2

example (d : Nat) (hd : 0 < d) (x : Stream) (t : Nat) :
    output (fixed .integer d) x t = .bit true ↔
    moved x t = true ∧ ∃ u, Last (valid x) u t ∧ ticks x t = ticks x u + d :=
  fixed_timing .integer d hd x t

example : width (fixed .floating (2^53)) = 54 := power_boundary .floating false 53 (by decide)

example (x : Stream) (t : Nat) : savedRun (2^53) 53 x t = 0 :=
  (saved_underwidth 53 (by decide) x t).2.1

example : savedOutput 1 1 (isolated true) 2 = .bit true ∧
    output (fixed .integer 1) (isolated true) 2 = .bit false :=
  ⟨(saved_divergence .integer true).2.1, (saved_divergence .integer true).2.2.2⟩

end FixedSyncDelayEnClient
