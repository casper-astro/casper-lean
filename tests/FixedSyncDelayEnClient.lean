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
    output (fixed .floating 1) x (t+1) =
      .bit ((x t).sync || (!(x t).en && (output (fixed .floating 1) x t).bitVal)) :=
  fixed_one .floating x t

example (d : Nat) (hd : 0 < d) (x : Stream) (t : Nat)
    (hs : (x t).sync = false) (he : (x t).en = false) :
    output (fixed .integer d) x (t+1) = output (fixed .integer d) x t :=
  (fixed_stall .integer d hd x t hs he).2

example (d : Nat) (hd : 0 < d) (x : Stream) (t : Nat) :
    output (fixed .integer d) x t = .bit true ↔
    ∃ u, Last (rawTrigger x) u t ∧ d = ticks x t - ticks x (u+1) + 1 :=
  fixed_timing .integer d hd x t

example (d : Nat) (hd : 1 ≤ d) (x : Stream) (u T : Nat)
    (hsync : (x u).sync = true)
    (hquiet : ∀ j, u < j → j ≤ T → (x j).sync = false)
    (hservice : ticks x (u + 1) + d ≤ ticks x (T + 1)) :
    ∃ t, u < t ∧ t ≤ T ∧ (x t).en = true ∧ output (fixed .integer d) x t = .bit true := by
  obtain ⟨t, h1, h2, h3, h4, _, _⟩ := stalled_sync_never_dropped .integer d hd x u T hsync hquiet hservice
  exact ⟨t, h1, h2, h3, h4⟩

example : output (fixed .integer 2) stallAtDueTrace 3 = .bit true ∧
    output (fixed .integer 2) stallAtDueTrace 4 = .bit false :=
  ⟨(stall_at_due_witness .integer).2.2.2.2.1, (stall_at_due_witness .integer).2.2.2.2.2.2⟩

example : width (fixed .floating (2^53)) = 54 := power_boundary .floating false 53 (by decide)

example (x : Stream) (t : Nat) : savedRun (2^53) 53 x t = 0 :=
  (saved_underwidth 53 (by decide) x t).2.1

example (d host : Nat) (x : Stream) (t : Nat) (fits : d < 2^savedWidth host) :
    output (fixed .integer d) x t = savedOutput d host x t :=
  (saved_agreement .integer d host x t fits).2

end FixedSyncDelayEnClient
