import CasperLean.Candidates

namespace FixedSyncDelayClient
open Casper.Fixed.SyncDelay

example (c : Config) (w : Nat) :
    bitWidth c ≤ w ↔ 2 ≤ w ∧ c.delayLen < 2^w := width_le_iff c w

example (c : Config) (x : Stream) (h : Legal c x) (t : Nat) :
    output c x t = .bit (contract c x t) := (complete_contract c x h t).2.2.2.2

example (d u t : Nat) :
    output ⟨.integer,d,false,false⟩ (impulse u d) t = .bit (decide (t = u+d)) :=
  fixed_impulse .integer d u t

example (x : Stream) (t : Nat) :
    output ⟨.floating,1,true,false⟩ x (t+1) =
      .bit ((x t).sync || (!(x t).en && (output ⟨.floating,1,true,false⟩ x t).bitVal)) :=
  fixed_one .floating true x t

example : bitWidth ⟨.floating,2^53,false,false⟩ = 54 :=
  power_boundary .floating false false 53 (by decide)

example (g : Graph) :
    initializeDrawing (some g) (.scalar .integer (-1)) false false = .rejected (some g) := rfl

example (x : Stream) (t : Nat) : (savedRun (2^53) 53 x t).count = 0 :=
  (saved_underwidth 53 (by decide) x t).2.1

end FixedSyncDelayClient
