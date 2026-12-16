import CasperLean.Migration.M2025a.PhasePipeline
namespace Casper.Migration.M2025a.MiscCapture
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
def bank : Array PhasePipe := #[
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 0)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 1)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 2)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 3)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 4)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 5)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 6)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 7)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 8)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 9)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 10)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 11)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 12)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 13)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 14)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 15)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 16)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 17)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 18)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 19)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 20)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 21)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 22)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 23)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 24)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 25)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 26)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 27)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 28)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 29)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 30)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 31)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 32)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 33)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 34)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 35)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 36)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 37)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 38)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 39)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 40)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 41)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 42)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 43)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 44)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 45)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 46)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 47)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 48)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 49)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 50)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 51)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 52)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 53)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 54)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 55)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 56)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 57)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 58)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 59)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 60)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 61)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 62)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 63)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 64)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 65)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 66)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 67)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 68)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 69)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 70)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 71)))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 72))))))))]
theorem checked (bit : Fin 73) : (bank.getD bit.val (.comb (.input 999))).decode = some (6,.input bit.val) := by
  fin_cases bit <;> decide +kernel
def run (misc : Nat → Nat) (rise : Nat → Nat → Bool) (t : Nat) : Fin 73 → Nat :=
  fun bit => ((bank.getD bit.val (.comb (.input 999))).run misc rise t).getD 0
theorem identity (misc : Nat → Nat) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) (bit : Fin 73) :
    run misc rise t bit = if 6≤t then bitAt (misc (t-6)) bit.val else 0 := by
  have h := PhasePipe.decode_sound (bank.getD bit.val (.comb (.input 999))) 6 (.input bit.val)
    (checked bit) misc rise clock0 t
  simpa [run,phaseDelay_eq,PhaseBit.eval] using congrArg (fun v : Option Nat => v.getD 0) h
theorem startup (misc : Nat → Nat) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) (ht : t<6) : run misc rise t = fun _ => 0 := by
  funext bit; simp [identity misc rise clock0 t bit,show ¬6≤t by omega]
theorem after (misc : Nat → Nat) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) (ht : 6≤t) :
    run misc rise t = fun bit => bitAt (misc (t-6)) bit.val := by
  funext bit; simp [identity misc rise clock0 t bit,ht]
#print axioms checked
#print axioms identity
#print axioms startup
#print axioms after
end Casper.Migration.M2025a.MiscCapture
