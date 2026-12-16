import CasperLean.Migration.M2025a.Stage3Packing
namespace Casper.Migration.M2025a.PublicSideband
open Casper.Migration.M2025a.Stage3Packing
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
def bank : Array PhasePipe := #[
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 0)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 1)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 2)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 3)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 4)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 5)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 6)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 7)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 8)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 9)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 10)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 11)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 12)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 13)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 14)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 15)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 16)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 17)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 18)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 19)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 20)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 21)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 22)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 23)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 24)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 25)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 26)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 27)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 28)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 29)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 30)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 31)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 32)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 33)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 34)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 35)))))))))))),
  (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.reg 1 0 0 true (.comb (.input 36))))))))))))]
theorem checked (bit : Fin 37) : (bank.getD bit.val (.comb (.input 999))).decode = some (10,.input bit.val) := by
  fin_cases bit <;> decide +kernel
def payload (a : Fin (2^36)) (sync : Bool) : Fin (2^37) :=
  ⟨Casper.concat [(sync.toNat,1),(a.val,36)],by
    have hf : Casper.Fits [(sync.toNat,1),(a.val,36)] := by
      intro pair hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl
      · cases sync <;> decide +kernel
      · exact a.isLt
    simpa using Casper.concat_lt _ hf⟩
theorem payload_eq (a : Fin (2^36)) (sync : Bool) :
    (payload a sync).val = (pack73 a ⟨0,by decide⟩ sync).val := by
  simp [payload,pack73,pieces,Casper.concat]
def run (a : Nat → Fin (2^36)) (sync : Nat → Bool) (rise : Nat → Nat → Bool) (t : Nat) : Fin 37 → Nat :=
  fun bit => ((bank.getD bit.val (.comb (.input 999))).run (fun s => (payload (a s) (sync s)).val) rise t).getD 0
theorem identity (a : Nat → Fin (2^36)) (sync : Nat → Bool) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) (bit : Fin 37) :
    run a sync rise t bit = if 10≤t then bitAt (payload (a (t-10)) (sync (t-10))).val bit.val else 0 := by
  have h := PhasePipe.decode_sound (bank.getD bit.val (.comb (.input 999))) 10 (.input bit.val)
    (checked bit) (fun s => (payload (a s) (sync s)).val) rise clock0 t
  simpa [run,phaseDelay_eq,PhaseBit.eval] using congrArg (fun v : Option Nat => v.getD 0) h
theorem ao_after (a : Nat → Fin (2^36)) (sync : Nat → Bool) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 10≤t) (bit : Fin 36) :
    run a sync rise t ⟨bit.val,by omega⟩ = bitAt (a (t-10)).val bit.val := by
  rw [identity a sync rise clock0 t,ite_eq_left ht,payload_eq]
  exact bit_a _ _ _ bit
theorem sync_after (a : Nat → Fin (2^36)) (sync : Nat → Bool) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 10≤t) :
    run a sync rise t ⟨36,by decide⟩ = (sync (t-10)).toNat := by
  rw [identity a sync rise clock0 t,ite_eq_left ht,payload_eq]
  exact bit_sync _ _ _
theorem startup (a : Nat → Fin (2^36)) (sync : Nat → Bool) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : t<10) : run a sync rise t = fun _ => 0 := by
  funext bit; simp [identity a sync rise clock0 t bit,show ¬10≤t by omega]
#print axioms identity
#print axioms ao_after
#print axioms sync_after
#print axioms startup
end Casper.Migration.M2025a.PublicSideband
