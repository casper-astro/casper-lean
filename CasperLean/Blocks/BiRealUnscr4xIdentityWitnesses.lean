import CasperLean.Blocks.BiRealUnscr4xIdentity
import CasperLean.Blocks.BiRealUnscr4xWitnesses

/-! Productive original-input ancestry in the fixed, single, and custom floating
classes, with and without enable ports. Every input payload is zero, so event
identity must come from the ghost history rather than from unequal values.
The source pulse is at clock zero, and service continues at every input clock.
-/
namespace Casper.BiRealUnscr4x.Identity

def singleConfig : Config :=
  configurationOf { numericFallback with floatingPoint := 1 } single_sync_live
def singleAsyncConfig : Config :=
  configurationOf { numericFallback with floatingPoint := 1, async := "on" } single_async_live
def customConfig : Config :=
  configurationOf { numericFallback with floatingPoint := 1, floatType := 2, expWidth := 5, fracWidth := 11 } custom_sync_live
def customAsyncConfig : Config :=
  configurationOf { numericFallback with floatingPoint := 1, floatType := 2, expWidth := 5, fracWidth := 11, async := "on" } custom_async_live

def allStreamsIdentified (c : Config) (t : Nat) : Bool :=
  (publicIdentity c (constantInput 0) 0 t).isSome &&
  (publicIdentity c (constantInput 0) 1 t).isSome &&
  (publicIdentity c (constantInput 0) 2 t).isSome &&
  (publicIdentity c (constantInput 0) 3 t).isSome

theorem fixed_sync_original_inputs : allStreamsIdentified fixedConfig 32 = true := by decide
theorem fixed_async_original_inputs : allStreamsIdentified asyncConfig 32 = true := by decide
theorem single_sync_original_inputs : allStreamsIdentified singleConfig 32 = true := by decide
theorem single_async_original_inputs : allStreamsIdentified singleAsyncConfig 32 = true := by decide
theorem custom_sync_original_inputs : allStreamsIdentified customConfig 32 = true := by decide
theorem custom_async_original_inputs : allStreamsIdentified customAsyncConfig 32 = true := by decide

theorem allStreamsIdentified_exists (c : Config) (t : Nat)
    (h : allStreamsIdentified c t = true) (k : Stream) :
    ∃ p, publicIdentity c (constantInput 0) k t = some p := by
  have hsome : (publicIdentity c (constantInput 0) k t).isSome = true := by
    rcases k with ⟨k, hbound⟩
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with hk | hk | hk | hk <;> subst k <;>
      simp_all [allStreamsIdentified, Bool.and_eq_true]
  cases ho : publicIdentity c (constantInput 0) k t with
  | none => simp [ho] at hsome
  | some p => exact ⟨p, by simp [ho]⟩

/-- Nonvacuity supplies an actual pair, and the generic theorem then proves its
admission and numerical value. It supplies no desired output as a premise. -/
theorem productive_original_input_witness (c : Config) (t : Nat)
    (h : allStreamsIdentified c t = true) (k : Stream) :
    ∃ p, publicIdentity c (constantInput 0) k t = some p ∧
      Admitted c (constantInput 0) p.component.pair ∧ p.mirror.stream = k ∧
      ((run c (constantInput 0) t).data k).value = publicValue c (constantInput 0) p := by
  obtain ⟨p, hp⟩ := allStreamsIdentified_exists c t h k
  exact ⟨p, hp, publicIdentity_correct c (constantInput 0) k t p hp⟩

end Casper.BiRealUnscr4x.Identity
