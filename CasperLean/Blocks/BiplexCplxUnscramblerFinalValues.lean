/- Final actual counter/barrel/output composition, conditional only on typed
prefixes of the real reorder children. No ideal permutation is assumed. -/
import CasperLean.Blocks.BiplexCplxUnscramblerBarrelValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Typed values of the actual reorder calls. Their data permutation and sync
timing must be established separately before using this final composition. -/
structure BcuReorderPrefix (p : BiplexCplxUnscramblerP) (ins : Array BcuStream)
    (T : ℕ) (tyR tyE ty : Ty) (rst en0 en1 : ℕ → Bool) (x y : ℕ → ℕ) : Prop where
  sync : ∀ s ≤ T, (bcurAt (bcurReorder p ins T false) T 0)[s]?.getD none=
    some ⟨tyR,if rst s then 1 else 0⟩
  enable0 : p.async=true → ∀ s ≤ T, (bcurAt (bcurReorder p ins T false) T 1)[s]?.getD none=
    some ⟨tyE,if en0 s then 1 else 0⟩
  enable1 : p.async=true → ∀ s ≤ T, (bcurAt (bcurReorder p ins T true) T 1)[s]?.getD none=
    some ⟨tyE,if en1 s then 1 else 0⟩
  left : ∀ s ≤ T, (bcurAt (bcurReorder p ins T false) T 2)[s]?.getD none=some ⟨ty,x s⟩
  right : ∀ s ≤ T, (bcurAt (bcurReorder p ins T true) T 2)[s]?.getD none=some ⟨ty,y s⟩

/-- The second real counter reads the first reorder's sync and valid. -/
theorem bcurCounter1_value (p : BiplexCplxUnscramblerP) (ins : Array BcuStream)
    (T : ℕ) (tyR tyE ty : Ty) (rst en0 en1 : ℕ → Bool) (x y : ℕ → ℕ)
    (H : BcuReorderPrefix p ins T tyR tyE ty rst en0 en1 x y)
    (t : ℕ) (ht : t ≤ T) :
    (bcurAt (bcurCounter1 p ins T) T 0)[t]?.getD none=
      some ⟨{w:=p.FFTSize},bcuPhase p rst en0 t⟩ := by
  rw [bcurAt_sample]
  exact bcuCounter_run_value p ins T _ _ tyR tyE rst en0 H.sync H.enable0 t ht

/-- The final selector uses the second counter's exact pre-update phase. -/
theorem bcurSelector1_value (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize)
    (ins : Array BcuStream) (T : ℕ) (tyR tyE ty : Ty)
    (rst en0 en1 : ℕ → Bool) (x y : ℕ → ℕ)
    (H : BcuReorderPrefix p ins T tyR tyE ty rst en0 en1 x y)
    (t : ℕ) (ht : t ≤ T) :
    (bcurAt (bcurConv ins T (bcurRel ins T (bcurConstant p ins T) (bcurCounter1 p ins T)))
      T 0)[t]?.getD none=some ⟨{w:=1},bcuSelect p rst en0 t⟩ := by
  have h := bcurConv_value ins T _ (fun s => decide (2^(p.FFTSize-1) ≤ bcuPhase p rst en0 s))
    (fun s hs => bcurRel_value ins T _ _ _ _ _
      (fun u hu => bcurConstant_value p hn ins T u hu)
      (fun u hu => bcurCounter1_value p ins T tyR tyE ty rst en0 en1 x y H u hu) s hs) t ht
  simpa [bcuSelect] using h

/-- The final actual barrel selects the real reordered data, with one register. -/
theorem bcurBarrel1_data (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize)
    (ins : Array BcuStream) (T : ℕ) (tyR tyE ty : Ty)
    (rst en0 en1 : ℕ → Bool) (x y : ℕ → ℕ)
    (H : BcuReorderPrefix p ins T tyR tyE ty rst en0 en1 x y)
    (q : Bool) (t : ℕ) (ht : t ≤ T) :
    (bcurAt (bcurBarrel1 p ins T) T (if q then 2 else 1))[t]?.getD none=
      some ⟨ty,bcuBarrelBits p rst en0 x y q t⟩ := by
  have h := bcuBarrel_run_data p ins T _ (bcurAt (bcurReorder p ins T false) T 0)
    _ _ (bcurAt (bcurReorder p ins T true) T 1) ty
    (fun s => ⟨{w:=1},bcuSelect p rst en0 s⟩) x y (by simp)
    (fun s hs => bcurSelector1_value p hn ins T tyR tyE ty rst en0 en1 x y H s hs)
    H.left H.right q t ht
  simpa only [bcurBarrel1,biplexBarrelDataBits,bcuBarrelBits,bcuSelect_selection] using h

/-- Physical data outputs after the last barrel, once actual reorder prefixes
are supplied. This retains each child's concrete timing rather than equating them. -/
theorem biplexCplxUnscrambler_sem_data_value (p : BiplexCplxUnscramblerP)
    (hn : 0 < p.FFTSize) (fuel : ℕ) (ins : Array BcuStream) (T : ℕ)
    (tyR tyE ty : Ty) (rst en0 en1 : ℕ → Bool) (x y : ℕ → ℕ)
    (H : BcuReorderPrefix p ins T tyR tyE ty rst en0 en1 x y)
    (q : Bool) (t : ℕ) (ht : t ≤ T) :
    ((Netlist.sem fuel (biplexCplxUnscrambler p) ins T)[if q then 1 else 0]?.bind
      (·[t]?)).getD none=some ⟨ty,bcuBarrelBits p rst en0 x y q t⟩ := by
  rw [biplexCplxUnscrambler_sem_nonzero p hn]
  have h := bcurBarrel1_data p hn ins T tyR tyE ty rst en0 en1 x y H q t ht
  cases ha : p.async <;> cases q <;>
    simpa [bcurOutputs,bcurPort,runBlockStreams,bcurAt,ha] using h

/-- Physical output sync comes from the first reorder's sync, delayed once. -/
theorem biplexCplxUnscrambler_sem_sync_value (p : BiplexCplxUnscramblerP)
    (hn : 0 < p.FFTSize) (fuel : ℕ) (ins : Array BcuStream) (T : ℕ)
    (tyR tyE ty : Ty) (rst en0 en1 : ℕ → Bool) (x y : ℕ → ℕ)
    (H : BcuReorderPrefix p ins T tyR tyE ty rst en0 en1 x y)
    (t : ℕ) (ht : t ≤ T) :
    ((Netlist.sem fuel (biplexCplxUnscrambler p) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨tyR,delayed 1 0 (fun s => if rst s then 1 else 0) t⟩ := by
  rw [biplexCplxUnscrambler_sem_nonzero p hn]
  have h : (bcurAt (bcurBarrel1 p ins T) T 0)[t]?.getD none=
      some ⟨tyR,delayed 1 0 (fun s => if rst s then 1 else 0) t⟩ :=
    bcuBarrel_run_sync p ins T _ _ _ _ _ tyR _ H.sync t ht
  cases ha : p.async <;> simpa [bcurOutputs,bcurPort,runBlockStreams,bcurAt,ha] using h

/-- Physical output valid uses the second reorder's valid; the phase counter
instead uses the first reorder's valid. No equality between these is presumed. -/
theorem biplexCplxUnscrambler_sem_valid_value (p : BiplexCplxUnscramblerP)
    (hn : 0 < p.FFTSize) (ha : p.async=true) (fuel : ℕ) (ins : Array BcuStream) (T : ℕ)
    (tyR tyE ty : Ty) (rst en0 en1 : ℕ → Bool) (x y : ℕ → ℕ)
    (H : BcuReorderPrefix p ins T tyR tyE ty rst en0 en1 x y)
    (t : ℕ) (ht : t ≤ T) :
    ((Netlist.sem fuel (biplexCplxUnscrambler p) ins T)[3]?.bind (·[t]?)).getD none=
      some ⟨tyE,delayed 1 0 (fun s => if en1 s then 1 else 0) t⟩ := by
  rw [biplexCplxUnscrambler_sem_nonzero p hn]
  have h : (bcurAt (bcurBarrel1 p ins T) T 3)[t]?.getD none=
      some ⟨tyE,delayed 1 0 (fun s => if en1 s then 1 else 0) t⟩ :=
    bcuBarrel_run_valid p ha ins T _ _ _ _ _ tyE _ (H.enable1 ha) t ht
  simpa [bcurOutputs,bcurPort,runBlockStreams,bcurAt,ha] using h

end Casper.Blocks
