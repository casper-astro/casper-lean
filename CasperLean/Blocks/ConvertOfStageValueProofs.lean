/- Finite-prefix values of the actual convert_of primitive-stream hierarchy. -/
import CasperLean.Blocks.ConvertOfFlagArithmetic
import CasperLean.Blocks.ConvertOfRunStreams

namespace Casper.Convert
open Casper.HW Casper.HW.Netlist

/-- The declared signed input type and present data are required only through the horizon. -/
def ConvertOfInputPrefix (p : ConvertOfP) (ins : Array (Array (Option TV)))
    (T : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨convertOfInputTy p,x s⟩

private theorem cof_input_value (p : ConvertOfP) (ins : Array (Array (Option TV)))
    (T : ℕ) (x : ℕ → ℕ) (hx : ConvertOfInputPrefix p ins T x) (s : ℕ) (hs : s ≤ T) :
    (convertOfRunInput ins T)[s]?.getD none = some ⟨convertOfInputTy p,x s⟩ := by
  simpa [convertOfRunInput,show s < T+1 by omega] using hx s hs

private theorem cof_bool_delayed (L : ℕ) (b : ℕ → Bool) (t : ℕ) :
    (⟨{w:=1,bool:=true},delayed L 0 (fun s => if b s then 1 else 0) t⟩ : TV) =
      convertOfBool (delayed L false b t) := by
  by_cases h : L ≤ t <;> simp [delayed,convertOfBool,h]

/-- The data primitive performs exactly its configured conversion, including startup. -/
theorem convertOfRunData_value (p : ConvertOfP) (ins : Array (Array (Option TV)))
    (T : ℕ) (x : ℕ → ℕ) (hx : ConvertOfInputPrefix p ins T x) (t : ℕ) (ht : t ≤ T) :
    ((convertOfRunData p ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨convertOfOutputTy p,delayed p.latency 0 (fun s => convertOfWord p (x s)) t⟩ := by
  apply run_unary_delayed ins T _ _ rfl rfl (by intros; simp)
    (fun s => ⟨convertOfInputTy p,x s⟩) (convertOfOutputTy p)
    (fun s => convertOfWord p (x s)) (cof_input_value p ins T x hx) _ t ht
  intro s _
  rfl

/-- Each actual source slice yields the requested high bit. -/
theorem convertOfRunSlice_value (p : ConvertOfP) (ins : Array (Array (Option TV)))
    (T : ℕ) (x : ℕ → ℕ) (hx : ConvertOfInputPrefix p ins T x)
    (j : ℕ) (hj : j < p.bitWidthI.toNat) (t : ℕ) (ht : t ≤ T) :
    ((convertOfRunSlice ins T j)[0]?.bind (·[t]?)).getD none =
      some (convertOfBool (convertOfTopBit p.bitWidthI.toNat (x t) j)) := by
  have h := run_unary_delayed ins T (.sliceU 1 (-(j : ℤ)) true)
    (convertOfRunInput ins T) rfl rfl (by intros; simp)
    (fun s => ⟨convertOfInputTy p,x s⟩) {w:=1,bool:=true}
    (fun s => if convertOfTopBit p.bitWidthI.toNat (x s) j then 1 else 0)
    (cof_input_value p ins T x hx) (fun s _ => convertOfTopBit_slice p (x s) j hj) t ht
  simpa [convertOfRunSlice,Prim.latency,convertOfBool] using h

/-- Each generated inverter complements its Boolean slice without adding latency. -/
theorem convertOfRunInvert_value (p : ConvertOfP) (ins : Array (Array (Option TV)))
    (T : ℕ) (x : ℕ → ℕ) (hx : ConvertOfInputPrefix p ins T x)
    (j : ℕ) (hj : j < p.bitWidthI.toNat) (t : ℕ) (ht : t ≤ T) :
    ((convertOfRunInvert ins T j)[0]?.bind (·[t]?)).getD none =
      some (convertOfBool (!(convertOfTopBit p.bitWidthI.toNat (x t) j))) := by
  have h := run_unary_delayed ins T (.inverter 0)
    (convertOfRunAt (convertOfRunSlice ins T j) T 0) rfl rfl (by intros; simp)
    (fun s => convertOfBool (convertOfTopBit p.bitWidthI.toNat (x s) j)) {w:=1,bool:=true}
    (fun s => if !(convertOfTopBit p.bitWidthI.toNat (x s) j) then 1 else 0)
    (by
      intro s hs
      rw [convertOfRunAt,run_sample_default]
      exact convertOfRunSlice_value p ins T x hx j hj s hs)
    (fun s _ => convertOfBool_invert _) t ht
  simpa [convertOfRunInvert,Prim.latency,convertOfBool] using h

/-- Boolean output of either source NAND before its register delay. -/
def convertOfNandBit (p : ConvertOfP) (x : ℕ) (inverted : Bool) : Bool :=
  !((convertOfTopBits p x).map fun b => if inverted then !b else b).all id

private theorem cof_mapM {α β : Type} (l : List α) (f : α → Option β)
    (g : α → β) (h : ∀ j ∈ l, f j = some (g j)) : l.mapM f = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mapM_cons,List.map_cons,h j (by simp)]
    rw [ih (fun k hk => h k (by simp [hk]))]
    rfl

/-- Both actual NAND streams, with their source-assigned latency and zero startup. -/
theorem convertOfRunNand_value (p : ConvertOfP) (ins : Array (Array (Option TV)))
    (T : ℕ) (x : ℕ → ℕ) (hx : ConvertOfInputPrefix p ins T x)
    (hcount : convertOfCount p ≤ p.bitWidthI.toNat) (inverted : Bool)
    (t : ℕ) (ht : t ≤ T) :
    ((convertOfRunNand p ins T inverted)[0]?.bind (·[t]?)).getD none =
      some (convertOfBool (delayed (p.latency-convertOfAndLatency p) false
        (fun s => convertOfNandBit p (x s) inverted) t)) := by
  let bs (s : ℕ) := (List.range (convertOfCount p)).map fun j =>
    if inverted then !(convertOfTopBit p.bitWidthI.toNat (x s) j)
    else convertOfTopBit p.bitWidthI.toNat (x s) j
  have hc (s : ℕ) : (Prim.logical .nand (convertOfCount p)
      (p.latency-convertOfAndLatency p)).evalComb ((bs s).map convertOfBool) =
      some (convertOfBool (convertOfNandBit p (x s) inverted)) := by
    have hn : bs s ≠ [] := by simp [bs,convertOfCount]
    simpa [bs,convertOfNandBit,convertOfTopBits,List.map_map,Function.comp_def]
      using convertOfBool_nand (bs s) hn (p.latency-convertOfAndLatency p)
  have h := run_comb_delayed ins T (.logical .nand (convertOfCount p)
      (p.latency-convertOfAndLatency p))
    ((List.range (convertOfCount p)).map fun j => convertOfRunAt
      (if inverted then convertOfRunInvert ins T j else convertOfRunSlice ins T j) T 0)
    rfl rfl (by intros; simp) (fun s => (bs s).map convertOfBool) {w:=1,bool:=true}
    (fun s => if convertOfNandBit p (x s) inverted then 1 else 0) (by
      intro s hs
      simp only [List.map_map,List.mapM_map,Function.comp_def,bs]
      apply cof_mapM
      intro j hj
      have hjw : j < p.bitWidthI.toNat := lt_of_lt_of_le (List.mem_range.mp hj) hcount
      cases inverted <;> simp only [Bool.false_eq_true,↓reduceIte]
      · rw [convertOfRunAt,run_sample_default]
        exact convertOfRunSlice_value p ins T x hx j hjw s hs
      · rw [convertOfRunAt,run_sample_default]
        exact convertOfRunInvert_value p ins T x hx j hjw s hs)
    (fun s _ => hc s) t ht
  simpa only [convertOfRunNand,Prim.latency,cof_bool_delayed] using h

private theorem cof_delayed_and (J L : ℕ) (a b : ℕ → Bool) (t : ℕ) :
    delayed L false (fun s => delayed J false a s && delayed J false b s) t =
      delayed (J+L) false (fun s => a s && b s) t := by
  by_cases hL : L ≤ t
  · by_cases hJ : J ≤ t-L
    · have hJL : J+L ≤ t := by omega
      simp [delayed,hL,hJ,hJL,Nat.sub_sub,Nat.add_comm]
    · have hJL : ¬ J+L ≤ t := by omega
      simp [delayed,hL,hJ,hJL]
  · have hJL : ¬ J+L ≤ t := by omega
    simp [delayed,hL,hJL]

/-- The no-lost-integer-bit branch emits false even when the data input is absent. -/
theorem convertOfRunFlag_zeroLost (p : ConvertOfP) (ins : Array (Array (Option TV)))
    (T : ℕ) (hz : convertOfLost p = 0) (t : ℕ) (ht : t ≤ T) :
    ((convertOfRunFlag p ins T)[0]?.bind (·[t]?)).getD none = some (convertOfBool false) := by
  simp [convertOfRunFlag,hz,runBlockStreams,Prim.evalComb,Prim.latency,Prim.stateful,
    Casper.Fixed.toBits,Casper.Fixed.fit,Casper.Fixed.lo,Casper.Fixed.hi,
    convertOfBool,show t < T+1 by omega]

/-- Exact registered stock overflow-logic predicate; no ideal quantization-overflow claim. -/
theorem convertOfRunFlag_value (p : ConvertOfP) (ins : Array (Array (Option TV)))
    (T : ℕ) (x : ℕ → ℕ) (hx : ConvertOfInputPrefix p ins T x)
    (hcount : convertOfCount p ≤ p.bitWidthI.toNat) (t : ℕ) (ht : t ≤ T) :
    ((convertOfRunFlag p ins T)[0]?.bind (·[t]?)).getD none =
      some (convertOfBool (delayed p.latency false (fun s => convertOfFlag p (x s)) t)) := by
  by_cases hz : convertOfLost p = 0
  · rw [convertOfRunFlag_zeroLost p ins T hz t ht]
    simp [convertOfFlag,hz,delayed]
  let J := p.latency-convertOfAndLatency p
  let b (inv : Bool) (s : ℕ) := delayed J false (fun u => convertOfNandBit p (x u) inv) s
  have h := run_binary_delayed ins T (.logical .and 2 (convertOfAndLatency p))
    (convertOfRunAt (convertOfRunNand p ins T true) T 0)
    (convertOfRunAt (convertOfRunNand p ins T false) T 0)
    rfl rfl (by intros; simp) (fun s => convertOfBool (b true s))
    (fun s => convertOfBool (b false s)) {w:=1,bool:=true}
    (fun s => if b true s && b false s then 1 else 0)
    (by
      intro s hs
      rw [convertOfRunAt,run_sample_default]
      exact convertOfRunNand_value p ins T x hx hcount true s hs)
    (by
      intro s hs
      rw [convertOfRunAt,run_sample_default]
      exact convertOfRunNand_value p ins T x hx hcount false s hs)
    (fun s _ => convertOfBool_and _ _ _) t ht
  have hL : convertOfAndLatency p ≤ p.latency := by
    simp only [convertOfAndLatency]
    split_ifs <;> omega
  have hsum : J+convertOfAndLatency p = p.latency := Nat.sub_add_cancel hL
  simp only [Prim.latency,cof_bool_delayed,b,cof_delayed_and,hsum] at h
  simpa [convertOfRunFlag,hz,convertOfNandBit,convertOfFlag,List.all_map,
    Function.comp_def] using h

end Casper.Convert
