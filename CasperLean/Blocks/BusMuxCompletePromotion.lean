import CasperLean.Blocks.BusMuxSingleProofs
namespace Casper.Blocks
open Casper.HW
private theorem mux_max_cast (ws : List ℕ) (z : ℕ) :
    (ws.map Int.ofNat).foldl max (Int.ofNat z) = Int.ofNat (ws.foldl max z) := by
  induction ws generalizing z with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons,List.foldl_cons]
    rw [show max (Int.ofNat z) (Int.ofNat w)=Int.ofNat (max z w) by simp only [Int.ofNat_eq_natCast,Nat.cast_max],ih]
private theorem mux_max_constant (ws : List ℕ) (z : ℕ) (h : ∀ w∈ws,w=z) :
    ws.foldl max z=z := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl_cons,h w (by simp),max_self]
    apply ih
    intro w hw
    exact h w (by simp [hw])
private theorem mux_max_mem (ws : List ℕ) (z w : ℕ) (h : w∈ws) : w≤ws.foldl max z := by
  have seed : ∀ (ys : List ℕ) (a : ℕ),a≤ys.foldl max a := by
    intro ys
    induction ys with
    | nil => intro a; rfl
    | cons b ys ih => intro a; exact (le_max_left a b).trans (ih _)
  induction ws generalizing z with
  | nil => simp at h
  | cons a ws ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact (le_max_right z w).trans (seed ws _)
    · exact ih (max z a) h
private theorem mux_fold_zero (n : ℕ) : (List.replicate n (0:ℤ)).foldl max 0=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ,List.foldl_cons] using ih
/-- Exact full-precision promotion, including the equal-type fast path.
All assumptions concern input selector, input metadata and raw bit bounds. -/
theorem mux_evalComb_exact_max (vs : List TV) (hN : 0<vs.length)
    (hcanonical : ∀ v∈vs,v.ty={w:=v.ty.w})
    (hfit : ∀ v∈vs,v.bits<2^v.ty.w) (sel : TV) (hbp : sel.ty.bp=0)
    (hsel : sel.bits<vs.length) (L : ℕ) :
    (Prim.mux vs.length L).evalComb (sel::vs) =
      some ⟨{w:=(vs.map (·.ty.w)).foldl max 0},(vs[sel.bits]'hsel).bits⟩ := by
  cases vs with
  | nil => simp at hN
  | cons d ds =>
    let vs := d::ds
    let W := (vs.map (·.ty.w)).foldl max 0
    let chosen := vs[sel.bits]'hsel
    have hd : d.ty={w:=d.ty.w} := hcanonical d (by simp)
    have hc : chosen.ty={w:=chosen.ty.w} := hcanonical chosen (List.getElem_mem _)
    have hchosen : chosen.bits<2^chosen.ty.w := hfit chosen (List.getElem_mem _)
    have hW : chosen.ty.w≤W := mux_max_mem _ 0 chosen.ty.w
      (List.mem_map.mpr ⟨chosen,List.getElem_mem _,rfl⟩)
    have hbound : chosen.bits<2^W := hchosen.trans_le (Nat.pow_le_pow_right (by omega) hW)
    have hsigned : vs.any (fun v => v.ty.arith=.signed)=false := by
      apply List.any_eq_false.mpr
      intro v hv
      rw [hcanonical v hv]
      simp
    have hbps : vs.map (·.ty.bp)=List.replicate vs.length (0:ℤ) := by
      calc
        _ = vs.map (fun _ => (0:ℤ)) := by
          apply List.map_congr_left
          intro v hv
          rw [hcanonical v hv]
        _ = _ := by simp
    have hib : vs.map (fun v => (v.ty.w:ℤ)-v.ty.bp+
          (if false ∧ v.ty.arith=.unsigned then 1 else 0)) =
        (vs.map (·.ty.w)).map Int.ofNat := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro v hv
      rw [hcanonical v hv]
      simp
    have hp : (Prim.mux vs.length L).evalComb (sel::vs) =
        some (busMuxSingleCombValue vs (by simpa [vs] using hN) sel.bits hsel) := by
      have hi : sel.bits≤ds.length := by simpa using hsel
      simp [vs,Prim.evalComb,hbp,hi,busMuxSingleCombValue,List.getElem?_eq_getElem hsel]
      all_goals split_ifs <;> rfl
    rw [hp]
    change some (busMuxSingleCombValue vs _ sel.bits _) = some ⟨{w:=W},chosen.bits⟩
    unfold busMuxSingleCombValue
    change some (if vs.all (fun v => v.ty=d.ty) then chosen else
      let signed := vs.any (fun v => v.ty.arith=.signed)
      let bp := (vs.map (·.ty.bp)).foldl max d.ty.bp
      let ib (ty : Ty) : ℤ := (ty.w:ℤ)-ty.bp+(if signed ∧ ty.arith=.unsigned then 1 else 0)
      let width := ((vs.map (fun v => ib v.ty)).foldl max (ib d.ty)+bp).toNat
      ⟨{w:=width,arith:=if signed then .signed else .unsigned,bp:=bp},
        Fixed.toBits width (chosen.val*2^(bp-chosen.ty.bp).toNat)⟩) = _
    split_ifs with hall
    · have hall' : ∀ v∈vs,v.ty=d.ty := by simpa only [List.all_eq_true,decide_eq_true_eq] using hall
      have hwidth : W=d.ty.w := by
        dsimp [W]
        change (d.ty.w::ds.map (·.ty.w)).foldl max 0=d.ty.w
        simp only [List.foldl_cons,Nat.zero_max]
        apply mux_max_constant
        intro w hw
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
        exact congrArg Ty.w (hall' v (by simp [vs,hv]))
      have ht : chosen.ty={w:=W} := by
        rw [hall' chosen (List.getElem_mem _),hd,hwidth]
      exact congrArg some (congrArg (fun ty => (⟨ty,chosen.bits⟩ : TV)) ht)
    · have hfold : ((vs.map (·.ty.w)).map Int.ofNat).foldl max (d.ty.w:ℤ)=(W:ℤ) := by
        have hm := mux_max_cast (vs.map (·.ty.w)) d.ty.w
        have hm' : (vs.map (·.ty.w)).foldl max d.ty.w=W := by simp [vs,W]
        simpa only [Int.ofNat_eq_natCast,hm'] using hm
      have hbits : Casper.Fixed.toBits W (chosen.bits:ℤ)=chosen.bits := by
        have hm : (chosen.bits:ℤ) % (2:ℤ)^W=chosen.bits :=
          Int.emod_eq_of_lt (by omega) (by exact_mod_cast hbound)
        simpa [Casper.Fixed.toBits] using congrArg Int.toNat hm
      have hdbp : d.ty.bp=0 := congrArg Ty.bp hd
      have hcbp : chosen.ty.bp=0 := congrArg Ty.bp hc
      have hcv : chosen.val=(chosen.bits:ℤ) := by
        unfold TV.val
        rw [hc]
        rfl
      simp only [List.map_map] at hfold
      simp only [hsigned,hbps,hdbp,hib,mux_fold_zero]
      simp [hcbp,hcv,hfold,hbits]
end Casper.Blocks
