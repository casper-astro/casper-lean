import CasperLean.Fixed.BusMux.Mask
import CasperLean.Fixed.BusDelay.Execution
import CasperLean.Blocks.BusMuxCompleteValues

namespace Casper.Fixed.BusMux
open Casper.HW Casper.Blocks
open BusExpand (scalar)
open BusDelay (split dataArgs createArgs)

def bypass (c : Config) := decide (fan c = 1)
def selWidths (c : Config) := List.replicate (lanes c) (clog2 (fan c))

theorem dimensions (c : Config) :
    (c.n = 1 → fan c = c.ws.length ∧ lanes c = 1) ∧
    (c.n ≠ 1 → fan c = c.n ∧ lanes c = c.ws.length) := by
  simp [fan,lanes,inputs]
  grind

theorem bounds (c : Config) (h : Legal c) :
    0 < lanes c ∧ lanes c ≤ 1024 ∧ 0 < fan c ∧ fan c ≤ 1024 := by
  unfold Legal at h
  unfold lanes fan inputs
  split <;> omega

theorem bypass_iff (c : Config) : bypass c = true ↔ c.n = 1 ∧ c.ws.length = 1 := by
  simp [bypass,fan,inputs]; grind

/-- The selector is absent in the singleton case. In every other legal
case the width is the least number of bits covering all data positions. -/
theorem selector_width (c : Config) (h : Legal c) (hm : bypass c = false) :
    0 < clog2 (fan c) ∧ clog2 (fan c) ≤ 10 ∧ fan c ≤ 2^clog2 (fan c) ∧
      ∀ b < clog2 (fan c), 2^b < fan c := by
  obtain ⟨_,_,ha,hb⟩ := bounds c h
  simp [bypass] at hm
  have hn : 2 * fan c - 1 ≠ 0 := by omega
  refine ⟨clog2_pos_of_two_le _ (by omega),?_,?_,?_⟩
  · exact Nat.le_of_lt_succ ((Nat.log2_lt hn).mpr (by omega))
  · have := Nat.lt_log2_self (n := 2 * fan c - 1)
    rw [pow_succ] at this
    unfold clog2
    omega
  · intro b hlt
    have a := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.succ_le_of_lt hlt)
    rw [pow_succ] at a
    have bnd := Nat.log2_self_le hn
    unfold clog2 at a
    omega

def selectorArgs (n w : Nat) : BusExpand.Args :=
  [("mode",.text "divisions of equal size"),("outputNum",scalar n),
   ("outputWidth",scalar w),("outputBinaryPt",scalar 0),("outputArithmeticType",scalar 0),
   ("show_format",.text "on"),("outputToWorkspace",.text "off"),
   ("variablePrefix",.text ""),("outputToModelAsWell",.text "on")]

def selArgs (c : Config) := selectorArgs (lanes c) (clog2 (fan c))

theorem argument_lists (c : Config) (v : BusExpand.Value) :
    dataArgs c.ws v =
      [("mode",.text "divisions of arbitrary size"),("outputNum",v),
       ("outputWidth",.array .double .row (c.ws.map fun w : Nat => .int w)),
       ("outputBinaryPt",.array .double .row (c.ws.map fun _ => .int 0)),
       ("outputArithmeticType",.array .double .row (c.ws.map fun _ => .int 0)),
       ("show_format",.text "on"),("outputToWorkspace",.text "off"),
       ("variablePrefix",.text ""),("outputToModelAsWell",.text "on")] ∧
    selArgs c =
      [("mode",.text "divisions of equal size"),("outputNum",scalar (lanes c)),
       ("outputWidth",scalar (clog2 (fan c))),("outputBinaryPt",scalar 0),
       ("outputArithmeticType",scalar 0),("show_format",.text "on"),
       ("outputToWorkspace",.text "off"),("variablePrefix",.text ""),
       ("outputToModelAsWell",.text "on")] ∧
    createArgs (lanes c) = [("inputNum",.integral .double (lanes c))] :=
  ⟨(BusDelay.argument_lists c.ws v).1,rfl,rfl⟩

def ungated (ws : List Nat) : BusDelay.Config := ⟨ws,0,false,false,true⟩

theorem data_legal (c : Config) (h : Legal c) : BusDelay.Legal (ungated c.ws) := by
  obtain ⟨_,_,ha,hb,hw,hs⟩ := h
  exact ⟨ha,by change c.ws.length < 2^53; omega,hs,hw,by simp [ungated]⟩

theorem selector_legal (c : Config) (h : Legal c) (hm : bypass c = false) :
    BusDelay.Legal (ungated (selWidths c)) := by
  obtain ⟨ha,hb,_⟩ := bounds c h
  obtain ⟨hw,hx,_⟩ := selector_width c h hm
  have hs := Nat.mul_le_mul hb hx
  simp [BusDelay.Legal,ungated,selWidths,ha,hw]
  omega

theorem data_resolves (c : Config) (h : Legal c) (v : BusExpand.Value) (test : String → Bool) :
    BusExpand.resolve test (dataArgs c.ws v) = some (split c.ws) ∧
    BusExpand.Contract (split c.ws) (BusExpand.draw (split c.ws)) (BusExpand.display (split c.ws)) :=
  ⟨BusDelay.expand_resolves _ (data_legal c h) v test,
    BusExpand.complete _ (BusDelay.split_legal _ (data_legal c h)).1⟩

theorem selector_resolves (c : Config) (h : Legal c) (hm : bypass c = false)
    (test : String → Bool) :
    BusExpand.resolve test (selArgs c) = some (split (selWidths c)) ∧
    BusExpand.Contract (split (selWidths c)) (BusExpand.draw (split (selWidths c)))
      (BusExpand.display (split (selWidths c))) := by
  obtain ⟨ha,hb,_⟩ := bounds c h
  obtain ⟨hw,hx,_⟩ := selector_width c h hm
  have hs := Nat.mul_le_mul hb hx
  have hl : lanes c < 2^53 := by omega
  have eq := BusExpand.equal_mask (selArgs c) (lanes c) ha
    ⟨clog2 (fan c),0,.unsigned⟩ (by simp [BusExpand.Lane.Valid, hw])
    [] [] [] .double .row (by decide) (by decide) rfl rfl rfl rfl rfl
  rw [ite_eq_left ⟨⟨hl,hl⟩,by exact Nat.le_trans hs (by decide)⟩] at eq
  refine ⟨?_,BusExpand.complete _ (BusDelay.split_legal _ (selector_legal c h hm)).1⟩
  rw [BusExpand.resolve,eq,split,selWidths,List.map_replicate]
  rfl

theorem join_resolves (c : Config) (h : Legal c) :
    BusCreate.validate (BusCreate.resolve (createArgs (lanes c))) = some (lanes c) ∧
    BusCreate.drawing (lanes c) = bcBase (lanes c) ∧
    (BusCreate.drawing (lanes c)).driver .busOut 1 =
      some (if lanes c > 1 then .concat else .reint 1,1) :=
  ⟨by simp [BusCreate.validate,BusCreate.resolve,createArgs],
    BusCreate.drawing_exact _ (bounds c h).1,(BusCreate.output_route _ (bounds c h).1).1⟩

end Casper.Fixed.BusMux
