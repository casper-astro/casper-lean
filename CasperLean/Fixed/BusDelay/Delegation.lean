import CasperLean.Fixed.BusDelay.Mask
import CasperLean.Fixed.BusExpand.Interface
import CasperLean.Fixed.BusScale.Primitives

namespace Casper.Fixed.BusDelay
open BusExpand (Lane Scalar scalar)

def dataArgs (ws : List Nat) (v : BusExpand.Value) : BusExpand.Args :=
  [("mode",.text "divisions of arbitrary size"),("outputNum",v),
   ("outputWidth",.array .double .row (ws.map fun w : Nat => .int w)),
   ("outputBinaryPt",.array .double .row (List.replicate ws.length (.int 0))),
   ("outputArithmeticType",.array .double .row (List.replicate ws.length (.int 0))),
   ("show_format",.text "on"),("outputToWorkspace",.text "off"),
   ("variablePrefix",.text ""),("outputToModelAsWell",.text "on")]

def controlArgs (n : Nat) : BusExpand.Args :=
  [("mode",.text "divisions of equal size"),("outputNum",scalar n),
   ("outputWidth",scalar 1),("outputBinaryPt",scalar 0),("outputArithmeticType",scalar 2),
   ("show_format",.text "on"),("outputToWorkspace",.text "off"),
   ("variablePrefix",.text ""),("outputToModelAsWell",.text "on")]

def createArgs (n : Nat) : BusCreate.Args := [("inputNum",.integral .double n)]

def split (ws : List Nat) : BusExpand.Config :=
  ⟨ws.map fun w => ⟨w,0,.unsigned⟩,false,true,"",true⟩

def controls (n : Nat) : BusExpand.Config :=
  ⟨List.replicate n ⟨1,0,.boolean⟩,false,true,"",true⟩

theorem argument_lists (ws : List Nat) (v : BusExpand.Value) :
    dataArgs ws v =
      [("mode",.text "divisions of arbitrary size"),("outputNum",v),
       ("outputWidth",.array .double .row (ws.map fun w : Nat => .int w)),
       ("outputBinaryPt",.array .double .row (ws.map fun _ => .int 0)),
       ("outputArithmeticType",.array .double .row (ws.map fun _ => .int 0)),
       ("show_format",.text "on"),("outputToWorkspace",.text "off"),
       ("variablePrefix",.text ""),("outputToModelAsWell",.text "on")] ∧
    controlArgs ws.length =
      [("mode",.text "divisions of equal size"),("outputNum",scalar ws.length),
       ("outputWidth",scalar 1),("outputBinaryPt",scalar 0),("outputArithmeticType",scalar 2),
       ("show_format",.text "on"),("outputToWorkspace",.text "off"),
       ("variablePrefix",.text ""),("outputToModelAsWell",.text "on")] ∧
    createArgs ws.length = [("inputNum",.integral .double ws.length)] := by
  have hz : ws.map (fun _ => Scalar.int 0) = List.replicate ws.length (.int 0) := by
    induction ws <;> simp [List.replicate_succ, *]
  exact ⟨by rw [hz]; rfl,rfl,rfl⟩

theorem split_legal (c : Config) (h : Legal c) :
    BusExpand.Legal (split c.ws).lanes ∧ BusExpand.Legal (controls c.ws.length).lanes := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · simp [split,BusExpand.Lane.Valid]
    exact h.2.2.2.1
  · simpa [split,BusExpand.total,BusExpand.maxBits,Function.comp_def] using h.2.2.1
  · intro l hl
    rw [(List.mem_replicate.mp hl).2]
    decide
  · rw [controls,BusExpand.total_repeat]
    simpa [BusExpand.maxBits] using Nat.le_of_lt h.2.1

theorem expand_resolves (c : Config) (h : Legal c) (v : BusExpand.Value) (test : String → Bool) :
    BusExpand.resolve test (dataArgs c.ws v) = some (split c.ws) := by
  have hv := (split_legal c h).1
  have hn : BusExpand.normalize (dataArgs c.ws v) = some (split c.ws).lanes := by
    have hz : c.ws.map (fun _ => Scalar.int 0) = List.replicate c.ws.length (.int 0) := by
      generalize c.ws = ws
      induction ws <;> simp [List.replicate_succ, *]
    let zs := List.replicate c.ws.length (Scalar.int 0)
    change (if BusExpand.arbitraryOK (dataArgs c.ws v)
        (c.ws.map fun w : Nat => Scalar.int w).length then
      BusExpand.arbitrary (c.ws.map fun w : Nat => .int w) zs zs else none) = _
    have ok : BusExpand.arbitraryOK (dataArgs c.ws v) c.ws.length = true := by
      change (decide (c.ws.length < 2^53) && true && true) = true
      simp [h.2.1]
    rw [List.length_map,ite_eq_left ok]
    have he := BusExpand.arbitrary_all _ hv.1
    rw [ite_eq_left hv.2] at he
    simpa only [split,List.map_map,Function.comp_def,BusExpand.Kind.code,hz,zs] using he
  rw [BusExpand.resolve,hn]
  rfl

theorem control_resolves (c : Config) (h : Legal c) (test : String → Bool) :
    BusExpand.resolve test (controlArgs c.ws.length) = some (controls c.ws.length) := by
  have he := BusExpand.equal_mask (controlArgs c.ws.length) c.ws.length h.1
    ⟨1,0,.boolean⟩ (by decide) [] [] [] .double .row (by decide) (by decide) rfl rfl rfl rfl rfl
  rw [ite_eq_left ⟨⟨h.2.1,h.2.1⟩,by simpa [BusExpand.maxBits] using Nat.le_of_lt h.2.1⟩] at he
  rw [BusExpand.resolve,he]
  rfl

theorem create_resolves (c : Config) (h : Legal c) :
    BusCreate.validate (BusCreate.resolve (createArgs c.ws.length)) = some c.ws.length ∧
    BusCreate.drawing c.ws.length = Casper.Blocks.bcBase c.ws.length ∧
    (BusCreate.drawing c.ws.length).driver .busOut 1 =
      some (if c.ws.length > 1 then .concat else .reint 1,1) := by
  exact ⟨by simp [BusCreate.validate,BusCreate.resolve,createArgs],
    BusCreate.drawing_exact _ h.1,(BusCreate.output_route _ h.1).1⟩

end Casper.Fixed.BusDelay
