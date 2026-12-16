import CasperLean.Fixed.BusRelational.Validation
import CasperLean.Fixed.BusDelay.Delegation
import CasperLean.Blocks.BusRelationalProofs

namespace Casper.Fixed.BusRelational
open Casper.Blocks
open BusExpand (Lane Scalar)
open BusDelay (controlArgs controls createArgs)

structure Config where
  a : List Lane
  b : List Lane
  op : BusRelation
  delay : Nat
  enable : Bool
  misc : Bool
  deriving DecidableEq

def Config.n (c : Config) := max c.a.length c.b.length

def Proper (ls : List Lane) : Prop :=
  BusExpand.Legal ls ∧ (∀ l ∈ ls, l.kept = true) ∧ 0 < ls.length

def Legal (c : Config) : Prop :=
  Proper c.a ∧ Proper c.b ∧ BusScale.fits c.n c.a.length ∧
    BusScale.fits c.n c.b.length ∧ c.n < 2^53

instance (ls : List Lane) : Decidable (Proper ls) := by
  unfold Proper BusExpand.Legal
  infer_instance

instance (c : Config) : Decidable (Legal c) := by unfold Legal; infer_instance

def encode (ls : List Lane) : Rows :=
  ⟨ls.map fun l => .int l.width,ls.map fun l => .int l.bp,ls.map fun l => .int l.kind.code⟩

def describe (c : Config) : Plan :=
  ⟨encode c.a,encode c.b,.text c.op.mode,some c.delay,c.enable,c.misc⟩

def mode : Value → Option BusRelation
  | .text "a=b" => some .eq
  | .text "a!=b" => some .ne
  | .text "a<b" => some .lt
  | .text "a>b" => some .gt
  | .text "a<=b" => some .le
  | .text "a>=b" => some .ge
  | _ => none

theorem modes (r : BusRelation) (s : Value) :
    mode s = some r ↔ s = .text r.mode := by
  constructor
  · unfold mode
    split <;> simp <;> rintro rfl <;> rfl
  · rintro rfl
    cases r <;> rfl

def decode (x : Rows) := BusExpand.divisions 0 x.widths x.points x.types

theorem decode_encode (ls : List Lane) (h : Proper ls) : decode (encode ls) = some ls := by
  have he := BusExpand.divisions_all ls 0 h.1.1 (Nat.zero_le _)
  rw [Nat.zero_add,ite_eq_left h.1.2] at he
  exact he

/-- After parent expiry, check the delegated Slice domain and the
primitive arguments. Require a lossless round trip of integral descriptors. -/
def elaborate (p : Plan) : Option Config := do
  let a ← decode p.a
  let b ← decode p.b
  let r ← mode p.mode
  let l ← p.cycles
  let c : Config := ⟨a,b,r,l.toNat,p.enable,p.misc⟩
  if Legal c ∧ describe c = p then some c else none

theorem elaborate_iff (p : Plan) (c : Config) :
    elaborate p = some c ↔ describe c = p ∧ Legal c := by
  constructor
  · simp only [elaborate,bind,Option.bind_eq_some_iff]
    rintro ⟨a,_,b,_,r,_,l,_,h⟩
    split at h <;> grind
  · rintro ⟨rfl,h⟩
    have hm := (modes c.op (.text c.op.mode)).mpr rfl
    simp only [elaborate,describe,decode_encode _ h.1,decode_encode _ h.2.1,hm,bind,
      Option.bind_some,Int.toNat_natCast]
    exact ite_eq_left ⟨h,trivial⟩

def split (ls : List Lane) : BusExpand.Config := ⟨ls,false,true,"",true⟩

def dataArgs (x : Rows) (v : BusExpand.Value) : BusExpand.Args :=
  [("mode",.text "divisions of arbitrary size"),("outputNum",v),
   ("outputWidth",.array .double .row x.widths),("outputBinaryPt",.array .double .row x.points),
   ("outputArithmeticType",.array .double .row x.types),("show_format",.text "on"),
   ("outputToWorkspace",.text "off"),("variablePrefix",.text ""),("outputToModelAsWell",.text "on")]

theorem argument_lists (ls : List Lane) (v : BusExpand.Value) (n : Nat) :
    dataArgs (encode ls) v =
      [("mode",.text "divisions of arbitrary size"),("outputNum",v),
       ("outputWidth",.array .double .row (ls.map fun l => .int l.width)),
       ("outputBinaryPt",.array .double .row (ls.map fun l => .int l.bp)),
       ("outputArithmeticType",.array .double .row (ls.map fun l => .int l.kind.code)),
       ("show_format",.text "on"),("outputToWorkspace",.text "off"),
       ("variablePrefix",.text ""),("outputToModelAsWell",.text "on")] ∧
    controlArgs n =
      [("mode",.text "divisions of equal size"),("outputNum",BusExpand.scalar n),
       ("outputWidth",BusExpand.scalar 1),("outputBinaryPt",BusExpand.scalar 0),
       ("outputArithmeticType",BusExpand.scalar 2),("show_format",.text "on"),
       ("outputToWorkspace",.text "off"),("variablePrefix",.text ""),("outputToModelAsWell",.text "on")] ∧
    createArgs n = [("inputNum",.integral .double n)] := ⟨rfl,rfl,rfl⟩

theorem expand_resolves (ls : List Lane) (h : Proper ls) (hn : ls.length < 2^53)
    (v : BusExpand.Value) (test : String → Bool) :
    BusExpand.resolve test (dataArgs (encode ls) v) = some (split ls) := by
  have he := BusExpand.arbitrary_all ls h.1.1
  rw [ite_eq_left h.1.2] at he
  have hx : BusExpand.normalize (dataArgs (encode ls) v) = some ls := by
    let x := encode ls
    change (if BusExpand.arbitraryOK (dataArgs x v) x.widths.length then
      BusExpand.arbitrary x.widths x.points x.types else none) = _
    have ho : BusExpand.arbitraryOK (dataArgs x v) x.widths.length = true := by
      change (decide (x.widths.length < 2^53) && true && true) = true
      simp only [x,encode,List.length_map,decide_eq_true hn,Bool.and_self]
    rw [ite_eq_left ho]
    exact he
  rw [BusExpand.resolve,hx]
  rfl

theorem bounds (c : Config) (h : Legal c) :
    0 < c.n ∧ c.a.length < 2^53 ∧ c.b.length < 2^53 := by
  have := h.1.2.2
  have hi := h.2.2.2.2
  unfold Config.n at *
  omega

theorem control_legal (c : Config) (h : Legal c) :
    BusExpand.Legal (controls c.n).lanes := by
  constructor
  · intro l hl
    rw [(List.mem_replicate.mp hl).2]
    decide
  · rw [controls,BusExpand.total_repeat]
    simpa [BusExpand.maxBits] using Nat.le_of_lt h.2.2.2.2

theorem children_resolve (c : Config) (h : Legal c) (u v : BusExpand.Value) (test : String → Bool) :
    BusExpand.resolve test (dataArgs (encode c.a) u) = some (split c.a) ∧
    BusExpand.resolve test (dataArgs (encode c.b) v) = some (split c.b) ∧
    BusExpand.resolve test (controlArgs c.n) = some (controls c.n) ∧
    BusCreate.validate (BusCreate.resolve (createArgs c.n)) = some c.n ∧
    BusCreate.drawing c.n = bcBase c.n ∧ (BusCreate.drawing c.n).driver .busOut 1 =
      some (if c.n > 1 then .concat else .reint 1,1) := by
  obtain ⟨hn,ha,hb⟩ := bounds c h
  refine ⟨expand_resolves _ h.1 ha u test,expand_resolves _ h.2.1 hb v test,?_,
    by simp [BusCreate.validate,BusCreate.resolve,createArgs],
    BusCreate.drawing_exact _ hn,(BusCreate.output_route _ hn).1⟩
  have he := BusExpand.equal_mask (controlArgs c.n) c.n hn
    ⟨1,0,.boolean⟩ (by decide) [] [] [] .double .row (by decide) (by decide) rfl rfl rfl rfl rfl
  have ht := h.2.2.2.2
  rw [ite_eq_left ⟨⟨ht,ht⟩,by simpa [BusExpand.maxBits] using Nat.le_of_lt ht⟩] at he
  rw [BusExpand.resolve,he]
  rfl

end Casper.Fixed.BusRelational
