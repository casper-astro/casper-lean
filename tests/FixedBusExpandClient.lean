import CasperLean.Candidates

namespace FixedBusExpandClient
open Casper.Fixed.BusExpand

example (e : Environment) (a : Args) (old : State) (c : Config)
    (valid : validated e a = some c) (ok : e.interrupted = none) (hc : Coherent e old) :
    Contract c (prepare e a old).state.graph (prepare e a old).state.annotation :=
  successful_contract e a old c valid ok hc

example (c : Config) (h : Legal c.lanes) (xs : Nat → Sample) (t : Nat) :
    run (draw c) xs t = expected c (xs t) := all_histories c h xs t

example (p : List Lane) (s : Switches) (h : Legal p) (v : String → Bool)
    (hc : p.length < 2^53) (hp : s.log = true → v s.stem = true) :
    resolve v (vectors p s) = some ⟨p,s⟩ := all_vectors p s v h hc hp

example (c : Config) : ((draw c).nodes.map Node.name).Nodup := unique_children c

example : normalize [("outputNum", .array (.uint 8) .row [.int 255])] = none := rfl

example : normalize [("outputWidth", .array .logical .row [.int 1]),
    ("outputBinaryPt", scalar 0)] = none := rfl

example (e : Environment) (old : State) :
    prepare e [("mode", .text "divisions of arbitrary size"),
      ("outputWidth", .array .double .row [.int 8,.int 8]),
      ("outputBinaryPt", .array (.uint 8) .row [.int 0])] old =
        ⟨.rejected,old,[],none⟩ := rejected_before_reuse _ _ _ rfl

example : normalize [("mode", .text "divisions of arbitrary size"),
    ("outputWidth", scalar 8), ("outputBinaryPt", .array (.uint 8) .row [.int 0]),
    ("outputArithmeticType", .array (.sint 16) .row [.int 1])] =
    some [⟨8,0,.signed⟩] := rfl

example : toExpr (.array (.uint 64) .column [.int 9007199254740993, .int 2]) =
    .matrix (.uint 64) .column [.words 2097152 1, .words 0 2] := rfl

example (c : Config) :
    portnum c - 1 = (draw c).nodes.countP isPort ∧
    workspaceCount c = (draw c).nodes.countP isSink := actual_counts c

example (k : String) (a : Args) (x : Value) :
    getVar (("other",.text k)::(k,x)::a) k = if k = "other" then some (.text k) else some x := by
  by_cases h : k = "other" <;> simp [getVar,findKey,h]

example : cycle (draw ⟨[⟨1,0,.discard⟩,⟨2,1,.unsigned⟩],true,false,"test",false⟩)
    (some ⟨4,7,0,.signed⟩) = [(.workspace "test_1",some ⟨2,3,1,.unsigned⟩)] := by decide

end FixedBusExpandClient
