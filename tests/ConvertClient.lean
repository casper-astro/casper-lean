import CasperLean.Candidates
open Casper.Convert Casper.Convert.Family Casper.Fixed Casper.HW

example (c : Configuration) (old : Paths) (xs : Streams) (T : Nat) :
    Family.run c old xs T = specification c.model old xs T :=
  contract c old xs T

example (c : Configuration) (old : Paths) (h : Admitted c.model)
    (hq : c.q = .truncate) (w x : Nat) (hw : 0 < w) (hx : x < 2^w) :
    (draw c old).eval (some ⟨{w := w},x⟩) =
      some ⟨outputType c.model,toBits c.nBitsOut (fit c.overflow.hardware true c.nBitsOut
        (ofBits true w x / 2^chop c.model))⟩ :=
  truncate_all_widths c old h hq w x hw hx

example (n : Nat) (v : Value) : getVar "x" (nestedDefaults n v) = v :=
  full_traversal n v

example (hash : Hash) (old : Cache) (a : Args)
    (h : ∀ v, old.snapshot = some v → view true v ≠ view true (pack (stateArgs a))) :
    hit hash old a = false := collision_miss hash old a h

#check @Casper.Convert.Family.ideal_sem
#check @Casper.Convert.Family.reject_points
#check @Casper.Convert.Family.tie54_redraw
#check @Casper.Convert.Family.unsigned_reinterpretation_witness
#check @Casper.Convert.Family.isolated_event_discrimination

example :
    resolvedResources (.array .double [1,1] [⟨.finite 1,.finite 0⟩] true) =
      some ("DSP48",false) :=
  complex_one_dsp48

example :
    resolvedResources (.array .double [1,1] [⟨.finite 2,.finite 0⟩] true) =
      some ("Fabric",true) :=
  complex_two_behavioral

example :
    resolvedResources (.array .double [1,1] [⟨.finite 1,.finite 1⟩] true) =
      some ("Fabric",false) :=
  complex_nonreal_fabric
