import CasperLean.Contracts.ConvertFamilyWitnesses

open Lean Casper.Fixed Casper.HW Casper.Convert Casper.Convert.Family

private def line (tag : String) (j : Json) : IO Unit :=
  IO.println ("CONVERT_" ++ tag ++ " " ++ j.compress)

private def graphJson (g : Drawing) : Json :=
  Json.mkObj [
    ("paths",toJson [g.paths.parity,g.paths.widen]),
    ("nodes",toJson (g.nodes.map fun n => (n.name,n.kind,n.params))),
    ("wires",toJson g.wires),("setters",toJson g.setters),("annotation",toJson g.annotation)]

private def describe : Result → Json
  | .stopped e => toJson (reprStr e)
  | .cached _ => toJson "cached"
  | .upgradeFailed _ e => toJson (reprStr e)
  | .redrawn _ up _ _ g _ => Json.mkObj [("upgrade",toJson up),("graph",graphJson g)]

#eval do
  let h : Hash := fun _ => 0
  let defaultsArgs := callback libraryMask
  line "LIBRARY" (describe (initializeMask h {} defaultsArgs))
  line "HIT" (describe (initializeMask h {cache := save h false defaultsArgs} defaultsArgs))
  line "FALLBACK" (describe (initializeMask h {} (defaultsArgs.filter (·.1 != "csp_latency"))))
  for (i,n,o,l,impl) in ([(7,4,3,4,0),(0,1,0,0,1),(1,0,0,1,2),(53,8,0,2,3),
      (54,8,0,0,-2),(56,9,2,4,1),(4095,16,0,1,2)] : List (Int × Nat × Int × Nat × Int)) do
    for q in modes do
      for ov in [SourceOverflow.wrap,.saturate,.error] do
        for old in [Paths.mk false false,⟨true,false⟩,⟨false,true⟩,⟨true,true⟩] do
          let c : Configuration := ⟨i,n,o,q,ov,l,impl⟩
          line "ROW" (Json.mkObj [
            ("case",toJson (i,n,o,l,impl,quantStr q,ov.text,old.parity,old.widen)),
            ("upgrade",toJson (needUpgrade c.model old)),
            ("graph",graphJson (draw c old))])
  for (i,o,q) in ([(0,1,"Truncate"),(0,-2,"Truncate"),(4096,0,"Truncate"),
      (1,0,"bad"),(1,1,"bad"),(54,0,"Round  (unbiased: Even Values)")] : List (Int × Int × String)) do
    let a := callback {libraryMask with bpIn := num i, bpOut := num o, quant := text q}
    line "INIT" (describe (initializeMask h {} a))
  line "CLASSES" (toJson ([Class.double,.single,.int8,.uint8,.int16,.uint16,.int32,.uint32,
    .int64,.uint64,.logical].map fun k =>
    let v := column k [realInt 1]
    [isequal v (num 1),isequaln (text "\x01") v,sameValues v (num 1)]))
