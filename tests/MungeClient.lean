import CasperLean.Candidates

open Casper.HW Casper.Munge Casper.Munge.Source

-- An external client consumes the quantified public initializer-to-run theorem;
-- it assumes no internal child correctness or desired-output relation.
#check fun (p : Params) (c : Circuit) (h : full p = .ok c)
    (input : Nat → Option TV) (T : Nat) => full_contract p c h input T

-- Empty success is a real API case, distinct from an error.
#guard resolve maskDefaults = .ok .empty
example : maskDefaults = ⟨0, [1], [0], .unsigned, 0⟩ := exact_defaults.1
example : initializerDefaults = ⟨4, [32,0,16,16], [3,0,1,2], .unsigned, 0⟩ :=
  exact_defaults.2
#check Casper.Munge.empty_order_absent

-- A distinguishing nonzero word exercises generation, MSB-relative slicing,
-- field reversal, packing, and signed/binary-point output metadata.
#guard ((full ⟨2, [4, 4], [1, 0], .signed, 1⟩).toOption.bind fun c =>
    c.step (some ⟨{w := 8}, 163⟩)) = some ⟨8, 58, .signed, 1⟩

-- The floating mask choice retains the exact bit encoding and output label.
#guard ((full ⟨1, [8], [0], .floating, 0⟩).toOption.bind fun c =>
    c.step (some ⟨{w := 8}, 165⟩)) = some ⟨8, 165, .floating, 0⟩

#check Casper.Munge.Source.resolve_specification
#check Casper.Munge.Source.resolve_partition
#check Casper.Munge.family_complete
#check Casper.Munge.full_delivery
#check Casper.Munge.full_productive
#check Casper.Munge.prefix_consistency
#check Casper.Munge.lane_event_identity
#check Casper.Munge.fixed_decode

#check Casper.Munge.Mask.initialize_contract
#check Casper.Munge.Mask.redraw_run
#check Casper.Munge.Mask.exact_iff
#check Casper.Munge.Mask.recursive_first
#check Casper.Munge.Drawing.diagram_inventory
#check Casper.Munge.Drawing.routed_wire
#check Casper.Munge.Source.route_specification
#check Casper.Munge.Source.scalar_productive
#check Casper.Munge.Source.repeated_single
#check Casper.Munge.Source.selected_width
#check Casper.Munge.split_delivery

#guard ((full ⟨4,[0,8,0,8],[0,1,2,3],.unsigned,0⟩).toOption.bind fun c =>
  c.step (some ⟨{w := 16},258⟩)) = some ⟨16,258,.unsigned,0⟩
#guard ((full ⟨1,[4],[0,0,0],.unsigned,0⟩).toOption.bind fun c =>
  c.step (some ⟨{w := 4},10⟩)) = some ⟨12,2730,.unsigned,0⟩
#guard resolve ⟨3,[8],[2],.unsigned,9⟩ = .error .binaryPoint
#guard resolve ⟨1025,[1],[0],.unsigned,0⟩ = .error .splitLimit
#guard resolve ⟨1024,[1],[1023],.unsigned,0⟩ =
  .ok (.split ⟨List.replicate 1024 1,[1023],1,1,false⟩)
#guard resolve ⟨1,[1],List.replicate 1025 0,.unsigned,0⟩ = .error .joinLimit
#guard resolve ⟨1,[1],List.replicate 1024 0,.unsigned,0⟩ =
  .ok (.split ⟨[1],List.replicate 1024 0,1024,1024,false⟩)
#guard resolve ⟨2,[2^53,1],[1],.unsigned,0⟩ = .error .inputOverflow
#guard resolve ⟨1,[2^53],[0,0],.unsigned,0⟩ = .error .outputOverflow
#guard resolve ⟨1,[2^53],[0],.unsigned,0⟩ = .ok (.bypass (2^53))
#guard resolve ⟨3,[0,1,0],[2,0],.unsigned,0⟩ = .error .noSelection

open Casper.Munge.Mask
example (w o a b : Value) :
    decode (row [2,3]) w o a b = .error .divisions :=
  (nonscalar_divisions .double [1,2] [real 2,real 3] w o a b (by decide)).2 (by decide)
#guard prepare (callback (row [2,3]) (num 4) (num 0) (text "Unsigned") (num 0)) =
  .error .divisions
#guard prepare (callback (row [0,0]) (num 4) (num 0) (text "Unsigned") (num 0)) =
  .ok ⟨0,[],[],.unsigned,0⟩
example (r : Part) : integer (r,.nan) = none := imaginary_nan_integer r
example (r : Part) :
    isequal (scalar .double (r,.nan)) (scalar .double (r,.nan)) = false ∧
    isequaln (scalar .double (r,.nan)) (scalar .double (r,.nan)) = true :=
  imaginary_nan_comparison .double r
#guard prepare (callback (scalar .double (.finite 2,.nan)) (num 4)
  (num 0) (text "Unsigned") (num 0)) = .error .divisions
#guard getVar "x" (entries [("miss",text "x"),("defaults",key
  [("defaults",key [("x",num 8)])]),("defaults",key [("x",num 7)])]) = num 8
#guard getVar "x" (entries [("defaults",key [("x",num 8)]),("x",num 2),("x",num 3)]) = num 2
#guard isequaln (text "𝄞") (vector .uint16 false [real 55348,real 56606])
#guard !sameExact (fun _ => 0) (save (fun _ => 0) false [("d",num 1)]) [("d",scalar .logical (real 1))]
#guard prepare maskArgs = .ok ⟨0,[],[],.unsigned,0⟩
#guard prepare [] = .ok initializerDefaults
#guard prepare (callback (num 2) (vector .logical true [real 1,real 1])
  (vector .uint8 false [real 1,real 0]) (text "Unsigned") (num 0)) =
  .ok ⟨2,[1,1],[1,0],.unsigned,0⟩

-- All numeric and logical classes compare by value under isequaln.
#guard ([Class.double,.single,.int8,.uint8,.int16,.uint16,.int32,.uint32,.int64,.uint64,.logical].all
  fun c => isequaln (scalar c (real 1)) (text (String.singleton (Char.ofNat 1))))
#guard isequaln (scalar .double (.finite 3,.finite 0)) (num 3)
#guard !isequaln (scalar .double (.finite 3,.finite 1)) (num 3)
#guard !isequaln (vector .double true [real 1,real 2]) (row [1,2])
#guard !isequal (scalar .double (.nan,.finite 0)) (scalar .double (.nan,.finite 0))
#guard isequaln (scalar .double (.nan,.finite 0)) (scalar .single (.nan,.finite 0))
#guard prepare (callback (num 2) (num 1) (vector .double false [(.finite (1/2),.finite 0)])
    (text "Unsigned") (num 0)) = .error .order
#guard prepare (callback (num 2) (scalar .double (.posInf,.finite 0)) (row [0])
    (text "Unsigned") (num 0)) = .error .widths
