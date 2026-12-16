/- Exact generated non-complex bus_negate with explicit arithmetic lanes. -/
import CasperLean.Blocks.BusMult
import CasperLean.Blocks.BusParamLemmas
import CasperLean.Blocks.BusExpandRunProofs
import CasperLean.Blocks.BusCreateRunProofs
import CasperLean.Core.LibraryLemmas
import CasperLean.Core.FixedProofs
import CasperLean.Core.UserArithmeticProofs
import CasperLean.Core.RegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.Fixed

structure BusNegateLane where
  width : ℕ
  bp : ℤ
  overflow : Ovf
  deriving Repr

def BusNegateLane.Valid (l : BusNegateLane) : Prop := 0 < l.width ∧ l.bp ≤ l.width

def BusNegateLane.overflowCode (l : BusNegateLane) : ℤ :=
  match l.overflow with | .wrap => 0 | .saturate => 1

def busNegateParams (lanes : List BusNegateLane) (latency : ℕ) (misc : Bool) : BusNegateP :=
  { nBitsIn := lanes.map (fun l => (l.width : ℤ)),
    binPtIn := lanes.map (·.bp), cmplx := false,
    overflow := lanes.map BusNegateLane.overflowCode,
    misc := misc, latency := latency }

def busNegateInputs (lanes : List BusNegateLane) : List BusExpandLane :=
  lanes.map fun l => ⟨l.width,l.bp,true⟩

def busNegateWidths (lanes : List BusNegateLane) : List ℕ := lanes.map (·.width)

def busNegateDebus (lanes : List BusNegateLane) : Prim :=
  .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of arbitrary size"),
     ("outputWidth", mat2str (lanes.map (fun l => (l.width : ℤ)))),
     ("outputBinaryPt", mat2str (lanes.map (·.bp))),
     ("outputArithmeticType", s!"ones(1,{lanes.length})")]
    1 lanes.length
    (Netlist.sem 64 (busExpand (busExpandParams (busNegateInputs lanes))))

def busNegateDrawing (lanes : List BusNegateLane) (latency : ℕ) (misc : Bool) : Netlist BN where
  blocks := [(.din,.inport 1)] ++ (if misc then [(.misci,.inport 2)] else []) ++
    [(.debus,busNegateDebus lanes)] ++
    (List.range lanes.length).map (fun i =>
      (.neg (i+1), .negate (lanes.getD i ⟨0,0,.wrap⟩).width
        (lanes.getD i ⟨0,0,.wrap⟩).bp
        (lanes.getD i ⟨0,0,.wrap⟩).overflow latency)) ++
    (if misc then [(.dmisc,.delay latency false)] else []) ++
    [(.bussify,bussifyPrim lanes.length),(.dout,.outport 1)] ++
    (if misc then [(.misco,.outport 2)] else [])
  wires := [⟨.din,1,.debus,1⟩] ++
    (List.range lanes.length).map (fun i => ⟨.debus,i+1,.neg (i+1),1⟩) ++
    (if misc then [⟨.misci,1,.dmisc,1⟩] else []) ++
    (List.range lanes.length).map (fun i => ⟨.neg (i+1),1,.bussify,i+1⟩) ++
    [⟨.bussify,1,.dout,1⟩] ++
    (if misc then [⟨.dmisc,1,.misco,1⟩] else [])
  name
    | .din => "din" | .misci => "misci" | .debus => "debus" | .neg i => s!"neg{i}"
    | .dmisc => "dmisc" | .bussify => "bussify" | .dout => "dout" | .misco => "misco"

def busNegateLaneBits (lanes : List BusNegateLane) (i : ℕ) (x : ℕ) : ℕ :=
  let l := lanes.getD i ⟨0,0,.wrap⟩
  toBits l.width (fit l.overflow true l.width
    (-(ofBits true l.width (Casper.field (busNegateWidths lanes) x i))))

def busNegateLaneValue (lanes : List BusNegateLane) (latency : ℕ)
    (x : ℕ → ℕ) (t i : ℕ) : TV :=
  let l := lanes.getD i ⟨0,0,.wrap⟩
  ⟨{w := l.width, arith := .signed, bp := l.bp},
    delayed latency 0 (fun t => busNegateLaneBits lanes i (x t)) t⟩

def busNegateOutput (lanes : List BusNegateLane) (latency : ℕ)
    (x : ℕ → ℕ) (t : ℕ) : TV :=
  let vs := (List.range lanes.length).map (fun i => busNegateLaneValue lanes latency x t i)
  ⟨{w := (vs.map (·.ty.w)).sum}, Casper.concat (vs.map fun v => (v.bits,v.ty.w))⟩

private def bnBlock (lanes : List BusNegateLane) (latency i : ℕ) : BN × Prim :=
  let l := lanes.getD i ⟨0,0,.wrap⟩
  (.neg (i+1), .negate l.width l.bp l.overflow latency)

private def bnWire (i : ℕ) : Wire BN := ⟨.debus,i+1,.neg (i+1),1⟩

private def bnStep (lanes : List BusNegateLane) (latency i : ℕ)
    (s : List (BN × Prim) × List (Wire BN) × Option Ovf) :
    List (BN × Prim) × List (Wire BN) × Option Ovf :=
  (s.1 ++ [bnBlock lanes latency i], s.2.1 ++ [bnWire i],
    some (lanes.getD i ⟨0,0,.wrap⟩).overflow)

private def bnActualStep (lanes : List BusNegateLane) (latency i : ℕ)
    (s : List (BN × Prim) × List (Wire BN) × Option Ovf) :
    Except String (ForInStep (List (BN × Prim) × List (Wire BN) × Option Ovf)) := do
  let mut oflow := s.2.2
  match (lanes.map BusNegateLane.overflowCode).getD i 0 with
  | 0 => oflow := some .wrap
  | 1 => oflow := some .saturate
  | 2 => throw "Flag as error: not modelled"
  | _ => pure ()
  let some o := oflow | throw "Unrecognized function or variable 'of'"
  pure (.yield
    (s.1 ++ [(.neg (i+1), .negate
      (((lanes.map (fun l => (l.width : ℤ))).getD i 0).toNat)
      ((lanes.map (·.bp)).getD i 0) o latency)],
     s.2.1 ++ [bnWire i], oflow))

private theorem bn_step_eq (lanes : List BusNegateLane) (latency i : ℕ)
    (hi : i < lanes.length) (s : List (BN × Prim) × List (Wire BN) × Option Ovf) :
    bnActualStep lanes latency i s =
      (pure (.yield (bnStep lanes latency i s)) : Except String (ForInStep _)) := by
  cases ho : (lanes[i]'hi).overflow <;>
    simp [bnActualStep, bnStep, bnBlock, bnWire, BusNegateLane.overflowCode, ho,
      List.getElem?_eq_getElem hi]

private theorem bn_forIn (lanes : List BusNegateLane) (latency : ℕ)
    (xs : List ℕ) (hxs : ∀ i ∈ xs, i < lanes.length)
    (s : List (BN × Prim) × List (Wire BN) × Option Ovf) :
    (forIn xs s (bnActualStep lanes latency)) =
      (pure (xs.foldl (fun s i => bnStep lanes latency i s) s) : Except String _) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
      rw [List.forIn_cons, bn_step_eq lanes latency i (hxs i (by simp)) s]
      simpa [List.foldl_cons, Except.bind] using
        ih (fun j hj => hxs j (by simp [hj])) (bnStep lanes latency i s)

private theorem bn_fold (lanes : List BusNegateLane) (latency : ℕ) (xs : List ℕ)
    (blocks : List (BN × Prim)) (wires : List (Wire BN)) (oflow : Option Ovf) :
    ∃ o, xs.foldl (fun s i => bnStep lanes latency i s) (blocks,wires,oflow) =
      (blocks ++ xs.map (bnBlock lanes latency), wires ++ xs.map bnWire, o) := by
  induction xs generalizing blocks wires oflow with
  | nil => exact ⟨oflow, by simp⟩
  | cons i xs ih =>
      obtain ⟨o,ho⟩ := ih (blocks ++ [bnBlock lanes latency i])
        (wires ++ [bnWire i]) (some (lanes.getD i ⟨0,0,.wrap⟩).overflow)
      refine ⟨o, ?_⟩
      simpa [bnStep, List.map_cons, List.append_assoc] using ho

private theorem bn_debus_eq (lanes : List BusNegateLane) :
    busNegateDebus lanes =
      .lib "casper_library_flow_control/bus_expand"
        [("mode", "divisions of arbitrary size"),
         ("outputWidth", mat2str (lanes.map (fun l => (l.width : ℤ)))),
         ("outputBinaryPt", mat2str (lanes.map (·.bp))),
         ("outputArithmeticType", s!"ones(1,{lanes.length})")]
        1 lanes.length
        (Netlist.sem 64 (busExpand ⟨false, 0, lanes.map (fun l => (l.width : ℤ)),
          lanes.map (·.bp), List.replicate lanes.length 1⟩)) := by
  simp [busNegateDebus, busNegateInputs, busExpandParams, List.map_map,
    List.map_const', Function.comp_def]

private def bnGeneratedDebus (lanes : List BusNegateLane) : Prim :=
  .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of arbitrary size"),
     ("outputWidth", mat2str (lanes.map (fun l => (l.width : ℤ)))),
     ("outputBinaryPt", mat2str (lanes.map (·.bp))),
     ("outputArithmeticType", s!"ones(1,{lanes.length})")]
    1 lanes.length
    (Netlist.sem 64 (busExpand ⟨false, 0, lanes.map (fun l => (l.width : ℤ)),
      lanes.map (·.bp), List.replicate lanes.length 1⟩))

theorem busNegate_generate (lanes : List BusNegateLane) (latency : ℕ) (misc : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid) :
    busNegate (busNegateParams lanes latency misc) =
      .ok (busNegateDrawing lanes latency misc).clean := by
  have hzero : (lanes.map (fun l => (l.width : ℤ))).all (· = 0) = false := by
    cases lanes with
    | nil => simp at hn
    | cons l ls =>
        have hl := (hv l (by simp)).1
        have hne : l.width ≠ 0 := by omega
        simp [hne]
  have hcomp : compCount [lanes.length,lanes.length] "input" = .ok lanes.length := by
    simpa using compCount_repeat lanes.length 2 (by omega) "input"
  have hnb : repTo (lanes.map (fun l => (l.width : ℤ))) lanes.length =
      .ok (lanes.map (fun l => (l.width : ℤ))) :=
    repTo_of_length _ _ hn (by simp)
  have hbp : repTo (lanes.map (·.bp)) lanes.length = .ok (lanes.map (·.bp)) :=
    repTo_of_length _ _ hn (by simp)
  have hovf : repTo (lanes.map BusNegateLane.overflowCode) lanes.length =
      .ok (lanes.map BusNegateLane.overflowCode) :=
    repTo_of_length _ _ hn (by simp)
  cases misc <;>
    simp [busNegate, busNegateParams, hzero, hcomp, hnb, hbp, hovf,
      Bind.bind, Except.bind] <;>
    simp only [← List.getElem?_map] <;>
    (conv_lhs =>
      pattern forIn (List.range lanes.length) _ _
      change forIn (List.range lanes.length) _ (bnActualStep lanes latency)) <;>
    rw [bn_forIn lanes latency (List.range lanes.length) (by simp)]
  case false =>
    obtain ⟨o,ho⟩ := bn_fold lanes latency (List.range lanes.length)
      [(.din,.inport 1),(.debus,bnGeneratedDebus lanes)] [⟨.din,1,.debus,1⟩] none
    conv_lhs =>
      pattern List.foldl (fun s i => bnStep lanes latency i s) _ (List.range lanes.length)
      change (List.range lanes.length).foldl (fun s i => bnStep lanes latency i s)
        ([(.din,.inport 1),(.debus,bnGeneratedDebus lanes)], [⟨.din,1,.debus,1⟩], none)
    rw [ho]
    simp [pure, Except.pure, busNegateDrawing, bnGeneratedDebus, bn_debus_eq,
      List.append_assoc]
    rfl
  case true =>
    obtain ⟨o,ho⟩ := bn_fold lanes latency (List.range lanes.length)
      [(.din,.inport 1),(.misci,.inport 2),(.debus,bnGeneratedDebus lanes)]
      [⟨.din,1,.debus,1⟩] none
    conv_lhs =>
      pattern List.foldl (fun s i => bnStep lanes latency i s) _ (List.range lanes.length)
      change (List.range lanes.length).foldl (fun s i => bnStep lanes latency i s)
        ([ (.din,.inport 1),(.misci,.inport 2),(.debus,bnGeneratedDebus lanes)],
          [⟨.din,1,.debus,1⟩], none)
    rw [ho]
    simp [pure, Except.pure, busNegateDrawing, bnGeneratedDebus, bn_debus_eq,
      List.append_assoc]
    rfl

private theorem bn_mem_blocks (lanes : List BusNegateLane) (latency : ℕ) (misc : Bool)
    (v : BN × Prim) : v ∈ (busNegateDrawing lanes latency misc).blocks ↔
      v = (.din,.inport 1) ∨
      (misc = true ∧ v = (.misci,.inport 2)) ∨
      v = (.debus,busNegateDebus lanes) ∨
      (∃ i < lanes.length, v = bnBlock lanes latency i) ∨
      (misc = true ∧ v = (.dmisc,.delay latency false)) ∨
      v = (.bussify,bussifyPrim lanes.length) ∨
      v = (.dout,.outport 1) ∨
      (misc = true ∧ v = (.misco,.outport 2)) := by
  cases misc <;>
    simp [busNegateDrawing, List.mem_map, List.mem_range, bnBlock] <;> aesop

private theorem bn_mem_wires (lanes : List BusNegateLane) (latency : ℕ) (misc : Bool)
    (w : Wire BN) : w ∈ (busNegateDrawing lanes latency misc).wires ↔
      w = ⟨.din,1,.debus,1⟩ ∨
      (∃ i < lanes.length, w = bnWire i) ∨
      (misc = true ∧ w = ⟨.misci,1,.dmisc,1⟩) ∨
      (∃ i < lanes.length, w = ⟨.neg (i+1),1,.bussify,i+1⟩) ∨
      w = ⟨.bussify,1,.dout,1⟩ ∨
      (misc = true ∧ w = ⟨.dmisc,1,.misco,1⟩) := by
  cases misc <;>
    simp [busNegateDrawing, List.mem_map, List.mem_range, bnWire] <;> aesop

theorem bn_driver_debus (lanes : List BusNegateLane) (latency : ℕ) (misc : Bool) :
    (busNegateDrawing lanes latency misc).driver .debus 1 = some (.din,1) := by
  apply Netlist.driver_of_unique
  · exact (bn_mem_wires lanes latency misc _).mpr (Or.inl rfl)
  · intro w hw hd hp
    rcases (bn_mem_wires lanes latency misc w).mp hw with h | ⟨i,hi,h⟩ |
      ⟨_,h⟩ | ⟨i,hi,h⟩ | h | ⟨_,h⟩ <;> cases h <;>
      first | rfl | cases hd

theorem bn_driver_neg (lanes : List BusNegateLane) (latency : ℕ) (misc : Bool)
    (i : ℕ) (hi : i < lanes.length) :
    (busNegateDrawing lanes latency misc).driver (.neg (i+1)) 1 = some (.debus,i+1) := by
  apply Netlist.driver_of_unique
  · exact (bn_mem_wires lanes latency misc _).mpr (Or.inr (Or.inl ⟨i,hi,rfl⟩))
  · intro w hw hd hp
    rcases (bn_mem_wires lanes latency misc w).mp hw with h | ⟨j,hj,h⟩ |
      ⟨_,h⟩ | ⟨j,hj,h⟩ | h | ⟨_,h⟩ <;> cases h
    · cases hd
    · simp only [bnWire] at hd hp ⊢
      have : j = i := by cases hd; omega
      subst j
      rfl
    all_goals cases hd

theorem bn_driver_bussify (lanes : List BusNegateLane) (latency : ℕ) (misc : Bool)
    (i : ℕ) (hi : i < lanes.length) :
    (busNegateDrawing lanes latency misc).driver .bussify (i+1) = some (.neg (i+1),1) := by
  apply Netlist.driver_of_unique
  · exact (bn_mem_wires lanes latency misc _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi,rfl⟩))))
  · intro w hw hd hp
    rcases (bn_mem_wires lanes latency misc w).mp hw with h | ⟨j,hj,h⟩ |
      ⟨_,h⟩ | ⟨j,hj,h⟩ | h | ⟨_,h⟩ <;> cases h
    · cases hd
    · cases hd
    · cases hd
    · have : j = i := by simp at hp; omega
      subst j
      rfl
    all_goals cases hd

theorem bn_driver_dout (lanes : List BusNegateLane) (latency : ℕ) (misc : Bool) :
    (busNegateDrawing lanes latency misc).driver .dout 1 = some (.bussify,1) := by
  apply Netlist.driver_of_unique
  · exact (bn_mem_wires lanes latency misc _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · intro w hw hd hp
    rcases (bn_mem_wires lanes latency misc w).mp hw with h | ⟨i,hi,h⟩ |
      ⟨_,h⟩ | ⟨i,hi,h⟩ | h | ⟨_,h⟩ <;> cases h <;>
      first | rfl | cases hd

theorem bn_driver_dmisc (lanes : List BusNegateLane) (latency : ℕ)
    : (busNegateDrawing lanes latency true).driver .dmisc 1 = some (.misci,1) := by
  apply Netlist.driver_of_unique
  · exact (bn_mem_wires lanes latency true _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  · intro w hw hd hp
    rcases (bn_mem_wires lanes latency true w).mp hw with h | ⟨i,hi,h⟩ |
      ⟨_,h⟩ | ⟨i,hi,h⟩ | h | ⟨_,h⟩ <;> cases h <;>
      first | rfl | cases hd

theorem bn_driver_misco (lanes : List BusNegateLane) (latency : ℕ) :
    (busNegateDrawing lanes latency true).driver .misco 1 = some (.dmisc,1) := by
  apply Netlist.driver_of_unique
  · exact (bn_mem_wires lanes latency true _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))))
  · intro w hw hd hp
    rcases (bn_mem_wires lanes latency true w).mp hw with h | ⟨i,hi,h⟩ |
      ⟨_,h⟩ | ⟨i,hi,h⟩ | h | ⟨_,h⟩ <;> cases h <;>
      first | rfl | cases hd

private theorem bn_driver_some_of_mem {ι : Type} [DecidableEq ι] (nl : Netlist ι) (w : Wire ι)
    (hw : w ∈ nl.wires) : (nl.driver w.dst w.dp).isSome = true := by
  simp only [Netlist.driver, Option.isSome_map, List.find?_isSome]
  exact ⟨w, hw, by simp⟩

/-- Every block in the generated nonempty drawing survives cleanup. -/
theorem busNegateDrawing_clean (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) : (busNegateDrawing lanes L m).clean = busNegateDrawing lanes L m := by
  apply Netlist.clean_eq_self
  · intro b p hb j hj
    rcases (bn_mem_blocks lanes L m (b,p)).mp hb with h | ⟨hm,h⟩ | h | ⟨i,hi,h⟩ |
      ⟨hm,h⟩ | h | h | ⟨hm,h⟩
    · cases h; simp [Prim.arity] at hj
    · cases h; simp [Prim.arity] at hj
    · cases h
      have hj0 : j = 0 := by simp [busNegateDebus, Prim.arity] at hj; omega
      subst j
      apply bn_driver_some_of_mem (busNegateDrawing lanes L m) (⟨.din,1,.debus,1⟩ : Wire BN)
      exact (bn_mem_wires lanes L m _).mpr (Or.inl rfl)
    · simp only [bnBlock] at h
      cases h
      have hj0 : j = 0 := by simp [Prim.arity] at hj; omega
      subst j
      apply bn_driver_some_of_mem (busNegateDrawing lanes L m) (⟨.debus,i+1,.neg (i+1),1⟩ : Wire BN)
      exact (bn_mem_wires lanes L m _).mpr (Or.inr (Or.inl ⟨i,hi,rfl⟩))
    · cases h; subst m
      have hj0 : j = 0 := by simp [Prim.arity] at hj; omega
      subst j
      apply bn_driver_some_of_mem (busNegateDrawing lanes L true) (⟨.misci,1,.dmisc,1⟩ : Wire BN)
      exact (bn_mem_wires lanes L true _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    · cases h
      have hj' : j < lanes.length := by simpa [bussifyPrim, Prim.arity] using hj
      apply bn_driver_some_of_mem (busNegateDrawing lanes L m) (⟨.neg (j+1),1,.bussify,j+1⟩ : Wire BN)
      exact (bn_mem_wires lanes L m _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j,hj',rfl⟩))))
    · cases h
      have hj0 : j = 0 := by simp [Prim.arity] at hj; omega
      subst j
      apply bn_driver_some_of_mem (busNegateDrawing lanes L m) (⟨.bussify,1,.dout,1⟩ : Wire BN)
      exact (bn_mem_wires lanes L m _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · cases h; subst m
      have hj0 : j = 0 := by simp [Prim.arity] at hj; omega
      subst j
      apply bn_driver_some_of_mem (busNegateDrawing lanes L true) (⟨.dmisc,1,.misco,1⟩ : Wire BN)
      exact (bn_mem_wires lanes L true _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))))
  · intro b p hb
    rcases (bn_mem_blocks lanes L m (b,p)).mp hb with h | ⟨hm,h⟩ | h | ⟨i,hi,h⟩ |
      ⟨hm,h⟩ | h | h | ⟨hm,h⟩
    · cases h
      exact ⟨⟨.din,1,.debus,1⟩, (bn_mem_wires lanes L m _).mpr (Or.inl rfl), Or.inl rfl⟩
    · cases h
      exact ⟨⟨.misci,1,.dmisc,1⟩,
        (bn_mem_wires lanes L m _).mpr (Or.inr (Or.inr (Or.inl ⟨hm,rfl⟩))), Or.inl rfl⟩
    · cases h
      exact ⟨⟨.din,1,.debus,1⟩, (bn_mem_wires lanes L m _).mpr (Or.inl rfl), Or.inr rfl⟩
    · simp only [bnBlock] at h
      cases h
      exact ⟨⟨.debus,i+1,.neg (i+1),1⟩,
        (bn_mem_wires lanes L m _).mpr (Or.inr (Or.inl ⟨i,hi,rfl⟩)), Or.inr rfl⟩
    · cases h
      exact ⟨⟨.misci,1,.dmisc,1⟩,
        (bn_mem_wires lanes L m _).mpr (Or.inr (Or.inr (Or.inl ⟨hm,rfl⟩))), Or.inr rfl⟩
    · cases h
      exact ⟨⟨.neg 1,1,.bussify,1⟩,
        (bn_mem_wires lanes L m _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨0,hn,by simp⟩)))), Or.inr rfl⟩
    · cases h
      exact ⟨⟨.bussify,1,.dout,1⟩,
        (bn_mem_wires lanes L m _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), Or.inr rfl⟩
    · cases h
      exact ⟨⟨.dmisc,1,.misco,1⟩,
        (bn_mem_wires lanes L m _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hm,rfl⟩))))), Or.inr rfl⟩

/-- The actual generator returns the explicit, fully connected drawing. -/
theorem busNegate_eq (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid) :
    busNegate (busNegateParams lanes L m) = .ok (busNegateDrawing lanes L m) := by
  rw [busNegate_generate lanes L m hn hv, busNegateDrawing_clean lanes L m hn]

private def bnPrimSpec (lanes : List BusNegateLane) (L : ℕ) : BN → Prim
  | .din => .inport 1 | .misci => .inport 2 | .debus => busNegateDebus lanes
  | .neg k => .negate (lanes.getD (k-1) ⟨0,0,.wrap⟩).width
      (lanes.getD (k-1) ⟨0,0,.wrap⟩).bp (lanes.getD (k-1) ⟨0,0,.wrap⟩).overflow L
  | .dmisc => .delay L false | .bussify => bussifyPrim lanes.length
  | .dout => .outport 1 | .misco => .outport 2

private theorem bn_mem_spec (lanes : List BusNegateLane) (L : ℕ) (m : Bool) (v : BN × Prim)
    (hv : v ∈ (busNegateDrawing lanes L m).blocks) : v.2 = bnPrimSpec lanes L v.1 := by
  rcases (bn_mem_blocks lanes L m v).mp hv with rfl | ⟨_,rfl⟩ | rfl | ⟨i,_,rfl⟩ |
    ⟨_,rfl⟩ | rfl | rfl | ⟨_,rfl⟩ <;> simp [bnPrimSpec, bnBlock]

private theorem bn_prim_of_mem (lanes : List BusNegateLane) (L : ℕ) (m : Bool) (b : BN)
    (hb : (b,bnPrimSpec lanes L b) ∈ (busNegateDrawing lanes L m).blocks) :
    (busNegateDrawing lanes L m).prim b = some (bnPrimSpec lanes L b) := by
  apply (busNegateDrawing lanes L m).prim_of_unique b (bnPrimSpec lanes L b) hb
  intro v hv he
  rw [bn_mem_spec lanes L m v hv, he]

theorem bn_prim_din (lanes : List BusNegateLane) (L : ℕ) (m : Bool) :
    (busNegateDrawing lanes L m).prim .din = some (.inport 1) := by
  apply bn_prim_of_mem
  simp [busNegateDrawing, bnPrimSpec]

theorem bn_prim_debus (lanes : List BusNegateLane) (L : ℕ) (m : Bool) :
    (busNegateDrawing lanes L m).prim .debus = some (busNegateDebus lanes) := by
  apply bn_prim_of_mem
  simp [busNegateDrawing, bnPrimSpec]

theorem bn_prim_neg (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (i : ℕ) (hi : i < lanes.length) :
    (busNegateDrawing lanes L m).prim (.neg (i+1)) =
      some (.negate (lanes[i]'hi).width (lanes[i]'hi).bp (lanes[i]'hi).overflow L) := by
  have h := bn_prim_of_mem lanes L m (.neg (i+1))
  have hm : (.neg (i+1), bnPrimSpec lanes L (.neg (i+1))) ∈
      (busNegateDrawing lanes L m).blocks := by
    apply (bn_mem_blocks lanes L m _).mpr
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi,by simp [bnPrimSpec,bnBlock]⟩)))
  simpa [bnPrimSpec, List.getElem?_eq_getElem hi] using h hm

theorem bn_prim_bussify (lanes : List BusNegateLane) (L : ℕ) (m : Bool) :
    (busNegateDrawing lanes L m).prim .bussify = some (bussifyPrim lanes.length) := by
  apply bn_prim_of_mem
  simp [busNegateDrawing, bnPrimSpec]

theorem bn_prim_dout (lanes : List BusNegateLane) (L : ℕ) (m : Bool) :
    (busNegateDrawing lanes L m).prim .dout = some (.outport 1) := by
  apply bn_prim_of_mem
  simp [busNegateDrawing, bnPrimSpec]

theorem bn_prim_misci (lanes : List BusNegateLane) (L : ℕ) :
    (busNegateDrawing lanes L true).prim .misci = some (.inport 2) := by
  apply bn_prim_of_mem
  simp [busNegateDrawing, bnPrimSpec]

theorem bn_prim_dmisc (lanes : List BusNegateLane) (L : ℕ) :
    (busNegateDrawing lanes L true).prim .dmisc = some (.delay L false) := by
  apply bn_prim_of_mem
  simp [busNegateDrawing, bnPrimSpec]

theorem bn_prim_misco (lanes : List BusNegateLane) (L : ℕ) :
    (busNegateDrawing lanes L true).prim .misco = some (.outport 2) := by
  apply bn_prim_of_mem
  simp [busNegateDrawing, bnPrimSpec]

end Casper.Blocks
