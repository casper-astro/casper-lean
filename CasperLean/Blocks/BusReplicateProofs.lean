/- Generated bus replication with arbitrary positive copy count and zero or one
cycle of latency, including the optional miscellaneous stream. -/
import CasperLean.Blocks.Bus
import CasperLean.Blocks.BusCreateRunProofs
import CasperLean.Core.EvalLemmas
import CasperLean.Core.StructureLemmas
import CasperLean.Core.LibraryLemmas

namespace Casper.Blocks
open Casper.HW

private def brName : BR → String
  | .inp => "in" | .misci => "misci" | .din s r => s!"din{s}_{r}" | .dmisc => "dmisc"
  | .bussify => "bussify" | .out => "out" | .misco => "misco"

private def brPack (R : ℕ) : Prim :=
  .lib "casper_library_flow_control/bus_create" [("inputNum", toString R)] R 1
    (Netlist.sem 64 (busCreate R))

/-- Drawing for the branches with at most one stage. The final stage directly
creates every requested copy, so no floating-point fanout calculation is used. -/
def busReplicateShallowDrawing (p : BusReplicateP) : Netlist BR where
  blocks := [(.inp, .inport 1)] ++ (if p.misc then [(.misci, .inport 2)] else []) ++
    (if 0 < p.latency then
      (List.range p.replication).map (fun i => (.din 0 i, .delay 1 p.behavioral)) ++
      (if p.misc then [(.dmisc, .delay p.latency true)] else []) else []) ++
    [(.bussify, brPack p.replication), (.out, .outport 1)] ++
    (if p.misc then [(.misco, .outport 2)] else [])
  wires := (if 0 < p.latency then
      (List.range p.replication).map (fun i => (⟨.inp,1,.din 0 i,1⟩ : Wire BR)) ++
      (if p.misc then [⟨.misci,1,.dmisc,1⟩] else []) else []) ++
    (List.range p.replication).map (fun i =>
      ⟨if 0 < p.latency then .din 0 i else .inp, 1, .bussify, i+1⟩) ++
    [⟨.bussify,1,.out,1⟩] ++
    (if p.misc then [⟨if 0 < p.latency then .dmisc else .misci,1,.misco,1⟩] else [])
  name := brName

private theorem br_fold_append {α β γ : Type} (l : List α) (a : List β) (b : List γ)
    (f : α → β) (g : α → γ) :
    l.foldl (fun s x => (s.1 ++ [f x], s.2 ++ [g x])) (a,b) =
      (a ++ l.map f, b ++ l.map g) := by
  induction l generalizing a b with
  | nil => simp
  | cons x xs ih => simp [ih, List.append_assoc]

/-- Exact generator equality before its normal cleanup pass. -/
theorem busReplicate_shallow_generate (p : BusReplicateP)
    (hR : 0 < p.replication) (hL : p.latency ≤ 1) :
    busReplicate p = .ok (busReplicateShallowDrawing p).clean := by
  rcases p with ⟨R,L,misc,beh⟩
  have hR0 : R ≠ 0 := by simpa using Nat.ne_of_gt hR
  have hL' : L = 0 ∨ L = 1 := by simp_all; omega
  rcases hL' with rfl | rfl <;> cases misc <;>
    simp [busReplicate, busReplicateShallowDrawing, brPack, hR0,
      List.forIn_pure_yield_eq_foldl, br_fold_append, List.foldl_append_eq_append,
      ← List.flatMap_def, ← List.map_eq_flatMap] <;> rfl

private theorem br_mem_blocks (p : BusReplicateP) (v : BR × Prim) :
    v ∈ (busReplicateShallowDrawing p).blocks ↔
      v = (.inp, .inport 1) ∨
      (p.misc = true ∧ v = (.misci, .inport 2)) ∨
      (0 < p.latency ∧ ∃ i < p.replication, v = (.din 0 i, .delay 1 p.behavioral)) ∨
      (0 < p.latency ∧ p.misc = true ∧ v = (.dmisc, .delay p.latency true)) ∨
      v = (.bussify, brPack p.replication) ∨ v = (.out, .outport 1) ∨
      (p.misc = true ∧ v = (.misco, .outport 2)) := by
  by_cases hL : 0 < p.latency <;> cases hM : p.misc <;>
    simp [busReplicateShallowDrawing, hL, hM, List.mem_map, List.mem_range] <;> aesop

private theorem br_mem_wires (p : BusReplicateP) (w : Wire BR) :
    w ∈ (busReplicateShallowDrawing p).wires ↔
      (0 < p.latency ∧ ∃ i < p.replication, w = ⟨.inp,1,.din 0 i,1⟩) ∨
      (0 < p.latency ∧ p.misc = true ∧ w = ⟨.misci,1,.dmisc,1⟩) ∨
      (∃ i < p.replication,
        w = ⟨if 0 < p.latency then .din 0 i else .inp,1,.bussify,i+1⟩) ∨
      w = ⟨.bussify,1,.out,1⟩ ∨
      (p.misc = true ∧ w = ⟨if 0 < p.latency then .dmisc else .misci,1,.misco,1⟩) := by
  by_cases hL : 0 < p.latency <;> cases hM : p.misc <;>
    simp [busReplicateShallowDrawing, hL, hM, List.mem_map, List.mem_range] <;> aesop

theorem br_driver_pack (p : BusReplicateP) (i : ℕ) (hi : i < p.replication) :
    (busReplicateShallowDrawing p).driver .bussify (i+1) =
      some (if 0 < p.latency then .din 0 i else .inp,1) := by
  apply Netlist.driver_of_unique
  · exact (br_mem_wires p _).mpr (Or.inr (Or.inr (Or.inl ⟨i,hi,rfl⟩)))
  · intro w hw hd hp
    rcases (br_mem_wires p w).mp hw with ⟨_,j,hj,rfl⟩ | ⟨_,_,rfl⟩ |
      ⟨j,hj,rfl⟩ | rfl | ⟨_,rfl⟩
    · cases hd
    · cases hd
    · simp only at hp
      have hji : j = i := by omega
      subst j
      rfl
    · cases hd
    · cases hd

theorem br_driver_din (p : BusReplicateP) (i : ℕ)
    (hi : i < p.replication) (hL : 0 < p.latency) :
    (busReplicateShallowDrawing p).driver (.din 0 i) 1 = some (.inp,1) := by
  apply Netlist.driver_of_unique
  · exact (br_mem_wires p _).mpr (Or.inl ⟨hL,i,hi,rfl⟩)
  · intro w hw hd hp
    rcases (br_mem_wires p w).mp hw with ⟨_,j,hj,rfl⟩ | ⟨_,_,rfl⟩ |
      ⟨j,hj,rfl⟩ | rfl | ⟨_,rfl⟩
    all_goals first | rfl | cases hd

theorem br_driver_out (p : BusReplicateP) :
    (busReplicateShallowDrawing p).driver .out 1 = some (.bussify,1) := by
  apply Netlist.driver_of_unique
  · exact (br_mem_wires p _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · intro w hw hd hp
    rcases (br_mem_wires p w).mp hw with ⟨_,j,hj,rfl⟩ | ⟨_,_,rfl⟩ |
      ⟨j,hj,rfl⟩ | rfl | ⟨_,rfl⟩
    all_goals first | rfl | cases hd

theorem br_driver_dmisc (p : BusReplicateP) (hM : p.misc = true)
    (hL : 0 < p.latency) :
    (busReplicateShallowDrawing p).driver .dmisc 1 = some (.misci,1) := by
  apply Netlist.driver_of_unique
  · exact (br_mem_wires p _).mpr (Or.inr (Or.inl ⟨hL,hM,rfl⟩))
  · intro w hw hd hp
    rcases (br_mem_wires p w).mp hw with ⟨_,j,hj,rfl⟩ | ⟨_,_,rfl⟩ |
      ⟨j,hj,rfl⟩ | rfl | ⟨_,rfl⟩
    all_goals first | rfl | cases hd

theorem br_driver_misco (p : BusReplicateP) (hM : p.misc = true) :
    (busReplicateShallowDrawing p).driver .misco 1 =
      some (if 0 < p.latency then .dmisc else .misci,1) := by
  apply Netlist.driver_of_unique
  · exact (br_mem_wires p _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hM,rfl⟩))))
  · intro w hw hd hp
    rcases (br_mem_wires p w).mp hw with ⟨_,j,hj,rfl⟩ | ⟨_,_,rfl⟩ |
      ⟨j,hj,rfl⟩ | rfl | ⟨_,rfl⟩
    all_goals first | rfl | cases hd

private theorem br_prim_of_mem (p : BusReplicateP) (b : BR) (q : Prim)
    (hb : (b,q) ∈ (busReplicateShallowDrawing p).blocks) :
    (busReplicateShallowDrawing p).prim b = some q := by
  apply Netlist.prim_of_unique _ _ _ hb
  rintro ⟨b',q'⟩ hv he
  dsimp at he
  subst b'
  have hb' := (br_mem_blocks p _).mp hb
  have hv' := (br_mem_blocks p _).mp hv
  cases b <;> simp_all

theorem br_prim_inp (p : BusReplicateP) :
    (busReplicateShallowDrawing p).prim .inp = some (.inport 1) :=
  br_prim_of_mem p _ _ ((br_mem_blocks p _).mpr (Or.inl rfl))

theorem br_prim_misci (p : BusReplicateP) (hM : p.misc = true) :
    (busReplicateShallowDrawing p).prim .misci = some (.inport 2) :=
  br_prim_of_mem p _ _ ((br_mem_blocks p _).mpr (Or.inr (Or.inl ⟨hM,rfl⟩)))

theorem br_prim_din (p : BusReplicateP) (i : ℕ)
    (hi : i < p.replication) (hL : 0 < p.latency) :
    (busReplicateShallowDrawing p).prim (.din 0 i) = some (.delay 1 p.behavioral) :=
  br_prim_of_mem p _ _ ((br_mem_blocks p _).mpr (Or.inr (Or.inr (Or.inl ⟨hL,i,hi,rfl⟩))))

theorem br_prim_dmisc (p : BusReplicateP) (hM : p.misc = true) (hL : 0 < p.latency) :
    (busReplicateShallowDrawing p).prim .dmisc = some (.delay p.latency true) :=
  br_prim_of_mem p _ _ ((br_mem_blocks p _).mpr
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨hL,hM,rfl⟩)))))

theorem br_prim_pack (p : BusReplicateP) :
    (busReplicateShallowDrawing p).prim .bussify = some (brPack p.replication) :=
  br_prim_of_mem p _ _ ((br_mem_blocks p _).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))

theorem br_prim_out (p : BusReplicateP) :
    (busReplicateShallowDrawing p).prim .out = some (.outport 1) :=
  br_prim_of_mem p _ _ ((br_mem_blocks p _).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))

theorem br_prim_misco (p : BusReplicateP) (hM : p.misc = true) :
    (busReplicateShallowDrawing p).prim .misco = some (.outport 2) :=
  br_prim_of_mem p _ _ ((br_mem_blocks p _).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hM,rfl⟩)))))))

/-- All requested copies and the optional miscellaneous path survive cleanup. -/
theorem busReplicateShallow_clean (p : BusReplicateP) (hR : 0 < p.replication) :
    (busReplicateShallowDrawing p).clean = busReplicateShallowDrawing p := by
  apply Netlist.clean_eq_self
  · intro b q hb j hj
    rcases (br_mem_blocks p _).mp hb with he | ⟨hM,he⟩ | ⟨hL,i,hi,he⟩ |
      ⟨hL,hM,he⟩ | he | he | ⟨hM,he⟩ <;> cases he
    · simp [Prim.arity] at hj
    · simp [Prim.arity] at hj
    · have : j = 0 := by simpa [Prim.arity] using hj
      subst j
      simp [br_driver_din p i hi hL]
    · have : j = 0 := by simpa [Prim.arity] using hj
      subst j
      simp [br_driver_dmisc p hM hL]
    · have hj' : j < p.replication := by simpa [brPack, Prim.arity] using hj
      simp [br_driver_pack p j hj']
    · have : j = 0 := by simpa [Prim.arity] using hj
      subst j
      simp [br_driver_out p]
    · have : j = 0 := by simpa [Prim.arity] using hj
      subst j
      simp [br_driver_misco p hM]
  · intro b q hb
    rcases (br_mem_blocks p _).mp hb with he | ⟨hM,he⟩ | ⟨hL,i,hi,he⟩ |
      ⟨hL,hM,he⟩ | he | he | ⟨hM,he⟩ <;> cases he
    · by_cases hL : 0 < p.latency
      · refine ⟨⟨.inp,1,.din 0 0,1⟩, (br_mem_wires p _).mpr (Or.inl ⟨hL,0,hR,rfl⟩), by simp⟩
      · refine ⟨⟨.inp,1,.bussify,1⟩, ?_, by simp⟩
        exact (br_mem_wires p _).mpr (Or.inr (Or.inr (Or.inl ⟨0,hR,by simp [hL]⟩)))
    · by_cases hL : 0 < p.latency
      · exact ⟨⟨.misci,1,.dmisc,1⟩, (br_mem_wires p _).mpr (Or.inr (Or.inl ⟨hL,hM,rfl⟩)), by simp⟩
      · refine ⟨⟨.misci,1,.misco,1⟩, ?_, by simp⟩
        exact (br_mem_wires p _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hM,by simp [hL]⟩))))
    · exact ⟨⟨.inp,1,.din 0 i,1⟩, (br_mem_wires p _).mpr (Or.inl ⟨hL,i,hi,rfl⟩), by simp⟩
    · exact ⟨⟨.misci,1,.dmisc,1⟩, (br_mem_wires p _).mpr (Or.inr (Or.inl ⟨hL,hM,rfl⟩)), by simp⟩
    · exact ⟨⟨.bussify,1,.out,1⟩, (br_mem_wires p _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp⟩
    · exact ⟨⟨.bussify,1,.out,1⟩, (br_mem_wires p _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp⟩
    · refine ⟨⟨if 0 < p.latency then .dmisc else .misci,1,.misco,1⟩, ?_, by simp⟩
      exact (br_mem_wires p _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hM,rfl⟩))))

theorem busReplicate_shallow_eq (p : BusReplicateP)
    (hR : 0 < p.replication) (hL : p.latency ≤ 1) :
    busReplicate p = .ok (busReplicateShallowDrawing p) := by
  rw [busReplicate_shallow_generate p hR hL, busReplicateShallow_clean p hR]

private theorem br_input_value (p : BusReplicateP) (hL : p.latency ≤ 1)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (f t i : ℕ) (hi : i < p.replication) :
    (do let (s,q) ← (busReplicateShallowDrawing p).driver .bussify (i+1)
        (busReplicateShallowDrawing p).eval inp (f+2) t s q) =
      some ⟨ty, delayed p.latency 0 x t⟩ := by
  rw [br_driver_pack p i hi]
  by_cases hpos : 0 < p.latency
  · have h1 : p.latency = 1 := by omega
    simp only [hpos, ↓reduceIte]
    change (busReplicateShallowDrawing p).eval inp (f+2) t (.din 0 i) 1 = _
    rw [(busReplicateShallowDrawing p).eval_delay inp
      (br_prim_din p i hi hpos) (br_driver_din p i hi hpos)]
    simp only [(busReplicateShallowDrawing p).eval_inport inp (br_prim_inp p), hx,
      Option.bind_some, h1, delayed]
    split_ifs <;> rfl
  · have h0 : p.latency = 0 := by omega
    simp only [hpos, ↓reduceIte]
    change (busReplicateShallowDrawing p).eval inp (f+2) t .inp 1 = _
    rw [(busReplicateShallowDrawing p).eval_inport inp (br_prim_inp p)]
    simp [hx, h0]

/-- The optional miscellaneous stream retains its type and is delayed by the
same number of cycles as the data copies. -/
theorem busReplicate_shallow_misc (p : BusReplicateP)
    (hR : 0 < p.replication) (hL : p.latency ≤ 1) (hM : p.misc = true)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 2 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 3 ≤ f)
    (nl : Netlist BR) (hg : busReplicate p = .ok nl) (t : ℕ) :
    nl.eval inp f t .misco 1 = some ⟨ty, delayed p.latency 0 x t⟩ := by
  have hn : nl = busReplicateShallowDrawing p :=
    Except.ok.inj (hg.symm.trans (busReplicate_shallow_eq p hR hL))
  subst nl
  obtain ⟨g,rfl⟩ : ∃ g, f = g+3 := ⟨f-3,by omega⟩
  rw [(busReplicateShallowDrawing p).eval_outport inp
    (br_prim_misco p hM) (br_driver_misco p hM)]
  by_cases hpos : 0 < p.latency
  · simp only [hpos, ↓reduceIte]
    rw [(busReplicateShallowDrawing p).eval_delay inp
      (br_prim_dmisc p hM hpos) (br_driver_dmisc p hM hpos)]
    simp only [(busReplicateShallowDrawing p).eval_inport inp (br_prim_misci p hM), hx,
      Option.bind_some, delayed]
    split_ifs <;> rfl
  · have h0 : p.latency = 0 := by omega
    simp only [hpos, ↓reduceIte]
    rw [(busReplicateShallowDrawing p).eval_inport inp (br_prim_misci p hM)]
    simp [hx, h0]

/-- The raw packed word consisting of `R` copies of the same `w`-bit field. -/
def replicatedBits (R w x : ℕ) : ℕ := Casper.concat (List.replicate R (x,w))

theorem replicatedBits_zero (R w : ℕ) : replicatedBits R w 0 = 0 := by
  induction R with
  | zero => rfl
  | succ R ih => simpa [replicatedBits, Casper.concat, List.replicate_succ] using ih

theorem replicatedBits_field (R w x i : ℕ) (hx : x < 2^w) (hi : i < R) :
    Casper.field (List.replicate R w) (replicatedBits R w x) i = x := by
  have hf : Casper.Fits (List.replicate R (x,w)) := by
    intro v hv
    have : v = (x,w) := (List.mem_replicate.mp hv).2
    simpa [this] using hx
  have he := Casper.field_concat (List.replicate R (x,w)) hf i (by simpa using hi)
  have hget : (List.replicate R (x,w))[i]'(by simpa using hi) = (x,w) :=
    List.getElem_replicate _
  rw [hget] at he
  simpa [replicatedBits] using he

theorem replicatedBits_lt (R w x : ℕ) (hx : x < 2^w) :
    replicatedBits R w x < 2^(R*w) := by
  apply (Casper.concat_lt (List.replicate R (x,w)) ?_).trans_le
  · simp
  · intro v hv
    have : v = (x,w) := (List.mem_replicate.mp hv).2
    simpa [this] using hx

private theorem br_pack_compose (p : BusReplicateP) (hL : p.latency ≤ 1)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (g t : ℕ)
    (hpack : ∀ ins : Array (Array (Option TV)),
      (∀ j < p.replication, (ins[j]?.bind (·[t]?)).getD none =
        some ⟨ty,delayed p.latency 0 x t⟩) →
      ((Netlist.sem 64 (busCreate p.replication) ins t)[0]?.bind (·[t]?)).getD none =
        some ⟨{w := p.replication*ty.w},
          replicatedBits p.replication ty.w (delayed p.latency 0 x t)⟩) :
    (busReplicateShallowDrawing p).eval inp (g+4) t .out 1 =
      some ⟨{w := p.replication*ty.w},
        replicatedBits p.replication ty.w (delayed p.latency 0 x t)⟩ := by
  rw [(busReplicateShallowDrawing p).eval_outport inp (br_prim_out p) (br_driver_out p)]
  apply (busReplicateShallowDrawing p).eval_lib_values inp (br_prim_pack p)
    (g+2) t 1 (fun _ => ⟨ty,delayed p.latency 0 x t⟩)
  · exact br_input_value p hL inp ty x hx g t
  · exact hpack

/-- For every positive replication count, the actual generated drawing with
zero or one stage packs that many copies of the delayed input. This theorem
discharges the nested `bus_create` using its actual optimized runner. -/
theorem busReplicate_shallow_eval (p : BusReplicateP)
    (hR : 0 < p.replication) (hL : p.latency ≤ 1)
    (nl : Netlist BR) (hg : busReplicate p = .ok nl)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (t f : ℕ) (hf : 4 ≤ f) :
    nl.eval inp f t .out 1 = some ⟨{w := p.replication*ty.w},
      replicatedBits p.replication ty.w (delayed p.latency 0 x t)⟩ := by
  have hn : nl = busReplicateShallowDrawing p :=
    Except.ok.inj (hg.symm.trans (busReplicate_shallow_eq p hR hL))
  subst nl
  obtain ⟨g,rfl⟩ : ∃ g, f = g+4 := ⟨f-4,by omega⟩
  apply br_pack_compose p hL inp ty x hx g t
  intro ins hv
  have h := busCreate_sem_value p.replication (by omega) 64 t t ins
    (fun _ => ⟨ty,delayed p.latency 0 x t⟩) (Nat.le_refl t) hv
  simpa [replicatedBits, List.map_const'] using h

/-- Generator success and all-cycle replication, for both miscellaneous-port
settings and either behavioral flag. -/
theorem busReplicate_shallow_correct (p : BusReplicateP)
    (hR : 0 < p.replication) (hL : p.latency ≤ 1)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 4 ≤ f) :
    ∃ nl, busReplicate p = .ok nl ∧ ∀ t,
      nl.eval inp f t .out 1 = some ⟨{w := p.replication*ty.w},
        replicatedBits p.replication ty.w (delayed p.latency 0 x t)⟩ := by
  refine ⟨busReplicateShallowDrawing p,busReplicate_shallow_eq p hR hL,?_⟩
  intro t
  exact busReplicate_shallow_eval p hR hL _ (busReplicate_shallow_eq p hR hL)
    inp ty x hx t f hf

/-- Every field of the actual packed result is the delayed input field, when
the source word fits its width. -/
theorem busReplicate_shallow_field (p : BusReplicateP)
    (hR : 0 < p.replication) (hL : p.latency ≤ 1)
    (nl : Netlist BR) (hg : busReplicate p = .ok nl)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (hfit : ∀ t, x t < 2^ty.w)
    (t f i : ℕ) (hf : 4 ≤ f) (hi : i < p.replication) :
    (nl.eval inp f t .out 1).map
      (fun v => Casper.field (List.replicate p.replication ty.w) v.bits i) =
      some (delayed p.latency 0 x t) := by
  rw [busReplicate_shallow_eval p hR hL nl hg inp ty x hx t f hf]
  simp only [Option.map_some]
  congr 1
  apply replicatedBits_field _ _ _ _ _ hi
  unfold delayed
  split_ifs
  · exact hfit _
  · positivity

theorem busReplicate_shallow_startup (p : BusReplicateP)
    (hR : 0 < p.replication) (hL : p.latency ≤ 1)
    (nl : Netlist BR) (hg : busReplicate p = .ok nl)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (t f : ℕ) (hf : 4 ≤ f)
    (ht : t < p.latency) :
    nl.eval inp f t .out 1 = some ⟨{w := p.replication*ty.w},0⟩ := by
  rw [busReplicate_shallow_eval p hR hL nl hg inp ty x hx t f hf,
    delayed_of_lt 0 x ht, replicatedBits_zero]

end Casper.Blocks
