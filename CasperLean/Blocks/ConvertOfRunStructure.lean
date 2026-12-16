/- Indexed structure of the unchanged nonzero-lost-bit convert_of drawing. -/
import CasperLean.Blocks.ConvertOfRunStreams
import CasperLean.Core.StructureLemmas

namespace Casper.Convert
open Casper.HW Casper.HW.Netlist

private def corPairs (N : ℕ) : List (CO × Prim) :=
  (List.range N).flatMap fun j =>
    [(.slice (j+1),.sliceU 1 (-(j : ℤ)) true),(.invert (j+1),.inverter 0)]

private theorem corPairs_succ (N : ℕ) : corPairs (N+1) = corPairs N ++
    [(.slice (N+1),.sliceU 1 (-(N : ℤ)) true),(.invert (N+1),.inverter 0)] := by
  simp [corPairs,List.range_succ,List.flatMap_append]

private theorem corPairs_length (N : ℕ) : (corPairs N).length = 2*N := by
  induction N with
  | zero => simp [corPairs]
  | succ N ih => rw [corPairs_succ]; simp [ih]; omega

private theorem corPairs_get_slice (N j : ℕ) (hj : j < N) :
    (corPairs N)[2*j]? = some (.slice (j+1),.sliceU 1 (-(j : ℤ)) true) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [corPairs_succ]
    by_cases h : j < N
    · rw [List.getElem?_append_left (by rw [corPairs_length]; omega)]
      exact ih h
    · have : j = N := by omega
      subst j
      rw [List.getElem?_append_right (by simp [corPairs_length])]
      simp [corPairs_length]

private theorem corPairs_get_invert (N j : ℕ) (hj : j < N) :
    (corPairs N)[2*j+1]? = some (.invert (j+1),.inverter 0) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [corPairs_succ]
    by_cases h : j < N
    · rw [List.getElem?_append_left (by rw [corPairs_length]; omega)]
      exact ih h
    · have : j = N := by omega
      subst j
      rw [List.getElem?_append_right (by simp [corPairs_length])]
      simp [corPairs_length]

theorem cor_blocks (p : ConvertOfP) (hz : convertOfLost p ≠ 0) :
    (convertOfDrawing p).blocks =
      [(.din,.inport 1),(.dout,.outport 1),(.of,.outport 2),
       (.convert,.xconvert .signed p.bitWidthO.toNat p.binaryPointO p.q p.o p.latency),
       (.all0,.logical .nand (convertOfCount p) (p.latency-convertOfAndLatency p)),
       (.all1,.logical .nand (convertOfCount p) (p.latency-convertOfAndLatency p))] ++
      corPairs (convertOfCount p) ++ [(.and,.logical .and 2 (convertOfAndLatency p))] := by
  simp only [convertOfDrawing,hz,ite_false]
  rfl

@[simp] theorem cor_length (p : ConvertOfP) (hz : convertOfLost p ≠ 0) :
    (convertOfDrawing p).blocks.length = 7+2*convertOfCount p := by
  rw [cor_blocks p hz]
  simp [corPairs_length]
  omega

def corHead (p : ConvertOfP) : Array (CO × Prim) :=
  #[(.din,.inport 1),(.dout,.outport 1),(.of,.outport 2),
    (.convert,.xconvert .signed p.bitWidthO.toNat p.binaryPointO p.q p.o p.latency),
    (.all0,.logical .nand (convertOfCount p) (p.latency-convertOfAndLatency p)),
    (.all1,.logical .nand (convertOfCount p) (p.latency-convertOfAndLatency p))]

theorem cor_get_head (p : ConvertOfP) (hz : convertOfLost p ≠ 0) (i : ℕ) (hi : i < 6) :
    (convertOfDrawing p).blocks[i]? = (corHead p)[i]? := by
  rw [cor_blocks p hz]
  interval_cases i <;> rfl

theorem cor_get_slice (p : ConvertOfP) (hz : convertOfLost p ≠ 0) (j : ℕ)
    (hj : j < convertOfCount p) :
    (convertOfDrawing p).blocks[6+2*j]? = some (.slice (j+1),.sliceU 1 (-(j : ℤ)) true) := by
  rw [cor_blocks p hz,List.append_assoc,List.getElem?_append_right (by simp)]
  simp only [List.length_cons,List.length_nil]
  rw [show 6+2*j-6=2*j by omega,List.getElem?_append_left (by rw [corPairs_length];omega)]
  exact corPairs_get_slice _ _ hj

theorem cor_get_invert (p : ConvertOfP) (hz : convertOfLost p ≠ 0) (j : ℕ)
    (hj : j < convertOfCount p) :
    (convertOfDrawing p).blocks[7+2*j]? = some (.invert (j+1),.inverter 0) := by
  rw [cor_blocks p hz,List.append_assoc,List.getElem?_append_right (by simp;omega)]
  simp only [List.length_cons,List.length_nil]
  rw [show 7+2*j-6=2*j+1 by omega,List.getElem?_append_left (by rw [corPairs_length];omega)]
  exact corPairs_get_invert _ _ hj

theorem cor_get_and (p : ConvertOfP) (hz : convertOfLost p ≠ 0) :
    (convertOfDrawing p).blocks[6+2*convertOfCount p]? = some (.and,.logical .and 2 (convertOfAndLatency p)) := by
  rw [cor_blocks p hz,List.getElem?_append_right (by simp [corPairs_length];omega)]
  simp only [List.length_append,corPairs_length,List.length_cons,List.length_nil]
  have hh : 6+2*convertOfCount p - (0+1+1+1+1+1+1+2*convertOfCount p) = 0 := by omega
  rw [hh]
  rfl

theorem cor_index_cases (p : ConvertOfP) (hz : convertOfLost p ≠ 0) (i : ℕ)
    (hi : i < (convertOfDrawing p).blocks.length) :
    i < 6 ∨ (∃ j < convertOfCount p, i = 6+2*j ∨ i = 7+2*j) ∨ i = 6+2*convertOfCount p := by
  rw [cor_length p hz] at hi
  by_cases h : i < 6
  · exact Or.inl h
  by_cases he : i = 6+2*convertOfCount p
  · exact Or.inr (Or.inr he)
  refine Or.inr (Or.inl ⟨(i-6)/2,by omega,?_⟩)
  omega

def corIndex (p : ConvertOfP) : CO → ℕ
  | .din => 0 | .dout => 1 | .of => 2 | .convert => 3 | .never => 4
  | .all0 => 4 | .all1 => 5 | .slice j => 6+2*(j-1) | .invert j => 7+2*(j-1)
  | .and => 6+2*convertOfCount p

theorem cor_index_get (p : ConvertOfP) (hz : convertOfLost p ≠ 0) (i : ℕ)
    (hi : i < (convertOfDrawing p).blocks.length) :
    ((convertOfDrawing p).blocks[i]?).map (fun v => corIndex p v.1) = some i := by
  rcases cor_index_cases p hz i hi with hh | ⟨j,hj,rfl|rfl⟩ | rfl
  · rw [cor_get_head p hz i hh]
    interval_cases i <;> rfl
  · simp [cor_get_slice p hz j hj,corIndex]
  · simp [cor_get_invert p hz j hj,corIndex]
  · simp [cor_get_and p hz,corIndex]

theorem cor_find (p : ConvertOfP) (hz : convertOfLost p ≠ 0) (i : ℕ) (b : CO) (prim : Prim)
    (hb : (convertOfDrawing p).blocks[i]? = some (b,prim)) :
    (convertOfDrawing p).blocks.toArray.findIdx? (·.1 = b) = some i := by
  obtain ⟨hi,hbi⟩ := List.getElem?_eq_some_iff.mp hb
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi,by simpa using congrArg Prod.fst hbi,?_⟩
  intro j hj he
  have hjl : j < (convertOfDrawing p).blocks.length := by omega
  have hidx := cor_index_get p hz i hi
  rw [hb] at hidx
  simp only [Option.map_some,Option.some.injEq] at hidx
  have hidxj := cor_index_get p hz j hjl
  simp only [List.getElem?_eq_getElem hjl,Option.map_some,Option.some.injEq] at hidxj
  have he' : ((convertOfDrawing p).blocks[j]'hjl).1 = b := by simpa using he
  rw [he',hidx] at hidxj
  omega

private def corSliceWires (j : ℕ) : List (Wire CO) :=
  [⟨.din,1,.slice (j+1),1⟩,⟨.slice (j+1),1,.all1,j+1⟩,
   ⟨.slice (j+1),1,.invert (j+1),1⟩,⟨.invert (j+1),1,.all0,j+1⟩]

private theorem cor_mem_wires (p : ConvertOfP) (hz : convertOfLost p ≠ 0) (w : Wire CO) :
    w ∈ (convertOfDrawing p).wires ↔
      w = ⟨.din,1,.convert,1⟩ ∨ w = ⟨.convert,1,.dout,1⟩ ∨
      (∃ j < convertOfCount p,
        w = ⟨.din,1,.slice (j+1),1⟩ ∨ w = ⟨.slice (j+1),1,.all1,j+1⟩ ∨
        w = ⟨.slice (j+1),1,.invert (j+1),1⟩ ∨ w = ⟨.invert (j+1),1,.all0,j+1⟩) ∨
      w = ⟨.all0,1,.and,1⟩ ∨ w = ⟨.all1,1,.and,2⟩ ∨ w = ⟨.and,1,.of,1⟩ := by
  have he : (convertOfDrawing p).wires = [⟨.din,1,.convert,1⟩,⟨.convert,1,.dout,1⟩] ++
      (List.range (convertOfCount p)).flatMap corSliceWires ++
      [⟨.all0,1,.and,1⟩,⟨.all1,1,.and,2⟩,⟨.and,1,.of,1⟩] := by
    simp only [convertOfDrawing,hz,ite_false]
    rfl
  simp [he,corSliceWires,List.mem_flatMap,List.mem_range]

private def corDriverSpec : CO → ℕ → Option (CO × ℕ)
  | .dout,_ => some (.convert,1) | .of,_ => some (.and,1) | .convert,_ => some (.din,1)
  | .slice _,_ => some (.din,1) | .invert j,_ => some (.slice j,1)
  | .all0,j => some (.invert j,1) | .all1,j => some (.slice j,1)
  | .and,j => if j=1 then some (.all0,1) else some (.all1,1)
  | _,_ => none

private theorem cor_wire_spec (p : ConvertOfP) (hz : convertOfLost p ≠ 0) (w : Wire CO)
    (hw : w ∈ (convertOfDrawing p).wires) : corDriverSpec w.dst w.dp = some (w.src,w.sp) := by
  rcases (cor_mem_wires p hz w).mp hw with rfl|rfl|⟨j,hj,rfl|rfl|rfl|rfl⟩|rfl|rfl|rfl <;>
    simp [corDriverSpec]

private theorem cor_driver (p : ConvertOfP) (hz : convertOfLost p ≠ 0) (w : Wire CO)
    (hw : w ∈ (convertOfDrawing p).wires) :
    (convertOfDrawing p).driver w.dst w.dp = some (w.src,w.sp) := by
  apply Netlist.driver_of_unique _ _ _ _ _ hw
  intro v hv hd hp
  have h := cor_wire_spec p hz v hv
  rw [hd,hp] at h
  exact Option.some.inj (h.symm.trans (cor_wire_spec p hz w hw))

theorem cor_driver_convert (p : ConvertOfP) (hz : convertOfLost p ≠ 0) :
    (convertOfDrawing p).driver .convert 1 = some (.din,1) := by
  apply cor_driver p hz ⟨.din,1,.convert,1⟩
  simp [cor_mem_wires p hz]

theorem cor_driver_dout (p : ConvertOfP) (hz : convertOfLost p ≠ 0) :
    (convertOfDrawing p).driver .dout 1 = some (.convert,1) := by
  apply cor_driver p hz ⟨.convert,1,.dout,1⟩
  simp [cor_mem_wires p hz]

theorem cor_driver_flag (p : ConvertOfP) (hz : convertOfLost p ≠ 0) :
    (convertOfDrawing p).driver .of 1 = some (.and,1) := by
  apply cor_driver p hz ⟨.and,1,.of,1⟩
  simp [cor_mem_wires p hz]

theorem cor_driver_and0 (p : ConvertOfP) (hz : convertOfLost p ≠ 0) :
    (convertOfDrawing p).driver .and 1 = some (.all0,1) := by
  apply cor_driver p hz ⟨.all0,1,.and,1⟩
  simp [cor_mem_wires p hz]

theorem cor_driver_and1 (p : ConvertOfP) (hz : convertOfLost p ≠ 0) :
    (convertOfDrawing p).driver .and 2 = some (.all1,1) := by
  apply cor_driver p hz ⟨.all1,1,.and,2⟩
  simp [cor_mem_wires p hz]

theorem cor_driver_slice (p : ConvertOfP) (hz : convertOfLost p ≠ 0) (j : ℕ)
    (hj : j < convertOfCount p) :
    (convertOfDrawing p).driver (.slice (j+1)) 1 = some (.din,1) := by
  apply cor_driver p hz ⟨.din,1,(.slice (j+1)),1⟩
  apply (cor_mem_wires p hz _).mpr
  exact Or.inr (Or.inr (Or.inl ⟨j,hj,by simp⟩))

theorem cor_driver_invert (p : ConvertOfP) (hz : convertOfLost p ≠ 0) (j : ℕ)
    (hj : j < convertOfCount p) :
    (convertOfDrawing p).driver (.invert (j+1)) 1 = some ((.slice (j+1)),1) := by
  apply cor_driver p hz ⟨(.slice (j+1)),1,(.invert (j+1)),1⟩
  apply (cor_mem_wires p hz _).mpr
  exact Or.inr (Or.inr (Or.inl ⟨j,hj,by simp⟩))

theorem cor_driver_nand0 (p : ConvertOfP) (hz : convertOfLost p ≠ 0) (j : ℕ)
    (hj : j < convertOfCount p) :
    (convertOfDrawing p).driver .all0 (j+1) = some ((.invert (j+1)),1) := by
  apply cor_driver p hz ⟨(.invert (j+1)),1,.all0,(j+1)⟩
  apply (cor_mem_wires p hz _).mpr
  exact Or.inr (Or.inr (Or.inl ⟨j,hj,by simp⟩))

theorem cor_driver_nand1 (p : ConvertOfP) (hz : convertOfLost p ≠ 0) (j : ℕ)
    (hj : j < convertOfCount p) :
    (convertOfDrawing p).driver .all1 (j+1) = some ((.slice (j+1)),1) := by
  apply cor_driver p hz ⟨(.slice (j+1)),1,.all1,(j+1)⟩
  apply (cor_mem_wires p hz _).mpr
  exact Or.inr (Or.inr (Or.inl ⟨j,hj,by simp⟩))

theorem cor_runPrim (p : ConvertOfP) (i : ℕ) (b : CO) (prim : Prim)
    (hb : (convertOfDrawing p).blocks[i]? = some (b,prim)) :
    runPrim (convertOfDrawing p) i = prim := by
  simp [runPrim,hb]

theorem cor_compiled (p : ConvertOfP) (hz : convertOfLost p ≠ 0) (i j s : ℕ)
    (b a : CO) (prim primA : Prim) (hb : (convertOfDrawing p).blocks[i]? = some (b,prim))
    (ha : (convertOfDrawing p).blocks[s]? = some (a,primA)) (hj : j < prim.arity)
    (hd : (convertOfDrawing p).driver b (j+1) = some (a,1)) :
    ((runDrivers (convertOfDrawing p))[i]!)[j]?.getD none = some (s,1) := by
  have hf := cor_find p hz s a primA ha
  have hfl : (convertOfDrawing p).blocks.findIdx? (·.1 = a) = some s := by simpa using hf
  simp [runDrivers,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hb,hj,hd,hfl]

/-- Numeric source indexes in source input-port order. -/
def corDeps (p : ConvertOfP) (i : ℕ) : List ℕ :=
  if i = 0 then [] else if i = 1 then [3] else if i = 2 then [6+2*convertOfCount p]
  else if i = 3 then [0] else if i = 4 then (List.range (convertOfCount p)).map (fun j => 7+2*j)
  else if i = 5 then (List.range (convertOfCount p)).map (fun j => 6+2*j)
  else if i < 6+2*convertOfCount p then (if (i-6)%2=0 then [0] else [i-1]) else [4,5]

theorem corDeps_head (p : ConvertOfP) (i : ℕ) (hi : i < 6) :
    corDeps p i = #[[],[3],[6+2*convertOfCount p],[0],
      (List.range (convertOfCount p)).map (fun j => 7+2*j),
      (List.range (convertOfCount p)).map (fun j => 6+2*j)][i]! := by
  interval_cases i <;> rfl

@[simp] theorem corDeps_slice (p : ConvertOfP) (j : ℕ) (hj : j < convertOfCount p) : corDeps p (6+2*j) = [0] := by
  simp [corDeps,
    show 6+2*j ≠ 1 by omega,
    show 6+2*j ≠ 2 by omega,
    show 6+2*j ≠ 3 by omega,
    show 6+2*j ≠ 4 by omega,
    show 6+2*j ≠ 5 by omega,
    show 6+2*j < 6+2*convertOfCount p by omega]

@[simp] theorem corDeps_invert (p : ConvertOfP) (j : ℕ) (hj : j < convertOfCount p) : corDeps p (7+2*j) = [6+2*j] := by
  simp [corDeps,
    show 7+2*j ≠ 1 by omega,
    show 7+2*j ≠ 2 by omega,
    show 7+2*j ≠ 3 by omega,
    show 7+2*j ≠ 4 by omega,
    show 7+2*j ≠ 5 by omega,
    show 7+2*j < 6+2*convertOfCount p by omega,
    show (7+2*j-6)%2 = 1 by omega,
    show 7+2*j-1=6+2*j by omega]

@[simp] theorem corDeps_and (p : ConvertOfP) : corDeps p (6+2*convertOfCount p) = [4,5] := by
  simp [corDeps,
    show 6+2*convertOfCount p ≠ 1 by omega,
    show 6+2*convertOfCount p ≠ 2 by omega,
    show 6+2*convertOfCount p ≠ 3 by omega,
    show 6+2*convertOfCount p ≠ 4 by omega,
    show 6+2*convertOfCount p ≠ 5 by omega]

/-- Compiled driver rows correspond to the exact graph's numeric source indexes. -/
theorem cor_compiled_deps (p : ConvertOfP) (hz : convertOfLost p ≠ 0) (i : ℕ)
    (hi : i < (convertOfDrawing p).blocks.length) :
    (runPrim (convertOfDrawing p) i).arity = (corDeps p i).length ∧
    ∀ j, (hj : j < (corDeps p i).length) →
      ((runDrivers (convertOfDrawing p))[i]!)[j]?.getD none = some ((corDeps p i)[j],1) := by
  have hh (k : ℕ) (hk : k < 6) :
      (convertOfDrawing p).blocks[k]? = (corHead p)[k]? := cor_get_head p hz k hk
  rcases cor_index_cases p hz i hi with h | ⟨q,hq,rfl|rfl⟩ | rfl
  · interval_cases i
    all_goals simp only [corDeps_head p _ (by omega),corHead] at *
    all_goals constructor
    all_goals try (solve | simp [cor_runPrim p _ _ _ (hh _ (by omega)),Prim.arity])
    all_goals intro j hj
    all_goals simp at hj
    case «1».right =>
      have : j = 0 := by omega
      subst j
      exact cor_compiled p hz 1 0 3 _ _ _ _ (hh 1 (by omega)) (hh 3 (by omega)) (by simp [Prim.arity]) (cor_driver_dout p hz)
    case «2».right =>
      have : j = 0 := by omega
      subst j
      exact cor_compiled p hz 2 0 _ _ _ _ _ (hh 2 (by omega)) (cor_get_and p hz) (by simp [Prim.arity]) (cor_driver_flag p hz)
    case «3».right =>
      have : j = 0 := by omega
      subst j
      exact cor_compiled p hz 3 0 0 _ _ _ _ (hh 3 (by omega)) (hh 0 (by omega)) (by simp [Prim.arity]) (cor_driver_convert p hz)
    case «4».right =>
      simpa using cor_compiled p hz 4 j (7+2*j) _ _ _ _ (hh 4 (by omega))
        (cor_get_invert p hz j hj) hj (cor_driver_nand0 p hz j hj)
    case «5».right =>
      simpa using cor_compiled p hz 5 j (6+2*j) _ _ _ _ (hh 5 (by omega))
        (cor_get_slice p hz j hj) hj (cor_driver_nand1 p hz j hj)
  · rw [corDeps_slice p q hq,cor_runPrim p _ _ _ (cor_get_slice p hz q hq)]
    refine ⟨rfl,?_⟩
    intro j hj
    have : j = 0 := by simpa using hj
    subst j
    exact cor_compiled p hz _ 0 0 _ _ _ _ (cor_get_slice p hz q hq) (hh 0 (by omega))
      (by simp [Prim.arity]) (cor_driver_slice p hz q hq)
  · rw [corDeps_invert p q hq,cor_runPrim p _ _ _ (cor_get_invert p hz q hq)]
    refine ⟨rfl,?_⟩
    intro j hj
    have : j = 0 := by simpa using hj
    subst j
    exact cor_compiled p hz _ 0 _ _ _ _ _ (cor_get_invert p hz q hq) (cor_get_slice p hz q hq)
      (by simp [Prim.arity]) (cor_driver_invert p hz q hq)
  · rw [corDeps_and,cor_runPrim p _ _ _ (cor_get_and p hz)]
    refine ⟨rfl,?_⟩
    intro j hj
    have hj2 : j < 2 := by simpa using hj
    interval_cases j
    · exact cor_compiled p hz _ 0 4 _ _ _ _ (cor_get_and p hz) (hh 4 (by omega))
        (by simp [Prim.arity]) (cor_driver_and0 p hz)
    · exact cor_compiled p hz _ 1 5 _ _ _ _ (cor_get_and p hz) (hh 5 (by omega))
        (by simp [Prim.arity]) (cor_driver_and1 p hz)

theorem corMapM_congr {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

theorem cor_inputs (p : ConvertOfP) (hz : convertOfLost p ≠ 0) (T i : ℕ) (st : RunState)
    (hi : i < (convertOfDrawing p).blocks.length) :
    runInputs (convertOfDrawing p) T st i = (corDeps p i).mapM
      (fun s => st[s]!.map (fun out => convertOfRunAt out T 0)) := by
  obtain ⟨hlen,hdrivers⟩ := cor_compiled_deps p hz i hi
  unfold runInputs
  rw [hlen]
  have hlist : (List.range (corDeps p i).length).map (fun j => (corDeps p i)[j]!) = corDeps p i := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp [hj']
  rw [← hlist]
  simp only [List.length_map,List.length_range,List.mapM_map]
  apply corMapM_congr
  intro j hj
  have hj' := List.mem_range.mp hj
  rw [hdrivers j hj']
  simp [List.getElem?_eq_getElem hj',convertOfRunAt]

theorem cor_collect (p : ConvertOfP) (hz : convertOfLost p ≠ 0) (T : ℕ) (st : RunState) :
    runCollect (convertOfDrawing p) T st =
      #[((st[1]!).bind (·[0]?)).getD (Array.replicate (T+1) none),
        ((st[2]!).bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  let outNum : Prim → ℕ := fun p => match p with
    | .outport n => n | .tap b _ _ nin _ => b+nin-1 | _ => 0
  have hp (N : ℕ) : ((corPairs N).map (fun v => outNum v.2)).foldl max 2 = 2 := by
    induction N with
    | zero => simp [corPairs]
    | succ N ih => simp [corPairs_succ,List.map_append,List.foldl_append,ih,outNum]
  simp only [runCollect,cor_blocks p hz,List.map_toArray,
    List.map_append,List.map_cons,List.map_nil,List.foldl_append,List.foldl_cons,List.foldl_nil,
    List.map_map,Function.comp_def]
  change (List.map _ (List.range (((corPairs (convertOfCount p)).map (fun v => outNum v.2)).foldl max 2 |>.max 0))).toArray = _
  rw [hp]
  simp [show List.range 2 = [0,1] from rfl,List.findIdx?_cons]

end Casper.Convert
