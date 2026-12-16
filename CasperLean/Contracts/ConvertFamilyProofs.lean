/- Exact post-redraw inventory and execution refinement. -/
import CasperLean.Contracts.ConvertFamily
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts
namespace Casper.Convert.Family
open Casper.Fixed Casper.HW

theorem generator_partition (c : Configuration) (old : Paths) :
    generate c old = if Admitted c.model then some (draw c old) else none := by
  unfold generate
  split_ifs <;> first | rfl | (simp only [Admitted,Configuration.model] at *; omega)

theorem mode_table (d : ℕ) :
    [Quant.truncate,.roundInf,.roundEven,.roundZero,.roundOdd,.roundUp,.roundDown].map
        (fun q => mode q d) =
      [⟨false,0,.nor,.truncate,"truncate"⟩,⟨false,0,.nor,.roundInf,"round inf"⟩,
       ⟨false,d,.and,.truncate,"round even"⟩,⟨true,0,.and,.truncate,"round zero"⟩,
       ⟨false,d,.xor,.truncate,"round odd"⟩,⟨false,0,.or,.truncate,"round half up"⟩,
       ⟨false,0,.nor,.truncate,"round half down"⟩] := rfl

theorem migration_iff (p : ConvertP) (old : Paths) :
    needUpgrade p old = true ↔
      ((quantizer p = .roundEven ∨ quantizer p = .roundOdd) ∧ 0 < chop p ∧
       p.binPtOut = 0 ∧ old.parity = false) ∨
      (quantizer p ≠ .truncate ∧ quantizer p ≠ .roundInf ∧ 53 < chop p ∧ old.widen = false) := by
  unfold needUpgrade
  cases quantizer p <;> simp [nativeMode,mode,and_assoc]

theorem drawing_contract (c : Configuration) (old : Paths) :
    draw c old =
    ⟨if needUpgrade c.model old then ⟨true,true⟩ else old,
     mode (if c.binPtOut = c.binPtIn then .truncate else c.q) (c.binPtIn-c.binPtOut).toNat,
     bias (if c.binPtOut = c.binPtIn then .truncate else c.q) (c.binPtIn-c.binPtOut).toNat
       (c.binPtIn+1).toNat, c.binPtIn+1,c.nBitsOut,c.binPtOut,c.overflow,c.latency,
     decide (c.impl = 2),if c.impl = 1 then "DSP48" else "Fabric",true⟩ := by
  simp only [draw,Configuration.behavioralHDL,Bool.beq_eq_decide_eq]
  rfl

theorem setter_order (g : Drawing) :
    g.setters.map Prod.fst = ["bit","tweak_op","almost_half"] ++
      (if g.paths.widen then ["bias_widen"] else []) ++ ["force1","force2","adder"] := by
  cases h : g.paths.widen <;> simp [Drawing.setters,h]

theorem child_inventory (g : Drawing) : g.nodes =
  [⟨"in","Inport",[("Port","1")]⟩,
   ⟨"Reinterpret","xbsIndex_r4/Reinterpret",[("force_arith_type","on"),("arith_type","Unsigned"),
    ("force_bin_pt","on"),("bin_pt","0")]⟩,
   ⟨"Constant","xbsIndex_r4/Constant",[("const","1"),("gui_display_data_type","Fixed-point"),
    ("arith_type","Unsigned"),("n_bits","1"),("bin_pt","0"),("explicit_period","off"),("period","1")]⟩,
   ⟨"bit","xbsIndex_r4/Slice",[("mode","Lower Bit Location + Width"),("nbits","1"),
    ("boolean_output","off"),("base0",if g.selector.msb then "MSB of Input" else "LSB of Input"),
    ("bit0",toString g.selector.offset)]⟩,
   ⟨"tweak_op","xbsIndex_r4/Logical",[("inputs","2"),("en","off"),("latency","0"),
    ("precision","Full"),("align_bp","on"),("logical_function",g.selector.gate.str)]⟩,
   ⟨"Concat","xbsIndex_r4/Concat",[("num_inputs","2")]⟩,
   ⟨"almost_half","xbsIndex_r4/Constant",[("explicit_period","off"),("period","1"),
    ("const",toString g.constant.literal),("gui_display_data_type","Fixed-point"),
    ("arith_type",if g.constant.signed then "Signed (2's comp)" else "Unsigned"),
    ("n_bits",toString g.constant.width),("bin_pt","0")]⟩,
   ⟨"force1","xbsIndex_r4/Reinterpret",[("force_arith_type","on"),("arith_type","Signed  (2's comp)"),
    ("force_bin_pt","on"),("bin_pt",toString g.point)]⟩,
   ⟨"force2","xbsIndex_r4/Reinterpret",[("force_arith_type","on"),("arith_type","Unsigned"),
    ("force_bin_pt","on"),("bin_pt",toString g.point)]⟩,
   ⟨"adder","xbsIndex_r4/AddSub",[("mode","Addition"),("precision","User Defined"),
    ("arith_type","Signed  (2's comp)"),("use_carryin","off"),("use_carryout","off"),("en","off"),
    ("n_bits",toString g.width),("bin_pt",toString g.outPoint),("quantization",quantStr g.selector.adder),
    ("overflow",g.policy.text),("latency",toString g.delay),
    ("use_behavioral_HDL",if g.behavioral then "on" else "off"),("hw_selection",g.resource),
    ("pipelined",if g.pipelined then "on" else "off")]⟩,
   ⟨"out","Outport",[("Port","1")]⟩] ++
   (if g.paths.widen then
     [⟨"bias_unsigned","xbsIndex_r4/Reinterpret",[("force_arith_type","on"),("arith_type","Unsigned"),
      ("force_bin_pt","on"),("bin_pt","0"),("Position","[325 120 365 138]")]⟩,
      ⟨"bias_widen","xbsIndex_r4/Convert",[("arith_type","Unsigned"),("bin_pt","0"),
       ("quantization","Truncate"),("overflow","Wrap"),("latency","0"),
       ("Position","[390 120 430 138]"),("n_bits",toString g.point)]⟩] else []) ++
   (if g.paths.parity then
     [⟨"parity_sign","xbsIndex_r4/Slice",[("mode","Upper Bit Location + Width"),("bit1","0"),
       ("base1","MSB of Input"),("nbits","1"),("boolean_output","off"),("Position","[55 145 95 163]")]⟩,
      ⟨"parity_input","xbsIndex_r4/Concat",[("num_inputs","2"),("Position","[125 145 165 185]")]⟩]
    else []) := by
  obtain ⟨⟨a,b⟩,_,_,_,_,_,_,_,_,_,_⟩ := g
  cases a <;> cases b <;> rfl

theorem wire_inventory (g : Drawing) : g.wires =
  [("in",1,"Reinterpret",1),("Reinterpret",1,"Concat",1),("bit",1,"tweak_op",1),
   ("Constant",1,"tweak_op",2),("tweak_op",1,"Concat",2),("Concat",1,"force1",1),
   ("force1",1,"adder",1),("force2",1,"adder",2),("adder",1,"out",1)] ++
  (if g.paths.widen then [("almost_half",1,"bias_unsigned",1),("bias_unsigned",1,"bias_widen",1),
    ("bias_widen",1,"force2",1)] else [("almost_half",1,"force2",1)]) ++
  (if g.paths.parity then [("Reinterpret",1,"parity_sign",1),("parity_sign",1,"parity_input",1),
    ("Reinterpret",1,"parity_input",2),("parity_input",1,"bit",1)] else [("in",1,"bit",1)]) := rfl

theorem bias_settings (q : Quant) (d n : ℕ) :
    bias q d n =
    if q = .truncate ∨ q = .roundInf then ⟨false,n,0⟩
    else if 53 < d then ⟨true,d,-1⟩ else ⟨false,n,2^d-1⟩ := by
  cases q <;> simp [bias,nativeMode] <;> split_ifs <;> first | rfl | omega

theorem bias_exact (q : Quant) (d n : ℕ) (wide : Bool) (h : d ≤ n) :
    (bias q d n).read wide n = if q = .truncate ∨ q = .roundInf then 0 else 2^d-1 := by
  have hp : (0:ℤ) < 2^d := by positivity
  have hl : (2:ℤ)^d ≤ 2^n := pow_le_pow_right₀ (by decide) h
  have ha : ((2:ℤ)^d-1) % 2^n = 2^d-1 := Int.emod_eq_of_lt (by omega) (by omega)
  have hb : (-1:ℤ) % 2^d = 2^d-1 := by
    calc
      _ = (-1 + (2:ℤ)^d) % 2^d := by simp
      _ = -1 + (2:ℤ)^d := Int.emod_eq_of_lt (by omega) (by omega)
      _ = _ := by omega
  rw [bias_settings]
  split_ifs <;> cases wide <;> simp [Bias.read,ha,hb]

theorem wide_bias_path (c : Configuration) (old : Paths)
    (hd : 53 < chop c.model) (ht : quantizer c.model ≠ .truncate)
    (hi : quantizer c.model ≠ .roundInf) :
    (draw c old).constant = ⟨true,chop c.model,-1⟩ ∧ (draw c old).paths.widen = true := by
  constructor
  · simp [draw,bias_settings,ht,hi,hd]
  · change (installed c.model old).widen = true
    unfold installed
    split
    · rfl
    · rename_i h
      rw [migration_iff] at h
      by_contra hw
      exact h (.inr ⟨ht,hi,hd,by simpa using hw⟩)

theorem truncate_slice (p : ConvertP) (old : Paths) (w x : ℕ) (hw : 0 < w)
    (hq : p.q = .truncate) :
    (mode (quantizer p) (chop p)).select (installed p old).parity w x = some (x % 2) ∧
      SliceValid p w old := by
  simp [quantizer,hq,Mode.select,mode,hw,ne_of_gt hw,SliceValid,parityMode]

private theorem select_parity (p : ConvertP) (old : Paths) (w x : ℕ)
    (hw : 0 < w) (hq : quantizer p = .roundEven ∨ quantizer p = .roundOdd) :
    (mode (quantizer p) (chop p)).select (installed p old).parity w x =
      if SliceValid p w old then some (parityBit w x (chop p)) else none := by
  have hex : chop p = w → ((installed p old).parity = true ↔ extended p old) := by
    intro h
    simp only [installed,extended]
    split <;> rename_i hneed <;> rw [migration_iff] at hneed <;>
      rcases hq with e|e <;> simp [e,h,hw] at hneed <;>
      cases ha : old.parity <;> simp_all
  rcases hq with h|h <;>
    simp only [h,mode,Mode.select,ne_of_gt hw,↓reduceIte,SliceValid,parityMode,parityBit] <;>
    by_cases he : chop p = w
  all_goals
    first
    | have hh := hex he
      simp [hw,he,hh]
    | simp [hw,he]

theorem guard_contract (p : ConvertP) (old : Paths) (w x : ℕ) :
    let m := mode (quantizer p) (chop p)
    ((m.select (installed p old).parity w x).map (gateOne m.gate)) =
      if SliceValid p w old then some (correction (quantizer p) w x (chop p)) else none := by
  dsimp only
  by_cases hw : 0 < w
  · cases h : quantizer p
    case roundEven =>
      have e := select_parity p old w x hw (.inl h)
      rw [h] at e
      rw [e]; split <;> rfl
    case roundOdd =>
      have e := select_parity p old w x hw (.inr h)
      rw [h] at e
      rw [e]; split <;> rfl
    all_goals simp [mode,Mode.select,gateOne,correction,SliceValid,h,parityMode,hw,ne_of_gt hw]
  · simp [Mode.select,show w = 0 by omega,SliceValid]

private theorem adder_contract (p : ConvertP) (old : Paths) (w x : ℕ) (h : Admitted p) :
    let d := chop p
    let q := quantizer p
    let point := p.binPtIn+1
    requant (mode q d).adder
      (ofBits true (w+1) (x*2 + correction q w x d) +
      (bias q d point.toNat).read (installed p old).widen point.toNat)
      point p.binPtOut = unfitted p w x := by
  have hn : chop p ≤ (p.binPtIn+1).toNat := by unfold Admitted at h; unfold chop; omega
  have hn' : ¬p.binPtOut ≥ p.binPtIn+1 := by unfold Admitted at h; omega
  have hd : (p.binPtIn+1-p.binPtOut).toNat = chop p+1 := by
    unfold Admitted at h; unfold chop; omega
  dsimp only
  rw [bias_exact _ _ _ _ hn]
  simp only [requant,hn',↓reduceIte,hd,unfitted]
  cases quantizer p <;> simp [mode,Fixed.round]

theorem eval_exact (c : Configuration) (old : Paths) (v : Option TV) (h : Admitted c.model) :
    (draw c old).eval v = valueAt c.model old v := by
  cases v with
  | none => rfl
  | some v =>
    let p := c.model
    let m := mode (quantizer p) (chop p)
    let sel := m.select (installed p old).parity v.ty.w v.bits
    have hg : sel.map (gateOne m.gate) =
      if SliceValid p v.ty.w old then some (correction (quantizer p) v.ty.w v.bits (chop p))
      else none := guard_contract p old _ _
    have he : (draw c old).eval (some v) =
        (sel.map (gateOne m.gate)).map (fun b =>
          ⟨outputType p,toBits p.nBitsOut (fit p.o true p.nBitsOut
            (requant m.adder (ofBits true (v.ty.w+1) (v.bits*2+b) +
             (bias (quantizer p) (chop p) (p.binPtIn+1).toNat).read
             (installed p old).widen (p.binPtIn+1).toNat) (p.binPtIn+1) p.binPtOut))⟩) := by
      change (sel.bind _) = _
      cases sel <;> rfl
    rw [he,hg]
    change _ = valueAt p old (some v)
    split <;> rename_i hs
    · simp [valueAt,hs,m,adder_contract p old v.ty.w v.bits h,word]
    · simp [valueAt,hs]

theorem tick_exact (c : Configuration) (old : Paths) (x : ℕ → Option TV) (t : ℕ)
    (h : Admitted c.model) :
    (draw c old).tick x t = sample c.model x t old := by
  simp only [Drawing.tick,eval_exact c old _ h,sample]
  change (valueAt c.model old (x t) >>= fun now =>
    if c.model.latency = 0 then pure now else if c.model.latency ≤ t then
      valueAt c.model old (x (t-c.model.latency)) else pure {now with bits := 0}) = _
  cases hv : valueAt c.model old (x t) with
  | none => rfl
  | some v =>
    have ht : v.ty = outputType c.model := by
      cases hx : x t <;> simp [valueAt,hx] at hv
      exact congrArg TV.ty hv.2.symm
    by_cases hz : c.model.latency = 0
    · simp [hz,hv]
    · by_cases hl : c.model.latency ≤ t
      · simp [hz,hl,not_lt.mpr hl]
      · simp [hz,hl,not_le.mp hl,ht]

theorem execution_contract (c : Configuration) (old : Paths) (ins : Streams) (T : ℕ)
    (h : Admitted c.model) :
    execute (draw c old) ins T = specification c.model old ins T := by
  simp [execute,specification,h,show (draw c old).tick (inputAt ins) =
    fun t => sample c.model (inputAt ins) t old from funext fun t => tick_exact c old _ t h]

theorem contract (c : Configuration) (old : Paths) (ins : Streams) (T : ℕ) :
    run c old ins T = specification c.model old ins T := by
  unfold run
  rw [generator_partition]
  split
  · exact execution_contract _ _ _ _ ‹_›
  · simp [specification,‹¬Admitted c.model›]

end Casper.Convert.Family

namespace Casper.Convert.Family.Simulink
open Casper.Simulink Casper.HW

def inputs (c : Configuration) (w : Nat) : Ports := single (signedTy w c.binPtIn)
def outputs (c : Configuration) : Ports := single (outputType c.model)

/-- A rejected drawing or invalid slice cannot deliver a marked word. -/
def decode (c : Configuration) (old : Paths) (w : Nat) (x : Stream (inputs c w))
    (t : Nat) (ys : Streams) : PortFrame (outputs c) :=
  ⟨fun _ => Bridge.unpack (outputType c.model) (Bridge.read ys 0 t),
    if Admitted c.model ∧ SliceValid c.model w old then
      ((sourceEvent c.latency t).map (pulses x)).getD false
    else false⟩

def block (c : Configuration) (old : Paths) (w : Nat) :
    SimulinkBlock (inputs c w) (outputs c) :=
  ⟨fun x t => decode c old w x t (run c old (Bridge.unary x t) t)⟩

theorem spec (c : Configuration) (old : Paths) (w : Nat) :
    Spec (block c old w) (fun x t =>
      decode c old w x t (specification c.model old (Bridge.unary x t) t)) := by
  intro x
  funext t
  exact congrArg (decode c old w x t) (contract c old (Bridge.unary x t) t)

theorem sync (c : Configuration) (old : Paths) (w : Nat)
    (hc : Admitted c.model) (hw : SliceValid c.model w old) :
    SyncContract (block c old w) c.latency := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  simp only [pulses, block, decode, PortFrame.sync, hc, hw, and_self, ↓reduceIte,
    sourceEvent, shift]
  split <;> rfl

end Casper.Convert.Family.Simulink
