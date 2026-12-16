import CasperLean.Core.Ports
import CasperLean.Fixed.DelayComplex.Lifecycle

namespace Casper.Fixed.DelayComplex

/-- The two saved references target a library template with legacy bindings. -/
structure Template where
  sid : Nat
  maskValues : List (String × String)
  ports : List Nat
  bindings : List (String × String)

def savedBram : Template :=
  ⟨103,[("DelayLen","4"),("bram_latency","2"),("use_dsp48","off"),("async","off")],
    [1,1],[("cnt_to","DelayLen - bram_latency - 1"),("n_bits","2"),("depth","4"),
    ("latency","bram_latency")]⟩

def savedSlr : Template := ⟨114,[("DelayLen","0"),("async","off")],[],[]⟩

def savedLinks : List (Nat × String × String) :=
  [(243,"c_to_ri","casper_library_misc/c_to_ri"), (244,"delay1","$bdroot/delay_bram"),
   (245,"delay2","$bdroot/delay_bram"), (246,"ri_to_c","casper_library_misc/ri_to_c")]

theorem templates :
    savedBram = ⟨103,[("DelayLen","4"),("bram_latency","2"),("use_dsp48","off"),("async","off")],
      [1,1],[("cnt_to","DelayLen - bram_latency - 1"),("n_bits","2"),("depth","4"),
      ("latency","bram_latency")]⟩ ∧
    savedSlr = ⟨114,[("DelayLen","0"),("async","off")],[],[]⟩ ∧
    savedLinks = [(243,"c_to_ri","casper_library_misc/c_to_ri"),(244,"delay1","$bdroot/delay_bram"),
      (245,"delay2","$bdroot/delay_bram"),(246,"ri_to_c","casper_library_misc/ri_to_c")] ∧
    generatedWires ⟨6,18,17,true,3⟩ ⟨"In1","Out1"⟩ =
      [("In1",1,"c_to_ri",1),("ri_to_c",1,"Out1",1),("c_to_ri",1,"delay1",1),
       ("delay1",1,"ri_to_c",1),("c_to_ri",2,"delay2",1),("delay2",1,"ri_to_c",2)] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem complete (h : Hash) (lib : Bool) (a : Args) (p : Config) (s : State)
    (hr : resolve a = .draw p)
    (hit : cached h s.cache a p = true → Ready p s)
    (miss : cached h s.cache a p = false → Coherent h a p s.re ∧ Coherent h a p s.im)
    (x : Input) (t : Nat) :
    run (init h lib "delay_complex" a s none).2.diagram x t =
      some ⟨p.bits+p.bits, if t < p.depth then 0 else
        (x (t-p.depth)).payload / 2^((x (t-p.depth)).bits-p.bits) % 2^p.bits * 2^p.bits +
        (x (t-p.depth)).payload % 2^p.bits⟩ := by
  have ready : Ready p (init h lib "delay_complex" a s none).2 := by
    cases hc : cached h s.cache a p with
    | true =>
      rw [hit_retains h lib a p s none hr hc]
      exact hit hc
    | false =>
      rw [miss_redraw h lib a p s hr hc]
      exact delivered h lib a p s (miss hc).1 (miss hc).2
  obtain ⟨dr,di,eq⟩ := ready
  rw [eq]
  exact cycle p (resolved_legal a p hr) _ dr di x t

theorem bypass_now (h : Hash) (lib : Bool) (a : Args) (p : Config) (s : State)
    (hz : p.depth = 0) (x : Input) (t : Nat) :
    run (redraw h lib a p s).diagram x t =
      some ⟨p.bits+p.bits, (x t).payload / 2^((x t).bits-p.bits) % 2^p.bits * 2^p.bits +
        (x t).payload % 2^p.bits⟩ := by
  rw [bypass_redraw h lib a p s hz]
  simp [run, joinWord, splitWord]

theorem startup (p : Config) (hp : Legal p) (s : State) (hs : Ready p s)
    (x : Input) (t : Nat) (ht : t < p.depth) :
    run s.diagram x t = some ⟨p.bits+p.bits,0⟩ := by
  obtain ⟨dr,di,eq⟩ := hs
  rw [eq, cycle p hp, ite_eq_left ht]

theorem fields (n r i : Nat) (hr : r < 2^n) (hi : i < 2^n) :
    r*2^n+i < 2^(n+n) ∧ (r*2^n+i)/2^n = r ∧ (r*2^n+i)%2^n = i := by
  have hm := Nat.mul_le_mul_right (2^n) (show r+1 ≤ 2^n by omega)
  rw [Nat.succ_mul] at hm
  rw [Nat.pow_add, Nat.mul_comm r, Nat.mul_add_div (Nat.two_pow_pos n),
    Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi]
  rw [Nat.mul_comm r] at hm
  omega

theorem numerical (p : Config) (hp : Legal p) (s : State) (hs : Ready p s)
    (x : Input) (t : Nat) (ht : p.depth ≤ t) :
    ∃ out, run s.diagram x t = some out ∧ out.bits = p.bits+p.bits ∧
      out.payload < 2^out.bits ∧ out.payload / 2^p.bits =
        (x (t-p.depth)).payload / 2^((x (t-p.depth)).bits-p.bits) % 2^p.bits ∧
      out.payload % 2^p.bits = (x (t-p.depth)).payload % 2^p.bits := by
  obtain ⟨dr,di,eq⟩ := hs
  rw [eq, cycle p hp, ite_eq_right (Nat.not_lt.mpr ht)]
  exact ⟨_,rfl,rfl, fields _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.mod_lt _ (Nat.two_pow_pos _))⟩

theorem packed_delay (p : Config) (hp : Legal p) (s : State) (hs : Ready p s)
    (x : Input) (t : Nat) (ht : p.depth ≤ t)
    (hw : (x (t-p.depth)).bits = p.bits+p.bits)
    (hv : (x (t-p.depth)).payload < 2^(p.bits+p.bits)) :
    run s.diagram x t = some (x (t-p.depth)) := by
  obtain ⟨dr,di,eq⟩ := hs
  rw [eq, cycle p hp, ite_eq_right (Nat.not_lt.mpr ht), hw, Nat.add_sub_cancel]
  rw [Nat.pow_add] at hv
  rw [Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hv),
      Nat.div_add_mod' _ _]
  rw [← hw]

theorem productive (h : Hash) (lib : Bool) (a : Args) (p : Config) (s : State)
    (hr : resolve a = .draw p) (x : Input) (t : Nat) :
    ∃ v, run (init h lib "delay_complex" a
      { s with cache := empty, re := none, im := none } none).2.diagram x t =
        some ⟨p.bits+p.bits,v⟩ := by
  obtain ⟨dr,di,eq⟩ := (fresh h lib a p s hr).2
  rw [eq, cycle p (resolved_legal a p hr)]
  exact ⟨_,rfl⟩

theorem exact_ring_run (l n : Nat) (bp : Int) (io : Ports) (dr di : Bool)
    (hl : 1 ≤ l) (hd : l+2 ≤ 2^53) (x : Input) (t : Nat) :
    let p : Config := ⟨l+2,n,bp,true,l⟩
    resolve (callback (.num .double (l+2 : Nat)) (.num .double n) (.num .double bp)
      (.num .double 1) (.num .double l)) = .draw p ∧
    address (p.depth-p.latency-1) (2^width p.depth) t = t % 2 ∧
    run (drawing p io (core p dr) (core p di)) x (t+(l+2)) =
      some ⟨n+n, (x t).payload / 2^((x t).bits-n) % 2^n * 2^n + (x t).payload % 2^n⟩ := by
  intro p
  have hp : Legal p := by simp [Legal, p, hl, hd]
  refine ⟨?_,?_,?_⟩
  · rw [callback_resolved]
    change check _ _ true _ _ = _
    rw [bram_dispatch _ _ _ (l+2) l _ (by simp [natural,integer]; omega) (by simp [natural,integer]) (by omega)]
    simp [hl, hd, p]
  · rw [(address_safe p.depth p.latency t (by simp [p])).1]
    simp [p]
  · rw [cycle p hp]
    simp [p]; omega

theorem two_mode_bypass (b : Bool) (l : Value) (n : Nat) (bp : Int)
    (h : Hash) (lib : Bool) (s : State) (x : Input) (t : Nat) :
    let a := callback (.num .double 0) (.num .double n) (.num .double bp) (.logical b) l
    let result := init h lib "delay_complex" a { s with cache := empty } none
    result.1 = .saved ∧ result.2.re = none ∧ result.2.im = none ∧
      run result.2.diagram x t =
        some ⟨n+n,(x t).payload / 2^((x t).bits-n) % 2^n * 2^n + (x t).payload % 2^n⟩ := by
  intro a result
  have hr : resolve a = .draw ⟨0,n,bp,b,0⟩ := by
    change (match natural (.num .double n), some bp, integer (.logical b) with
        | some k, some q, some u => check (.num .double 0) l (u != 0) k q
        | _, _, _ => Edit.external) = _
    cases b <;> simp [integer, natural, check]
  unfold result
  rw [miss_redraw _ _ _ _ _ hr (by rfl)]
  refine ⟨rfl,?_,?_,bypass_now _ _ _ _ _ rfl x t⟩ <;>
    rw [bypass_redraw _ _ _ _ _ rfl]

theorem above_power_core (k l n : Nat) (bp : Int) (dsp : Bool) (hk : 1 ≤ k) :
    let p : Config := ⟨2^k+1,n,bp,true,l⟩
    (core p dsp).nodes =
      [.din,.constant true,.counter (k+1) (2^k+1-l-1) dsp dsp (!dsp),
       .readBeforeWrite (2^(k+1)) l,.dout] ∧
      2^k < p.depth ∧ p.depth ≤ 2^(k+1) := by
  intro p
  have hw : width p.depth = k+1 := by
    simp only [p, width_above, Nat.max_eq_right (show 2 ≤ k+1 by omega)]
  have hcap := (width_bounds p.depth).2
  rw [hw] at hcap
  rw [bram_core p rfl, hw]
  exact ⟨rfl, Nat.lt_succ_self _, hcap⟩

theorem nonidentity :
    let p : Config := ⟨1,2,-1,false,0⟩
    let g := drawing p ⟨"In1","Out1"⟩ (core p false) (core p false)
    let x : Input := fun s => ⟨4,9+s⟩
    run g x 0 = some ⟨4,0⟩ ∧ run g x 1 = some ⟨4,9⟩ ∧ run g x 2 = some ⟨4,10⟩ := by
  decide

end Casper.Fixed.DelayComplex

namespace Casper.Fixed.DelayComplex
namespace Simulink
open Casper.Simulink

def inputs (p : Config) : Casper.Simulink.Ports := single (packed (p.bits + p.bits))
def outputs (p : Config) : Casper.Simulink.Ports := inputs p

variable (p : Config)

def encode (x : Casper.Simulink.Stream (inputs p)) : Input :=
  fun t => ⟨p.bits + p.bits, ((x t).data ()).toNat⟩

def decode (x : Casper.Simulink.Stream (inputs p)) (t : Nat) (y : Option Word) :
    PortFrame (outputs p) :=
  ⟨fun _ => BitVec.ofNat _ ((y.map Word.payload).getD 0),
    Casper.Simulink.shift p.depth false (pulses x) t⟩

variable (h : Hash) (lib : Bool) (a : Args) (s : State)

def block : SimulinkBlock (inputs p) (outputs p) :=
  ⟨fun x t => decode p x t (run (init h lib "delay_complex" a s none).2.diagram (encode p x) t)⟩

/-- On a coherent drawing, both halves of a full-width word arrive together. -/
theorem spec (hr : resolve a = .draw p)
    (hit : cached h s.cache a p = true → Ready p s)
    (miss : cached h s.cache a p = false → Coherent h a p s.re ∧ Coherent h a p s.im) :
    Spec (block p h lib a s) (fun x t =>
      ⟨fun _ => Casper.Simulink.shift p.depth 0 (fun k => (x k).data ()) t,
        Casper.Simulink.shift p.depth false (pulses x) t⟩) := by
  intro x
  funext t
  change (decode p x t (run (init h lib "delay_complex" a s none).2.diagram (encode p x) t)) = _
  rw [complete h lib a p s hr hit miss]
  simp only [decode, Option.map_some, Option.getD_some, encode, Nat.add_sub_cancel]
  by_cases ht : p.depth ≤ t
  · have hv : ((x (t - p.depth)).data ()).toNat < 2 ^ (p.bits + p.bits) :=
      ((x (t - p.depth)).data ()).isLt
    rw [Nat.pow_add] at hv
    rw [ite_eq_right (Nat.not_lt.mpr ht),
      Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hv), Nat.div_add_mod']
    simp [Casper.Simulink.shift, ht, inputs, outputs, single, bus, packed]
  · simp [Casper.Simulink.shift, ht, Nat.lt_of_not_ge ht, inputs, outputs, single, bus, packed]

theorem sync (hr : resolve a = .draw p)
    (hit : cached h s.cache a p = true → Ready p s)
    (miss : cached h s.cache a p = false → Coherent h a p s.re ∧ Coherent h a p s.im) :
    SyncContract (block p h lib a s) p.depth := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec p h lib a s hr hit miss x]
  rfl

end Simulink
end Casper.Fixed.DelayComplex
