import CasperLean.Blocks.SpeadPackProofs

namespace Casper.SpeadPack

/-- Two input streams agree through the current physical clock. -/
def AgreeThrough (x y : Nat → Input) (t : Nat) : Prop :=
  ∀ k, k ≤ t → x k = y k

theorem agree_through_mono {x y : Nat → Input} {t k : Nat}
    (h : AgreeThrough x y t) (hk : k ≤ t) : AgreeThrough x y k := by
  intro j hj
  exact h j (Nat.le_trans hj hk)

theorem delay_causal (d t : Nat) (x y : Nat → Nat)
    (h : ∀ k, k ≤ t → x k = y k) : delay d t x = delay d t y := by
  by_cases hd : d ≤ t
  · simp only [delay, hd, ↓reduceIte]
    exact h (t - d) (Nat.sub_le t d)
  · simp [delay, hd]

theorem delayBool_causal (d t : Nat) (x y : Nat → Bool)
    (h : ∀ k, k ≤ t → x k = y k) : delayBool d t x = delayBool d t y := by
  by_cases hd : d ≤ t
  · simp only [delayBool, hd, ↓reduceIte]
    exact h (t - d) (Nat.sub_le t d)
  · simp [delayBool, hd]

theorem rising_causal (t : Nat) (x y : Nat → Bool)
    (h : ∀ k, k ≤ t → x k = y k) : rising x t = rising y t := by
  simp only [rising, h t (Nat.le_refl t), delayBool_causal 1 t x y h]

theorem payloadValid_causal (c : Config) (x y : Nat → Input) (t : Nat)
    (h : AgreeThrough x y t) : payloadValid c x t = payloadValid c y t := by
  apply delayBool_causal
  intro k hk
  rw [h k hk]

theorem payload_rising_causal (c : Config) (x y : Nat → Input) (t : Nat)
    (h : AgreeThrough x y t) : rising (payloadValid c x) t = rising (payloadValid c y) t := by
  apply rising_causal
  intro k hk
  exact payloadValid_causal c x y k (agree_through_mono h hk)

theorem newSync_causal (x y : Nat → Input) (t : Nat) (s : Control)
    (h : AgreeThrough x y t) : newSync x t s = newSync y t s := by
  have hv : rising (fun k => (x k).valid) t = rising (fun k => (y k).valid) t := by
    apply rising_causal
    intro k hk
    rw [h k hk]
  simp only [newSync, hv]

theorem step_causal (c : Config) (x y : Nat → Input) (t : Nat) (s : Control)
    (h : AgreeThrough x y t) : step c x t s = step c y t s := by
  have hr : (x t).ready = (y t).ready := congrArg Input.ready (h t (Nat.le_refl t))
  have hv : rising (fun k => (x k).valid) t = rising (fun k => (y k).valid) t := by
    apply rising_causal
    intro k hk
    rw [h k hk]
  simp only [step, hr, hv, newSync_causal x y t s h,
    payloadValid_causal c x y t h, payload_rising_causal c x y t h]

/-- The executable state cannot depend on any input after the observed prefix. -/
theorem run_causal (c : Config) (x y : Nat → Input) (t : Nat)
    (h : AgreeThrough x y t) : run c x t = run c y t := by
  revert h
  induction t with
  | zero => intro h; rfl
  | succ t ih =>
    intro h
    have hp : AgreeThrough x y t := agree_through_mono h (by omega)
    simp only [run]
    rw [ih hp]
    exact step_causal c x y t (run c y t) hp

theorem headerLow_causal (c : Config) (x y : Nat → Input) (t i : Nat)
    (h : AgreeThrough x y t) : headerLow c x t i = headerLow c y t i := by
  have hh : ∀ k, k ≤ t → (x k).header i % 2 ^ c.valueBits = (y k).header i % 2 ^ c.valueBits := by
    intro k hk
    rw [h k hk]
  simp only [headerLow,
    delay_causal (headerDelay c i) t _ _ hh, delay_causal (i + 1) t _ _ hh]

/-- A fitting legal word count becomes exactly that count times the evaluated
power-of-two bytes per word, sampled at the same epoch as the other headers.
This includes the padBits = 0 branch, where the source uses the Convert directly. -/
theorem header_four_word_to_bytes (c : Config) (x : Nat → Input) (epoch : Nat)
    (hx : LegalInput c x) (hh : 4 ≤ c.headers)
    (hfit : (x epoch).header 4 < 2 ^ (c.valueBits - c.padBits)) :
    headerLow c x (epoch + 5) 4 = (x epoch).header 4 * 2 ^ c.padBits := by
  rw [header_four_samples_current_epoch,
    assert_header_identity c x hx epoch 4 (by decide) hh,
    narrowed_length_exact c ((x epoch).header 4) hfit]

theorem itemWord_causal (c : Config) (x y : Nat → Input) (t i : Nat)
    (h : AgreeThrough x y t) : itemWord c x t i = itemWord c y t i := by
  simp only [itemWord, headerLow_causal c x y t i h]

theorem mux_causal (c : Config) (x y : Nat → Input) (t selector : Nat)
    (h : AgreeThrough x y t) : mux c x t selector = mux c y t selector := by
  have hd : ∀ k, k ≤ t → (x k).data = (y k).data := by
    intro k hk
    rw [h k hk]
  simp only [mux, itemWord_causal c x y t selector h,
    delay_causal c.payloadDelay t _ _ hd]

theorem busy_causal (c : Config) (x y : Nat → Input) (t : Nat) (s : Control)
    (h : AgreeThrough x y t) : busy c x t s = busy c y t s := by
  simp only [busy, payloadValid_causal c x y t h]

theorem eofCompare_causal (c : Config) (x y : Nat → Input) (t : Nat) (s : Control)
    (h : AgreeThrough x y t) : eofCompare c x t s = eofCompare c y t s := by
  have hh : ∀ k, k ≤ t → (x k).header 4 % 2 ^ c.valueBits = (y k).header 4 % 2 ^ c.valueBits := by
    intro k hk
    rw [h k hk]
  simp only [eofCompare, delay_causal 5 t _ _ hh]

theorem overflowAt_causal (c : Config) (x y : Nat → Input) (t : Nat)
    (h : AgreeThrough x y t) : overflowAt c x t = overflowAt c y t := by
  simp only [overflowAt, run_causal c x y t h,
    busy_causal c x y t (run c y t) h, newSync_causal x y t (run c y t) h]

/-- All four outputs and the origin tag are invariant under arbitrary future changes.
The current input is included because overflow is combinational at the current clock. -/
theorem output_causal (c : Config) (x y : Nat → Input) (t : Nat)
    (h : AgreeThrough x y t) : output c x t = output c y t := by
  cases t with
  | zero => simp only [output, overflowAt_causal c x y 0 h]
  | succ t =>
    have hp : AgreeThrough x y t := agree_through_mono h (by omega)
    simp only [output, run_causal c x y t hp,
      mux_causal c x y t (run c y t).selector hp,
      busy_causal c x y t (run c y t) hp,
      eofCompare_causal c x y t (run c y t) hp,
      overflowAt_causal c x y (t + 1) h]

/-- A finite input prefix determines the whole corresponding output prefix,
regardless of which infinite extension is chosen. -/
theorem executePrefix_causal (c : Config) (x y : Nat → Input) (n : Nat)
    (h : ∀ k, k < n → x k = y k) : executePrefix c x n = executePrefix c y n := by
  funext i
  apply output_causal
  intro k hk
  exact h k (by omega)

/-- Monotonicity needed to embed the fixed 64-bit preamble in a wider Full mux. -/
theorem power_two_mono (a b : Nat) (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  have hp : 0 < 2 ^ (b - a) := Nat.pow_pos (by decide)
  have hm := Nat.mul_le_mul_left (2 ^ a) (show 1 ≤ 2 ^ (b - a) by omega)
  have he : 2 ^ a * 2 ^ (b - a) = 2 ^ b := by
    rw [← Nat.pow_add]
    congr 1
    omega
  simpa only [Nat.mul_one, he] using hm

/-- All six prefix fields fit their fixed 64-bit concatenation. -/
theorem preamble_word_bound (c : Config) : prefixWord c < 2 ^ 64 := by
  have hv : c.version % 256 < 256 := Nat.mod_lt _ (by decide)
  have hi : (c.wordBits - c.valueBits) / 8 % 256 < 256 := Nat.mod_lt _ (by decide)
  have ha : c.valueBits / 8 % 256 < 256 := Nat.mod_lt _ (by decide)
  have hh : c.headers % 65536 < 65536 := Nat.mod_lt _ (by decide)
  change 83 * 72057594037927936 +
    ((c.version % 256) * 281474976710656 +
      (((c.wordBits - c.valueBits) / 8 % 256) * 1099511627776 +
        ((c.valueBits / 8 % 256) * 4294967296 + c.headers % 65536))) <
    18446744073709551616
  omega

theorem preamble_word_assert_identity (c : Config) (hc : Encodable c) :
    prefixWord c % 2 ^ c.wordBits = prefixWord c := by
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (preamble_word_bound c)
    (power_two_mono 64 c.wordBits hc.1))

/-- Even the out-of-range lookup's zero fallback fits a positive unsigned width. -/
theorem list_lookup_bound (xs : List Nat) (bound index : Nat)
    (hb : 0 < bound) (h : ∀ value ∈ xs, value < bound) :
    xs[index]?.getD 0 < bound := by
  induction index generalizing xs with
  | zero =>
    cases xs with
    | nil => exact hb
    | cons value tail => exact h value (by simp)
  | succ index ih =>
    cases xs with
    | nil => exact hb
    | cons value tail =>
      change tail[index]?.getD 0 < bound
      apply ih
      intro entry he
      exact h entry (by simp [he])

/-- The high ID field and narrowed low field fit M bits before Assert18.
No final wrap is needed to make a well-typed item fit. -/
theorem item_word_bound (c : Config) (x : Nat → Input) (t i : Nat)
    (hc : Encodable c) : itemWord c x t i < 2 ^ c.wordBits := by
  rcases hc with ⟨hword, hheaders, hcounter, hpad, hvalue, hm8, hl8,
    hid8, haddr8, hversion, hcount, hids⟩
  let id := c.headerIds[i - 1]?.getD 0
  have hi : id < 2 ^ (c.wordBits - c.valueBits) :=
    list_lookup_bound c.headerIds (2 ^ (c.wordBits - c.valueBits)) (i - 1)
      (Nat.pow_pos (by decide)) hids
  have hl := header_low_bound c x t i (Nat.le_of_lt hpad)
  have hm := Nat.mul_le_mul_right (2 ^ c.valueBits)
    (show id + 1 ≤ 2 ^ (c.wordBits - c.valueBits) by omega)
  have he : 2 ^ (c.wordBits - c.valueBits) * 2 ^ c.valueBits = 2 ^ c.wordBits := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hb : id * 2 ^ c.valueBits + headerLow c x t i < (id + 1) * 2 ^ c.valueBits := by
    rw [Nat.add_mul]
    simp only [Nat.one_mul]
    omega
  rw [he] at hm
  exact Nat.lt_of_lt_of_le hb hm

theorem item_word_assert_identity (c : Config) (x : Nat → Input) (t i : Nat)
    (hc : Encodable c) : itemWord c x t i % 2 ^ c.wordBits = itemWord c x t i :=
  Nat.mod_eq_of_lt (item_word_bound c x t i hc)

/-- Every selected source word is already within the asserted output type. -/
theorem mux_word_bound (c : Config) (x : Nat → Input) (t selector : Nat)
    (hc : Encodable c) (hx : LegalInput c x) :
    (mux c x t selector).value < 2 ^ c.wordBits := by
  by_cases hz : selector = 0
  · simp only [mux, hz, ↓reduceIte]
    exact Nat.lt_of_lt_of_le (preamble_word_bound c) (power_two_mono 64 c.wordBits hc.1)
  · by_cases hh : selector ≤ c.headers
    · simp only [mux, hz, hh, ↓reduceIte]
      exact item_word_bound c x t selector hc
    · simp only [mux, hz, hh, ↓reduceIte]
      unfold delay
      split
      · exact (hx (t - c.payloadDelay)).1
      · exact Nat.pow_pos (by decide)

/-- The total model's final modulo is inactive on the actual Assert-domain:
this bridge prevents that totalization from hiding a packing overflow. -/
theorem output_assert_identity (c : Config) (x : Nat → Input) (t : Nat)
    (hc : Encodable c) (hx : LegalInput c x) :
    (output c x (t + 1)).data = (mux c x t (run c x t).selector).value := by
  simp only [output]
  exact Nat.mod_eq_of_lt (mux_word_bound c x t (run c x t).selector hc hx)

end Casper.SpeadPack
