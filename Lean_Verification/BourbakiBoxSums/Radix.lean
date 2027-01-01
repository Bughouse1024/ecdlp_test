import BourbakiBoxSums.Equation17

/-!
# The odd radix and its logarithmic bound

For positive `m`, `manuscriptRadix r m` is the least odd natural number `L`
satisfying `r < L^m`.  The definition is a mathematical specification using
`Nat.find`; it is not yet a verified binary-search implementation.  We prove
its defining property, an explicit upper bound, and the logarithmic estimate
needed by equation (17).
-/

namespace BourbakiBoxSums

set_option maxHeartbeats 800000

open Filter
open scoped Topology

/-- The explicit odd witness `2⌈r^(1/m)⌉+1` satisfies `r < L^m`. -/
lemma odd_radix_witness (r m : ℕ) (hm : 0 < m) :
    Odd (2 * ⌈(r : ℝ) ^ (1 / (m : ℝ))⌉₊ + 1) ∧
      r < (2 * ⌈(r : ℝ) ^ (1 / (m : ℝ))⌉₊ + 1) ^ m := by
  let a := ⌈(r : ℝ) ^ (1 / (m : ℝ))⌉₊
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hroot0 : (0 : ℝ) ≤ (r : ℝ) ^ (1 / (m : ℝ)) := Real.rpow_nonneg hr0 _
  have hrootpow : ((r : ℝ) ^ (1 / (m : ℝ))) ^ m = (r : ℝ) := by
    rw [one_div, Real.rpow_inv_natCast_pow hr0 (Nat.ne_of_gt hm)]
  have hbase : (r : ℝ) ^ (1 / (m : ℝ)) < ((2 * a + 1 : ℕ) : ℝ) := by
    have ha := Nat.le_ceil ((r : ℝ) ^ (1 / (m : ℝ)))
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith
  have hpow : (r : ℝ) < ((2 * a + 1 : ℕ) : ℝ) ^ m := by
    rw [← hrootpow]
    exact pow_lt_pow_left₀ hbase hroot0 (Nat.ne_of_gt hm)
  refine ⟨⟨a, by ring⟩, ?_⟩
  exact_mod_cast hpow

lemma exists_odd_radix (r m : ℕ) (hm : 0 < m) :
    ∃ L : ℕ, Odd L ∧ r < L ^ m :=
  ⟨_, odd_radix_witness r m hm⟩

/-- The least odd integer whose `m`th power exceeds `r`. -/
noncomputable def manuscriptRadix (r m : ℕ) : ℕ :=
  if hm : 0 < m then Nat.find (exists_odd_radix r m hm) else 1

lemma manuscriptRadix_spec (r m : ℕ) (hm : 0 < m) :
    Odd (manuscriptRadix r m) ∧ r < manuscriptRadix r m ^ m := by
  simp only [manuscriptRadix, hm, dite_true]
  exact Nat.find_spec (p := fun L : ℕ => Odd L ∧ r < L ^ m)
    (exists_odd_radix r m hm)

lemma manuscriptRadix_pos (r m : ℕ) (hm : 0 < m) : 0 < manuscriptRadix r m := by
  obtain ⟨k, hk⟩ := (manuscriptRadix_spec r m hm).1
  omega

lemma manuscriptRadix_power_gt (r m : ℕ) (hm : 0 < m) :
    r < manuscriptRadix r m ^ m :=
  (manuscriptRadix_spec r m hm).2

lemma manuscriptRadix_le (r m : ℕ) (hm : 0 < m) :
    manuscriptRadix r m ≤ 2 * ⌈(r : ℝ) ^ (1 / (m : ℝ))⌉₊ + 3 := by
  simp only [manuscriptRadix, hm, dite_true]
  exact (Nat.find_le (odd_radix_witness r m hm)).trans (by omega)

/-- An upper bound near `r^(1/m)` controls the logarithm with an offset. -/
lemma logb_radix_le_add {r b m L : ℕ} {c : ℝ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hL : 0 < L) (hupper : L ≤ 2 * ⌈(r : ℝ) ^ (1 / (m : ℝ))⌉₊ + 3)
    (hc : 0 ≤ c) (hlogr : Real.logb 2 (r : ℝ) ≤ (b : ℝ) + c) :
    Real.logb 2 (L : ℝ) ≤ (3 + c) * (1 + (b : ℝ) / (m : ℝ)) := by
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hroot0 : (0 : ℝ) ≤ (r : ℝ) ^ (1 / (m : ℝ)) :=
    Real.rpow_nonneg hrpos.le _
  have hroot1 : (1 : ℝ) ≤ (r : ℝ) ^ (1 / (m : ℝ)) := by
    calc
      (1 : ℝ) = 1 ^ (1 / (m : ℝ)) := (Real.one_rpow _).symm
      _ ≤ (r : ℝ) ^ (1 / (m : ℝ)) :=
        Real.rpow_le_rpow zero_le_one hrR (div_nonneg zero_le_one hmR.le)
  have hrootpos : (0 : ℝ) < (r : ℝ) ^ (1 / (m : ℝ)) := by linarith
  have hupperR : (L : ℝ) ≤
      2 * (⌈(r : ℝ) ^ (1 / (m : ℝ))⌉₊ : ℝ) + 3 := by exact_mod_cast hupper
  have hceil := Nat.ceil_lt_add_one hroot0
  have hL7 : (L : ℝ) ≤ 7 * (r : ℝ) ^ (1 / (m : ℝ)) := by nlinarith
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hlog := Real.logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num) hLR hL7
  rw [Real.logb_mul (by norm_num) hrootpos.ne',
    Real.logb_rpow_eq_mul_logb_of_pos hrpos] at hlog
  have hlog7 : Real.logb 2 (7 : ℝ) ≤ 3 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
    norm_num [Real.rpow_natCast]
  have hdiv : (1 / (m : ℝ)) * Real.logb 2 (r : ℝ) ≤
      ((b : ℝ) + c) / (m : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlogr (div_nonneg zero_le_one hmR.le)
    calc
      (1 / (m : ℝ)) * Real.logb 2 (r : ℝ) ≤ (1 / (m : ℝ)) * ((b : ℝ) + c) := h
      _ = ((b : ℝ) + c) / (m : ℝ) := by ring
  have hbdiv : (0 : ℝ) ≤ (b : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg b) hmR.le
  have hcdiv : c / (m : ℝ) ≤ c := by
    rw [div_le_iff₀ hmR]
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hm1R)]
  have hcb : 0 ≤ c * ((b : ℝ) / (m : ℝ)) := mul_nonneg hc hbdiv
  calc
    Real.logb 2 (L : ℝ) ≤ Real.logb 2 7 + (1 / (m : ℝ)) * Real.logb 2 (r : ℝ) := hlog
    _ ≤ 3 + ((b : ℝ) + c) / (m : ℝ) := add_le_add hlog7 hdiv
    _ = 3 + (b : ℝ) / (m : ℝ) + c / (m : ℝ) := by ring
    _ ≤ 3 + c + (b : ℝ) / (m : ℝ) := by linarith
    _ ≤ (3 + c) * (1 + (b : ℝ) / (m : ℝ)) := by nlinarith

/-- The zero-offset form used by the first parameter calculation. -/
lemma logb_radix_le_three {r b m L : ℕ} (hr : 1 ≤ r) (hm : 0 < m)
    (hL : 0 < L) (hupper : L ≤ 2 * ⌈(r : ℝ) ^ (1 / (m : ℝ))⌉₊ + 3)
    (hlogr : Real.logb 2 (r : ℝ) ≤ (b : ℝ)) :
    Real.logb 2 (L : ℝ) ≤ 3 * (1 + (b : ℝ) / (m : ℝ)) := by
  simpa using logb_radix_le_add (c := 0) hr (by omega) hL hupper (le_refl 0)
    (by simpa using hlogr)

/-- The manuscript's least odd radix satisfies the same explicit bound. -/
theorem manuscriptRadix_logBound {r b m : ℕ} (hr : 1 ≤ r) (hm : 0 < m)
    (hlogr : Real.logb 2 (r : ℝ) ≤ (b : ℝ)) :
    Real.logb 2 (manuscriptRadix r m : ℝ) ≤ 3 * (1 + (b : ℝ) / (m : ℝ)) :=
  logb_radix_le_three hr hm (manuscriptRadix_pos r m hm)
    (manuscriptRadix_le r m hm) hlogr

/-- Package the radix estimate for every input bit length and legal `m`. -/
theorem radixLogBound_manuscript (r : ℕ → ℕ) (hr : ∀ b, 1 ≤ r b)
    (hlogr : ∀ b, Real.logb 2 (r b : ℝ) ≤ (b : ℝ)) :
    RadixLogBound (fun b m => manuscriptRadix (r b) m) 3 := by
  intro b m hm
  exact manuscriptRadix_logBound (hr b) (by omega) (hlogr b)

/-- The least odd radix with a general logarithmic offset. -/
theorem manuscriptRadix_logBound_add {r b m : ℕ} {c : ℝ} (hr : 1 ≤ r)
    (hm : 1 ≤ m) (hc : 0 ≤ c)
    (hlogr : Real.logb 2 (r : ℝ) ≤ (b : ℝ) + c) :
    Real.logb 2 (manuscriptRadix r m : ℝ) ≤
      (3 + c) * (1 + (b : ℝ) / (m : ℝ)) :=
  logb_radix_le_add hr hm (manuscriptRadix_pos r m (by omega))
    (manuscriptRadix_le r m (by omega)) hc hlogr

/-- Hasse's inequality in the form `r < 2p` gives a one-bit offset. -/
lemma logb_order_le_ceil_add_one {r p : ℕ} (hr : 0 < r) (hp : 0 < p)
    (hHasse : r < 2 * p) :
    Real.logb 2 (r : ℝ) ≤ (⌈Real.logb 2 (p : ℝ)⌉₊ : ℝ) + 1 := by
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hltR : (r : ℝ) < ((2 * p : ℕ) : ℝ) := by exact_mod_cast hHasse
  have hlt := Real.logb_lt_logb (b := (2 : ℝ)) (by norm_num) hrR hltR
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hlt
  rw [Real.logb_mul (by norm_num) hpR.ne',
    Real.logb_self_eq_one (by norm_num)] at hlt
  have hpceil := Nat.le_ceil (Real.logb 2 (p : ℝ))
  linarith

/-- The actual Hasse/bit-length hypotheses give radix constant `4`. -/
theorem radixLogBound_manuscript_hasse (r p : ℕ → ℕ) (hr : ∀ b, 1 ≤ r b)
    (hp : ∀ b, 0 < p b) (hHasse : ∀ b, r b < 2 * p b)
    (hb : ∀ b, b = ⌈Real.logb 2 (p b : ℝ)⌉₊) :
    RadixLogBound (fun b m => manuscriptRadix (r b) m) 4 := by
  intro b m hm
  have hlog : Real.logb 2 (r b : ℝ) ≤ (b : ℝ) + 1 := by
    calc
      Real.logb 2 (r b : ℝ) ≤ (⌈Real.logb 2 (p b : ℝ)⌉₊ : ℝ) + 1 :=
        logb_order_le_ceil_add_one (by have := hr b; omega) (hp b) (hHasse b)
      _ = (b : ℝ) + 1 := congrArg (fun n : ℕ => (n : ℝ) + 1) (hb b).symm
  have h := manuscriptRadix_logBound_add (r := r b) (b := b) (m := m) (c := 1)
    (hr b) (by omega) zero_le_one hlog
  have h31 : (3 : ℝ) + 1 = 4 := by norm_num
  rw [h31] at h
  exact h

/-- Equation (17) with the manuscript radix yields the final exponential bound. -/
theorem exists_exp_twoThirds_of_rawEquation17Bound_manuscriptRadix
    {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ} {K : ℕ}
    (hraw : RawEquation17Bound T (fun b m => manuscriptRadix (r b) m) K)
    (hT : ∀ b m : ℕ, 30 ≤ m → 0 < T b m)
    (hr : ∀ b, 1 ≤ r b)
    (hlogr : ∀ b, Real.logb 2 (r b : ℝ) ≤ (b : ℝ)) :
    ∃ D : ℝ, ∀ᶠ b : ℕ in atTop,
      (T b (cubeParameterNat b) : ℝ) ≤
        2 ^ (D * (b : ℝ) ^ (2 / 3 : ℝ)) :=
  exists_exp_twoThirds_of_rawEquation17Bound hraw hT
    (fun b m hm => manuscriptRadix_pos (r b) m (by omega))
    (radixLogBound_manuscript r hr hlogr)

/-- The raw equation-(17) bound under the manuscript's Hasse conventions. -/
theorem exists_exp_twoThirds_of_rawEquation17Bound_hasse
    {T : ℕ → ℕ → ℕ} {r p : ℕ → ℕ} {K : ℕ}
    (hraw : RawEquation17Bound T (fun b m => manuscriptRadix (r b) m) K)
    (hT : ∀ b m : ℕ, 30 ≤ m → 0 < T b m)
    (hr : ∀ b, 1 ≤ r b) (hp : ∀ b, 0 < p b)
    (hHasse : ∀ b, r b < 2 * p b)
    (hb : ∀ b, b = ⌈Real.logb 2 (p b : ℝ)⌉₊) :
    ∃ D : ℝ, ∀ᶠ b : ℕ in atTop,
      (T b (cubeParameterNat b) : ℝ) ≤
        2 ^ (D * (b : ℝ) ^ (2 / 3 : ℝ)) :=
  exists_exp_twoThirds_of_rawEquation17Bound hraw hT
    (fun b m hm => manuscriptRadix_pos (r b) m (by omega))
    (radixLogBound_manuscript_hasse r p hr hp hHasse hb)

end BourbakiBoxSums
