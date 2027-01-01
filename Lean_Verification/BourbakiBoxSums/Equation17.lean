import BourbakiBoxSums.SubexponentialCost

/-!
# The raw power-product form of equation (17)

This module connects a natural-number operation-count bound to the logarithmic
interface in `SubexponentialCost`.  The raw bound and the radix estimate remain
explicit hypotheses.  No box-sum or LLL implementation is supplied here.
-/

namespace BourbakiBoxSums

open Filter
open scoped Topology

/-- The integral cube-root parameter used by an actual algorithm. -/
noncomputable def cubeParameterNat (b : ℕ) : ℕ :=
  max 30 ⌈(b : ℝ) ^ (1 / 3 : ℝ)⌉₊

lemma cubeParameterNat_cast (b : ℕ) :
    (cubeParameterNat b : ℝ) = cubeParameter (b : ℝ) := by
  simp [cubeParameterNat, cubeParameter]

lemma cubeParameterNat_lower (b : ℕ) : 30 ≤ cubeParameterNat b := by
  exact le_max_left _ _

lemma auxiliarySize_natCast (b : ℕ) :
    ((b + cubeParameterNat b + 2 : ℕ) : ℝ) = auxiliarySize (b : ℝ) := by
  rw [Nat.cast_add, Nat.cast_add, cubeParameterNat_cast]
  rfl

/--
The power-product bound in equation (17).  All operations inside the bound are
natural-number operations, so this can be compared directly with an exact step
count without real-valued rounding.
-/
def RawEquation17Bound (T L : ℕ → ℕ → ℕ) (K : ℕ) : Prop :=
  ∀ b m : ℕ, 30 ≤ m →
    T b m ≤ 2 ^ (K * m ^ 2) * L b m ^ 12 * (b + m + 2) ^ (K * m)

/-- The logarithmic radix estimate used before the cube-root substitution. -/
def RadixLogBound (L : ℕ → ℕ → ℕ) (C : ℝ) : Prop :=
  ∀ b m : ℕ, 30 ≤ m →
    Real.logb 2 (L b m : ℝ) ≤ C * (1 + (b : ℝ) / (m : ℝ))

/-- Take logarithms in the raw equation-(17) bound. -/
theorem equation17LogBound_of_raw {T L : ℕ → ℕ → ℕ} {K : ℕ} {C : ℝ}
    (hraw : RawEquation17Bound T L K)
    (hT : ∀ b m : ℕ, 30 ≤ m → 0 < T b m)
    (hL : ∀ b m : ℕ, 30 ≤ m → 0 < L b m)
    (hradix : RadixLogBound L C) :
    Equation17LogBound (fun b => T b (cubeParameterNat b)) K (12 * C) := by
  filter_upwards [] with b
  let m := cubeParameterNat b
  have hm : 30 ≤ m := cubeParameterNat_lower b
  have hm0 : 0 < m := by omega
  have hTb : 0 < T b m := hT b m hm
  have hLb : 0 < L b m := hL b m hm
  have hBb : 0 < b + m + 2 := by omega
  have hTR : (0 : ℝ) < (T b m : ℝ) := by exact_mod_cast hTb
  have hLR : (0 : ℝ) < (L b m : ℝ) := by exact_mod_cast hLb
  have hBR : (0 : ℝ) < ((b + m + 2 : ℕ) : ℝ) := by exact_mod_cast hBb
  have hbound : (T b m : ℝ) ≤
      (2 : ℝ) ^ (K * m ^ 2) * (L b m : ℝ) ^ 12 *
        ((b + m + 2 : ℕ) : ℝ) ^ (K * m) := by
    exact_mod_cast hraw b m hm
  have hlog := Real.logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num) hTR hbound
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have hp₂ : (0 : ℝ) < (2 : ℝ) ^ (K * m ^ 2) := pow_pos h₂ _
  have hpL : (0 : ℝ) < (L b m : ℝ) ^ 12 := pow_pos hLR _
  have hpB : (0 : ℝ) < ((b + m + 2 : ℕ) : ℝ) ^ (K * m) := pow_pos hBR _
  rw [Real.logb_mul (mul_ne_zero hp₂.ne' hpL.ne') hpB.ne',
    Real.logb_mul hp₂.ne' hpL.ne', Real.logb_pow, Real.logb_pow,
    Real.logb_pow] at hlog
  norm_num only [Real.logb_self_eq_one, mul_one] at hlog
  have hr := hradix b m hm
  have hmul := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 12)
  refine ⟨Real.logb_nonneg (b := (2 : ℝ)) (by norm_num) (by exact_mod_cast hTb), ?_⟩
  rw [← cubeParameterNat_cast b, ← auxiliarySize_natCast b]
  change Real.logb 2 (T b m : ℝ) ≤
    (K : ℝ) * (m : ℝ) ^ 2 + (12 * C) * (1 + (b : ℝ) / (m : ℝ)) +
      (K : ℝ) * ((m : ℝ) * Real.logb 2 ((b + m + 2 : ℕ) : ℝ))
  norm_num only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hlog ⊢
  nlinarith

/-- The final exponential bound directly from the raw power-product form. -/
theorem exists_exp_twoThirds_of_rawEquation17Bound
    {T L : ℕ → ℕ → ℕ} {K : ℕ} {C : ℝ}
    (hraw : RawEquation17Bound T L K)
    (hT : ∀ b m : ℕ, 30 ≤ m → 0 < T b m)
    (hL : ∀ b m : ℕ, 30 ≤ m → 0 < L b m)
    (hradix : RadixLogBound L C) :
    ∃ D : ℝ, ∀ᶠ b : ℕ in atTop,
      (T b (cubeParameterNat b) : ℝ) ≤
        2 ^ (D * (b : ℝ) ^ (2 / 3 : ℝ)) :=
  exists_exp_twoThirds_of_equation17LogBound
    (equation17LogBound_of_raw hraw hT hL hradix)
    (Filter.Eventually.of_forall fun b => hT b (cubeParameterNat b)
      (cubeParameterNat_lower b))

end BourbakiBoxSums
