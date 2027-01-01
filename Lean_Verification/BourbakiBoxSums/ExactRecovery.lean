import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Exact recovery from residues and absolute approximations

This module contains the finite-set CRT uniqueness argument and the numerical
part of Section 9.16.  It does not assume anything about the box-sum algorithm:
the latter only has to supply the stated absolute error bound.
-/

namespace BourbakiBoxSums

open scoped BigOperators

/-- Congruence modulo every member of a pairwise-coprime family lifts to its product. -/
theorem modEq_prod_of_pairwise_coprime
    (s : Finset ℕ) (hcop : ∀ m ∈ s, ∀ n ∈ s, m ≠ n → Nat.Coprime m n)
    {a b : ℕ} (hres : ∀ m ∈ s, a ≡ b [MOD m]) :
    a ≡ b [MOD ∏ m ∈ s, m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert m s hm ih =>
      have hmc : Nat.Coprime m (∏ n ∈ s, n) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro n hn
        apply hcop m (Finset.mem_insert_self m s) n (Finset.mem_insert_of_mem hn)
        intro hmn
        subst n
        exact hm hn
      rw [Finset.prod_insert hm]
      apply (Nat.modEq_and_modEq_iff_modEq_mul hmc).mp
      constructor
      · exact hres m (Finset.mem_insert_self m s)
      · apply ih
        · intro x hx y hy hxy
          exact hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
        · intro n hn
          exact hres n (Finset.mem_insert_of_mem hn)

/-- Two integers below the product modulus have the same residues only if they are equal. -/
theorem eq_of_modEq_prod_of_lt
    {s : Finset ℕ} {a b : ℕ}
    (hcop : ∀ m ∈ s, ∀ n ∈ s, m ≠ n → Nat.Coprime m n)
    (hres : ∀ m ∈ s, a ≡ b [MOD m])
    (ha : a < ∏ m ∈ s, m) (hb : b < ∏ m ∈ s, m) : a = b := by
  exact Nat.ModEq.eq_of_lt_of_lt (modEq_prod_of_pairwise_coprime s hcop hres) ha hb

/-- The bounded-integer form of CRT uniqueness used after equation (12). -/
theorem crt_unique_below_power_of_two {s : Finset ℕ} {a b H : ℕ}
    (hcop : ∀ m ∈ s, ∀ n ∈ s, m ≠ n → Nat.Coprime m n)
    (hres : ∀ m ∈ s, a ≡ b [MOD m])
    (hmod : 2 ^ H ≤ ∏ m ∈ s, m)
    (ha : a < 2 ^ H) (hb : b < 2 ^ H) : a = b := by
  exact eq_of_modEq_prod_of_lt hcop hres (lt_of_lt_of_le ha hmod)
    (lt_of_lt_of_le hb hmod)

/-- Round to the nearest integer, with ties rounded upward. -/
noncomputable def nearestInteger (x : ℝ) : ℤ := ⌊x + (1 : ℝ) / 2⌋

/-- Absolute error below one half suffices for exact nearest-integer recovery. -/
theorem nearestInteger_eq_of_abs_sub_lt_half {x : ℝ} {z : ℤ}
    (h : |x - (z : ℝ)| < (1 : ℝ) / 2) : nearestInteger x = z := by
  have hb := abs_lt.mp h
  rw [nearestInteger, Int.floor_eq_iff]
  constructor <;> nlinarith [hb.1, hb.2]

/-- The algebraic error budget in Section 9.16. -/
theorem recovery_error_budget {A η : ℝ}
    (hA : 0 ≤ A) (hη : 0 < η) (hbound : η ≤ 1 / (32 * (A + 1))) :
    η * A + η ^ 2 < (1 : ℝ) / 32 := by
  have hA1 : 0 < A + 1 := by linarith
  have hden : 0 < 32 * (A + 1) := by positivity
  have hmain : η * (A + 1) ≤ (1 : ℝ) / 32 := by
    calc
      η * (A + 1) ≤ (1 / (32 * (A + 1))) * (A + 1) :=
        mul_le_mul_of_nonneg_right hbound (by linarith)
      _ = (1 : ℝ) / 32 := by field_simp
  have hden32 : (32 : ℝ) ≤ 32 * (A + 1) := by nlinarith
  have hfrac : 1 / (32 * (A + 1)) ≤ (1 : ℝ) / 32 :=
    one_div_le_one_div_of_le (by norm_num) hden32
  have hη32 : η ≤ (1 : ℝ) / 32 := hbound.trans hfrac
  have hη1 : η < 1 := lt_of_le_of_lt hη32 (by norm_num)
  have hsq : η ^ 2 < η := by nlinarith
  have hstrict : η * A + η ^ 2 < η * (A + 1) := by nlinarith
  exact hstrict.trans_le hmain

/-- Precision `P₀ = ⌈log₂(32(A+1))⌉` for a natural error weight `A`. -/
def recoveryPrecision (A : ℕ) : ℕ := Nat.clog 2 (32 * (A + 1))

/-- The corresponding dyadic absolute error `2^(-P₀)`. -/
noncomputable def recoveryEta (A : ℕ) : ℝ := 1 / (2 : ℝ) ^ recoveryPrecision A

theorem recoveryEta_pos (A : ℕ) : 0 < recoveryEta A := by
  unfold recoveryEta
  positivity

/-- Chosen precision makes `η₀ ≤ 1 / (32(A+1))`. -/
theorem recoveryEta_le (A : ℕ) :
    recoveryEta A ≤ 1 / (32 * ((A : ℝ) + 1)) := by
  have hN : 32 * (A + 1) ≤ 2 ^ recoveryPrecision A :=
    Nat.le_pow_clog (by omega) _
  have hNR : (32 : ℝ) * ((A : ℝ) + 1) ≤ (2 : ℝ) ^ recoveryPrecision A := by
    exact_mod_cast hN
  have hpos : (0 : ℝ) < 32 * ((A : ℝ) + 1) := by positivity
  exact one_div_le_one_div_of_le hpos hNR

/-- The total approximation error is strictly below `1/32`. -/
theorem recovery_total_error_lt (A : ℕ) :
    recoveryEta A * (A : ℝ) + recoveryEta A ^ 2 < (1 : ℝ) / 32 := by
  exact recovery_error_budget (by positivity) (recoveryEta_pos A) (recoveryEta_le A)

/-- Consequently, the real part can be rounded to the exact integer. -/
theorem nearestInteger_eq_of_recovery_error {x : ℝ} {z : ℤ}
    (h : |x - (z : ℝ)| < (1 : ℝ) / 32) : nearestInteger x = z := by
  apply nearestInteger_eq_of_abs_sub_lt_half
  exact h.trans (by norm_num)

/-- The complete Section 9.16 chain: the stated total error budget forces exact rounding. -/
theorem nearestInteger_eq_of_recovery_total_error {x : ℝ} {z : ℤ} (A : ℕ)
    (h : |x - (z : ℝ)| ≤ recoveryEta A * (A : ℝ) + recoveryEta A ^ 2) :
    nearestInteger x = z := by
  apply nearestInteger_eq_of_recovery_error
  exact h.trans_lt (recovery_total_error_lt A)

end BourbakiBoxSums
