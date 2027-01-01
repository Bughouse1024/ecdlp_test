import BourbakiBoxSums.DigitBoxes
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination

/-!
# Finite algebra behind the harmonic expansions

These are genuine Laurent-polynomial identities.  They do not assert the later
analytic sigma/Tate comparison; that comparison remains a separate step.
-/

namespace BourbakiBoxSums

open scoped BigOperators

/-- An integer power of a unit, coerced to the ambient commutative ring. -/
def unitMonomial {R : Type*} [CommRing R] (z : Rˣ) (i : ℤ) : R := ↑(z ^ i)

lemma bilateralDecode_mul_pred (c : Bool × ℕ) :
    bilateralDecode c * (bilateralDecode c - 1) = ((c.2 * (c.2 + 1) : ℕ) : ℤ) := by
  rcases c with ⟨branch, l⟩
  cases branch <;> simp [bilateralDecode] <;> push_cast <;> ring

lemma bilateralCode_mul_pred (u : ℤ) :
    u * (u - 1) = (((bilateralCode u).2 * ((bilateralCode u).2 + 1) : ℕ) : ℤ) := by
  conv_lhs => rw [← bilateralDecode_code u]
  exact bilateralDecode_mul_pred (bilateralCode u)

/-- The symmetric Laurent sum `∑_{i=-l}^l z^i`, reindexed by `range (2l+1)`. -/
def symmetricLaurentSum {R : Type*} [CommRing R] (z : Rˣ) (l : ℕ) : R :=
  ∑ k ∈ Finset.range (2 * l + 1), unitMonomial z ((k : ℤ) - l)

lemma unitMonomial_sub_nat {R : Type*} [CommRing R] (z : Rˣ) (l k : ℕ) :
    unitMonomial z ((k : ℤ) - l) = unitMonomial z (-(l : ℤ)) * (z : R) ^ k := by
  rw [unitMonomial, unitMonomial, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, ← zpow_natCast, ← zpow_add]
  congr 1
  push_cast
  ring

lemma symmetricLaurentSum_eq_scaled_geom {R : Type*} [CommRing R] (z : Rˣ) (l : ℕ) :
    symmetricLaurentSum z l = unitMonomial z (-(l : ℤ)) *
      ∑ k ∈ Finset.range (2 * l + 1), (z : R) ^ k := by
  rw [symmetricLaurentSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact unitMonomial_sub_nat z l k

/-- Pairing `u=-l` and `u=l+1` gives the cancellation by `1-z` used for `V`. -/
lemma unitMonomial_pair_eq_one_sub_mul_symmetric {R : Type*} [CommRing R]
    (z : Rˣ) (l : ℕ) :
    unitMonomial z (-(l : ℤ)) - unitMonomial z (l + 1) =
      (1 - (z : R)) * symmetricLaurentSum z l := by
  rw [symmetricLaurentSum_eq_scaled_geom]
  have hgeom : (1 - (z : R)) * ∑ k ∈ Finset.range (2 * l + 1), (z : R) ^ k =
      1 - (z : R) ^ (2 * l + 1) := by
    linear_combination -(geom_sum_mul (z : R) (2 * l + 1))
  calc
    unitMonomial z (-(l : ℤ)) - unitMonomial z (l + 1) =
        unitMonomial z (-(l : ℤ)) * (1 - (z : R) ^ (2 * l + 1)) := by
      rw [mul_sub, mul_one]
      congr 1
      rw [unitMonomial, unitMonomial, ← Units.val_pow_eq_pow_val,
        ← Units.val_mul, ← zpow_natCast, ← zpow_add]
      congr 1
      push_cast
      ring
    _ = unitMonomial z (-(l : ℤ)) *
        ((1 - (z : R)) * ∑ k ∈ Finset.range (2 * l + 1), (z : R) ^ k) := by rw [hgeom]
    _ = _ := by ring

/-- Numerator form of the quadratic exponent separation in equation (10a). -/
lemma square_exponent_separation (u v eta : ℤ) (heta : eta = 0 ∨ eta = 1) :
    (u + v) * (u + v - 1) + (u - v + eta) * (u - v + eta - 1) =
      2 * (u * (u - 1 + eta) + v * (v - eta)) := by
  rcases heta with rfl | rfl <;> ring

lemma int_mul_pred_nonneg (n : ℤ) : 0 ≤ n * (n - 1) := by
  rcases lt_or_ge n 1 with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

lemma square_exponent_nonneg (u : ℤ) {eta : ℤ} (heta : eta = 0 ∨ eta = 1) :
    0 ≤ u * (u - 1 + eta) := by
  rcases heta with rfl | rfl
  · simpa using int_mul_pred_nonneg u
  · convert sq_nonneg u using 1 <;> ring

lemma square_second_exponent_nonneg (v : ℤ) {eta : ℤ} (heta : eta = 0 ∨ eta = 1) :
    0 ≤ v * (v - eta) := by
  rcases heta with rfl | rfl
  · simpa using mul_self_nonneg v
  · simpa [sub_eq_add_neg, add_comm] using int_mul_pred_nonneg v

end BourbakiBoxSums
