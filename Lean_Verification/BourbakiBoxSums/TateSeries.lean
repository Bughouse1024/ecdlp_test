import BourbakiBoxSums.TateInitial
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.NumberTheory.Divisors

/-!
# Explicit Tate coefficient series

`E_j(q)=∑_{a≥1}a^j q^a/(1-q^a)` is represented by its exact divisor-sum
coefficients.  Thus the definitions are effective in a finite field and do not
hide convergence or an inverse-series oracle.
-/

namespace BourbakiBoxSums

open Polynomial
open scoped PowerSeries

/-- The divisor-sum form of `∑_{a≥1} a^j q^a/(1-q^a)`. -/
noncomputable def tateE (R : Type*) [CommRing R] (j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n => ∑ a ∈ n.divisors, (a : R) ^ j

@[simp]
lemma tateE_coeff_zero {R : Type*} [CommRing R] (j : ℕ) :
    PowerSeries.coeff 0 (tateE R j) = 0 := by
  simp [tateE]

@[simp]
lemma tateE_constantCoeff {R : Type*} [CommRing R] (j : ℕ) :
    PowerSeries.constantCoeff (tateE R j) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact tateE_coeff_zero j

@[simp]
lemma tateE_coeff_one {R : Type*} [CommRing R] (j : ℕ) :
    PowerSeries.coeff 1 (tateE R j) = 1 := by
  simp [tateE]

/-- Short Weierstrass `A_T(q)`. -/
noncomputable def tateA (F : Type*) [Field F] : F⟦X⟧ :=
  PowerSeries.C (-(1 / 48 : F)) - PowerSeries.C 5 * tateE F 3

/-- Short Weierstrass `B_T(q)`. -/
noncomputable def tateB (F : Type*) [Field F] : F⟦X⟧ :=
  PowerSeries.C (1 / 864 : F) - PowerSeries.C (7 / 12 : F) * tateE F 5

@[simp]
lemma tateA_coeff_zero {F : Type*} [Field F] :
    PowerSeries.coeff 0 (tateA F) = -(1 / 48) := by
  simp [tateA]

@[simp]
lemma tateB_coeff_zero {F : Type*} [Field F] :
    PowerSeries.coeff 0 (tateB F) = 1 / 864 := by
  simp [tateB]

@[simp]
lemma tateA_coeff_one {F : Type*} [Field F] :
    PowerSeries.coeff 1 (tateA F) = -5 := by
  simp [tateA]

@[simp]
lemma tateB_coeff_one {F : Type*} [Field F] :
    PowerSeries.coeff 1 (tateB F) = -(7 / 12) := by
  simp [tateB]

lemma tateA_lambda_linearization {F : Type*} [Field F] (h12 : (12 : F) ≠ 0) :
    4 * PowerSeries.coeff 0 (tateA F) = -(1 / 12) := by
  rw [tateA_coeff_zero]
  have h4 : (4 : F) ≠ 0 := by
    intro h4
    apply h12
    calc
      (12 : F) = 3 * 4 := by norm_num
      _ = 0 := by rw [h4, mul_zero]
  have h48 : (48 : F) ≠ 0 := by
    calc
      (48 : F) = 4 * 12 := by norm_num
      _ ≠ 0 := mul_ne_zero h4 h12
  field_simp [h48, h12]
  norm_num

lemma tateB_lambda_linearization {F : Type*} [Field F] (h12 : (12 : F) ≠ 0) :
    6 * PowerSeries.coeff 0 (tateB F) = 1 / (12 ^ 2) := by
  rw [tateB_coeff_zero]
  have h6 : (6 : F) ≠ 0 := by
    intro h6
    apply h12
    calc
      (12 : F) = 2 * 6 := by norm_num
      _ = 0 := by rw [h6, mul_zero]
  have h144 : (144 : F) ≠ 0 := by
    have h := pow_ne_zero 2 h12
    norm_num at h ⊢
    exact h
  have h864 : (864 : F) ≠ 0 := by
    calc
      (864 : F) = 6 * 144 := by norm_num
      _ ≠ 0 := mul_ne_zero h6 h144
  field_simp [h864, h144]
  norm_num

end BourbakiBoxSums
