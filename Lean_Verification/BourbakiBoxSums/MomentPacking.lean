import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Packing two prefix moments into disjoint coefficient ranges

The first theorem is equation (7a), proved in an arbitrary quotient where the
square of `X^M` vanishes.  The coefficient-level extraction lemmas are stated
for coefficient functions as well as for polynomial coefficients, so the two
ranges `0, …, M-1` and `M, …, 2M-1` have explicit, executable arithmetic
specifications.
-/

namespace BourbakiBoxSums

open Polynomial

/-- If `t² = 0`, the binomial expansion of `(1 + t)^n` stops after degree one. -/
theorem one_add_of_sq_eq_zero_pow {A : Type*} [CommSemiring A]
    {t : A} (ht : t ^ 2 = 0) (n : ℕ) :
    (1 + t) ^ n = 1 + (n : A) * t := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih]
      calc
        (1 + (n : A) * t) * (1 + t) =
            1 + ((n : A) * t + t) + (n : A) * t ^ 2 := by ring
        _ = 1 + ((n : A) * t + t) := by rw [ht]; ring
        _ = 1 + ((n + 1 : ℕ) : A) * t := by push_cast; ring

/-- Equation (7a) in any polynomial quotient containing `X^(2M)` in its ideal. -/
theorem one_add_X_pow_pow_mod {R : Type*} [CommRing R]
    (M n : ℕ) (I : Ideal R[X]) (hI : X ^ (2 * M) ∈ I) :
    Ideal.Quotient.mk I ((1 + X ^ M) ^ n) =
      Ideal.Quotient.mk I (1 + (n : R[X]) * X ^ M) := by
  let Q := R[X] ⧸ I
  let t : Q := Ideal.Quotient.mk I (X ^ M)
  have ht : t ^ 2 = 0 := by
    have hz : Ideal.Quotient.mk I (X ^ (2 * M)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hI
    calc
      t ^ 2 = Ideal.Quotient.mk I ((X ^ M) ^ 2) := by simp [t]
      _ = Ideal.Quotient.mk I (X ^ (2 * M)) := by
        apply congrArg (Ideal.Quotient.mk I)
        rw [← pow_mul, Nat.mul_comm M 2]
      _ = 0 := hz
  change (Ideal.Quotient.mk I (1 + X ^ M)) ^ n =
    Ideal.Quotient.mk I (1 + (n : R[X]) * X ^ M)
  simp only [map_add, map_one, map_pow, map_natCast, map_mul]
  exact one_add_of_sq_eq_zero_pow ht n

/-- The coefficient function represented by `P₀ + X^M P₁`. -/
def packedCoeff {R : Type*} [AddZeroClass R]
    (P₀ P₁ : ℕ → R) (M k : ℕ) : R :=
  P₀ k + if M ≤ k then P₁ (k - M) else 0

@[simp] theorem packedCoeff_low {R : Type*} [AddZeroClass R]
    (P₀ P₁ : ℕ → R) {M k : ℕ} (hk : k < M) :
    packedCoeff P₀ P₁ M k = P₀ k := by
  simp [packedCoeff, Nat.not_le.mpr hk]

theorem packedCoeff_high {R : Type*} [AddZeroClass R]
    (P₀ P₁ : ℕ → R) {M k : ℕ}
    (h₀ : ∀ j, M ≤ j → P₀ j = 0) :
    packedCoeff P₀ P₁ M (M + k) = P₁ k := by
  have hle : M ≤ M + k := Nat.le_add_right M k
  have hzero : P₀ (M + k) = 0 := h₀ (M + k) hle
  simp [packedCoeff, hle, hzero]

/-- The packed ranges determine the low polynomial coefficient function uniquely. -/
theorem packedCoeff_unique_low {R : Type*} [AddGroup R]
    {P₀ P₁ Q₀ Q₁ : ℕ → R} {M : ℕ}
    (h₀ : ∀ j, M ≤ j → P₀ j = 0)
    (hq₀ : ∀ j, M ≤ j → Q₀ j = 0)
    (hpack : ∀ k, packedCoeff P₀ P₁ M k = packedCoeff Q₀ Q₁ M k) :
    P₀ = Q₀ := by
  funext k
  by_cases hk : k < M
  · rw [← packedCoeff_low P₀ P₁ hk, ← packedCoeff_low Q₀ Q₁ hk]
    exact hpack k
  · have hk' : M ≤ k := Nat.le_of_not_gt hk
    rw [h₀ k hk', hq₀ k hk']

/-- The packed ranges determine the high polynomial coefficient function uniquely. -/
theorem packedCoeff_unique_high {R : Type*} [AddGroup R]
    {P₀ P₁ Q₀ Q₁ : ℕ → R} {M : ℕ}
    (h₀ : ∀ j, M ≤ j → P₀ j = 0)
    (hq₀ : ∀ j, M ≤ j → Q₀ j = 0)
    (hpack : ∀ k, packedCoeff P₀ P₁ M k = packedCoeff Q₀ Q₁ M k) :
    P₁ = Q₁ := by
  funext k
  rw [← packedCoeff_high P₀ P₁ h₀, ← packedCoeff_high Q₀ Q₁ hq₀]
  exact hpack (M + k)

/-- Degree bounds become vanishing conditions for polynomial coefficient functions. -/
def polynomialPackedCoeff {R : Type*} [Semiring R]
    (P₀ P₁ : R[X]) (M : ℕ) : ℕ → R :=
  packedCoeff P₀.coeff P₁.coeff M

/-- The coefficient-function definition is exactly the coefficient of `P₀ + X^M P₁`. -/
theorem coeff_add_X_pow_mul {R : Type*} [Semiring R]
    (P₀ P₁ : R[X]) (M k : ℕ) :
    (P₀ + X ^ M * P₁).coeff k = polynomialPackedCoeff P₀ P₁ M k := by
  simp [polynomialPackedCoeff, packedCoeff, Polynomial.coeff_X_pow_mul']

theorem polynomialPackedCoeff_low {R : Type*} [Semiring R]
    (P₀ P₁ : R[X]) {M k : ℕ} (hk : k < M) :
    polynomialPackedCoeff P₀ P₁ M k = P₀.coeff k :=
  packedCoeff_low P₀.coeff P₁.coeff hk

theorem polynomialPackedCoeff_high {R : Type*} [Semiring R]
    (P₀ P₁ : R[X]) {M k : ℕ} (hdeg : P₀.natDegree < M) :
    polynomialPackedCoeff P₀ P₁ M (M + k) = P₁.coeff k := by
  apply packedCoeff_high
  intro j hj
  exact P₀.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg hj)

end BourbakiBoxSums
