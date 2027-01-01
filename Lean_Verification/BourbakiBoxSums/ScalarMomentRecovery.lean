import BourbakiBoxSums.TateSignRecovery
import BourbakiBoxSums.MomentPacking
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Domain

/-!
# From equation (8) to ordinary scalar polynomials and two moments

A bounded-degree polynomial is recovered from a truncated class by taking the
canonical remainder of a quotient representative modulo `X^(N+1)`.  Monic
division by `X^M` then gives the low and high polynomials used in equation (7a).
-/

namespace BourbakiBoxSums

open Polynomial
open scoped BigOperators PowerSeries

/-- The degree-bounded representative of a truncated polynomial class. -/
noncomputable def canonicalRepresentative {R : Type*} [CommRing R] {N : ℕ}
    (q : Truncated R N) : R[X] :=
  Quotient.out q %ₘ X ^ (N + 1)

lemma truncate_canonicalRepresentative {R : Type*} [CommRing R] {N : ℕ}
    (q : Truncated R N) : truncate R N (canonicalRepresentative q) = q := by
  have hout : truncate R N (Quotient.out q) = q := Quotient.out_eq q
  calc
    truncate R N (canonicalRepresentative q) =
        truncate R N (Quotient.out q -
          X ^ (N + 1) * (Quotient.out q /ₘ X ^ (N + 1))) := by
      exact congrArg (truncate R N) (Polynomial.modByMonic_eq_sub_mul_div _ _)
    _ = truncate R N (Quotient.out q) := by
      rw [map_sub, truncate_X_pow_mul_of_ge R (le_refl (N + 1)), sub_zero]
    _ = q := hout

lemma natDegree_canonicalRepresentative_lt {F : Type*} [Field F] {N : ℕ}
    (q : Truncated F N) : (canonicalRepresentative q).natDegree < N + 1 := by
  have hX : (X ^ (N + 1) : F[X]) ≠ 1 := by
    intro h
    have hn := congrArg Polynomial.natDegree h
    simp at hn
  simpa [canonicalRepresentative] using Polynomial.natDegree_modByMonic_lt (Quotient.out q)
    (Polynomial.monic_X_pow (N + 1)) hX

/-- Bounded-degree polynomials are determined by their truncated classes. -/
lemma eq_of_truncate_eq_of_natDegree_lt {F : Type*} [Field F] {N : ℕ}
    {P Q : F[X]} (hP : P.natDegree < N + 1) (hQ : Q.natDegree < N + 1)
    (h : truncate F N P = truncate F N Q) : P = Q := by
  have hz : truncate F N (P - Q) = 0 := by rw [map_sub, h, sub_self]
  have hdvd : X ^ (N + 1) ∣ P - Q := (truncate_eq_zero_iff F N _).mp hz
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd
  have hsub := Polynomial.natDegree_sub_le P Q
  simp only [Polynomial.natDegree_X_pow]
  omega

@[simp]
lemma canonicalRepresentative_truncate {F : Type*} [Field F] {N : ℕ}
    (P : F[X]) (hP : P.natDegree < N + 1) :
    canonicalRepresentative (truncate F N P) = P := by
  apply eq_of_truncate_eq_of_natDegree_lt
    (natDegree_canonicalRepresentative_lt _) hP
  exact truncate_canonicalRepresentative _

/-- The low part of the two-range decomposition. -/
noncomputable def lowPart {R : Type*} [CommRing R] (P : R[X]) (M : ℕ) : R[X] :=
  P %ₘ X ^ M

/-- The high part, shifted down by `M` degrees. -/
noncomputable def highPart {R : Type*} [CommRing R] (P : R[X]) (M : ℕ) : R[X] :=
  P /ₘ X ^ M

lemma lowPart_add_X_pow_mul_highPart {R : Type*} [CommRing R] (P : R[X]) (M : ℕ) :
    lowPart P M + X ^ M * highPart P M = P := by
  exact Polynomial.modByMonic_add_div P (X ^ M)

lemma natDegree_lowPart_lt {F : Type*} [Field F] (P : F[X]) {M : ℕ} (hM : 0 < M) :
    (lowPart P M).natDegree < M := by
  have hX : (X ^ M : F[X]) ≠ 1 := by
    intro h
    have hn := congrArg Polynomial.natDegree h
    simp [hM.ne'] at hn
  simpa [lowPart] using Polynomial.natDegree_modByMonic_lt P (Polynomial.monic_X_pow M) hX

lemma natDegree_highPart_lt {F : Type*} [Field F] {P : F[X]} {M : ℕ}
    (hM : 0 < M) (hP : P.natDegree < 2 * M) : (highPart P M).natDegree < M := by
  rw [highPart, Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_pow M)]
  simp only [Polynomial.natDegree_X_pow]
  omega

lemma coeff_eq_packed_low_high {R : Type*} [CommRing R] (P : R[X]) (M k : ℕ) :
    P.coeff k = packedCoeff (lowPart P M).coeff (highPart P M).coeff M k := by
  calc
    P.coeff k = (lowPart P M + X ^ M * highPart P M).coeff k :=
      congrArg (fun D : R[X] => D.coeff k) (lowPart_add_X_pow_mul_highPart P M).symm
    _ = _ := by
      simpa only [polynomialPackedCoeff] using
        (coeff_add_X_pow_mul (lowPart P M) (highPart P M) M k)

lemma coeff_high_range_eq_highPart {F : Type*} [Field F] (P : F[X]) {M : ℕ}
    (hM : 0 < M) (k : ℕ) :
    P.coeff (M + k) = (highPart P M).coeff k := by
  rw [coeff_eq_packed_low_high]
  apply packedCoeff_high
  intro j hj
  exact (lowPart P M).coeff_eq_zero_of_natDegree_lt
    (lt_of_lt_of_le (natDegree_lowPart_lt P hM) hj)

/-- Equation (8), followed by exact ordinary-polynomial recovery. -/
lemma tateGSeries_recovers_polynomial {F : Type*} [Field F] {s N : ℕ}
    (P : Finset (Fin s) → F⟦X⟧) (y : Fin s → F⟦X⟧) (S : Finset (Fin s))
    (Q : F[X]) (hQ : P S = (Q : F⟦X⟧)) (hdeg : Q.natDegree < N + 1)
    (twoPowInv yInv : Truncated F N)
    (htwo : (2 : Truncated F N) ^ s * twoPowInv = 1)
    (hy : (∏ i ∈ S, powerSeriesClass N (y i)) * yInv = 1) :
    canonicalRepresentative (twoPowInv *
      (∑ ε : Fin s → Bool,
        powerSeriesClass N (tateGSeries P y ε) * signCharacter S ε) * yInv) = Q := by
  have hrec := tateGSeries_inversion_of_inverses N P y S twoPowInv yInv htwo hy
  rw [← hrec, hQ]
  have hclass : powerSeriesClass N (Q : F⟦X⟧) = truncate F N Q :=
    truncate_trunc_coe F N Q
  rw [hclass]
  exact canonicalRepresentative_truncate Q hdeg

/-- The complete order of recovery: sign inversion first, canonical polynomial
 recovery second, and only then separation of the low and first-moment ranges. -/
lemma tateGSeries_recovers_two_ranges {F : Type*} [Field F] {s M : ℕ}
    (hM : 0 < M) (P : Finset (Fin s) → F⟦X⟧) (y : Fin s → F⟦X⟧)
    (S : Finset (Fin s)) (Q : F[X]) (hQ : P S = (Q : F⟦X⟧))
    (hdeg : Q.natDegree < 2 * M) (twoPowInv yInv : Truncated F (2 * M))
    (htwo : (2 : Truncated F (2 * M)) ^ s * twoPowInv = 1)
    (hy : (∏ i ∈ S, powerSeriesClass (2 * M) (y i)) * yInv = 1) :
    let C := canonicalRepresentative (twoPowInv *
      (∑ ε : Fin s → Bool,
        powerSeriesClass (2 * M) (tateGSeries P y ε) * signCharacter S ε) * yInv)
    C = Q ∧
      (∀ k, k < M → C.coeff k = (lowPart Q M).coeff k) ∧
      (∀ k, C.coeff (M + k) = (highPart Q M).coeff k) := by
  have hdeg' : Q.natDegree < 2 * M + 1 := by omega
  have hC := tateGSeries_recovers_polynomial P y S Q hQ hdeg' twoPowInv yInv htwo hy
  dsimp only
  refine ⟨hC, ?_, ?_⟩
  · intro k hk
    rw [hC, coeff_eq_packed_low_high]
    exact packedCoeff_low _ _ hk
  · intro k
    rw [hC]
    exact coeff_high_range_eq_highPart Q hM k

end BourbakiBoxSums
