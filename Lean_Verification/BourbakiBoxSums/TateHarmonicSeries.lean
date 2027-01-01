import BourbakiBoxSums.HarmonicAlgebra
import BourbakiBoxSums.TateSeries
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Tate harmonic series with Laurent-polynomial coefficients

The bilateral theta sum is reindexed by `u=-l` and `u=l+1`.  At each fixed
power of `q`, only a finite range is retained in the coefficient definition.
The first theorem is the exact identity `Θ(z)=(1-z)V(z)`; the factor `J₀⁻³`
is deliberately not hidden in this unscaled statement.
-/

namespace BourbakiBoxSums

open scoped BigOperators PowerSeries LaurentPolynomial

/-- The Laurent variable as a unit. -/
noncomputable def laurentVariableUnit (R : Type*) [CommRing R] : R[T;T⁻¹]ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by
    change LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) = 1
    rw [← LaurentPolynomial.T_add]
    simp
  inv_val := by
    change LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 = 1
    rw [← LaurentPolynomial.T_add]
    simp

/-- The sign `(-1)^u` on the two branches `u=-l` and `u=l+1`. -/
def bilateralSign {R : Type*} [CommRing R] (c : Bool × ℕ) : R :=
  (if c.1 then -1 else 1) * (-1) ^ c.2

/-- The finite Laurent coefficient of `q^n` in the unscaled bilateral theta sum. -/
noncomputable def tateThetaSumCoefficient (R : Type*) [CommRing R] (n : ℕ) :
    R[T;T⁻¹] :=
  ∑ l ∈ Finset.range (n + 1), ∑ branch : Bool,
    if pairedTriangular l = n then
      LaurentPolynomial.C (bilateralSign (branch, l)) *
        unitMonomial (laurentVariableUnit R) (bilateralDecode (branch, l))
    else 0

/-- `∑_{u∈ℤ} (-1)^u q^{u(u-1)/2}z^u`, before multiplication by `J₀⁻³`. -/
noncomputable def tateThetaSum (R : Type*) [CommRing R] : R[T;T⁻¹]⟦X⟧ :=
  PowerSeries.mk (tateThetaSumCoefficient R)

/-- The finite Laurent coefficient of `q^n` in the paired symmetric sum. -/
noncomputable def tateVSumCoefficient (R : Type*) [CommRing R] (n : ℕ) : R[T;T⁻¹] :=
  ∑ l ∈ Finset.range (n + 1),
    if pairedTriangular l = n then
      LaurentPolynomial.C ((-1 : R) ^ l) *
        symmetricLaurentSum (laurentVariableUnit R) l
    else 0

/-- `∑_{l≥0}(-1)^l q^{l(l+1)/2}∑_{i=-l}^l z^i`. -/
noncomputable def tateVSum (R : Type*) [CommRing R] : R[T;T⁻¹]⟦X⟧ :=
  PowerSeries.mk (tateVSumCoefficient R)

/-- Pairing the two bilateral branches gives the exact unscaled `V` formula. -/
lemma tateThetaSum_eq_one_sub_mul_tateVSum (R : Type*) [CommRing R] :
    tateThetaSum R = PowerSeries.C (1 - (laurentVariableUnit R : R[T;T⁻¹])) *
      tateVSum R := by
  classical
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_C_mul]
  simp only [tateThetaSum, tateVSum, PowerSeries.coeff_mk]
  unfold tateThetaSumCoefficient tateVSumCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  by_cases h : pairedTriangular l = n
  · simp only [h, if_true]
    calc
      (∑ branch : Bool,
          LaurentPolynomial.C (bilateralSign (branch, l)) *
            unitMonomial (laurentVariableUnit R) (bilateralDecode (branch, l))) =
          LaurentPolynomial.C ((-1 : R) ^ l) *
            (unitMonomial (laurentVariableUnit R) (-(l : ℤ)) -
              unitMonomial (laurentVariableUnit R) (l + 1)) := by
            simp [bilateralSign, bilateralDecode]
            ring
      _ = LaurentPolynomial.C ((-1 : R) ^ l) *
            ((1 - (laurentVariableUnit R : R[T;T⁻¹])) *
              symmetricLaurentSum (laurentVariableUnit R) l) := by
            rw [unitMonomial_pair_eq_one_sub_mul_symmetric]
      _ = (1 - (laurentVariableUnit R : R[T;T⁻¹])) *
            (LaurentPolynomial.C ((-1 : R) ^ l) *
              symmetricLaurentSum (laurentVariableUnit R) l) := by ring
  · simp [h]

/-- A triangular index contributing to `q^n` lies in the chosen finite range. -/
lemma le_of_pairedTriangular_eq {l n : ℕ} (h : pairedTriangular l = n) : l ≤ n := by
  by_cases hl : l = 0
  · simp [hl]
  · have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl
    have hdiv : 2 * pairedTriangular l = l * (l + 1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self l)
    have hsq : l ≤ l * l := by
      simpa using Nat.mul_le_mul_left l hl1
    nlinarith

/-- Enlarging the finite cutoff does not change a theta coefficient. -/
lemma tateThetaSumCoefficient_eq_of_le {R : Type*} [CommRing R] {n m : ℕ}
    (hm : n ≤ m) :
    tateThetaSumCoefficient R n =
      ∑ l ∈ Finset.range (m + 1), ∑ branch : Bool,
        if pairedTriangular l = n then
          LaurentPolynomial.C (bilateralSign (branch, l)) *
            unitMonomial (laurentVariableUnit R) (bilateralDecode (branch, l))
        else 0 := by
  classical
  unfold tateThetaSumCoefficient
  apply Finset.sum_subset (Finset.range_subset_range.mpr (Nat.add_le_add_right hm 1))
  intro l hlm hln
  have hge : n < l := by
    simpa [Finset.mem_range] using hln
  have htri : pairedTriangular l ≠ n := by
    intro h
    have := le_of_pairedTriangular_eq h
    omega
  simp [htri]

/-- One factor `1-q^ν` of the theta denominator product. -/
noncomputable def tateJ0Factor (R : Type*) [CommRing R] (ν : ℕ) : R⟦X⟧ := 1 - PowerSeries.X ^ ν

/-- The finite product of the factors with `1≤ν≤m`. -/
noncomputable def tateJ0Partial (R : Type*) [CommRing R] (m : ℕ) : R⟦X⟧ :=
  ∏ ν ∈ Finset.Icc 1 m, tateJ0Factor R ν

/-- `J₀=∏_{ν≥1}(1-q^ν)`, with each coefficient computed by a stable finite product. -/
noncomputable def tateJ0 (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n => PowerSeries.coeff n (tateJ0Partial R n)

lemma tateJ0Partial_coeff_stable {R : Type*} [CommRing R] {n m : ℕ} (h : n ≤ m) :
    PowerSeries.coeff n (tateJ0Partial R m) = PowerSeries.coeff n (tateJ0Partial R n) := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
      calc
        PowerSeries.coeff n (tateJ0Partial R (m + 1)) =
            PowerSeries.coeff n (tateJ0Partial R m) -
              PowerSeries.coeff n (tateJ0Partial R m * PowerSeries.X ^ (m + 1)) := by
          rw [tateJ0Partial, Finset.prod_Icc_succ_top (a := 1) (b := m) (by omega)]
          simp [tateJ0Factor, tateJ0Partial, mul_sub, map_sub]
        _ = PowerSeries.coeff n (tateJ0Partial R m) := by
          rw [PowerSeries.coeff_mul_X_pow']
          simp [Nat.not_le.mpr (by omega : n < m + 1)]
        _ = _ := ih

lemma tateJ0_coeff_eq_partial {R : Type*} [CommRing R] {n m : ℕ} (h : n ≤ m) :
    PowerSeries.coeff n (tateJ0 R) = PowerSeries.coeff n (tateJ0Partial R m) := by
  rw [tateJ0, PowerSeries.coeff_mk, tateJ0Partial_coeff_stable h]

@[simp]
lemma tateJ0_constantCoeff (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (tateJ0 R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [tateJ0, tateJ0Partial]

/-- The formal inverse of `J₀`, using its unit constant coefficient. -/
noncomputable def tateJ0Inv (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.invOfUnit (tateJ0 R) 1

lemma tateJ0_mul_inv (R : Type*) [CommRing R] : tateJ0 R * tateJ0Inv R = 1 := by
  exact PowerSeries.mul_invOfUnit _ _ (by simp [tateJ0Inv])

lemma tateJ0Inv_mul (R : Type*) [CommRing R] : tateJ0Inv R * tateJ0 R = 1 := by
  exact PowerSeries.invOfUnit_mul _ _ (by simp [tateJ0Inv])

@[simp]
lemma tateJ0Inv_constantCoeff (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (tateJ0Inv R) = 1 := by
  simp [tateJ0Inv]

/-- `J₀⁻³`, transported to series with Laurent-polynomial coefficients. -/
noncomputable def tateJ0InvCubeLaurent (R : Type*) [CommRing R] : R[T;T⁻¹]⟦X⟧ :=
  (PowerSeries.map LaurentPolynomial.C (tateJ0Inv R)) ^ 3

/-- The manuscript's `T(z)=J₀⁻³Θ(z)`. -/
noncomputable def tateT (R : Type*) [CommRing R] : R[T;T⁻¹]⟦X⟧ :=
  tateJ0InvCubeLaurent R * tateThetaSum R

/-- The manuscript's `V(z)=T(z)/(1-z)`, represented without division. -/
noncomputable def tateV (R : Type*) [CommRing R] : R[T;T⁻¹]⟦X⟧ :=
  tateJ0InvCubeLaurent R * tateVSum R

@[simp]
lemma tateVSum_constantCoeff (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (tateVSum R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [tateVSum, tateVSumCoefficient, symmetricLaurentSum, unitMonomial,
    pairedTriangular]

@[simp]
lemma tateThetaSum_constantCoeff (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (tateThetaSum R) =
      1 - (laurentVariableUnit R : R[T;T⁻¹]) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [tateThetaSum, tateThetaSumCoefficient, bilateralSign, bilateralDecode,
    pairedTriangular, unitMonomial]
  ring

@[simp]
lemma tateJ0InvCubeLaurent_constantCoeff (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (tateJ0InvCubeLaurent R) = 1 := by
  have hmap : PowerSeries.constantCoeff
      (PowerSeries.map LaurentPolynomial.C (tateJ0Inv R)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
    simp
  rw [tateJ0InvCubeLaurent, map_pow, hmap, one_pow]

/-- The scaled form of `V=T/(1-z)`, proved without dividing by `1-z`. -/
lemma tateT_eq_one_sub_mul_tateV (R : Type*) [CommRing R] :
    tateT R = PowerSeries.C (1 - (laurentVariableUnit R : R[T;T⁻¹])) * tateV R := by
  calc
    tateT R = tateJ0InvCubeLaurent R * tateThetaSum R := rfl
    _ = tateJ0InvCubeLaurent R *
        (PowerSeries.C (1 - (laurentVariableUnit R : R[T;T⁻¹])) * tateVSum R) := by
      rw [tateThetaSum_eq_one_sub_mul_tateVSum]
    _ = PowerSeries.C (1 - (laurentVariableUnit R : R[T;T⁻¹])) * tateV R := by
      simp only [tateV]
      ring

@[simp]
lemma tateV_constantCoeff (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (tateV R) = 1 := by
  rw [tateV, map_mul, tateJ0InvCubeLaurent_constantCoeff, tateVSum_constantCoeff, one_mul]

@[simp]
lemma tateT_constantCoeff (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (tateT R) = 1 - (laurentVariableUnit R : R[T;T⁻¹]) := by
  rw [tateT, map_mul, tateJ0InvCubeLaurent_constantCoeff, one_mul,
    tateThetaSum_constantCoeff]

end BourbakiBoxSums
