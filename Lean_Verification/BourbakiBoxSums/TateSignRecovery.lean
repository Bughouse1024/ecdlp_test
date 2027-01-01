import BourbakiBoxSums.SignInversion

/-!
# Equation (8): recovery from the actual signed Tate branches

`tateGSeries` is the expansion evaluated at `y_i = ε_i y_i^+(t)`.  The main
theorems first map these genuine formal series into `R[t]/(t^(N+1))`, and then
recover the coefficient of the squarefree ordinate monomial.  All divisions are
represented by explicitly supplied inverse elements of the truncated ring.
-/

namespace BourbakiBoxSums

open scoped BigOperators PowerSeries

/-- The ordinate on the branch selected by one Boolean sign. -/
noncomputable def tateSignedOrdinateSeries {R : Type*} [CommRing R] {s : ℕ}
    (y : Fin s → R⟦X⟧) (ε : Fin s → Bool) (i : Fin s) : R⟦X⟧ :=
  if ε i then -y i else y i

/-- The value of `G` on a local sign branch, before truncation. -/
noncomputable def tateGSeries {R : Type*} [CommRing R] {s : ℕ}
    (P : Finset (Fin s) → R⟦X⟧) (y : Fin s → R⟦X⟧)
    (ε : Fin s → Bool) : R⟦X⟧ :=
  ∑ T : Finset (Fin s), P T * ∏ i ∈ T, tateSignedOrdinateSeries y ε i

/-- The value of `G` after truncation, expressed as a sign expansion. -/
noncomputable def tateG {R : Type*} [CommRing R] {s : ℕ} (N : ℕ)
    (P : Finset (Fin s) → Truncated R N) (y : Fin s → R⟦X⟧)
    (ε : Fin s → Bool) : Truncated R N :=
  signExpansion P (fun i => powerSeriesClass N (y i)) ε

@[simp]
lemma powerSeriesClass_tateSignedOrdinateSeries {R : Type*} [CommRing R]
    {s : ℕ} (N : ℕ) (y : Fin s → R⟦X⟧) (ε : Fin s → Bool) (i : Fin s) :
    powerSeriesClass N (tateSignedOrdinateSeries y ε i) =
      signValue (R := Truncated R N) (ε i) * powerSeriesClass N (y i) := by
  cases h : ε i <;>
    simp [tateSignedOrdinateSeries, h, signValue, powerSeriesClass_neg] <;> ring

/-- Truncation commutes with substitution into every signed branch of `G`. -/
lemma powerSeriesClass_tateGSeries {R : Type*} [CommRing R] {s : ℕ}
    (N : ℕ) (P : Finset (Fin s) → R⟦X⟧) (y : Fin s → R⟦X⟧)
    (ε : Fin s → Bool) :
    powerSeriesClass N (tateGSeries P y ε) =
      tateG N (fun T => powerSeriesClass N (P T)) y ε := by
  classical
  rw [tateGSeries, tateG, signExpansion, powerSeriesClass_sum]
  apply Finset.sum_congr rfl
  intro T hT
  rw [powerSeriesClass_mul, powerSeriesClass_prod, signedMonomial]
  apply congrArg (fun a : Truncated R N => powerSeriesClass N (P T) * a)
  apply Finset.prod_congr rfl
  intro i hi
  exact powerSeriesClass_tateSignedOrdinateSeries N y ε i

/-- Equation (8) for the actual truncated signed values of `G`. -/
lemma tateG_inversion_of_inverses {R : Type*} [CommRing R] {s : ℕ}
    (N : ℕ) (P : Finset (Fin s) → Truncated R N) (y : Fin s → R⟦X⟧)
    (S : Finset (Fin s)) (twoPowInv yInv : Truncated R N)
    (htwo : (2 : Truncated R N) ^ s * twoPowInv = 1)
    (hy : (∏ i ∈ S, powerSeriesClass N (y i)) * yInv = 1) :
    P S = twoPowInv *
      (∑ ε : Fin s → Bool, tateG N P y ε * signCharacter S ε) * yInv := by
  exact signExpansion_inversion_of_inverses P
    (fun i => powerSeriesClass N (y i)) S twoPowInv yInv htwo hy

/-- Equation (8) before choosing polynomial representatives: the recovered
 object is the truncation of the original formal coefficient series `P_S`. -/
lemma tateGSeries_inversion_of_inverses {R : Type*} [CommRing R] {s : ℕ}
    (N : ℕ) (P : Finset (Fin s) → R⟦X⟧) (y : Fin s → R⟦X⟧)
    (S : Finset (Fin s)) (twoPowInv yInv : Truncated R N)
    (htwo : (2 : Truncated R N) ^ s * twoPowInv = 1)
    (hy : (∏ i ∈ S, powerSeriesClass N (y i)) * yInv = 1) :
    powerSeriesClass N (P S) = twoPowInv *
      (∑ ε : Fin s → Bool,
        powerSeriesClass N (tateGSeries P y ε) * signCharacter S ε) * yInv := by
  have h := tateG_inversion_of_inverses N
    (fun T => powerSeriesClass N (P T)) y S twoPowInv yInv htwo hy
  simpa only [powerSeriesClass_tateGSeries] using h

end BourbakiBoxSums
