import BourbakiBoxSums.DigitBoxes
import BourbakiBoxSums.FormalRecovery

/-!
# From digit-box sums to scalar interpolation

This module joins the ordinary-polynomial degree bound for a lifted box sum to
Lagrange interpolation and only then reduces to `F[t]/(t^(N+1))`.
-/

namespace BourbakiBoxSums

open Polynomial
open scoped BigOperators

/-- The lifted box sum is recovered by interpolation before truncation. -/
theorem truncate_interpolate_liftedBoxSum {F : Type*} [Field F] [DecidableEq F]
    {μ : Type*} [Fintype μ] (Ω : Finset (ℕ → ℕ)) (base : μ → F[X])
    (Q : μ → (ℕ → ℕ) → ℕ) (N g B : ℕ)
    (hbase : ∀ k, (base k).natDegree ≤ N + 1)
    (hQ : ∀ w ∈ Ω, ∑ k : μ, Q k w ≤ exponentMonomialCount g * B ^ 2)
    (s : Finset F) (hs : s.card = interpolationDegree N g B + 1) :
    truncate F N (liftedBoxSum Ω base Q) =
      truncate F N (Lagrange.interpolate s id fun a => (liftedBoxSum Ω base Q).eval a) := by
  exact truncate_interpolate_representative s hs _
    (degree_liftedBoxSum_le Ω base Q N g B hbase hQ)

/-- Good nodes exist and interpolate the lifted sum, under the explicit field
 cardinality hypothesis from the root-exclusion bound. -/
theorem exists_good_points_interpolate_liftedBoxSum {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {μ : Type*} [Fintype μ] (Ω : Finset (ℕ → ℕ)) (base : μ → F[X])
    (Q : μ → (ℕ → ℕ) → ℕ) (N g B : ℕ)
    (hbase : ∀ k, (base k).natDegree ≤ N + 1)
    (hbase0 : ∀ k, base k ≠ 0)
    (hQ : ∀ w ∈ Ω, ∑ k : μ, Q k w ≤ exponentMonomialCount g * B ^ 2)
    (hcard : (baseProduct Finset.univ base).natDegree +
      (interpolationDegree N g B + 1) ≤ Fintype.card F) :
    ∃ s : Finset F, s.card = interpolationDegree N g B + 1 ∧
      (∀ a ∈ s, ∀ k, (base k).eval a ≠ 0) ∧
      truncate F N (liftedBoxSum Ω base Q) =
        truncate F N (Lagrange.interpolate s id fun a => (liftedBoxSum Ω base Q).eval a) := by
  classical
  obtain ⟨s, hs, hgood⟩ := exists_good_interpolation_points Finset.univ base
    (interpolationDegree N g B) (fun i hi => hbase0 i) hcard
  refine ⟨s, hs, ?_, ?_⟩
  · intro a ha k
    exact hgood a ha k (Finset.mem_univ k)
  · exact truncate_interpolate_liftedBoxSum Ω base Q N g B hbase hQ s hs

end BourbakiBoxSums
