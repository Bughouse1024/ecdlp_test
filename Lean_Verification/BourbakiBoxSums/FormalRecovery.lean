import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Truncated formal arithmetic and scalar interpolation

The computational ring is the actual quotient `R[X]/(X^(N+1))`.  Formal power
series enter only through their honest polynomial truncations.  Scalar values
are taken on ordinary polynomial representatives; no evaluation homomorphism
out of the truncated quotient is postulated.
-/

namespace BourbakiBoxSums

open Polynomial
open scoped BigOperators PowerSeries

/-- The ideal defining the truncation ring from the manuscript. -/
noncomputable def truncationIdeal (R : Type*) [CommRing R] (N : ℕ) : Ideal R[X] :=
  Ideal.span {X ^ (N + 1)}

/-- The ring `R[t]/(t^(N+1))`. -/
abbrev Truncated (R : Type*) [CommRing R] (N : ℕ) := R[X] ⧸ truncationIdeal R N

/-- Reduction of an ordinary polynomial representative. -/
noncomputable def truncate (R : Type*) [CommRing R] (N : ℕ) : R[X] →+* Truncated R N :=
  Ideal.Quotient.mk (truncationIdeal R N)

@[simp]
lemma truncate_X_pow_self (R : Type*) [CommRing R] (N : ℕ) :
    truncate R N (X ^ (N + 1)) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_span_singleton_self _

lemma truncate_X_pow_of_ge (R : Type*) [CommRing R] {N k : ℕ} (h : N + 1 ≤ k) :
    truncate R N (X ^ k) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, map_mul, truncate_X_pow_self, zero_mul]

lemma truncate_X_pow_mul_of_ge (R : Type*) [CommRing R] {N k : ℕ}
    (h : N + 1 ≤ k) (P : R[X]) :
    truncate R N (X ^ k * P) = 0 := by
  rw [map_mul, truncate_X_pow_of_ge R h, zero_mul]

/-- Divisibility by the modulus is exactly vanishing in the computational ring. -/
lemma truncate_eq_zero_iff (R : Type*) [CommRing R] (N : ℕ) (P : R[X]) :
    truncate R N P = 0 ↔ X ^ (N + 1) ∣ P := by
  rw [truncate, Ideal.Quotient.eq_zero_iff_mem, truncationIdeal, Ideal.mem_span_singleton]

/-- Truncating an ordinary polynomial after coercion to power series does not
 change its class in the quotient. -/
lemma truncate_trunc_coe (R : Type*) [CommRing R] (N : ℕ) (P : R[X]) :
    truncate R N (PowerSeries.trunc (N + 1) (P : R⟦X⟧)) = truncate R N P := by
  rw [← sub_eq_zero, ← map_sub, truncate_eq_zero_iff, Polynomial.X_pow_dvd_iff]
  intro d hd
  simp [PowerSeries.coeff_trunc, hd]

/-- The retained polynomial representative of a formal power series. -/
noncomputable def powerSeriesClass {R : Type*} [CommRing R] (N : ℕ) (f : R⟦X⟧) : Truncated R N :=
  truncate R N (PowerSeries.trunc (N + 1) f)

@[simp]
lemma powerSeriesClass_zero {R : Type*} [CommRing R] (N : ℕ) :
    powerSeriesClass N (0 : R⟦X⟧) = 0 := by
  simp [powerSeriesClass]

@[simp]
lemma powerSeriesClass_one {R : Type*} [CommRing R] (N : ℕ) :
    powerSeriesClass N (1 : R⟦X⟧) = 1 := by
  simp [powerSeriesClass]

lemma powerSeriesClass_add {R : Type*} [CommRing R] (N : ℕ) (f g : R⟦X⟧) :
    powerSeriesClass N (f + g) = powerSeriesClass N f + powerSeriesClass N g := by
  simp only [powerSeriesClass, map_add]

lemma powerSeriesClass_sum {R : Type*} [CommRing R] {ι : Type*}
    (N : ℕ) (s : Finset ι) (f : ι → R⟦X⟧) :
    powerSeriesClass N (∑ i ∈ s, f i) = ∑ i ∈ s, powerSeriesClass N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih, powerSeriesClass_add]

lemma powerSeriesClass_neg {R : Type*} [CommRing R] (N : ℕ) (f : R⟦X⟧) :
    powerSeriesClass N (-f) = -powerSeriesClass N f := by
  simp [powerSeriesClass]

lemma powerSeriesClass_mul {R : Type*} [CommRing R] (N : ℕ) (f g : R⟦X⟧) :
    powerSeriesClass N (f * g) = powerSeriesClass N f * powerSeriesClass N g := by
  change truncate R N (PowerSeries.trunc (N + 1) (f * g)) =
    truncate R N (PowerSeries.trunc (N + 1) f) *
      truncate R N (PowerSeries.trunc (N + 1) g)
  rw [← map_mul]
  have h := congrArg (truncate R N)
    (PowerSeries.trunc_trunc_mul_trunc (n := N + 1) f g).symm
  rw [← Polynomial.coe_mul] at h
  exact h.trans (truncate_trunc_coe R N _)

lemma powerSeriesClass_pow {R : Type*} [CommRing R] (N : ℕ) (f : R⟦X⟧) (a : ℕ) :
    powerSeriesClass N (f ^ a) = powerSeriesClass N f ^ a := by
  change truncate R N (PowerSeries.trunc (N + 1) (f ^ a)) =
    (truncate R N (PowerSeries.trunc (N + 1) f)) ^ a
  rw [← map_pow]
  have h := congrArg (truncate R N) (PowerSeries.trunc_trunc_pow f (N + 1) a).symm
  rw [← Polynomial.coe_pow] at h
  exact h.trans (truncate_trunc_coe R N _)

lemma powerSeriesClass_prod {R : Type*} [CommRing R] {ι : Type*}
    (N : ℕ) (s : Finset ι) (f : ι → R⟦X⟧) :
    powerSeriesClass N (∏ i ∈ s, f i) =
      ∏ i ∈ s, powerSeriesClass N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih, powerSeriesClass_mul]

/-- Truncation into the quotient is a ring homomorphism on formal power series. -/
noncomputable def powerSeriesClassHom (R : Type*) [CommRing R] (N : ℕ) :
    R⟦X⟧ →+* Truncated R N where
  toFun := powerSeriesClass N
  map_one' := powerSeriesClass_one N
  map_mul' := powerSeriesClass_mul N
  map_zero' := powerSeriesClass_zero N
  map_add' := powerSeriesClass_add N

@[simp]
lemma powerSeriesClassHom_apply {R : Type*} [CommRing R] (N : ℕ) (f : R⟦X⟧) :
    powerSeriesClassHom R N f = powerSeriesClass N f := rfl

lemma isUnit_powerSeriesClass {R : Type*} [CommRing R] (N : ℕ) {f : R⟦X⟧}
    (hf : IsUnit f) : IsUnit (powerSeriesClass N f) :=
  hf.map (powerSeriesClassHom R N)

@[simp]
lemma powerSeriesClass_coe {R : Type*} [CommRing R] (N : ℕ) (P : R[X]) :
    powerSeriesClass N (P : R⟦X⟧) = truncate R N P :=
  truncate_trunc_coe R N P

@[simp]
lemma coeff_powerSeries_representative {R : Type*} [CommRing R]
    (N : ℕ) (f : R⟦X⟧) {k : ℕ} (hk : k ≤ N) :
    (PowerSeries.trunc (N + 1) f).coeff k = PowerSeries.coeff k f := by
  rw [PowerSeries.coeff_trunc, if_pos (by omega)]

/-- If a unit power series is supplied with its inverse, truncation preserves
 the defining inverse identity.  No abstract unit field on the quotient is used. -/
lemma powerSeriesClass_mul_inverse {R : Type*} [CommRing R] (N : ℕ) (f g : R⟦X⟧)
    (hfg : f * g = 1) :
    powerSeriesClass N f * powerSeriesClass N g = 1 := by
  rw [← powerSeriesClass_mul, hfg, powerSeriesClass_one]

/-- Lagrange interpolation recovers a representative before quotient reduction. -/
lemma interpolate_representative {F : Type*} [Field F] [DecidableEq F] {D : ℕ}
    (s : Finset F) (hs : s.card = D + 1) (P : F[X]) (hdeg : P.degree ≤ D) :
    P = Lagrange.interpolate s id (fun a => P.eval a) := by
  apply Lagrange.eq_interpolate
  · exact Set.injOn_id _
  · rw [hs]
    exact lt_of_le_of_lt hdeg (by exact_mod_cast Nat.lt_succ_self D)

/-- The order-of-operations theorem: interpolation followed by reduction gives
 the same truncated class as the original ordinary polynomial representative. -/
lemma truncate_interpolate_representative {F : Type*} [Field F] [DecidableEq F] {D N : ℕ}
    (s : Finset F) (hs : s.card = D + 1) (P : F[X]) (hdeg : P.degree ≤ D) :
    truncate F N P = truncate F N
      (Lagrange.interpolate s id (fun a => P.eval a)) := by
  exact congrArg (truncate F N) (interpolate_representative s hs P hdeg)

/-- Product of a finite family of ordinary polynomial representatives. -/
noncomputable def baseProduct {F : Type*} [Field F]
    {ι : Type*} (bases : Finset ι) (B : ι → F[X]) : F[X] :=
  ∏ i ∈ bases, B i

lemma baseProduct_ne_zero {F : Type*} [Field F]
    {ι : Type*} (bases : Finset ι) (B : ι → F[X]) (hB : ∀ i ∈ bases, B i ≠ 0) :
    baseProduct bases B ≠ 0 := by
  classical
  rw [baseProduct, Finset.prod_ne_zero_iff]
  exact hB

lemma eval_baseProduct_ne_zero_iff {F : Type*} [Field F]
    {ι : Type*} (bases : Finset ι) (B : ι → F[X]) (a : F) :
    (baseProduct bases B).eval a ≠ 0 ↔ ∀ i ∈ bases, (B i).eval a ≠ 0 := by
  classical
  change (Polynomial.evalRingHom a) (baseProduct bases B) ≠ 0 ↔ _
  rw [baseProduct, map_prod, Finset.prod_ne_zero_iff]
  rfl

/-- There are `D+1` distinct good interpolation points whenever the field is
 larger than the root set plus the requested number of nodes. -/
lemma exists_good_interpolation_points {F : Type*} [Field F] [Fintype F]
    {ι : Type*} (bases : Finset ι) (B : ι → F[X]) (D : ℕ)
    (hB : ∀ i ∈ bases, B i ≠ 0)
    (hcard : (baseProduct bases B).natDegree + (D + 1) ≤ Fintype.card F) :
    ∃ s : Finset F, s.card = D + 1 ∧
      ∀ a ∈ s, ∀ i ∈ bases, (B i).eval a ≠ 0 := by
  classical
  let P := baseProduct bases B
  have hP : P ≠ 0 := baseProduct_ne_zero bases B hB
  let bad : Finset F := P.roots.toFinset
  have hbad : bad.card ≤ P.natDegree := by
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
  have hcomp : D + 1 ≤ badᶜ.card := by
    rw [Finset.card_compl]
    change P.natDegree + (D + 1) ≤ Fintype.card F at hcard
    omega
  obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq hcomp
  refine ⟨s, hscard, ?_⟩
  intro a ha i hi
  have hac : a ∈ badᶜ := hs ha
  have habad : a ∉ bad := Finset.mem_compl.mp hac
  have haeval : P.eval a ≠ 0 := by
    intro hzero
    apply habad
    simp only [bad, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hP).mpr hzero
  exact (eval_baseProduct_ne_zero_iff bases B a).mp haeval i hi

/-- The root-exclusion count is bounded by the sum of the individual degrees. -/
lemma good_interpolation_exclusion_bound {F : Type*} [Field F]
    {ι : Type*} (bases : Finset ι) (B : ι → F[X]) :
    (baseProduct bases B).natDegree ≤ ∑ i ∈ bases, (B i).natDegree := by
  exact Polynomial.natDegree_prod_le bases B

end BourbakiBoxSums
