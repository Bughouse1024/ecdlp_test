import BourbakiBoxSums.FormalImplicit
import BourbakiBoxSums.FormalRecovery
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Formal implicit solutions at fixed polynomial precision

The coefficient ring is the honest quotient `F[t]/(t^(N+1))`.  Its constant
coefficient is defined by quotient lifting, so no evaluation homomorphism out
of the quotient is postulated.  Over a field, nilpotence in this quotient is
exactly vanishing of the constant coefficient.
-/

namespace BourbakiBoxSums

open Polynomial
open scoped PowerSeries

/-- Power-series evaluation with the discrete uniformity fixed on the coefficient
 ring.  This keeps topology out of all subsequent object-level statements. -/
noncomputable def eval₂Discrete {A : Type*} [CommRing A] (a : A) (f : A⟦X⟧) : A :=
  letI : UniformSpace A := ⊥
  PowerSeries.eval₂ (RingHom.id A) a f

/-- Evaluation at a nilpotent point is a ring homomorphism, with the discrete
 uniformity fixed on the coefficient ring. -/
noncomputable def eval₂DiscreteHom {A : Type*} [CommRing A] (a : A)
    (ha : IsNilpotent a) : A⟦X⟧ →+* A :=
  letI : UniformSpace A := ⊥
  PowerSeries.eval₂Hom (φ := RingHom.id A) (a := a) continuous_id
    ha.isTopologicallyNilpotent

lemma eval₂DiscreteHom_apply {A : Type*} [CommRing A] (a : A)
    (ha : IsNilpotent a) (f : A⟦X⟧) :
    eval₂DiscreteHom a ha f = eval₂Discrete a f := by
  letI : UniformSpace A := ⊥
  simpa only [eval₂DiscreteHom, eval₂Discrete] using
    congrFun (PowerSeries.coe_eval₂Hom (φ := RingHom.id A) (a := a)
      continuous_id ha.isTopologicallyNilpotent) f

/-- Evaluation along a coefficient homomorphism, with discrete uniformities. -/
noncomputable def eval₂DiscreteMap {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (a : B) (f : A⟦X⟧) : B :=
  letI : UniformSpace A := ⊥
  letI : UniformSpace B := ⊥
  PowerSeries.eval₂ φ a f

/-- The ring homomorphism form of `eval₂DiscreteMap` at a nilpotent point. -/
noncomputable def eval₂DiscreteMapHom {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (a : B) (ha : IsNilpotent a) : A⟦X⟧ →+* B :=
  letI : UniformSpace A := ⊥
  letI : UniformSpace B := ⊥
  PowerSeries.eval₂Hom (φ := φ) (a := a) continuous_of_discreteTopology
    ha.isTopologicallyNilpotent

lemma eval₂DiscreteMapHom_apply {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (a : B) (ha : IsNilpotent a) (f : A⟦X⟧) :
    eval₂DiscreteMapHom φ a ha f = eval₂DiscreteMap φ a f := by
  letI : UniformSpace A := ⊥
  letI : UniformSpace B := ⊥
  simpa only [eval₂DiscreteMapHom, eval₂DiscreteMap] using
    congrFun (PowerSeries.coe_eval₂Hom (φ := φ) (a := a)
      continuous_of_discreteTopology ha.isTopologicallyNilpotent) f

@[simp]
lemma eval₂DiscreteMap_C {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (a : B) (c : A) :
    eval₂DiscreteMap φ a (PowerSeries.C c) = φ c := by
  letI : UniformSpace A := ⊥
  letI : UniformSpace B := ⊥
  simp [eval₂DiscreteMap]

@[simp]
lemma eval₂DiscreteMap_X {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (a : B) :
    eval₂DiscreteMap φ a (PowerSeries.X : A⟦X⟧) = a := by
  letI : UniformSpace A := ⊥
  letI : UniformSpace B := ⊥
  simp [eval₂DiscreteMap]

lemma eval₂DiscreteMap_neg {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) {a : B} (ha : IsNilpotent a) (f : A⟦X⟧) :
    eval₂DiscreteMap φ a (-f) = -eval₂DiscreteMap φ a f := by
  rw [← eval₂DiscreteMapHom_apply φ a ha, map_neg, eval₂DiscreteMapHom_apply]

@[simp]
lemma eval₂Discrete_C {A : Type*} [CommRing A] (a c : A) :
    eval₂Discrete a (PowerSeries.C c) = c := by
  letI : UniformSpace A := ⊥
  simp [eval₂Discrete]

@[simp]
lemma eval₂Discrete_one {A : Type*} [CommRing A] (a : A) :
    eval₂Discrete a (1 : A⟦X⟧) = 1 := by
  simpa using (eval₂Discrete_C (A := A) a (1 : A))

@[simp]
lemma eval₂Discrete_X {A : Type*} [CommRing A] (a : A) :
    eval₂Discrete a (PowerSeries.X : A⟦X⟧) = a := by
  letI : UniformSpace A := ⊥
  simp [eval₂Discrete]

lemma eval₂Discrete_add {A : Type*} [CommRing A] {a : A} (ha : IsNilpotent a)
    (f g : A⟦X⟧) :
    eval₂Discrete a (f + g) = eval₂Discrete a f + eval₂Discrete a g := by
  rw [← eval₂DiscreteHom_apply a ha, map_add,
    eval₂DiscreteHom_apply, eval₂DiscreteHom_apply]

lemma eval₂Discrete_neg {A : Type*} [CommRing A] {a : A} (ha : IsNilpotent a)
    (f : A⟦X⟧) : eval₂Discrete a (-f) = -eval₂Discrete a f := by
  rw [← eval₂DiscreteHom_apply a ha, map_neg, eval₂DiscreteHom_apply]

lemma eval₂Discrete_sub {A : Type*} [CommRing A] {a : A} (ha : IsNilpotent a)
    (f g : A⟦X⟧) :
    eval₂Discrete a (f - g) = eval₂Discrete a f - eval₂Discrete a g := by
  rw [← eval₂DiscreteHom_apply a ha, map_sub,
    eval₂DiscreteHom_apply, eval₂DiscreteHom_apply]

lemma eval₂Discrete_mul {A : Type*} [CommRing A] {a : A} (ha : IsNilpotent a)
    (f g : A⟦X⟧) :
    eval₂Discrete a (f * g) = eval₂Discrete a f * eval₂Discrete a g := by
  rw [← eval₂DiscreteHom_apply a ha, map_mul,
    eval₂DiscreteHom_apply, eval₂DiscreteHom_apply]

lemma eval₂Discrete_pow {A : Type*} [CommRing A] {a : A} (ha : IsNilpotent a)
    (f : A⟦X⟧) (n : ℕ) :
    eval₂Discrete a (f ^ n) = eval₂Discrete a f ^ n := by
  rw [← eval₂DiscreteHom_apply a ha, map_pow, eval₂DiscreteHom_apply]

@[simp]
lemma eval₂Discrete_zero {A : Type*} [CommRing A] (f : A⟦X⟧) :
    eval₂Discrete 0 f = PowerSeries.constantCoeff f := by
  letI : UniformSpace A := ⊥
  rw [eval₂Discrete, PowerSeries.eval₂_eq_tsum (φ := RingHom.id A) (a := 0)
    continuous_id (show IsNilpotent (0 : A) from ⟨1, by simp⟩).isTopologicallyNilpotent]
  classical
  rw [tsum_eq_single 0]
  · simp only [RingHom.id_apply, pow_zero, mul_one,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · intro d hd
    simp [zero_pow hd]

/-- The constant coefficient descends to `R[t]/(t^(N+1))`. -/
noncomputable def truncatedConstantCoeff {R : Type*} [CommRing R] (N : ℕ) :
    Truncated R N →+* R :=
  Ideal.Quotient.lift (truncationIdeal R N) Polynomial.constantCoeff (by
    intro P hP
    rw [truncationIdeal, Ideal.mem_span_singleton] at hP
    obtain ⟨Q, rfl⟩ := hP
    simp)

@[simp]
lemma truncatedConstantCoeff_truncate {R : Type*} [CommRing R] (N : ℕ) (P : R[X]) :
    truncatedConstantCoeff N (truncate R N P) = P.coeff 0 := rfl

/-- A zero-constant-term class in `R[t]/(t^(N+1))` is nilpotent. -/
lemma isNilpotent_of_truncatedConstantCoeff_eq_zero {R : Type*} [CommRing R]
    {N : ℕ} (q : Truncated R N) (hq : truncatedConstantCoeff N q = 0) :
    IsNilpotent q := by
  refine ⟨N + 1, ?_⟩
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
  change P.coeff 0 = 0 at hq
  change (truncate R N P) ^ (N + 1) = 0
  rw [← map_pow, truncate_eq_zero_iff]
  obtain ⟨Q, rfl⟩ := Polynomial.X_dvd_iff.mpr hq
  rw [mul_pow]
  exact dvd_mul_right _ _

/-- Over a field, every nilpotent truncated class has zero constant term. -/
lemma truncatedConstantCoeff_eq_zero_of_isNilpotent {F : Type*} [Field F]
    {N : ℕ} {q : Truncated F N} (hq : IsNilpotent q) :
    truncatedConstantCoeff N q = 0 := by
  exact isNilpotent_iff_eq_zero.mp (hq.map (truncatedConstantCoeff N))

/-- Over a field, nilpotence in the truncated quotient is exactly vanishing of
 the descended constant coefficient. -/
lemma isNilpotent_truncated_iff {F : Type*} [Field F] {N : ℕ}
    (q : Truncated F N) :
    IsNilpotent q ↔ truncatedConstantCoeff N q = 0 :=
  ⟨truncatedConstantCoeff_eq_zero_of_isNilpotent,
    isNilpotent_of_truncatedConstantCoeff_eq_zero q⟩

/-- A truncated polynomial class with nonzero constant term is a unit. -/
lemma isUnit_of_truncatedConstantCoeff_ne_zero {F : Type*} [Field F]
    {N : ℕ} {q : Truncated F N} (hq : truncatedConstantCoeff N q ≠ 0) :
    IsUnit q := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
  change P.coeff 0 ≠ 0 at hq
  have hP : IsUnit (P.coeff 0) := isUnit_iff_ne_zero.mpr hq
  have hPS : IsUnit (P : F⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa using hP)
  have h := hPS.map (powerSeriesClassHom F N)
  simpa only [powerSeriesClassHom_apply, powerSeriesClass_coe, truncate] using h

/-- The implicit-function theorem specialized to `F[t]/(t^(N+1))`, with the
 root measured by its descended constant coefficient rather than by an external
 evaluation axiom. -/
theorem existsUnique_truncated_eval₂_eq_zero {F : Type*} [Field F] (N : ℕ)
    (f : (Truncated F N)⟦X⟧)
    (hf₀ : truncatedConstantCoeff N (PowerSeries.constantCoeff f) = 0)
    (hf₁ : truncatedConstantCoeff N (PowerSeries.coeff 1 f) ≠ 0) :
    ∃! z : Truncated F N, truncatedConstantCoeff N z = 0 ∧
      eval₂Discrete z f = 0 := by
  letI : UniformSpace (Truncated F N) := ⊥
  have hf₀' : IsNilpotent (PowerSeries.constantCoeff f) :=
    isNilpotent_of_truncatedConstantCoeff_eq_zero _ hf₀
  have hf₁' : IsUnit (PowerSeries.coeff 1 f) :=
    isUnit_of_truncatedConstantCoeff_ne_zero hf₁
  obtain ⟨z, ⟨hz, hzroot⟩, hzunique⟩ :=
    existsUnique_nilpotent_eval₂_eq_zero f hf₀' hf₁'
  have hzroot' : eval₂Discrete z f = 0 := by
    simpa only [eval₂Discrete] using hzroot
  refine ⟨z, ⟨truncatedConstantCoeff_eq_zero_of_isNilpotent hz, hzroot'⟩, ?_⟩
  intro w hw
  apply hzunique w
  refine ⟨isNilpotent_of_truncatedConstantCoeff_eq_zero w hw.1, ?_⟩
  simpa only [eval₂Discrete] using hw.2

end BourbakiBoxSums
