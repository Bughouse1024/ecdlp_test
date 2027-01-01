import BourbakiBoxSums.NetQuotient
import BourbakiBoxSums.ShortRelations

/-!
# Multiplication quotients from equations (5) and (6)

The objects are defined over an arbitrary commutative ring.  The division
polynomial coefficients are Mathlib's signed univariate `preΨ` coefficients, so
zero and negative odd indices have the correct conventions.  The normalized
basis condition `u i = 1` is explicit in the comparison with `QuotientNetData.X`.
-/

namespace BourbakiBoxSums

open scoped BigOperators
open Polynomial

/-- The numerator `\mathcal X_v` in equation (6). -/
def netX {R ι : Type*} [CommRing R] [AddCommGroup ι]
    (F : ι → R) (e : ι) (x₁ : R) (v : ι) : R :=
  x₁ * F v ^ 2 - F (v + e) * F (v - e)

/-- The multiplication quotient `\mathcal D_a(v)` in equation (6). -/
noncomputable def multiplicationQuotient {R ι : Type*} [CommRing R] [AddCommGroup ι]
    (E : WeierstrassCurve R) (F : ι → R) (e : ι) (x₁ : R) (a : ℤ) (v : ι) : R :=
  ∑ ℓ ∈ Finset.range ((a.natAbs ^ 2 - 1) / 2 + 1),
    (E.preΨ a).coeff ℓ * netX F e x₁ v ^ ℓ *
      F v ^ (a.natAbs ^ 2 - 1 - 2 * ℓ)

@[simp] lemma multiplicationQuotient_zero {R ι : Type*} [CommRing R]
    [AddCommGroup ι] (E : WeierstrassCurve R) (F : ι → R) (e : ι) (x₁ : R) (v : ι) :
    multiplicationQuotient E F e x₁ 0 v = 0 := by
  simp [multiplicationQuotient]

@[simp] lemma multiplicationQuotient_one {R ι : Type*} [CommRing R]
    [AddCommGroup ι] (E : WeierstrassCurve R) (F : ι → R) (e : ι) (x₁ : R) (v : ι) :
    multiplicationQuotient E F e x₁ 1 v = 1 := by
  norm_num [multiplicationQuotient]

lemma multiplicationQuotient_neg {R ι : Type*} [CommRing R] [AddCommGroup ι]
    (E : WeierstrassCurve R) (F : ι → R) (e : ι) (x₁ : R) (a : ℤ) (v : ι) :
    multiplicationQuotient E F e x₁ (-a) v = -multiplicationQuotient E F e x₁ a v := by
  simp only [multiplicationQuotient, Int.natAbs_neg, E.preΨ_neg, Polynomial.coeff_neg,
    neg_mul, Finset.sum_neg_distrib]

namespace QuotientNetData

variable {R : Type*} [CommRing R] {s : ℕ} (N : QuotientNetData R s)

/-- A standard coordinate direction, regarded as an integer direction vector. -/
def standardDirection (i : Fin s) : Fin s → ℤ := Pi.single i 1

lemma directionValue_standardDirection (i : Fin s) :
    directionValue N.u (standardDirection i) = N.u i := by
  classical
  simp [directionValue, standardDirection, Pi.single_apply]

lemma sum_standardDirection (i : Fin s) :
    ∑ j, standardDirection i j = 1 := by
  classical
  simp [standardDirection, Pi.single_apply]

lemma alpha_standardDirection (i j : Fin s) :
    alpha (standardDirection i) j = standardDirection i j := by
  classical
  by_cases h : j = i
  · subst j
    simp [alpha, standardDirection, Pi.single_apply]
  · simp [alpha, standardDirection, Pi.single_apply, h]

lemma beta_standardDirection_of_ne (i j k : Fin s) (h : j ≠ k) :
    beta (standardDirection i) j k = 0 := by
  classical
  by_cases hji : j = i
  · subst j
    simp [beta, standardDirection, Ne.symm h]
  · simp [beta, standardDirection, Pi.single_apply, hji]

lemma denominatorUnit_standardDirection (i : Fin s) :
    N.denominatorUnit (standardDirection i) = N.baseUnit i := by
  classical
  have hbase : (∏ j, N.baseUnit j ^ alpha (standardDirection i) j) =
      N.baseUnit i := by
    simp_rw [alpha_standardDirection]
    simp [standardDirection, Pi.single_apply]
  have hpair : (∏ ij ∈ offDiag s,
      N.pairUnit ij.1 ij.2 ^ beta (standardDirection i) ij.1 ij.2) = 1 := by
    apply Finset.prod_eq_one
    intro ij hij
    have hne : ij.1 ≠ ij.2 := ne_of_lt (Finset.mem_filter.mp hij).2
    rw [beta_standardDirection_of_ne i ij.1 ij.2 hne]
    simp
  rw [denominatorUnit, hbase, hpair, mul_one]

@[simp] lemma F_standardDirection (i : Fin s) : N.F (standardDirection i) = 1 := by
  rw [F, directionValue_standardDirection, denominatorUnit_standardDirection,
    ← N.baseUnit_spec]
  simp [divp]

lemma baseUnit_eq_one {i : Fin s} (hu : N.u i = 1) : N.baseUnit i = 1 := by
  apply Units.ext
  rw [N.baseUnit_spec, hu, N.W_one]
  rfl

lemma denominatorUnit_standardDirection_eq_one {i : Fin s} (hu : N.u i = 1) :
    N.denominatorUnit (standardDirection i) = 1 := by
  rw [denominatorUnit_standardDirection, N.baseUnit_eq_one hu]

/-- Under `u_i=1`, equation (6)'s `\mathcal X_v` is the existing concrete `X_v`. -/
lemma netX_eq_X {i : Fin s} (hu : N.u i = 1) (x₁ : R) (v : Fin s → ℤ) :
    netX N.F (standardDirection i) x₁ v = N.X x₁ v := by
  have hden : N.denominatorUnit (v + standardDirection i) *
      N.denominatorUnit (v - standardDirection i) =
        N.denominatorUnit v * N.denominatorUnit v := by
    have h := N.denominatorUnit_add_sub v (standardDirection i)
    rw [N.denominatorUnit_standardDirection_eq_one hu] at h
    simpa only [pow_two, mul_one] using h
  simp only [netX, F, X, pow_two, divp_mul_divp, directionValue_add,
    directionValue_sub, directionValue_standardDirection, hu]
  rw [hden, ← divp_assoc, Units.divp_sub_divp_same]
  apply (divp_left_inj _).2
  simp only [phi]
  ring

/-- The first identity in (6a) for the actual `\mathcal X` object. -/
theorem netX_difference_identity {i : Fin s} (hu : N.u i = 1)
    (x₁ : R) (v w : Fin s → ℤ) :
    netX N.F (standardDirection i) x₁ w * N.F v ^ 2 -
      netX N.F (standardDirection i) x₁ v * N.F w ^ 2 =
        N.F (v + w) * N.F (v - w) := by
  rw [N.netX_eq_X hu, N.netX_eq_X hu]
  exact N.difference_identity x₁ v w

end QuotientNetData

/-- All objects appearing in the concrete kernel (5), with signed digits. -/
structure ManuscriptKernelInput (R : Type*) (s : ℕ) [CommRing R] where
  N : QuotientNetData R s
  E : WeierstrassCurve R
  i : Fin s
  x₁ : R
  d : ℕ
  L : ℕ
  v : ℕ → (Fin s → ℤ)
  w : ℕ → (Fin s → ℤ)
  a : ℕ → ℤ
  gamma : ℕ → R

namespace ManuscriptKernelInput

variable {R : Type*} {s : ℕ} [CommRing R]
variable (K : ManuscriptKernelInput R s)

/-- The concrete quotient-net kernel data, including `γ_j D_L(v_j)`. -/
noncomputable def toKernelData : KernelData R (Fin s → ℤ) :=
  K.N.toKernelData K.x₁ K.d
    (fun a v => multiplicationQuotient K.E K.N.F
      (QuotientNetData.standardDirection K.i) K.x₁ a v)
    K.v K.w K.a
    (fun j => K.gamma j * multiplicationQuotient K.E K.N.F
      (QuotientNetData.standardDirection K.i) K.x₁ (K.L : ℤ) (K.v j))

/-- The concrete value `K_n` in equation (5). -/
noncomputable def kernel : R := K.toKernelData.kernel

/-- Zero signed digits contribute zero, so omitting them is exact. -/
lemma summand_eq_zero_of_digit_eq_zero {j : ℕ} (ha : K.a j = 0) :
    K.toKernelData.summand j = 0 := by
  simp [toKernelData, KernelData.summand, QuotientNetData.toKernelData, ha]

/-- Use the full signed expansion of `r` for both `d` and the signed digits. -/
def withSignedExpansion (r : ℕ) : ManuscriptKernelInput R s :=
  { K with
    d := (signedExpansion K.L r).length
    a := fun j => (signedExpansion K.L r).getD j 0 }

lemma withSignedExpansion_length_le {r m : ℕ} (hL : 1 < K.L)
    (hr : r < K.L ^ m) : (K.withSignedExpansion r).d ≤ m + 1 := by
  exact signedExpansion_length_le hL hr

/-- The signed digits evaluate to `r` in every commutative ring. -/
lemma withSignedExpansion_digitIndex {r : ℕ} (hL : 1 < K.L) :
    (K.withSignedExpansion r).toKernelData.digitIndex (K.L : R) = (r : R) := by
  change (∑ j ∈ Finset.range (signedExpansion K.L r).length,
    (((signedExpansion K.L r).getD j 0 : ℤ) : R) * (K.L : R) ^ j) = (r : R)
  have h := congrArg (fun z : ℤ => (z : R))
    (PointCoordinates.signedValue_eq_sum_getD K.L (signedExpansion K.L r))
  rw [signedExpansion_reconstruct hL] at h
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at h
  exact h.symm

end ManuscriptKernelInput
end BourbakiBoxSums
