import BourbakiBoxSums.TateSeries
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Local Tate coordinates

The outer variable is `q` and the inner variable is `w = z - z₀`.  Positive and
negative indices in the bilateral sum share the same divisor parametrization.
All inverses are formal power-series inverses of units.
-/

namespace BourbakiBoxSums

open scoped PowerSeries

/-- The local coordinate `z = z₀ + w`. -/
noncomputable def tateLocalZ (F : Type*) [Field F] (z₀ : F) : F⟦X⟧ :=
  PowerSeries.C z₀ + PowerSeries.X

/-- The local denominator `1 - z = (1 - z₀) - w`. -/
noncomputable def tateLocalOneSub (F : Type*) [Field F] (z₀ : F) : F⟦X⟧ :=
  PowerSeries.C (1 - z₀) - PowerSeries.X

/-- The formal inverse of the local coordinate. -/
noncomputable def tateLocalZInv (F : Type*) [Field F] (z₀ : F) : F⟦X⟧ :=
  (tateLocalZ F z₀)⁻¹

/-- The formal inverse of `1-z`. -/
noncomputable def tateLocalOneSubInv (F : Type*) [Field F] (z₀ : F) : F⟦X⟧ :=
  (tateLocalOneSub F z₀)⁻¹

lemma isUnit_tateLocalZ {F : Type*} [Field F] {z₀ : F} (hz₀ : z₀ ≠ 0) :
    IsUnit (tateLocalZ F z₀) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by
    simpa [tateLocalZ] using (isUnit_iff_ne_zero.mpr hz₀))

lemma isUnit_tateLocalOneSub {F : Type*} [Field F] {z₀ : F} (hz₁ : z₀ ≠ 1) :
    IsUnit (tateLocalOneSub F z₀) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by
    simpa [tateLocalOneSub] using
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hz₁))))

@[simp]
lemma tateLocalZ_mul_inv {F : Type*} [Field F] {z₀ : F} (hz₀ : z₀ ≠ 0) :
    tateLocalZ F z₀ * tateLocalZInv F z₀ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp [tateLocalZ, hz₀]

@[simp]
lemma tateLocalOneSub_mul_inv {F : Type*} [Field F] {z₀ : F} (hz₁ : z₀ ≠ 1) :
    tateLocalOneSub F z₀ * tateLocalOneSubInv F z₀ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp [tateLocalOneSub, sub_ne_zero.mpr (Ne.symm hz₁)]

/-- The `ν = 0` summand, including the additive constant `1/12`. -/
noncomputable def tateNodalLocal (F : Type*) [Field F] (z₀ : F) : F⟦X⟧ :=
  PowerSeries.C (1 / 12) + tateLocalZ F z₀ * (tateLocalOneSubInv F z₀) ^ 2

/-- The combined positive and negative bilateral contributions at each fixed
 degree in `q`.  A divisor `ν` of `n` has `k = n/ν` and contributes
 `k (z^k + z⁻ᵏ)`. -/
noncomputable def tateLocalBilateral (F : Type*) [Field F] (z₀ : F) : (F⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun n =>
    ∑ ν ∈ n.divisors,
      PowerSeries.C ((n / ν : ℕ) : F) *
        ((tateLocalZ F z₀) ^ (n / ν) + (tateLocalZInv F z₀) ^ (n / ν))

@[simp]
lemma tateLocalBilateral_coeff_zero {F : Type*} [Field F] (z₀ : F) :
    PowerSeries.coeff 0 (tateLocalBilateral F z₀) = 0 := by
  simp [tateLocalBilateral]

@[simp]
lemma tateLocalBilateral_constantCoeff {F : Type*} [Field F] (z₀ : F) :
    PowerSeries.constantCoeff (tateLocalBilateral F z₀) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, tateLocalBilateral_coeff_zero]

/-- The full local Tate abscissa. -/
noncomputable def tateXLocal (F : Type*) [Field F] (z₀ : F) : (F⟦X⟧)⟦X⟧ :=
  PowerSeries.C (tateNodalLocal F z₀) + tateLocalBilateral F z₀ -
    PowerSeries.C (PowerSeries.C (2 : F)) *
      PowerSeries.map (PowerSeries.C : F →+* F⟦X⟧) (tateE F 1)

@[simp]
lemma tateXLocal_constantCoeff {F : Type*} [Field F] (z₀ : F) :
    PowerSeries.constantCoeff (tateXLocal F z₀) = tateNodalLocal F z₀ := by
  have hE : PowerSeries.constantCoeff
      (PowerSeries.map (PowerSeries.C : F →+* F⟦X⟧) (tateE F 1)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [tateXLocal, hE]

/-- Inner differentiation with respect to `w`, carried through every fixed
 degree of the outer `q`-series. -/
noncomputable def tateInnerDerivative {F : Type*} [Field F]
    (g : (F⟦X⟧)⟦X⟧) : (F⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun n => PowerSeries.derivative (PowerSeries.coeff n g)

/-- The local Tate ordinate `(z/2) ∂z x_T`; `∂z = ∂w`. -/
noncomputable def tateYLocal (F : Type*) [Field F] (z₀ : F) : (F⟦X⟧)⟦X⟧ :=
  PowerSeries.C (PowerSeries.C (1 / 2) * tateLocalZ F z₀) *
    tateInnerDerivative (tateXLocal F z₀)

@[simp]
lemma tateInnerDerivative_coeff {F : Type*} [Field F]
    (g : (F⟦X⟧)⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (tateInnerDerivative g) =
      PowerSeries.derivative (PowerSeries.coeff n g) := by
  simp [tateInnerDerivative]

@[simp]
lemma tateYLocal_constantCoeff {F : Type*} [Field F] (z₀ : F) :
    PowerSeries.constantCoeff (tateYLocal F z₀) =
      (PowerSeries.C (1 / 2) * tateLocalZ F z₀) *
        PowerSeries.derivative (tateNodalLocal F z₀) := by
  have hderiv : PowerSeries.constantCoeff
      (tateInnerDerivative (tateXLocal F z₀)) =
        PowerSeries.derivative (tateNodalLocal F z₀) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      tateInnerDerivative_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      tateXLocal_constantCoeff]
  simp only [tateYLocal, map_mul, PowerSeries.constantCoeff_C, hderiv]

@[simp]
lemma tateLocalOneSubInv_constantCoeff {F : Type*} [Field F] (z₀ : F) :
    PowerSeries.constantCoeff (tateLocalOneSubInv F z₀) = (1 - z₀)⁻¹ := by
  simp [tateLocalOneSubInv, tateLocalOneSub]

@[simp]
lemma tateLocalOneSubInv_coeff_one {F : Type*} [Field F] (z₀ : F) :
    PowerSeries.coeff 1 (tateLocalOneSubInv F z₀) = (1 - z₀)⁻¹ ^ 2 := by
  have h := PowerSeries.coeff_derivative (tateLocalOneSubInv F z₀) 0
  rw [tateLocalOneSubInv, PowerSeries.derivative_inv'] at h
  simp [tateLocalOneSub, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  have hf : (1 - PowerSeries.C z₀ - PowerSeries.X : F⟦X⟧) = tateLocalOneSub F z₀ := by
    simp [tateLocalOneSub]
  rw [hf] at h
  simpa [tateLocalOneSubInv, pow_two] using h.symm

@[simp]
lemma tateNodalLocal_constantCoeff {F : Type*} [Field F] {z₀ : F}
    (hz₁ : z₀ ≠ 1) :
    PowerSeries.constantCoeff (tateNodalLocal F z₀) = nodalX0 z₀ := by
  simp [tateNodalLocal, tateLocalZ, tateLocalOneSubInv, tateLocalOneSub,
    nodalX0, div_eq_mul_inv]

/-- The linear coefficient of the nodal local abscissa is the manuscript's
 nonzero nodal derivative. -/
lemma tateNodalLocal_coeff_one {F : Type*} [Field F] {z₀ : F}
    (hz₁ : z₀ ≠ 1) :
    PowerSeries.coeff 1 (tateNodalLocal F z₀) = nodalX0Derivative z₀ := by
  have hden : (1 - z₀ : F) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz₁)
  simp [tateNodalLocal, tateLocalZ, PowerSeries.coeff_one_mul,
    PowerSeries.coeff_one_pow, nodalX0Derivative, div_eq_mul_inv]
  field_simp [hden]
  ring

lemma tateYLocal_initial {F : Type*} [Field F] {z₀ : F} (hz₁ : z₀ ≠ 1) :
    PowerSeries.constantCoeff (PowerSeries.constantCoeff (tateYLocal F z₀)) =
      (1 / 2) * z₀ * nodalX0Derivative z₀ := by
  have hderiv : PowerSeries.constantCoeff
      (PowerSeries.derivative (tateNodalLocal F z₀)) = nodalX0Derivative z₀ := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]
    simpa using tateNodalLocal_coeff_one hz₁
  rw [tateYLocal_constantCoeff]
  simp only [map_mul, PowerSeries.constantCoeff_C, tateLocalZ, map_add,
    PowerSeries.constantCoeff_X, add_zero, hderiv]

@[simp]
lemma tateLocalZInv_inv {F : Type*} [Field F] {z₀ : F} (hz₀ : z₀ ≠ 0) :
    (tateLocalZInv F z₀)⁻¹ = tateLocalZ F z₀ := by
  have hconst : PowerSeries.constantCoeff (tateLocalZInv F z₀) ≠ 0 := by
    simp [tateLocalZInv, tateLocalZ, hz₀]
  apply (PowerSeries.inv_eq_iff_mul_eq_one hconst).mpr
  exact tateLocalZ_mul_inv hz₀

lemma one_sub_tateLocalZInv_constantCoeff {F : Type*} [Field F] (z₀ : F) :
    PowerSeries.constantCoeff (1 - tateLocalZInv F z₀) = 1 - z₀⁻¹ := by
  simp [tateLocalZInv, tateLocalZ]

lemma one_sub_tateLocalZInv_inv {F : Type*} [Field F] {z₀ : F}
    (hz₀ : z₀ ≠ 0) (hz₁ : z₀ ≠ 1) :
    (1 - tateLocalZInv F z₀)⁻¹ =
      -tateLocalZ F z₀ * tateLocalOneSubInv F z₀ := by
  have hz₁inv : z₀⁻¹ ≠ 1 := by
    intro h
    apply hz₁
    have hi := congrArg Inv.inv h
    simpa using hi
  have hconst : PowerSeries.constantCoeff (1 - tateLocalZInv F z₀) ≠ 0 := by
    rw [one_sub_tateLocalZInv_constantCoeff]
    exact sub_ne_zero.mpr (Ne.symm hz₁inv)
  apply (PowerSeries.inv_eq_iff_mul_eq_one hconst).mpr
  have hOne : 1 - tateLocalZ F z₀ = tateLocalOneSub F z₀ := by
    simp only [tateLocalZ, tateLocalOneSub, map_sub, map_one]
    ring
  calc
    (-tateLocalZ F z₀ * tateLocalOneSubInv F z₀) * (1 - tateLocalZInv F z₀) =
        tateLocalOneSubInv F z₀ *
          (tateLocalZ F z₀ * tateLocalZInv F z₀ - tateLocalZ F z₀) := by ring
    _ = tateLocalOneSubInv F z₀ * tateLocalOneSub F z₀ := by
      rw [tateLocalZ_mul_inv hz₀, ← hOne]
    _ = 1 := by rw [mul_comm]; exact tateLocalOneSub_mul_inv hz₁

/-- The nodal summand evaluated at the inverse local coordinate. -/
noncomputable def tateNodalInvertedLocal (F : Type*) [Field F] (z₀ : F) : F⟦X⟧ :=
  PowerSeries.C (1 / 12) + tateLocalZInv F z₀ * (1 - tateLocalZInv F z₀)⁻¹ ^ 2

lemma tateNodalInvertedLocal_eq {F : Type*} [Field F] {z₀ : F}
    (hz₀ : z₀ ≠ 0) (hz₁ : z₀ ≠ 1) :
    tateNodalInvertedLocal F z₀ = tateNodalLocal F z₀ := by
  rw [tateNodalInvertedLocal, one_sub_tateLocalZInv_inv hz₀ hz₁, tateNodalLocal]
  congr 1
  calc
    tateLocalZInv F z₀ * (-tateLocalZ F z₀ * tateLocalOneSubInv F z₀) ^ 2 =
        (tateLocalZ F z₀ * tateLocalZInv F z₀) *
          (tateLocalZ F z₀ * tateLocalOneSubInv F z₀ ^ 2) := by ring
    _ = tateLocalZ F z₀ * tateLocalOneSubInv F z₀ ^ 2 := by
      rw [tateLocalZ_mul_inv hz₀, one_mul]

/-- The bilateral coefficients evaluated at the inverse local coordinate. -/
noncomputable def tateBilateralInvertedLocal (F : Type*) [Field F]
    (z₀ : F) : (F⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun n =>
    ∑ ν ∈ n.divisors,
      PowerSeries.C ((n / ν : ℕ) : F) *
        ((tateLocalZInv F z₀) ^ (n / ν) + (tateLocalZInv F z₀)⁻¹ ^ (n / ν))

lemma tateBilateralInvertedLocal_eq {F : Type*} [Field F] {z₀ : F} (hz₀ : z₀ ≠ 0) :
    tateBilateralInvertedLocal F z₀ = tateLocalBilateral F z₀ := by
  simp [tateBilateralInvertedLocal, tateLocalBilateral,
    tateLocalZInv_inv hz₀, add_comm]

/-- The full Tate abscissa at the inverse local coordinate. -/
noncomputable def tateXInvertedLocal (F : Type*) [Field F]
    (z₀ : F) : (F⟦X⟧)⟦X⟧ :=
  PowerSeries.C (tateNodalInvertedLocal F z₀) + tateBilateralInvertedLocal F z₀ -
    PowerSeries.C (PowerSeries.C (2 : F)) *
      PowerSeries.map (PowerSeries.C : F →+* F⟦X⟧) (tateE F 1)

lemma tateXInvertedLocal_eq {F : Type*} [Field F] {z₀ : F}
    (hz₀ : z₀ ≠ 0) (hz₁ : z₀ ≠ 1) :
    tateXInvertedLocal F z₀ = tateXLocal F z₀ := by
  rw [tateXInvertedLocal, tateNodalInvertedLocal_eq hz₀ hz₁,
    tateBilateralInvertedLocal_eq hz₀, tateXLocal]

@[simp]
lemma tateLocalZInv_derivative {F : Type*} [Field F] (z₀ : F) :
    PowerSeries.derivative (tateLocalZInv F z₀) = -(tateLocalZInv F z₀) ^ 2 := by
  simp [tateLocalZInv, tateLocalZ]

lemma tateLocalZInv_derivative_mul_chainFactor {F : Type*} [Field F]
    {z₀ : F} (hz₀ : z₀ ≠ 0) :
    PowerSeries.derivative (tateLocalZInv F z₀) * (-(tateLocalZ F z₀) ^ 2) = 1 := by
  rw [tateLocalZInv_derivative]
  calc
    -(tateLocalZInv F z₀) ^ 2 * -(tateLocalZ F z₀) ^ 2 =
        (tateLocalZ F z₀ * tateLocalZInv F z₀) ^ 2 := by ring
    _ = 1 := by rw [tateLocalZ_mul_inv hz₀, one_pow]

/-- The ordinate at `u = z⁻¹`, using `du/dw = -u²` and the inverse chain factor
 `-z²`. -/
noncomputable def tateYInvertedLocal (F : Type*) [Field F]
    (z₀ : F) : (F⟦X⟧)⟦X⟧ :=
  PowerSeries.C (PowerSeries.C (1 / 2) * tateLocalZInv F z₀) *
    PowerSeries.C (-(tateLocalZ F z₀) ^ 2) *
      tateInnerDerivative (tateXInvertedLocal F z₀)

lemma tateYInvertedLocal_eq_neg {F : Type*} [Field F] {z₀ : F}
    (hz₀ : z₀ ≠ 0) (hz₁ : z₀ ≠ 1) :
    tateYInvertedLocal F z₀ = -tateYLocal F z₀ := by
  have hfactor :
      (PowerSeries.C (1 / 2) * tateLocalZInv F z₀) * (-(tateLocalZ F z₀) ^ 2) =
        -(PowerSeries.C (1 / 2) * tateLocalZ F z₀) := by
    calc
      (PowerSeries.C (1 / 2) * tateLocalZInv F z₀) * (-(tateLocalZ F z₀) ^ 2) =
          -PowerSeries.C (1 / 2) *
            (tateLocalZ F z₀ * tateLocalZInv F z₀) * tateLocalZ F z₀ := by ring
      _ = -(PowerSeries.C (1 / 2) * tateLocalZ F z₀) := by
        rw [tateLocalZ_mul_inv hz₀]
        ring
  have hfactorC :
      PowerSeries.C (PowerSeries.C (1 / 2) * tateLocalZInv F z₀) *
          PowerSeries.C (-(tateLocalZ F z₀) ^ 2) =
        PowerSeries.C (-(PowerSeries.C (1 / 2) * tateLocalZ F z₀)) := by
    rw [← map_mul, hfactor]
  rw [tateYInvertedLocal, tateXInvertedLocal_eq hz₀ hz₁, hfactorC,
    tateYLocal, map_neg, neg_mul]

end BourbakiBoxSums
