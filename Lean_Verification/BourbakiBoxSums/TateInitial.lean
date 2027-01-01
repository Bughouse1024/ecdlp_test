import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Initial data for the Tate formal path

This file proves the finite-field Jacobian and nodal-coordinate algebra.  It
does not yet assert existence or uniqueness of the formal implicit solution.
-/

namespace BourbakiBoxSums

open Matrix

/-- Jacobian of `(λ,q) ↦ (λ⁴A_T(q),λ⁶B_T(q))` at `(1,0)`. -/
def tateLambdaQJacobian (F : Type*) [Field F] : Matrix (Fin 2) (Fin 2) F :=
  !![-(1 / 12), -5; 1 / (12 ^ 2), -(7 / 12)]

lemma tateLambdaQJacobian_det {F : Type*} [Field F] (h12 : (12 : F) ≠ 0) :
    (tateLambdaQJacobian F).det = 1 / 12 := by
  rw [tateLambdaQJacobian, Matrix.det_fin_two_of]
  have h144 : (144 : F) ≠ 0 := by
    have h := pow_ne_zero 2 h12
    norm_num at h ⊢
    exact h
  field_simp
  ring

lemma tateLambdaQJacobian_det_ne_zero {F : Type*} [Field F] (h12 : (12 : F) ≠ 0) :
    (tateLambdaQJacobian F).det ≠ 0 := by
  rw [tateLambdaQJacobian_det h12]
  exact one_div_ne_zero h12

/-- The Tate abscissa on the nodal fibre, before the irrelevant constant `E₁`
 is expanded. -/
def nodalX0 {F : Type*} [Field F] (z : F) : F := 1 / 12 + z / (1 - z) ^ 2

/-- The derivative in `z` of `z/(1-z)^2`, written as a rational function. -/
def nodalX0Derivative {F : Type*} [Field F] (z : F) : F := (1 + z) / (1 - z) ^ 3

lemma nodalX0Derivative_ne_zero {F : Type*} [Field F] {z : F}
    (hz : z ≠ 1) (hzneg : z ≠ -1) : nodalX0Derivative z ≠ 0 := by
  apply div_ne_zero
  · intro h
    apply hzneg
    have : (1 : F) + z = 0 := h
    linear_combination this
  · exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hz))

/-- Exact difference formula for two nodal-fibre abscissae. -/
lemma nodalX0_sub {F : Type*} [Field F] {z w : F} (hz : z ≠ 1) (hw : w ≠ 1) :
    nodalX0 z - nodalX0 w =
      (z - w) * (1 - z * w) / ((1 - z) ^ 2 * (1 - w) ^ 2) := by
  have hz' : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have hw' : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  simp only [nodalX0]
  field_simp
  ring

/-- The defining derivative identity, cross-multiplied at a regular point. -/
lemma nodalX0Derivative_cross_mul {F : Type*} [Field F] {z : F} (hz : z ≠ 1) :
    nodalX0Derivative z * (1 - z) ^ 3 = 1 + z := by
  have hz' : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  simp [nodalX0Derivative, hz']

lemma nodalX0_inv {F : Type*} [Field F] {z : F} (hz₀ : z ≠ 0) (hz₁ : z ≠ 1) :
    nodalX0 z⁻¹ = nodalX0 z := by
  have hz₁inv : z⁻¹ ≠ 1 := by
    intro h
    apply hz₁
    have hi := congrArg Inv.inv h
    simpa using hi
  have hden : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz₁)
  have hdeninv : 1 - z⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm hz₁inv)
  simp only [nodalX0]
  field_simp [hz₀, hden, hdeninv]
  ring

lemma nodalX0Derivative_inv {F : Type*} [Field F] {z : F}
    (hz₀ : z ≠ 0) (hz₁ : z ≠ 1) :
    nodalX0Derivative z⁻¹ = -z ^ 2 * nodalX0Derivative z := by
  have hz₁inv : z⁻¹ ≠ 1 := by
    intro h
    apply hz₁
    have hi := congrArg Inv.inv h
    simpa using hi
  have hden : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz₁)
  have hdeninv : 1 - z⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm hz₁inv)
  simp only [nodalX0Derivative]
  field_simp [hz₀, hden, hdeninv]
  ring

/-- Inversion reverses the ordinate on the nodal fibre. -/
lemma nodalY0_inv {F : Type*} [Field F] {z : F} (hz₀ : z ≠ 0) (hz₁ : z ≠ 1) :
    (1 / 2) * z⁻¹ * nodalX0Derivative z⁻¹ =
      -((1 / 2) * z * nodalX0Derivative z) := by
  rw [nodalX0Derivative_inv hz₀ hz₁]
  have hz : z⁻¹ * z ^ 2 = z := by
    field_simp [hz₀]
  calc
    (1 / 2) * z⁻¹ * (-z ^ 2 * nodalX0Derivative z) =
        -(1 / 2) * (z⁻¹ * z ^ 2) * nodalX0Derivative z := by ring
    _ = -((1 / 2) * z * nodalX0Derivative z) := by rw [hz]; ring

end BourbakiBoxSums
