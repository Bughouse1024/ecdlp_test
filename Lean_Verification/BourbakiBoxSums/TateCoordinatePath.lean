import BourbakiBoxSums.TateFormalPath
import BourbakiBoxSums.TateCoordinates

/-!
# Tate coordinates along the truncated formal path

Substitution of the zero-constant-term path coordinate `q` is evaluation of the
outer power series.  Its coefficients remain formal series in the local inner
variable `w = z - z₀`; no Laurent localization or analytic convergence is used.
-/

namespace BourbakiBoxSums

open scoped PowerSeries

/-- Take an inner coefficient and then descend its constant term to the scalar
 field. -/
noncomputable def truncatedCoeffConstant {F : Type*} [Field F] (N k : ℕ) :
    (Truncated F N)⟦X⟧ →+ F :=
  (truncatedConstantCoeff N).toAddMonoidHom.comp
    (PowerSeries.coeff k).toAddMonoidHom

@[simp]
lemma truncatedCoeffConstant_apply {F : Type*} [Field F] (N k : ℕ)
    (g : (Truncated F N)⟦X⟧) :
    truncatedCoeffConstant N k g =
      truncatedConstantCoeff N (PowerSeries.coeff k g) := rfl

/-- Constant terms of all inner coefficients are obtained by setting the outer
 variable to zero before substitution. -/
lemma truncatedConstantCoeff_coeff_eval₂DiscreteMap {F : Type*} [Field F]
    {N : ℕ} {q : Truncated F N} (hq : truncatedConstantCoeff N q = 0)
    (k : ℕ) (g : (F⟦X⟧)⟦X⟧) :
    truncatedConstantCoeff N
        (PowerSeries.coeff k
          (eval₂DiscreteMap (PowerSeries.map (truncatedScalar F N))
            (PowerSeries.C q) g)) =
      PowerSeries.coeff k (PowerSeries.constantCoeff g) := by
  letI : UniformSpace (F⟦X⟧) := ⊥
  letI : UniformSpace ((Truncated F N)⟦X⟧) := ⊥
  letI : UniformSpace F := ⊥
  have hqnil : IsNilpotent q := isNilpotent_of_truncatedConstantCoeff_eq_zero q hq
  have hCqnil : IsNilpotent (PowerSeries.C q : (Truncated F N)⟦X⟧) :=
    hqnil.map PowerSeries.C
  have hsum := PowerSeries.hasSum_eval₂
    (φ := PowerSeries.map (truncatedScalar F N)) (a := PowerSeries.C q)
    continuous_of_discreteTopology hCqnil.isTopologicallyNilpotent g
  have hmap := hsum.map (truncatedCoeffConstant N k) continuous_of_discreteTopology
  change HasSum _ (truncatedConstantCoeff N
    (PowerSeries.coeff k
      (eval₂DiscreteMap (PowerSeries.map (truncatedScalar F N))
        (PowerSeries.C q) g))) at hmap
  have hCpow (n : ℕ) :
      (PowerSeries.C q : (Truncated F N)⟦X⟧) ^ n = PowerSeries.C (q ^ n) :=
    (map_pow PowerSeries.C q n).symm
  have hconstpow (n : ℕ) : truncatedConstantCoeff N (q ^ n) = 0 ^ n := by
    rw [map_pow, hq]
  simp only [Function.comp_def, truncatedCoeffConstant_apply, hCpow,
    PowerSeries.coeff_mul_C, map_mul, hconstpow, PowerSeries.coeff_map,
    truncatedConstantCoeff_scalar] at hmap
  have hsingle : HasSum
      (fun d : ℕ => PowerSeries.coeff k (PowerSeries.coeff d g) * (0 : F) ^ d)
      (PowerSeries.coeff k (PowerSeries.constantCoeff g)) := by
    convert hasSum_single
      (f := fun d : ℕ => PowerSeries.coeff k (PowerSeries.coeff d g) * (0 : F) ^ d) 0
      (fun d hd => by simp [zero_pow hd]) using 1 <;>
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact hmap.unique hsingle

/-- Evaluation at a zero-constant-term inner point preserves the descended
 constant term. -/
lemma truncatedConstantCoeff_eval₂Discrete_of_eq_zero {F : Type*} [Field F]
    {N : ℕ} {w : Truncated F N} (hw : truncatedConstantCoeff N w = 0)
    (g : (Truncated F N)⟦X⟧) :
    truncatedConstantCoeff N (eval₂Discrete w g) =
      truncatedConstantCoeff N (PowerSeries.constantCoeff g) := by
  letI : UniformSpace (Truncated F N) := ⊥
  letI : UniformSpace F := ⊥
  have hwnil : IsNilpotent w := isNilpotent_of_truncatedConstantCoeff_eq_zero w hw
  have hsum := PowerSeries.hasSum_eval₂ (φ := RingHom.id (Truncated F N)) (a := w)
    continuous_id hwnil.isTopologicallyNilpotent g
  have hmap := hsum.map (truncatedConstantCoeff N).toAddMonoidHom
    continuous_of_discreteTopology
  change HasSum
    (fun d : ℕ => truncatedConstantCoeff N (PowerSeries.coeff d g * w ^ d))
    (truncatedConstantCoeff N (eval₂Discrete w g)) at hmap
  simp only [map_mul, map_pow, hw] at hmap
  have hsingle : HasSum
      (fun d : ℕ => truncatedConstantCoeff N (PowerSeries.coeff d g) * (0 : F) ^ d)
      (truncatedConstantCoeff N (PowerSeries.constantCoeff g)) := by
    convert hasSum_single
      (f := fun d : ℕ => truncatedConstantCoeff N (PowerSeries.coeff d g) * (0 : F) ^ d) 0
      (fun d hd => by simp [zero_pow hd]) using 1
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact hmap.unique hsingle

/-- The local Tate abscissa after substitution of the path coordinate `q`. -/
noncomputable def tateXAt (F : Type*) [Field F] (N : ℕ) (z₀ : F)
    (q : Truncated F N) : (Truncated F N)⟦X⟧ :=
  eval₂DiscreteMap (PowerSeries.map (truncatedScalar F N))
    (PowerSeries.C q) (tateXLocal F z₀)

/-- The local Tate ordinate after substitution of the path coordinate `q`. -/
noncomputable def tateYAt (F : Type*) [Field F] (N : ℕ) (z₀ : F)
    (q : Truncated F N) : (Truncated F N)⟦X⟧ :=
  eval₂DiscreteMap (PowerSeries.map (truncatedScalar F N))
    (PowerSeries.C q) (tateYLocal F z₀)

/-- The abscissa of the inverse-coordinate branch after outer substitution. -/
noncomputable def tateXInvertedAt (F : Type*) [Field F] (N : ℕ) (z₀ : F)
    (q : Truncated F N) : (Truncated F N)⟦X⟧ :=
  eval₂DiscreteMap (PowerSeries.map (truncatedScalar F N))
    (PowerSeries.C q) (tateXInvertedLocal F z₀)

/-- The ordinate of the inverse-coordinate branch after outer substitution. -/
noncomputable def tateYInvertedAt (F : Type*) [Field F] (N : ℕ) (z₀ : F)
    (q : Truncated F N) : (Truncated F N)⟦X⟧ :=
  eval₂DiscreteMap (PowerSeries.map (truncatedScalar F N))
    (PowerSeries.C q) (tateYInvertedLocal F z₀)

lemma tateXInvertedAt_eq {F : Type*} [Field F] (N : ℕ) {z₀ : F}
    (q : Truncated F N) (hz₀ : z₀ ≠ 0) (hz₁ : z₀ ≠ 1) :
    tateXInvertedAt F N z₀ q = tateXAt F N z₀ q := by
  rw [tateXInvertedAt, tateXInvertedLocal_eq hz₀ hz₁, tateXAt]

lemma tateYInvertedAt_eq_neg {F : Type*} [Field F] {N : ℕ} {q : Truncated F N}
    (hq : truncatedConstantCoeff N q = 0) {z₀ : F} (hz₀ : z₀ ≠ 0) (hz₁ : z₀ ≠ 1) :
    tateYInvertedAt F N z₀ q = -tateYAt F N z₀ q := by
  have hqnil : IsNilpotent q := isNilpotent_of_truncatedConstantCoeff_eq_zero q hq
  have hCqnil : IsNilpotent (PowerSeries.C q : (Truncated F N)⟦X⟧) :=
    hqnil.map PowerSeries.C
  rw [tateYInvertedAt, tateYInvertedLocal_eq_neg hz₀ hz₁,
    eval₂DiscreteMap_neg _ hCqnil, tateYAt]

lemma truncatedConstantCoeff_coeff_tateXAt {F : Type*} [Field F]
    {N : ℕ} {q : Truncated F N} (hq : truncatedConstantCoeff N q = 0)
    (z₀ : F) (k : ℕ) :
    truncatedConstantCoeff N (PowerSeries.coeff k (tateXAt F N z₀ q)) =
      PowerSeries.coeff k (tateNodalLocal F z₀) := by
  rw [tateXAt, truncatedConstantCoeff_coeff_eval₂DiscreteMap hq,
    tateXLocal_constantCoeff]

lemma truncatedConstantCoeff_coeff_tateYAt {F : Type*} [Field F]
    {N : ℕ} {q : Truncated F N} (hq : truncatedConstantCoeff N q = 0)
    (z₀ : F) (k : ℕ) :
    truncatedConstantCoeff N (PowerSeries.coeff k (tateYAt F N z₀ q)) =
      PowerSeries.coeff k (PowerSeries.constantCoeff (tateYLocal F z₀)) := by
  rw [tateYAt, truncatedConstantCoeff_coeff_eval₂DiscreteMap hq]

lemma truncatedConstantCoeff_tateXAt_constant {F : Type*} [Field F]
    {N : ℕ} {q : Truncated F N} (hq : truncatedConstantCoeff N q = 0)
    {z₀ : F} (hz₁ : z₀ ≠ 1) :
    truncatedConstantCoeff N (PowerSeries.constantCoeff (tateXAt F N z₀ q)) =
      nodalX0 z₀ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    truncatedConstantCoeff_coeff_tateXAt hq,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,
    tateNodalLocal_constantCoeff hz₁]

lemma truncatedConstantCoeff_tateXAt_coeff_one {F : Type*} [Field F]
    {N : ℕ} {q : Truncated F N} (hq : truncatedConstantCoeff N q = 0)
    {z₀ : F} (hz₁ : z₀ ≠ 1) :
    truncatedConstantCoeff N (PowerSeries.coeff 1 (tateXAt F N z₀ q)) =
      nodalX0Derivative z₀ := by
  rw [truncatedConstantCoeff_coeff_tateXAt hq, tateNodalLocal_coeff_one hz₁]

/-- The scaled scalar equation for the local offset `w = z - z₀`. -/
noncomputable def tateZEquation {F : Type*} [Field F] (N : ℕ) (z₀ : F)
    (q l xline : Truncated F N) : (Truncated F N)⟦X⟧ :=
  PowerSeries.C ((1 + l) ^ 2) * tateXAt F N z₀ q - PowerSeries.C xline

lemma eval₂Discrete_tateZEquation {F : Type*} [Field F] {N : ℕ}
    (z₀ : F) (q l xline : Truncated F N) {w : Truncated F N}
    (hw : IsNilpotent w) :
    eval₂Discrete w (tateZEquation N z₀ q l xline) =
      (1 + l) ^ 2 * eval₂Discrete w (tateXAt F N z₀ q) - xline := by
  rw [tateZEquation, eval₂Discrete_sub hw, eval₂Discrete_mul hw,
    eval₂Discrete_C, eval₂Discrete_C]

/-- The object-level scaled abscissa equation and its initial condition. -/
def IsTateAbscissaPath {F : Type*} [Field F] (N : ℕ) (z₀ : F)
    (q l xline w : Truncated F N) : Prop :=
  truncatedConstantCoeff N w = 0 ∧
    xline = (1 + l) ^ 2 * eval₂Discrete w (tateXAt F N z₀ q)

/-- At a nonzero nodal derivative, the scaled local Tate abscissa has a unique
 formal branch through `z₀` at every fixed polynomial precision. -/
theorem existsUnique_tateAbscissaPath {F : Type*} [Field F] (N : ℕ)
    (z₀ : F) (q l xline : Truncated F N)
    (hq : truncatedConstantCoeff N q = 0) (hl : truncatedConstantCoeff N l = 0)
    (hz₁ : z₀ ≠ 1) (hx : truncatedConstantCoeff N xline = nodalX0 z₀)
    (hderiv : nodalX0Derivative z₀ ≠ 0) :
    ∃! w : Truncated F N, IsTateAbscissaPath N z₀ q l xline w := by
  have hconst : truncatedConstantCoeff N
      (PowerSeries.constantCoeff (tateZEquation N z₀ q l xline)) = 0 := by
    simp only [tateZEquation, map_sub, map_mul, PowerSeries.constantCoeff_C,
      map_pow, map_add, map_one, hl, add_zero, one_pow, one_mul,
      truncatedConstantCoeff_tateXAt_constant hq hz₁, hx, sub_self]
  have hlinear : truncatedConstantCoeff N
      (PowerSeries.coeff 1 (tateZEquation N z₀ q l xline)) ≠ 0 := by
    rw [tateZEquation, map_sub, PowerSeries.coeff_C_mul]
    simpa only [map_sub, map_mul, PowerSeries.coeff_C, one_ne_zero,
      ↓reduceIte, map_zero, sub_zero, map_pow, map_add, map_one, hl, add_zero,
      one_pow, one_mul, truncatedConstantCoeff_tateXAt_coeff_one hq hz₁] using hderiv
  obtain ⟨w, ⟨hw, hwroot⟩, hwunique⟩ :=
    existsUnique_truncated_eval₂_eq_zero N (tateZEquation N z₀ q l xline) hconst hlinear
  have hwnil : IsNilpotent w := isNilpotent_of_truncatedConstantCoeff_eq_zero w hw
  have hweq : xline = (1 + l) ^ 2 * eval₂Discrete w (tateXAt F N z₀ q) := by
    rw [eval₂Discrete_tateZEquation z₀ q l xline hwnil, sub_eq_zero] at hwroot
    exact hwroot.symm
  refine ⟨w, ⟨hw, hweq⟩, ?_⟩
  intro v hv
  apply hwunique v
  refine ⟨hv.1, ?_⟩
  have hvnil : IsNilpotent v := isNilpotent_of_truncatedConstantCoeff_eq_zero v hv.1
  rw [eval₂Discrete_tateZEquation z₀ q l xline hvnil, ← hv.2, sub_self]

/-- All three equations for one point on the Tate formal path. -/
def IsTatePointPath {F : Type*} [Field F] (N : ℕ)
    (Aline Bline xline : Truncated F N) (z₀ : F)
    (q l w : Truncated F N) : Prop :=
  IsTateScalePath N Aline Bline q l ∧ IsTateAbscissaPath N z₀ q l xline w

/-- Existence and uniqueness of the scaled Tate path for one point. -/
theorem existsUnique_tatePointPath {F : Type*} [Field F] (N : ℕ)
    (Aline Bline xline : Truncated F N) (z₀ : F) (h12 : (12 : F) ≠ 0)
    (hA : truncatedConstantCoeff N Aline = -(1 / 48))
    (hB : truncatedConstantCoeff N Bline = 1 / 864)
    (hx : truncatedConstantCoeff N xline = nodalX0 z₀)
    (hz₁ : z₀ ≠ 1) (hderiv : nodalX0Derivative z₀ ≠ 0) :
    ∃! p : (Truncated F N × Truncated F N) × Truncated F N,
      IsTatePointPath N Aline Bline xline z₀ p.1.1 p.1.2 p.2 := by
  obtain ⟨ql, hql, hqlunique⟩ := existsUnique_tateScalePath N Aline Bline h12 hA hB
  obtain ⟨w, hw, hwunique⟩ := existsUnique_tateAbscissaPath N z₀ ql.1 ql.2 xline
    hql.1 hql.2.1 hz₁ hx hderiv
  refine ⟨(ql, w), ⟨hql, hw⟩, ?_⟩
  intro p hp
  have hpql : p.1 = ql := hqlunique p.1 hp.1
  have hpw : IsTateAbscissaPath N z₀ ql.1 ql.2 xline p.2 := by
    simpa only [hpql] using hp.2
  exact Prod.ext hpql (hwunique p.2 hpw)

lemma truncatedConstantCoeff_tateYAt_eval {F : Type*} [Field F]
    {N : ℕ} {q w : Truncated F N} (hq : truncatedConstantCoeff N q = 0)
    (hw : truncatedConstantCoeff N w = 0) {z₀ : F} (hz₁ : z₀ ≠ 1) :
    truncatedConstantCoeff N (eval₂Discrete w (tateYAt F N z₀ q)) =
      (1 / 2) * z₀ * nodalX0Derivative z₀ := by
  calc
    truncatedConstantCoeff N (eval₂Discrete w (tateYAt F N z₀ q)) =
        truncatedConstantCoeff N (PowerSeries.constantCoeff (tateYAt F N z₀ q)) :=
      truncatedConstantCoeff_eval₂Discrete_of_eq_zero hw _
    _ = PowerSeries.constantCoeff (PowerSeries.constantCoeff (tateYLocal F z₀)) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply (tateYAt F N z₀ q),
        truncatedConstantCoeff_coeff_tateYAt hq,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
    _ = (1 / 2) * z₀ * nodalX0Derivative z₀ := tateYLocal_initial hz₁

/-- The ordinate on the scaled Tate path, with `lambda = 1 + l`. -/
noncomputable def tateScaledYAt (F : Type*) [Field F] (N : ℕ) (z₀ : F)
    (q l w : Truncated F N) : Truncated F N :=
  (1 + l) ^ 3 * eval₂Discrete w (tateYAt F N z₀ q)

/-- The scaled ordinate on the inverse-coordinate branch. -/
noncomputable def tateScaledYInvertedAt (F : Type*) [Field F] (N : ℕ) (z₀ : F)
    (q l w : Truncated F N) : Truncated F N :=
  (1 + l) ^ 3 * eval₂Discrete w (tateYInvertedAt F N z₀ q)

lemma tateScaledYInvertedAt_eq_neg {F : Type*} [Field F] {N : ℕ}
    {q w : Truncated F N} (hq : truncatedConstantCoeff N q = 0)
    (hw : truncatedConstantCoeff N w = 0) (l : Truncated F N) {z₀ : F}
    (hz₀ : z₀ ≠ 0) (hz₁ : z₀ ≠ 1) :
    tateScaledYInvertedAt F N z₀ q l w = -tateScaledYAt F N z₀ q l w := by
  have hwnil : IsNilpotent w := isNilpotent_of_truncatedConstantCoeff_eq_zero w hw
  rw [tateScaledYInvertedAt, tateYInvertedAt_eq_neg hq hz₀ hz₁,
    eval₂Discrete_neg hwnil, tateScaledYAt]
  ring

lemma truncatedConstantCoeff_tateScaledYAt {F : Type*} [Field F]
    {N : ℕ} {q l w : Truncated F N} (hq : truncatedConstantCoeff N q = 0)
    (hl : truncatedConstantCoeff N l = 0) (hw : truncatedConstantCoeff N w = 0)
    {z₀ : F} (hz₁ : z₀ ≠ 1) :
    truncatedConstantCoeff N (tateScaledYAt F N z₀ q l w) =
      (1 / 2) * z₀ * nodalX0Derivative z₀ := by
  simp only [tateScaledYAt, map_mul, map_pow, map_add, map_one, hl, map_zero,
    add_zero, one_pow, one_mul, truncatedConstantCoeff_tateYAt_eval hq hw hz₁]

lemma truncatedConstantCoeff_tateScaledYAt_ne_zero {F : Type*} [Field F]
    {N : ℕ} {q l w : Truncated F N} (hq : truncatedConstantCoeff N q = 0)
    (hl : truncatedConstantCoeff N l = 0) (hw : truncatedConstantCoeff N w = 0)
    {z₀ : F} (h12 : (12 : F) ≠ 0) (hz₀ : z₀ ≠ 0) (hz₁ : z₀ ≠ 1)
    (hzneg : z₀ ≠ -1) :
    truncatedConstantCoeff N (tateScaledYAt F N z₀ q l w) ≠ 0 := by
  rw [truncatedConstantCoeff_tateScaledYAt hq hl hw hz₁]
  exact mul_ne_zero
    (mul_ne_zero (one_div_ne_zero (two_ne_zero_of_twelve_ne_zero h12)) hz₀)
    (nodalX0Derivative_ne_zero hz₁ hzneg)

end BourbakiBoxSums
