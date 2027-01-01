import BourbakiBoxSums.FormalImplicitTruncated
import BourbakiBoxSums.TateSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Tate formal path at fixed precision

The two leading equations are solved without a bivariate implicit-function
axiom.  Eliminating `lambda` gives a scalar equation for `q`; its linear
coefficient is nonzero whenever `12` is nonzero.  The scale `lambda = 1 + l`
is then recovered from the first equation.
-/

namespace BourbakiBoxSums

open Polynomial
open scoped PowerSeries

/-- Constant scalars embedded in the truncated coefficient ring. -/
noncomputable def truncatedScalar (F : Type*) [Field F] (N : ℕ) : F →+* Truncated F N :=
  (truncate F N).comp Polynomial.C

@[simp]
lemma truncatedConstantCoeff_scalar {F : Type*} [Field F] (N : ℕ) (c : F) :
    truncatedConstantCoeff N (truncatedScalar F N c) = c := by
  simp [truncatedScalar]

/-- The Tate `A`-coefficient with scalars embedded at precision `N`. -/
noncomputable def tateATruncated (F : Type*) [Field F] (N : ℕ) : (Truncated F N)⟦X⟧ :=
  PowerSeries.map (truncatedScalar F N) (tateA F)

/-- The Tate `B`-coefficient with scalars embedded at precision `N`. -/
noncomputable def tateBTruncated (F : Type*) [Field F] (N : ℕ) : (Truncated F N)⟦X⟧ :=
  PowerSeries.map (truncatedScalar F N) (tateB F)

@[simp]
lemma tateATruncated_coeff_zero {F : Type*} [Field F] (N : ℕ) :
    PowerSeries.coeff 0 (tateATruncated F N) = truncatedScalar F N (-(1 / 48)) := by
  simp [tateATruncated]

@[simp]
lemma tateBTruncated_coeff_zero {F : Type*} [Field F] (N : ℕ) :
    PowerSeries.coeff 0 (tateBTruncated F N) = truncatedScalar F N (1 / 864) := by
  simp [tateBTruncated]

@[simp]
lemma tateATruncated_coeff_one {F : Type*} [Field F] (N : ℕ) :
    PowerSeries.coeff 1 (tateATruncated F N) = truncatedScalar F N (-5) := by
  simp [tateATruncated]

@[simp]
lemma tateBTruncated_coeff_one {F : Type*} [Field F] (N : ℕ) :
    PowerSeries.coeff 1 (tateBTruncated F N) = truncatedScalar F N (-(7 / 12)) := by
  simp [tateBTruncated]

@[simp]
lemma tateATruncated_constantCoeff {F : Type*} [Field F] (N : ℕ) :
    PowerSeries.constantCoeff (tateATruncated F N) = truncatedScalar F N (-(1 / 48)) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, tateATruncated_coeff_zero]

@[simp]
lemma tateBTruncated_constantCoeff {F : Type*} [Field F] (N : ℕ) :
    PowerSeries.constantCoeff (tateBTruncated F N) = truncatedScalar F N (1 / 864) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, tateBTruncated_coeff_zero]

/-- Constant terms commute with evaluation of an embedded scalar series at a
 zero-constant-term truncated class. -/
lemma truncatedConstantCoeff_eval₂Discrete_map {F : Type*} [Field F]
    {N : ℕ} {q : Truncated F N} (hq : truncatedConstantCoeff N q = 0)
    (g : F⟦X⟧) :
    truncatedConstantCoeff N
        (eval₂Discrete q (PowerSeries.map (truncatedScalar F N) g)) =
      PowerSeries.constantCoeff g := by
  letI : UniformSpace (Truncated F N) := ⊥
  letI : UniformSpace F := ⊥
  have hqnil : IsNilpotent q := isNilpotent_of_truncatedConstantCoeff_eq_zero q hq
  have hsum := PowerSeries.hasSum_eval₂ (φ := RingHom.id (Truncated F N)) (a := q)
    continuous_id hqnil.isTopologicallyNilpotent
    (PowerSeries.map (truncatedScalar F N) g)
  have hmap := hsum.map (truncatedConstantCoeff N) continuous_of_discreteTopology
  change HasSum _ (truncatedConstantCoeff N
    (eval₂Discrete q (PowerSeries.map (truncatedScalar F N) g))) at hmap
  simp only [Function.comp_def, map_mul, map_pow, RingHom.id_apply,
    PowerSeries.coeff_map, truncatedConstantCoeff_scalar, hq] at hmap
  have hsingle : HasSum (fun d : ℕ => PowerSeries.coeff d g * (0 : F) ^ d)
      (PowerSeries.coeff 0 g) := by
    convert hasSum_single (f := fun d : ℕ => PowerSeries.coeff d g * (0 : F) ^ d) 0
      (fun d hd => by simp [zero_pow hd]) using 1 <;> simp
  have h := hmap.unique hsingle
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h

lemma two_ne_zero_of_twelve_ne_zero {F : Type*} [Field F]
    (h12 : (12 : F) ≠ 0) : (2 : F) ≠ 0 := by
  intro h2
  apply h12
  calc
    (12 : F) = 6 * 2 := by norm_num
    _ = 0 := by rw [h2, mul_zero]

lemma sixteen_ne_zero_of_twelve_ne_zero {F : Type*} [Field F]
    (h12 : (12 : F) ≠ 0) : (16 : F) ≠ 0 := by
  have h := pow_ne_zero 4 (two_ne_zero_of_twelve_ne_zero h12)
  norm_num at h ⊢
  exact h

/-- The scalar equation obtained by eliminating `lambda` from the two Tate
 scaling equations. -/
noncomputable def tateQEquation {F : Type*} [Field F] (N : ℕ)
    (Aline Bline : Truncated F N) : (Truncated F N)⟦X⟧ :=
  PowerSeries.C (Aline ^ 3) * (tateBTruncated F N) ^ 2 -
    PowerSeries.C (Bline ^ 2) * (tateATruncated F N) ^ 3

@[simp]
lemma tateQEquation_constantCoeff {F : Type*} [Field F] (N : ℕ)
    (Aline Bline : Truncated F N) :
    PowerSeries.constantCoeff (tateQEquation N Aline Bline) =
      Aline ^ 3 * truncatedScalar F N (1 / 864) ^ 2 -
        Bline ^ 2 * truncatedScalar F N (-(1 / 48)) ^ 3 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [tateQEquation]

lemma tateQEquation_coeff_one {F : Type*} [Field F] (N : ℕ)
    (Aline Bline : Truncated F N) :
    PowerSeries.coeff 1 (tateQEquation N Aline Bline) =
      Aline ^ 3 * (2 * truncatedScalar F N (-(7 / 12)) * truncatedScalar F N (1 / 864)) -
        Bline ^ 2 * (3 * truncatedScalar F N (-5) * truncatedScalar F N (-(1 / 48)) ^ 2) := by
  simp [tateQEquation, PowerSeries.coeff_one_mul, PowerSeries.coeff_one_pow]
  ring

lemma tateQEquation_constantCoeff_vanishes {F : Type*} [Field F] (N : ℕ)
    (Aline Bline : Truncated F N)
    (hA : truncatedConstantCoeff N Aline = -(1 / 48))
    (hB : truncatedConstantCoeff N Bline = 1 / 864) :
    truncatedConstantCoeff N
      (PowerSeries.constantCoeff (tateQEquation N Aline Bline)) = 0 := by
  rw [tateQEquation_constantCoeff]
  simp only [map_sub, map_mul, map_pow, truncatedConstantCoeff_scalar, hA, hB]
  ring

lemma tateQEquation_coeff_one_constant {F : Type*} [Field F] (N : ℕ)
    (Aline Bline : Truncated F N) (h12 : (12 : F) ≠ 0)
    (hA : truncatedConstantCoeff N Aline = -(1 / 48))
    (hB : truncatedConstantCoeff N Bline = 1 / 864) :
    truncatedConstantCoeff N (PowerSeries.coeff 1 (tateQEquation N Aline Bline)) =
      1 / (16 * 12 ^ 6) := by
  rw [tateQEquation_coeff_one]
  simp only [map_sub, map_mul, map_pow, map_ofNat, truncatedConstantCoeff_scalar, hA, hB]
  have h4 : (4 : F) ≠ 0 := by
    intro h4
    apply h12
    calc
      (12 : F) = 3 * 4 := by norm_num
      _ = 0 := by rw [h4, mul_zero]
  have h48 : (48 : F) ≠ 0 := by
    calc
      (48 : F) = 4 * 12 := by norm_num
      _ ≠ 0 := mul_ne_zero h4 h12
  have h6 : (6 : F) ≠ 0 := by
    intro h6
    apply h12
    calc
      (12 : F) = 2 * 6 := by norm_num
      _ = 0 := by rw [h6, mul_zero]
  have h144 : (144 : F) ≠ 0 := by
    have h := pow_ne_zero 2 h12
    norm_num at h ⊢
    exact h
  have h864 : (864 : F) ≠ 0 := by
    calc
      (864 : F) = 6 * 144 := by norm_num
      _ ≠ 0 := mul_ne_zero h6 h144
  have h16 := sixteen_ne_zero_of_twelve_ne_zero h12
  field_simp [h48, h864, h12, h16]
  norm_num

/-- Existence and uniqueness of the zero-constant-term `q` component of the
 Tate formal path at precision `N`. -/
theorem existsUnique_tateQ {F : Type*} [Field F] (N : ℕ)
    (Aline Bline : Truncated F N) (h12 : (12 : F) ≠ 0)
    (hA : truncatedConstantCoeff N Aline = -(1 / 48))
    (hB : truncatedConstantCoeff N Bline = 1 / 864) :
    ∃! q : Truncated F N, truncatedConstantCoeff N q = 0 ∧
      eval₂Discrete q (tateQEquation N Aline Bline) = 0 := by
  apply existsUnique_truncated_eval₂_eq_zero
  · exact tateQEquation_constantCoeff_vanishes N Aline Bline hA hB
  · rw [tateQEquation_coeff_one_constant N Aline Bline h12 hA hB]
    exact one_div_ne_zero
      (mul_ne_zero (sixteen_ne_zero_of_twelve_ne_zero h12) (pow_ne_zero 6 h12))

/-- The equation for `l`, where the scale is `lambda = 1 + l`. -/
noncomputable def tateLambdaEquation {F : Type*} [Field F] (N : ℕ)
    (Aline Aq : Truncated F N) : (Truncated F N)⟦X⟧ :=
  PowerSeries.C Aq * (1 + PowerSeries.X) ^ 4 - PowerSeries.C Aline

@[simp]
lemma tateLambdaEquation_constantCoeff {F : Type*} [Field F] (N : ℕ)
    (Aline Aq : Truncated F N) :
    PowerSeries.constantCoeff (tateLambdaEquation N Aline Aq) = Aq - Aline := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [tateLambdaEquation]

lemma tateLambdaEquation_coeff_one {F : Type*} [Field F] (N : ℕ)
    (Aline Aq : Truncated F N) :
    PowerSeries.coeff 1 (tateLambdaEquation N Aline Aq) = 4 * Aq := by
  simp [tateLambdaEquation, PowerSeries.coeff_one_mul, PowerSeries.coeff_one_pow]
  ring

lemma truncatedConstantCoeff_tateA_eval {F : Type*} [Field F]
    {N : ℕ} {q : Truncated F N} (hq : truncatedConstantCoeff N q = 0) :
    truncatedConstantCoeff N (eval₂Discrete q (tateATruncated F N)) = -(1 / 48) := by
  rw [tateATruncated, truncatedConstantCoeff_eval₂Discrete_map hq,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, tateA_coeff_zero]

lemma truncatedConstantCoeff_tateB_eval {F : Type*} [Field F]
    {N : ℕ} {q : Truncated F N} (hq : truncatedConstantCoeff N q = 0) :
    truncatedConstantCoeff N (eval₂Discrete q (tateBTruncated F N)) = 1 / 864 := by
  rw [tateBTruncated, truncatedConstantCoeff_eval₂Discrete_map hq,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, tateB_coeff_zero]

lemma tateA0_ne_zero {F : Type*} [Field F] (h12 : (12 : F) ≠ 0) :
    (-(1 / 48 : F)) ≠ 0 := by
  intro h0
  have h := tateA_lambda_linearization (F := F) h12
  rw [tateA_coeff_zero, h0, mul_zero] at h
  exact (neg_ne_zero.mpr (one_div_ne_zero h12)) h.symm

lemma two_mul_tateB0_ne_zero {F : Type*} [Field F] (h12 : (12 : F) ≠ 0) :
    2 * (1 / 864 : F) ≠ 0 := by
  intro h0
  have h := tateB_lambda_linearization (F := F) h12
  rw [tateB_coeff_zero] at h
  have hzero : (6 : F) * (1 / 864) = 0 := by linear_combination 3 * h0
  rw [hzero] at h
  exact (one_div_ne_zero (pow_ne_zero 2 h12)) h.symm

/-- Existence and uniqueness of the scale offset `l = lambda - 1`. -/
theorem existsUnique_tateLambdaOffset {F : Type*} [Field F] (N : ℕ)
    (Aline : Truncated F N) {q : Truncated F N}
    (hq : truncatedConstantCoeff N q = 0) (h12 : (12 : F) ≠ 0)
    (hA : truncatedConstantCoeff N Aline = -(1 / 48)) :
    ∃! l : Truncated F N, truncatedConstantCoeff N l = 0 ∧
      eval₂Discrete l
        (tateLambdaEquation N Aline (eval₂Discrete q (tateATruncated F N))) = 0 := by
  apply existsUnique_truncated_eval₂_eq_zero
  · rw [tateLambdaEquation_constantCoeff, map_sub,
      truncatedConstantCoeff_tateA_eval hq, hA, sub_self]
  · rw [tateLambdaEquation_coeff_one, map_mul, map_ofNat,
      truncatedConstantCoeff_tateA_eval hq]
    have hderiv := tateA_lambda_linearization (F := F) h12
    rw [tateA_coeff_zero] at hderiv
    rw [hderiv]
    exact neg_ne_zero.mpr (one_div_ne_zero h12)

lemma eval₂Discrete_tateQEquation {F : Type*} [Field F] {N : ℕ}
    (Aline Bline : Truncated F N) {q : Truncated F N} (hq : IsNilpotent q) :
    eval₂Discrete q (tateQEquation N Aline Bline) =
      Aline ^ 3 * eval₂Discrete q (tateBTruncated F N) ^ 2 -
        Bline ^ 2 * eval₂Discrete q (tateATruncated F N) ^ 3 := by
  simp only [tateQEquation, eval₂Discrete_sub hq, eval₂Discrete_mul hq,
    eval₂Discrete_pow hq, eval₂Discrete_C]

lemma eval₂Discrete_tateLambdaEquation {F : Type*} [Field F] {N : ℕ}
    (Aline Aq : Truncated F N) {l : Truncated F N} (hl : IsNilpotent l) :
    eval₂Discrete l (tateLambdaEquation N Aline Aq) =
      Aq * (1 + l) ^ 4 - Aline := by
  simp only [tateLambdaEquation, eval₂Discrete_sub hl, eval₂Discrete_mul hl,
    eval₂Discrete_pow hl, eval₂Discrete_add hl, eval₂Discrete_C,
    eval₂Discrete_one, eval₂Discrete_X]

/-- Root equations for the scale imply the two actual Tate scaling equations. -/
lemma tateScale_equations {F : Type*} [Field F] {N : ℕ}
    (Aline Bline : Truncated F N) {q l : Truncated F N}
    (hq : truncatedConstantCoeff N q = 0) (hl : truncatedConstantCoeff N l = 0)
    (hqroot : eval₂Discrete q (tateQEquation N Aline Bline) = 0)
    (hlroot : eval₂Discrete l
      (tateLambdaEquation N Aline (eval₂Discrete q (tateATruncated F N))) = 0)
    (h12 : (12 : F) ≠ 0)
    (hA : truncatedConstantCoeff N Aline = -(1 / 48))
    (hB : truncatedConstantCoeff N Bline = 1 / 864) :
    Aline = (1 + l) ^ 4 * eval₂Discrete q (tateATruncated F N) ∧
      Bline = (1 + l) ^ 6 * eval₂Discrete q (tateBTruncated F N) := by
  have hqnil : IsNilpotent q := isNilpotent_of_truncatedConstantCoeff_eq_zero q hq
  have hlnil : IsNilpotent l := isNilpotent_of_truncatedConstantCoeff_eq_zero l hl
  let Aq := eval₂Discrete q (tateATruncated F N)
  let Bq := eval₂Discrete q (tateBTruncated F N)
  have hElim : Aline ^ 3 * Bq ^ 2 - Bline ^ 2 * Aq ^ 3 = 0 := by
    rw [← eval₂Discrete_tateQEquation Aline Bline hqnil]
    exact hqroot
  have hAscale : Aline = (1 + l) ^ 4 * Aq := by
    have hroot : Aq * (1 + l) ^ 4 - Aline = 0 := by
      rw [← eval₂Discrete_tateLambdaEquation Aline Aq hlnil]
      exact hlroot
    calc
      Aline = Aq * (1 + l) ^ 4 := (sub_eq_zero.mp hroot).symm
      _ = (1 + l) ^ 4 * Aq := mul_comm _ _
  refine ⟨hAscale, ?_⟩
  have hAqunit : IsUnit Aq := isUnit_of_truncatedConstantCoeff_ne_zero (by
    simp only [Aq, truncatedConstantCoeff_tateA_eval hq]
    exact tateA0_ne_zero h12)
  have hElim' : ((1 + l) ^ 4 * Aq) ^ 3 * Bq ^ 2 = Bline ^ 2 * Aq ^ 3 := by
    rw [← hAscale]
    exact sub_eq_zero.mp hElim
  have hsquare : Bline ^ 2 - ((1 + l) ^ 6 * Bq) ^ 2 = 0 := by
    apply (hAqunit.pow 3).mul_left_cancel
    calc
      Aq ^ 3 * (Bline ^ 2 - ((1 + l) ^ 6 * Bq) ^ 2) =
          Bline ^ 2 * Aq ^ 3 - ((1 + l) ^ 4 * Aq) ^ 3 * Bq ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hElim'.symm
      _ = Aq ^ 3 * 0 := (mul_zero _).symm
  have hplusconst : truncatedConstantCoeff N (Bline + (1 + l) ^ 6 * Bq) =
      2 * (1 / 864) := by
    simp only [map_add, map_mul, map_pow, hB, Bq,
      truncatedConstantCoeff_tateB_eval hq, map_one, hl, map_zero, add_zero,
      one_pow, one_mul]
    ring
  have hplus : IsUnit (Bline + (1 + l) ^ 6 * Bq) :=
    isUnit_of_truncatedConstantCoeff_ne_zero (by
      rw [hplusconst]
      exact two_mul_tateB0_ne_zero h12)
  have hminus : Bline - (1 + l) ^ 6 * Bq = 0 := by
    apply hplus.mul_left_cancel
    calc
      (Bline + (1 + l) ^ 6 * Bq) * (Bline - (1 + l) ^ 6 * Bq) =
          Bline ^ 2 - ((1 + l) ^ 6 * Bq) ^ 2 := by ring
      _ = 0 := hsquare
      _ = (Bline + (1 + l) ^ 6 * Bq) * 0 := (mul_zero _).symm
  exact sub_eq_zero.mp hminus

/-- The object-level predicate for the `q` and `lambda = 1 + l` components. -/
def IsTateScalePath {F : Type*} [Field F] (N : ℕ)
    (Aline Bline q l : Truncated F N) : Prop :=
  truncatedConstantCoeff N q = 0 ∧ truncatedConstantCoeff N l = 0 ∧
    Aline = (1 + l) ^ 4 * eval₂Discrete q (tateATruncated F N) ∧
    Bline = (1 + l) ^ 6 * eval₂Discrete q (tateBTruncated F N)

/-- The two leading Tate path components exist and are unique at precision `N`. -/
theorem existsUnique_tateScalePath {F : Type*} [Field F] (N : ℕ)
    (Aline Bline : Truncated F N) (h12 : (12 : F) ≠ 0)
    (hA : truncatedConstantCoeff N Aline = -(1 / 48))
    (hB : truncatedConstantCoeff N Bline = 1 / 864) :
    ∃! p : Truncated F N × Truncated F N,
      IsTateScalePath N Aline Bline p.1 p.2 := by
  obtain ⟨q, ⟨hq, hqroot⟩, hqunique⟩ := existsUnique_tateQ N Aline Bline h12 hA hB
  obtain ⟨l, ⟨hl, hlroot⟩, hlunique⟩ :=
    existsUnique_tateLambdaOffset N Aline hq h12 hA
  have heq := tateScale_equations Aline Bline hq hl hqroot hlroot h12 hA hB
  refine ⟨(q, l), ⟨hq, hl, heq.1, heq.2⟩, ?_⟩
  intro p hp
  have hqnil : IsNilpotent p.1 := isNilpotent_of_truncatedConstantCoeff_eq_zero p.1 hp.1
  have hlnil : IsNilpotent p.2 := isNilpotent_of_truncatedConstantCoeff_eq_zero p.2 hp.2.1
  have hpqroot : eval₂Discrete p.1 (tateQEquation N Aline Bline) = 0 := by
    rw [eval₂Discrete_tateQEquation Aline Bline hqnil, hp.2.2.1, hp.2.2.2]
    ring
  have hpq : p.1 = q := hqunique p.1 ⟨hp.1, hpqroot⟩
  have hplroot' : eval₂Discrete p.2
      (tateLambdaEquation N Aline (eval₂Discrete p.1 (tateATruncated F N))) = 0 := by
    rw [eval₂Discrete_tateLambdaEquation Aline _ hlnil, hp.2.2.1]
    ring
  have hplroot : eval₂Discrete p.2
      (tateLambdaEquation N Aline (eval₂Discrete q (tateATruncated F N))) = 0 := by
    simpa only [hpq] using hplroot'
  have hpl : p.2 = l := hlunique p.2 ⟨hp.2.1, hplroot⟩
  exact Prod.ext hpq hpl

end BourbakiBoxSums
