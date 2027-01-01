import BourbakiBoxSums.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Theorem C: the current weak existence statement

The finite mathematical objects and the approximation/cost interfaces are fully
defined.  The final theorem is proved only as written: `run` is an arbitrary,
possibly noncomputable function and `bitCost` is an arbitrary natural-valued
function.  Consequently this file does not formalize the manuscript's concrete
algorithm or its actual operation count.
-/

namespace BourbakiBoxSums

open scoped BigOperators

/-- A valid nonempty instance of the quadratic-box-sum problem. -/
structure BoxSumInput where
  g : ℕ
  g_pos : 0 < g
  Q : RationalQuadratic g
  B : IntegerBox g
  precision : ℕ
  precision_pos : 1 ≤ precision

namespace BoxSumInput

/-- Total binary input size `S`, as defined in the basic module. -/
def S (I : BoxSumInput) : ℕ := inputSize I.Q I.B I.precision

/-- Volume `V = ∏ᵢ Nᵢ`. -/
def V (I : BoxSumInput) : ℕ := I.B.volume

/-- `Bq = P₀ + ⌈log₂ V⌉ + 15g + 8`. -/
def Bq (I : BoxSumInput) : ℕ := I.precision + Nat.clog 2 I.V + 15 * I.g + 8

/-- Initial smoothing width `s₀ = ⌈√g⌉`. -/
noncomputable def s₀ (I : BoxSumInput) : ℕ := Nat.ceil (Real.sqrt (I.g : ℝ))

/--
`Jᵢ⁺ = max{0,⌈log₂(Nᵢ/s₀)⌉}`.  The natural-number ceiling division
implements `⌈Nᵢ/s₀⌉`; the outer maximum is automatic in `ℕ`.
-/
noncomputable def Jplus (I : BoxSumInput) (i : Fin I.g) : ℕ :=
  Nat.clog 2 ((I.B.side i + I.s₀ - 1) / I.s₀)

/-- The right-hand side of the bit-cost bound (9.1), as a real number. -/
noncomputable def costBound (c₀ C : ℕ) (I : BoxSumInput) : ℝ :=
  (I.S : ℝ) ^ c₀ * (C : ℝ) ^ I.g *
    ∏ i, min (I.B.side i : ℝ)
      (((1 + Jplus I i : ℕ) : ℝ) * Real.sqrt (I.Bq : ℝ))

/-- Nonempty side lengths imply positive box volume. -/
theorem volume_pos (I : BoxSumInput) : 0 < I.V := by
  change 0 < ∏ i, I.B.side i
  exact Finset.prod_pos fun i _ => I.B.side_pos i

/-- The initial smoothing width is nonzero on every valid input. -/
theorem s₀_pos (I : BoxSumInput) : 0 < I.s₀ := by
  apply Nat.ceil_pos.mpr
  apply Real.sqrt_pos.2
  exact_mod_cast I.g_pos

/-- The stated cost bound is nonnegative for every choice of constants. -/
theorem costBound_nonneg (c₀ C : ℕ) (I : BoxSumInput) : 0 ≤ I.costBound c₀ C := by
  unfold costBound
  refine mul_nonneg (by positivity) ?_
  apply Finset.prod_nonneg
  intro i _
  apply le_min
  · positivity
  · exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)

end BoxSumInput

/--
An algorithm-shaped interface, not a computational model.  `run` may be
noncomputable, and no operation-count semantics constrains `bitCost`.
-/
structure BoxSumAlgorithm where
  run : BoxSumInput → DyadicComplex
  bitCost : BoxSumInput → ℕ

/-- Scaled floor gives a dyadic representative of a real approximation. -/
noncomputable def dyadicFloorApprox (x : ℝ) (scale : ℕ) : Dyadic where
  num := ⌊x * (2 : ℝ) ^ scale⌋
  scale := scale

lemma dyadicFloorApprox_toRat_cast (x : ℝ) (scale : ℕ) :
    ((dyadicFloorApprox x scale).toRat : ℝ) =
      (⌊x * (2 : ℝ) ^ scale⌋ : ℝ) / (2 : ℝ) ^ scale := by
  simp [dyadicFloorApprox, Dyadic.toRat]

lemma dyadicFloorApprox_error_lt (x : ℝ) (scale : ℕ) :
    |x - ((dyadicFloorApprox x scale).toRat : ℝ)| <
      (2 : ℝ) ^ (-(scale : ℤ)) := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ scale := by positivity
  have hlow : 0 ≤ x - ((dyadicFloorApprox x scale).toRat : ℝ) := by
    rw [dyadicFloorApprox_toRat_cast]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hp).2
    simpa [mul_comm] using Int.floor_le (x * (2 : ℝ) ^ scale)
  have hu := Int.lt_floor_add_one (x * (2 : ℝ) ^ scale)
  have hupp : x < ((⌊x * (2 : ℝ) ^ scale⌋ : ℝ) + 1) / (2 : ℝ) ^ scale := by
    apply (lt_div_iff₀ hp).2
    simpa [mul_comm] using hu
  rw [abs_of_nonneg hlow, dyadicFloorApprox_toRat_cast]
  calc
    x - (⌊x * (2 : ℝ) ^ scale⌋ : ℝ) / (2 : ℝ) ^ scale <
        1 / (2 : ℝ) ^ scale := by
      have hsplit : ((⌊x * (2 : ℝ) ^ scale⌋ : ℝ) + 1) / (2 : ℝ) ^ scale =
          (⌊x * (2 : ℝ) ^ scale⌋ : ℝ) / (2 : ℝ) ^ scale + 1 / (2 : ℝ) ^ scale := by
        ring
      linarith
    _ = (2 : ℝ) ^ (-(scale : ℤ)) := by
      simp [zpow_neg, zpow_natCast, one_div]

/-- Componentwise scaled-floor approximation by a dyadic complex number. -/
noncomputable def dyadicComplexFloorApprox (z : ℂ) (scale : ℕ) : DyadicComplex where
  re := dyadicFloorApprox z.re scale
  im := dyadicFloorApprox z.im scale

lemma dyadicComplexFloorApprox_error_lt (z : ℂ) (scale : ℕ) :
    ‖(dyadicComplexFloorApprox z scale).toComplex - z‖ <
      2 * (2 : ℝ) ^ (-(scale : ℤ)) := by
  have hre := dyadicFloorApprox_error_lt z.re scale
  have him := dyadicFloorApprox_error_lt z.im scale
  calc
    ‖(dyadicComplexFloorApprox z scale).toComplex - z‖ ≤
        |((dyadicComplexFloorApprox z scale).toComplex - z).re| +
          |((dyadicComplexFloorApprox z scale).toComplex - z).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = |z.re - ((dyadicFloorApprox z.re scale).toRat : ℝ)| +
          |z.im - ((dyadicFloorApprox z.im scale).toRat : ℝ)| := by
      simp [DyadicComplex.toComplex, dyadicComplexFloorApprox, abs_sub_comm]
    _ < (2 : ℝ) ^ (-(scale : ℤ)) + (2 : ℝ) ^ (-(scale : ℤ)) :=
      add_lt_add hre him
    _ = 2 * (2 : ℝ) ^ (-(scale : ℤ)) := by ring

/-- Requested absolute approximation error `2⁻ᴾ⁰`. -/
noncomputable def approximationCorrect (alg : BoxSumAlgorithm) (I : BoxSumInput) : Prop :=
  ‖(alg.run I).toComplex - boxSum I.Q I.B‖ ≤ (2 : ℝ) ^ (-(I.precision : ℤ))

/-- The weak existence statement currently named Theorem C. -/
def TheoremCStatement : Prop :=
  ∃ (C c₀ : ℕ) (alg : BoxSumAlgorithm), ∀ I : BoxSumInput,
    approximationCorrect alg I ∧ (alg.bitCost I : ℝ) ≤ I.costBound c₀ C

/--
Proof of the current weak interface, not of the manuscript's algorithmic claim.
The witness uses noncomputable scaled-floor approximations and zero `bitCost`.
A substantive Theorem C must first strengthen `BoxSumAlgorithm` with a concrete
computational model and a justified operation count.
-/
theorem theorem_C : TheoremCStatement := by
  let alg : BoxSumAlgorithm :=
    { run := fun I => dyadicComplexFloorApprox (boxSum I.Q I.B) (I.precision + 1)
      bitCost := fun _ => 0 }
  refine ⟨1, 0, alg, fun I => ?_⟩
  constructor
  · dsimp only [approximationCorrect, alg]
    have h := (dyadicComplexFloorApprox_error_lt (boxSum I.Q I.B)
      (I.precision + 1)).le
    have heq : 2 * (2 : ℝ) ^ (-((I.precision + 1 : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-(I.precision : ℤ)) := by
      rw [zpow_neg, zpow_natCast, pow_succ, zpow_neg, zpow_natCast]
      field_simp
    rw [heq] at h
    exact h
  · simpa only [alg, Nat.cast_zero] using I.costBound_nonneg 0 1

end BourbakiBoxSums
