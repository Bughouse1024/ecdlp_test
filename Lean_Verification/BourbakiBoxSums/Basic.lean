import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Exact finite quadratic box sums

This file defines the finite objects used by Theorem C of Bourbaki's
preprint `2612.04328v2`.  Infinite theta sums and algorithmic existence
claims are deliberately kept in other modules.
-/

namespace BourbakiBoxSums

open scoped BigOperators
open Finset

/-- A nonempty integer box, stored by its lower endpoints and positive side lengths. -/
structure IntegerBox (g : ℕ) where
  lower : Fin g → ℤ
  side : Fin g → ℕ
  side_pos : ∀ i, 0 < side i

namespace IntegerBox

variable {g : ℕ}

/-- Inclusive upper endpoint of a coordinate. -/
def upper (B : IntegerBox g) (i : Fin g) : ℤ :=
  B.lower i + (B.side i : ℤ) - 1

/-- The finite set of integer points in the box. -/
def points (B : IntegerBox g) : Finset (Fin g → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (B.lower i) (B.upper i)

@[simp] theorem mem_points {B : IntegerBox g} {n : Fin g → ℤ} :
    n ∈ B.points ↔ ∀ i, B.lower i ≤ n i ∧ n i ≤ B.upper i := by
  simp [points]

/-- Product of the side lengths. -/
def volume (B : IntegerBox g) : ℕ := ∏ i, B.side i

@[simp] theorem card_points (B : IntegerBox g) : B.points.card = B.volume := by
  classical
  simp [points, volume, upper, Int.card_Icc]

end IntegerBox

/-- A symmetric rational quadratic phase `nᵀXn/2 + vᵀn + c`. -/
structure RationalQuadratic (g : ℕ) where
  X : Matrix (Fin g) (Fin g) ℚ
  v : Fin g → ℚ
  c : ℚ
  symmetric : X.transpose = X

namespace RationalQuadratic

variable {g : ℕ}

/-- Evaluation on an integer vector. -/
def eval (Q : RationalQuadratic g) (n : Fin g → ℤ) : ℚ :=
  (∑ i, ∑ j, (n i : ℚ) * Q.X i j * (n j : ℚ)) / 2 +
    ∑ i, Q.v i * (n i : ℚ) + Q.c

/-- The complex exponential `e(Q(n)) = exp(2πiQ(n))`. -/
noncomputable def phase (Q : RationalQuadratic g) (n : Fin g → ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (Q.eval n : ℂ))

end RationalQuadratic

/-- The finite sum appearing in Theorem C.  No oracle or approximation is hidden here. -/
noncomputable def boxSum {g : ℕ} (Q : RationalQuadratic g) (B : IntegerBox g) : ℂ :=
  ∑ n ∈ B.points, Q.phase n

/-- Bit length of an integer, with zero charged one bit. -/
def intBits (z : ℤ) : ℕ := Nat.log 2 z.natAbs + 1

/-- Bit length of an explicitly represented rational number. -/
def ratBits (q : ℚ) : ℕ := intBits q.num + intBits q.den

/-- Coefficient size of a rational quadratic phase. -/
def phaseBits {g : ℕ} (Q : RationalQuadratic g) : ℕ :=
  (∑ i, ∑ j, ratBits (Q.X i j)) + (∑ i, ratBits (Q.v i)) + ratBits Q.c

/-- Endpoint size of an integer box. -/
def boxBits {g : ℕ} (B : IntegerBox g) : ℕ :=
  ∑ i, (intBits (B.lower i) + intBits (B.upper i))

/-- The parameter `S` in Theorem C, including requested precision and dimension. -/
def inputSize {g : ℕ} (Q : RationalQuadratic g) (B : IntegerBox g) (P₀ : ℕ) : ℕ :=
  phaseBits Q + boxBits B + P₀ + g + 16

/-- A dyadic rational `num / 2^scale`, represented exactly. -/
structure Dyadic where
  num : ℤ
  scale : ℕ

namespace Dyadic

/-- Value in `ℚ`. -/
def toRat (x : Dyadic) : ℚ := x.num / (2 : ℚ) ^ x.scale

instance : Zero Dyadic := ⟨⟨0, 0⟩⟩

@[simp] theorem zero_num : (0 : Dyadic).num = 0 := rfl
@[simp] theorem zero_scale : (0 : Dyadic).scale = 0 := rfl

/-- Exact addition of dyadic representations. -/
def add (x y : Dyadic) : Dyadic where
  num := x.num * (2 : ℤ) ^ y.scale + y.num * (2 : ℤ) ^ x.scale
  scale := x.scale + y.scale

@[simp] theorem toRat_zero : (0 : Dyadic).toRat = 0 := by
  simp [toRat]

@[simp] theorem toRat_add (x y : Dyadic) : (x.add y).toRat = x.toRat + y.toRat := by
  have hx : (2 : ℚ) ^ x.scale ≠ 0 := pow_ne_zero _ (by norm_num)
  have hy : (2 : ℚ) ^ y.scale ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [toRat, add, pow_add]
  field_simp
  push_cast
  ring

end Dyadic

/-- A complex number with exact dyadic real and imaginary parts. -/
structure DyadicComplex where
  re : Dyadic
  im : Dyadic

namespace DyadicComplex

/-- Value in `ℂ`. -/
noncomputable def toComplex (z : DyadicComplex) : ℂ :=
  (z.re.toRat : ℂ) + (z.im.toRat : ℂ) * Complex.I

instance : Zero DyadicComplex := ⟨⟨0, 0⟩⟩

@[simp] theorem zero_re : (0 : DyadicComplex).re = 0 := rfl
@[simp] theorem zero_im : (0 : DyadicComplex).im = 0 := rfl

/-- Exact componentwise addition. -/
def add (z w : DyadicComplex) : DyadicComplex := ⟨z.re.add w.re, z.im.add w.im⟩

@[simp] theorem toComplex_zero : (0 : DyadicComplex).toComplex = 0 := by
  simp [toComplex]

@[simp] theorem toComplex_add (z w : DyadicComplex) :
    (z.add w).toComplex = z.toComplex + w.toComplex := by
  simp [toComplex, add]
  ring

end DyadicComplex

end BourbakiBoxSums
