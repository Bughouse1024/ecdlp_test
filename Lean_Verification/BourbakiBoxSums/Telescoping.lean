import BourbakiBoxSums.Basic

/-!
# Section 9.2: exact multiscale decomposition

The proof below is complete.  It isolates the purely algebraic telescoping
step from the Gaussian tail estimates, which belong to the analytic part of
Theorem C.
-/

namespace BourbakiBoxSums

open scoped BigOperators
open Finset

/-- Difference of the two endpoint windows at scale `s`. -/
noncomputable def window (Φ : ℝ → ℝ) (a b s : ℝ) (n : ℤ) : ℝ :=
  Φ (((n : ℝ) - a) / s) - Φ (((n : ℝ) - b) / s)

/-- Difference between the target function and its first smooth approximation. -/
noncomputable def windowError (Φ : ℝ → ℝ) (a b s : ℝ) (target : ℤ → ℝ) (n : ℤ) : ℝ :=
  target n - window Φ a b s n

/-- Geometrically increasing scales `s, 2s, 4s, ...`. -/
noncomputable def scale (s : ℝ) (j : ℕ) : ℝ := s * (2 : ℝ) ^ j

/--
Exact identity behind the displayed decomposition in Section 9.2.
No Gaussian or interval assumption is needed: `target` may be any function.
-/
theorem target_eq_error_add_coarse_add_scales
    (Φ : ℝ → ℝ) (a b s : ℝ) (target : ℤ → ℝ) (n : ℤ) (J : ℕ) :
    target n = windowError Φ a b s target n + window Φ a b (scale s J) n +
      ∑ j ∈ Finset.range J,
        (window Φ a b (scale s j) n - window Φ a b (scale s (j + 1)) n) := by
  induction J with
  | zero => simp [windowError, scale]
  | succ J ih =>
      calc
        target n = windowError Φ a b s target n + window Φ a b (scale s J) n +
            ∑ j ∈ Finset.range J,
              (window Φ a b (scale s j) n - window Φ a b (scale s (j + 1)) n) := ih
        _ = windowError Φ a b s target n + window Φ a b (scale s (J + 1)) n +
            ∑ j ∈ Finset.range (J + 1),
              (window Φ a b (scale s j) n - window Φ a b (scale s (j + 1)) n) := by
          rw [Finset.sum_range_succ]
          ring

/-- The `J = 0` case is exact cancellation, independently of `s`. -/
@[simp] theorem error_add_window (Φ : ℝ → ℝ) (a b s : ℝ) (target : ℤ → ℝ) (n : ℤ) :
    windowError Φ a b s target n + window Φ a b s n = target n := by
  simp [windowError]

end BourbakiBoxSums
