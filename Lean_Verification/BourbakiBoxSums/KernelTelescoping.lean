import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

/-!
# The generic algebraic core of the kernel-support proposition

The definitions below mirror equation (5), but use an arbitrary commutative
ring and arbitrary direction type.  No net value is made invertible in the
telescoping argument.  The universal elliptic-net identities are hypotheses of
this interface; proving them in the universal localized ring is a separate
algebraic-geometry task.
-/

namespace BourbakiBoxSums

open scoped BigOperators

/-- Abstract data entering equation (5). -/
structure KernelData (R ι : Type*) [CommRing R] [AddCommGroup ι] where
  d : ℕ
  F : ι → R
  X : ι → R
  D : ℤ → ι → R
  v : ℕ → ι
  w : ℕ → ι
  a : ℕ → ℤ
  trans : ℕ → R

namespace KernelData

variable {R ι : Type*} [CommRing R] [AddCommGroup ι] (K : KernelData R ι)

/-- Product of all squared net values except those at `j` and `j+1`. -/
def correctionProduct (j : ℕ) : R :=
  ∏ h ∈ ((Finset.range (K.d + 1)).erase j).erase (j + 1), K.F (K.w h) ^ 2

/-- The two telescope terms `B_j`. -/
def telescopeTerm (j : ℕ) : R :=
  K.X (K.w j) * ∏ h ∈ (Finset.range (K.d + 1)).erase j, K.F (K.w h) ^ 2

/-- One summand of equation (5). -/
def summand (j : ℕ) : R :=
  K.F (K.w j + K.w (j + 1)) * K.D (K.a j) (K.v j) *
    K.correctionProduct j * ∏ i ∈ Finset.range j, K.trans i

/-- The formal kernel before multiplication by `F(v₀)`. -/
def kernel : R := ∑ j ∈ Finset.range K.d, K.summand j

/-- Product of every squared value `F(w_h)`. -/
def fullFProduct : R := ∏ h ∈ Finset.range (K.d + 1), K.F (K.w h) ^ 2

/-- Multiplication by the omitted factor at `j+1` restores its telescope product. -/
theorem F_next_sq_mul_correction (j : ℕ) (hj : j < K.d) :
    K.F (K.w (j + 1)) ^ 2 * K.correctionProduct j =
      ∏ h ∈ (Finset.range (K.d + 1)).erase j, K.F (K.w h) ^ 2 := by
  rw [correctionProduct]
  apply Finset.mul_prod_erase ((Finset.range (K.d + 1)).erase j)
    (fun h => K.F (K.w h) ^ 2) (a := j + 1)
  simp only [Finset.mem_erase, Finset.mem_range]
  omega

/-- Multiplication by the omitted factor at `j` restores the other telescope product. -/
theorem F_current_sq_mul_correction (j : ℕ) (hj : j < K.d) :
    K.F (K.w j) ^ 2 * K.correctionProduct j =
      ∏ h ∈ (Finset.range (K.d + 1)).erase (j + 1), K.F (K.w h) ^ 2 := by
  have herase : ((Finset.range (K.d + 1)).erase j).erase (j + 1) =
      ((Finset.range (K.d + 1)).erase (j + 1)).erase j := by
    ext h
    simp only [Finset.mem_erase, and_left_comm]
  rw [correctionProduct, herase]
  apply Finset.mul_prod_erase ((Finset.range (K.d + 1)).erase (j + 1))
    (fun h => K.F (K.w h) ^ 2) (a := j)
  simp only [Finset.mem_erase, Finset.mem_range]
  omega

/-- Both omitted factors together restore the full product of squared values. -/
theorem fullFProduct_eq (j : ℕ) (hj : j < K.d) :
    K.fullFProduct = K.F (K.w j) ^ 2 * K.F (K.w (j + 1)) ^ 2 *
      K.correctionProduct j := by
  calc
    K.fullFProduct = K.F (K.w j) ^ 2 *
        ∏ h ∈ (Finset.range (K.d + 1)).erase j, K.F (K.w h) ^ 2 := by
      rw [fullFProduct]
      symm
      apply Finset.mul_prod_erase (Finset.range (K.d + 1))
        (fun h => K.F (K.w h) ^ 2) (a := j)
      simp only [Finset.mem_range]
      omega
    _ = K.F (K.w j) ^ 2 * (K.F (K.w (j + 1)) ^ 2 * K.correctionProduct j) := by
      rw [← F_next_sq_mul_correction K j hj]
    _ = K.F (K.w j) ^ 2 * K.F (K.w (j + 1)) ^ 2 * K.correctionProduct j := by ring

/-- Multiplication of one kernel summand by `F(v₀)` produces a telescope difference. -/
theorem Fv_zero_mul_summand
    {Fv₀ : R}
    (htrans : ∀ j, j < K.d →
      Fv₀ * (∏ i ∈ Finset.range j, K.trans i) = K.F (K.v j))
    (hrel : ∀ j, j < K.d → K.w (j + 1) - K.w j = K.a j • K.v j)
    (hFD : ∀ a v, K.F v * K.D a v = K.F (a • v))
    (hnet : ∀ z v, K.X z * K.F v ^ 2 - K.X v * K.F z ^ 2 =
      K.F (v + z) * K.F (v - z))
    (j : ℕ) (hj : j < K.d) :
    Fv₀ * K.summand j = K.telescopeTerm j - K.telescopeTerm (j + 1) := by
  have h₁ := F_next_sq_mul_correction K j hj
  have h₂ := F_current_sq_mul_correction K j hj
  have ht := htrans j hj
  have hr := hrel j hj
  have hn := hnet (K.w j) (K.w (j + 1))
  rw [hr] at hn
  calc
    Fv₀ * K.summand j =
        (Fv₀ * (∏ i ∈ Finset.range j, K.trans i)) *
          (K.F (K.w j + K.w (j + 1)) * K.D (K.a j) (K.v j) *
            K.correctionProduct j) := by simp [summand]; ring
    _ = K.F (K.a j • K.v j) * K.F (K.w j + K.w (j + 1)) *
          K.correctionProduct j := by
        rw [ht]
        have hfd := hFD (K.a j) (K.v j)
        rw [← hfd]
        ring
    _ = (K.X (K.w j) * K.F (K.w (j + 1)) ^ 2 -
          K.X (K.w (j + 1)) * K.F (K.w j) ^ 2) * K.correctionProduct j := by
        rw [hn]
        rw [add_comm (K.w (j + 1)) (K.w j)]
        ring
    _ = K.telescopeTerm j - K.telescopeTerm (j + 1) := by
        simp only [telescopeTerm]
        rw [← h₁, ← h₂]
        ring

/-- Finite forward differences telescope in any additive group. -/
theorem sum_range_telescope {A : Type*} [AddCommGroup A] (B : ℕ → A) (d : ℕ) :
    (∑ j ∈ Finset.range d, (B j - B (j + 1))) = B 0 - B d := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Finset.sum_range_succ, ih]
      abel

/-- After multiplication by `F(v₀)`, the entire off-solution kernel telescopes. -/
theorem Fv_zero_mul_kernel
    {Fv₀ : R}
    (htrans : ∀ j, j < K.d →
      Fv₀ * (∏ i ∈ Finset.range j, K.trans i) = K.F (K.v j))
    (hrel : ∀ j, j < K.d → K.w (j + 1) - K.w j = K.a j • K.v j)
    (hFD : ∀ a v, K.F v * K.D a v = K.F (a • v))
    (hnet : ∀ z v, K.X z * K.F v ^ 2 - K.X v * K.F z ^ 2 =
      K.F (v + z) * K.F (v - z))
    (hend : K.telescopeTerm 0 = K.telescopeTerm K.d) :
    Fv₀ * K.kernel = 0 := by
  calc
    Fv₀ * K.kernel = ∑ j ∈ Finset.range K.d, Fv₀ * K.summand j := by
      rw [kernel, Finset.mul_sum]
    _ = ∑ j ∈ Finset.range K.d,
        (K.telescopeTerm j - K.telescopeTerm (j + 1)) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact Fv_zero_mul_summand K htrans hrel hFD hnet j (Finset.mem_range.mp hj)
    _ = K.telescopeTerm 0 - K.telescopeTerm K.d := sum_range_telescope _ _
    _ = 0 := sub_eq_zero.mpr hend

/-- In a domain, nonvanishing of `F(v₀)` turns the telescoping identity into `K = 0`. -/
theorem kernel_eq_zero_of_off_solution {R ι : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup ι] (K : KernelData R ι) {Fv₀ : R}
    (htrans : ∀ j, j < K.d →
      Fv₀ * (∏ i ∈ Finset.range j, K.trans i) = K.F (K.v j))
    (hrel : ∀ j, j < K.d → K.w (j + 1) - K.w j = K.a j • K.v j)
    (hFD : ∀ a v, K.F v * K.D a v = K.F (a • v))
    (hnet : ∀ z v, K.X z * K.F v ^ 2 - K.X v * K.F z ^ 2 =
      K.F (v + z) * K.F (v - z))
    (hend : K.telescopeTerm 0 = K.telescopeTerm K.d)
    (hFv₀ : Fv₀ ≠ 0) : K.kernel = 0 := by
  have h := Fv_zero_mul_kernel K htrans hrel hFD hnet hend
  exact (mul_eq_zero.mp h).resolve_left hFv₀

end KernelData

namespace KernelData

variable {R ι : Type*} [CommRing R] [AddCommGroup ι] (K : KernelData R ι)

/-- The weighted digit sum occurring on a solution. -/
def digitIndex (L : R) : R :=
  ∑ j ∈ Finset.range K.d, (K.a j : R) * L ^ j

/-- Multiplicative telescoping of the translation factors, without division. -/
theorem trans_product_mul_c_zero {L : R} {c : ι → R}
    (ht : ∀ i, i < K.d → K.trans i * c (K.v i) = L * c (K.v (i + 1)))
    (j : ℕ) (hj : j ≤ K.d) :
    (∏ i ∈ Finset.range j, K.trans i) * c (K.v 0) = L ^ j * c (K.v j) := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hjd : j < K.d := by omega
      have hjd' : j ≤ K.d := by omega
      calc
        (∏ i ∈ Finset.range (j + 1), K.trans i) * c (K.v 0) =
            ((∏ i ∈ Finset.range j, K.trans i) * c (K.v 0)) * K.trans j := by
          rw [Finset.prod_range_succ]
          ring
        _ = (L ^ j * c (K.v j)) * K.trans j := by rw [ih hjd']
        _ = L ^ (j + 1) * c (K.v (j + 1)) := by
          have htj := ht j hjd
          rw [pow_succ]
          calc
            (L ^ j * c (K.v j)) * K.trans j =
                L ^ j * (K.trans j * c (K.v j)) := by ring
            _ = L ^ j * (L * c (K.v (j + 1))) := by rw [htj]
            _ = L ^ j * L * c (K.v (j + 1)) := by ring

section Field

variable {R ι : Type*} [Field R] [AddCommGroup ι] (K : KernelData R ι)

/-- The common nonzero factor in equation (6c). -/
def solutionCommon (c : ι → R) (F₂e : R) : R :=
  F₂e / c (K.v 0) * K.fullFProduct

/-- Evaluation of one summand on the solution set, using only cross-multiplied identities. -/
theorem summand_eq_on_solution {L F₂e : R} {c : ι → R} {j : ℕ}
    (hc₀ : c (K.v 0) ≠ 0)
    (hprefix : (∏ i ∈ Finset.range j, K.trans i) * c (K.v 0) = L ^ j * c (K.v j))
    (hDcross : c (K.v j) * K.D (K.a j) (K.v j) =
      (K.a j : R) * c (K.a j • K.v j))
    (hphase : K.F (K.w j + K.w (j + 1)) * c (K.a j • K.v j) =
      F₂e * K.F (K.w j) ^ 2 * K.F (K.w (j + 1)) ^ 2)
    (hfull : K.fullFProduct = K.F (K.w j) ^ 2 * K.F (K.w (j + 1)) ^ 2 *
      K.correctionProduct j) :
    K.summand j = (K.a j : R) * L ^ j * K.solutionCommon c F₂e := by
  have hmain : K.summand j * c (K.v 0) =
      (K.a j : R) * L ^ j * F₂e * K.fullFProduct := by
    calc
      K.summand j * c (K.v 0) =
          K.F (K.w j + K.w (j + 1)) * K.D (K.a j) (K.v j) *
            K.correctionProduct j *
            ((∏ i ∈ Finset.range j, K.trans i) * c (K.v 0)) := by
        simp only [summand]
        ring
      _ = K.F (K.w j + K.w (j + 1)) * K.D (K.a j) (K.v j) *
            K.correctionProduct j * (L ^ j * c (K.v j)) := by rw [hprefix]
      _ = L ^ j * K.F (K.w j + K.w (j + 1)) * K.correctionProduct j *
            (c (K.v j) * K.D (K.a j) (K.v j)) := by ring
      _ = L ^ j * K.F (K.w j + K.w (j + 1)) * K.correctionProduct j *
            ((K.a j : R) * c (K.a j • K.v j)) := by rw [hDcross]
      _ = (K.a j : R) * L ^ j *
            (K.F (K.w j + K.w (j + 1)) * c (K.a j • K.v j)) *
            K.correctionProduct j := by ring
      _ = (K.a j : R) * L ^ j *
            (F₂e * K.F (K.w j) ^ 2 * K.F (K.w (j + 1)) ^ 2) *
            K.correctionProduct j := by rw [hphase]
      _ = (K.a j : R) * L ^ j * F₂e * K.fullFProduct := by rw [hfull]; ring
  calc
    K.summand j = K.summand j * c (K.v 0) / c (K.v 0) := by field_simp
    _ = ((K.a j : R) * L ^ j * F₂e * K.fullFProduct) / c (K.v 0) := by rw [hmain]
    _ = (K.a j : R) * L ^ j * K.solutionCommon c F₂e := by
      simp only [solutionCommon]
      ring

/-- Equation (6c), once the per-summand evaluations and digit identity are supplied. -/
theorem kernel_eq_on_solution {L F₂e : R} {c : ι → R} {r : ℕ}
    (hsummand : ∀ j, j < K.d →
      K.summand j = (K.a j : R) * L ^ j * K.solutionCommon c F₂e)
    (hdigits : K.digitIndex L = (r : R)) :
    K.kernel = (r : R) * K.solutionCommon c F₂e := by
  calc
    K.kernel = ∑ j ∈ Finset.range K.d,
        ((K.a j : R) * L ^ j * K.solutionCommon c F₂e) := by
      rw [kernel]
      apply Finset.sum_congr rfl
      intro j hj
      exact hsummand j (Finset.mem_range.mp hj)
    _ = (∑ j ∈ Finset.range K.d, ((K.a j : R) * L ^ j)) *
        K.solutionCommon c F₂e := by rw [Finset.sum_mul]
    _ = (r : R) * K.solutionCommon c F₂e := by rw [← digitIndex, hdigits]

/-- All factors on a solution are nonzero, hence the kernel value is nonzero. -/
theorem kernel_ne_zero_on_solution {L F₂e : R} {c : ι → R} {r : ℕ}
    (hsummand : ∀ j, j < K.d →
      K.summand j = (K.a j : R) * L ^ j * K.solutionCommon c F₂e)
    (hdigits : K.digitIndex L = (r : R))
    (hr : (r : R) ≠ 0) (hF₂e : F₂e ≠ 0) (hc₀ : c (K.v 0) ≠ 0)
    (hF : ∀ h, h ≤ K.d → K.F (K.w h) ≠ 0) : K.kernel ≠ 0 := by
  have hprod : K.fullFProduct ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro h hh
    apply pow_ne_zero
    apply hF h
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hh)
  rw [kernel_eq_on_solution K hsummand hdigits]
  exact mul_ne_zero hr (mul_ne_zero (div_ne_zero hF₂e hc₀) hprod)

end Field

end KernelData

end BourbakiBoxSums
