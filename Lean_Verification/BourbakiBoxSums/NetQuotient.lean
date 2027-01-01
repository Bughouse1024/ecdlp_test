import BourbakiBoxSums.KernelTelescoping
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.EllipticDivisibilitySequence
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Concrete quotient model of an elliptic net

`F_v` is built from a scalar division sequence and unit denominators.  Division
is multiplication by a unit inverse in an arbitrary commutative ring.  The net
hypothesis is Mathlib's full four-parameter `IsEllipticNet` relator, not merely
the two-parameter addition law derived from it below.
-/

namespace BourbakiBoxSums

open scoped BigOperators

structure QuotientNetData (R : Type u) [CommRing R] (s : ℕ) where
  W : ℤ → R
  u : Fin s → ℤ
  baseUnit : Fin s → Rˣ
  pairUnit : Fin s → Fin s → Rˣ
  baseUnit_spec : ∀ i, (baseUnit i : R) = W (u i)
  pairUnit_spec : ∀ i j, i < j → (pairUnit i j : R) = W (u i + u j)
  W_zero : W 0 = 0
  W_one : W 1 = 1
  W_neg : ∀ n, W (-n) = -W n
  isNet : IsEllipticNet W

namespace QuotientNetData

variable {R : Type u} [CommRing R] {s : ℕ} (N : QuotientNetData R s)

def directionValue {s : ℕ} (u v : Fin s → ℤ) : ℤ :=
  ∑ i, u i * v i

def alpha {s : ℕ} (v : Fin s → ℤ) (i : Fin s) : ℤ :=
  2 * v i ^ 2 - v i * ∑ l, v l

def beta {s : ℕ} (v : Fin s → ℤ) (i j : Fin s) : ℤ :=
  v i * v j

def offDiag (s : ℕ) : Finset (Fin s × Fin s) :=
  Finset.univ.filter fun ij => ij.1 < ij.2

lemma directionValue_add (u v w : Fin s → ℤ) :
    directionValue u (v + w) = directionValue u v + directionValue u w := by
  simp [directionValue, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma directionValue_sub (u v w : Fin s → ℤ) :
    directionValue u (v - w) = directionValue u v - directionValue u w := by
  simp [directionValue, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma directionValue_neg (u v : Fin s → ℤ) :
    directionValue u (-v) = -directionValue u v := by
  simp [directionValue]

@[simp]
lemma directionValue_zero (u : Fin s → ℤ) : directionValue u 0 = 0 := by
  simp [directionValue]

lemma alpha_add_sub (v w : Fin s → ℤ) (i : Fin s) :
    alpha (v + w) i + alpha (v - w) i = 2 * alpha v i + 2 * alpha w i := by
  simp only [alpha, Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

lemma beta_add_sub (v w : Fin s → ℤ) (i j : Fin s) :
    beta (v + w) i j + beta (v - w) i j = 2 * beta v i j + 2 * beta w i j := by
  simp only [beta, Pi.add_apply, Pi.sub_apply]
  ring

lemma alpha_neg (v : Fin s → ℤ) (i : Fin s) : alpha (-v) i = alpha v i := by
  simp only [alpha, Pi.neg_apply, Finset.sum_neg_distrib]
  ring

lemma beta_neg (v : Fin s → ℤ) (i j : Fin s) : beta (-v) i j = beta v i j := by
  simp [beta]

/-- Unit-valued denominator from equation (3). -/
def denominatorUnit (v : Fin s → ℤ) : Rˣ :=
  (∏ i, N.baseUnit i ^ alpha v i) *
    ∏ ij ∈ offDiag s, N.pairUnit ij.1 ij.2 ^ beta v ij.1 ij.2

@[simp]
lemma denominatorUnit_zero : N.denominatorUnit 0 = 1 := by
  simp [denominatorUnit, alpha, beta]

lemma denominatorUnit_neg (v : Fin s → ℤ) :
    N.denominatorUnit (-v) = N.denominatorUnit v := by
  simp only [denominatorUnit, alpha_neg, beta_neg]

lemma prod_zpow_add_two {ι : Type*} (t : Finset ι) (a : ι → Rˣ) (e f : ι → ℤ) :
    (∏ i ∈ t, a i ^ (2 * e i + 2 * f i)) =
      (∏ i ∈ t, a i ^ e i) ^ 2 * (∏ i ∈ t, a i ^ f i) ^ 2 := by
  calc
    (∏ i ∈ t, a i ^ (2 * e i + 2 * f i)) =
        ∏ i ∈ t, ((a i ^ e i) ^ 2 * (a i ^ f i) ^ 2) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [show 2 * e i + 2 * f i = e i + e i + (f i + f i) by ring]
      simp only [zpow_add, pow_two]
    _ = (∏ i ∈ t, (a i ^ e i) ^ 2) * (∏ i ∈ t, (a i ^ f i) ^ 2) :=
      Finset.prod_mul_distrib
    _ = _ := by rw [Finset.prod_pow, Finset.prod_pow]

lemma denominatorUnit_add_sub (v w : Fin s → ℤ) :
    N.denominatorUnit (v + w) * N.denominatorUnit (v - w) =
      N.denominatorUnit v ^ 2 * N.denominatorUnit w ^ 2 := by
  have hbase :
      (∏ i, N.baseUnit i ^ alpha (v + w) i) *
          (∏ i, N.baseUnit i ^ alpha (v - w) i) =
        (∏ i, N.baseUnit i ^ alpha v i) ^ 2 *
          (∏ i, N.baseUnit i ^ alpha w i) ^ 2 := by
    calc
      _ = ∏ i, (N.baseUnit i ^ alpha (v + w) i *
          N.baseUnit i ^ alpha (v - w) i) := Finset.prod_mul_distrib.symm
      _ = ∏ i, N.baseUnit i ^ (alpha (v + w) i + alpha (v - w) i) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [zpow_add]
      _ = ∏ i, N.baseUnit i ^ (2 * alpha v i + 2 * alpha w i) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [alpha_add_sub]
      _ = _ := by
        simpa using prod_zpow_add_two Finset.univ N.baseUnit (alpha v) (alpha w)
  have hpair :
      (∏ ij ∈ offDiag s, N.pairUnit ij.1 ij.2 ^ beta (v + w) ij.1 ij.2) *
          (∏ ij ∈ offDiag s, N.pairUnit ij.1 ij.2 ^ beta (v - w) ij.1 ij.2) =
        (∏ ij ∈ offDiag s, N.pairUnit ij.1 ij.2 ^ beta v ij.1 ij.2) ^ 2 *
          (∏ ij ∈ offDiag s, N.pairUnit ij.1 ij.2 ^ beta w ij.1 ij.2) ^ 2 := by
    calc
      _ = ∏ ij ∈ offDiag s, (N.pairUnit ij.1 ij.2 ^ beta (v + w) ij.1 ij.2 *
          N.pairUnit ij.1 ij.2 ^ beta (v - w) ij.1 ij.2) := Finset.prod_mul_distrib.symm
      _ = ∏ ij ∈ offDiag s, N.pairUnit ij.1 ij.2 ^
          (beta (v + w) ij.1 ij.2 + beta (v - w) ij.1 ij.2) := by
        apply Finset.prod_congr rfl
        intro ij hij
        rw [zpow_add]
      _ = ∏ ij ∈ offDiag s, N.pairUnit ij.1 ij.2 ^
          (2 * beta v ij.1 ij.2 + 2 * beta w ij.1 ij.2) := by
        apply Finset.prod_congr rfl
        intro ij hij
        rw [beta_add_sub]
      _ = _ := by
        exact prod_zpow_add_two (offDiag s)
          (fun ij => N.pairUnit ij.1 ij.2)
          (fun ij => beta v ij.1 ij.2) (fun ij => beta w ij.1 ij.2)
  simp only [denominatorUnit]
  calc
    _ = ((∏ i, N.baseUnit i ^ alpha (v + w) i) *
          (∏ i, N.baseUnit i ^ alpha (v - w) i)) *
        ((∏ ij ∈ offDiag s, N.pairUnit ij.1 ij.2 ^ beta (v + w) ij.1 ij.2) *
          (∏ ij ∈ offDiag s, N.pairUnit ij.1 ij.2 ^ beta (v - w) ij.1 ij.2)) := by
      ac_rfl
    _ = _ := by rw [hbase, hpair]
    _ = _ := by simp only [pow_two]; ac_rfl

/-- The concrete quotient `W(ℓ_v)/D(v)`. -/
def F (v : Fin s → ℤ) : R := N.W (directionValue N.u v) /ₚ N.denominatorUnit v

def phi (x₀ : R) (n : ℤ) : R := x₀ * N.W n ^ 2 - N.W (n + 1) * N.W (n - 1)

def X (x₀ : R) (v : Fin s → ℤ) : R :=
  N.phi x₀ (directionValue N.u v) /ₚ (N.denominatorUnit v) ^ 2

@[simp]
lemma F_zero : N.F 0 = 0 := by
  simp [F, N.W_zero, divp]

lemma F_neg (v : Fin s → ℤ) : N.F (-v) = -N.F v := by
  simp [F, directionValue_neg, denominatorUnit_neg, N.W_neg, divp]

lemma mul_add_mul_sub (m n : ℤ) :
    N.W (m + n) * N.W (m - n) =
      N.phi 0 n * N.W m ^ 2 - N.phi 0 m * N.W n ^ 2 := by
  have h := N.isNet m n 1 0
  simp only [IsEllipticNet.rel, add_zero, N.W_one, mul_one] at h
  simp only [phi, zero_mul, zero_sub]
  linear_combination h

/-- The cross-multiplied kernel identity for the concrete quotient model. -/
lemma difference_identity (x₀ : R) (v w : Fin s → ℤ) :
    N.X x₀ w * N.F v ^ 2 - N.X x₀ v * N.F w ^ 2 =
      N.F (v + w) * N.F (v - w) := by
  simp only [X, F, pow_two, divp_mul_divp, directionValue_add, directionValue_sub]
  rw [show N.denominatorUnit (v + w) * N.denominatorUnit (v - w) =
      (N.denominatorUnit v * N.denominatorUnit v) *
        (N.denominatorUnit w * N.denominatorUnit w) by
    simpa only [pow_two] using N.denominatorUnit_add_sub v w]
  rw [show (N.denominatorUnit w * N.denominatorUnit w) *
      (N.denominatorUnit v * N.denominatorUnit v) =
      (N.denominatorUnit v * N.denominatorUnit v) *
        (N.denominatorUnit w * N.denominatorUnit w) by ac_rfl]
  rw [Units.divp_sub_divp_same]
  apply (divp_left_inj _).2
  rw [N.mul_add_mul_sub]
  simp only [phi]
  ring

/-- Push a quotient net forward along a ring homomorphism, including its units. -/
def specialize {S : Type*} [CommRing S] (f : R →+* S) : QuotientNetData S s where
  W := f ∘ N.W
  u := N.u
  baseUnit := fun i => Units.map f.toMonoidHom (N.baseUnit i)
  pairUnit := fun i j => Units.map f.toMonoidHom (N.pairUnit i j)
  baseUnit_spec := fun i => by simp [N.baseUnit_spec]
  pairUnit_spec := fun i j hij => by simp [N.pairUnit_spec i j hij]
  W_zero := by simp [N.W_zero]
  W_one := by simp [N.W_one]
  W_neg := fun n => by simp [N.W_neg]
  isNet := N.isNet.comp f

lemma specialize_denominatorUnit {S : Type*} [CommRing S] (f : R →+* S)
    (v : Fin s → ℤ) :
    (N.specialize f).denominatorUnit v =
      Units.map f.toMonoidHom (N.denominatorUnit v) := by
  simp [denominatorUnit, specialize]

lemma specialize_F {S : Type*} [CommRing S] (f : R →+* S) (v : Fin s → ℤ) :
    f (N.F v) = (N.specialize f).F v := by
  simp only [F]
  rw [N.specialize_denominatorUnit]
  simp [specialize, Function.comp_def, divp]

lemma specialize_X {S : Type*} [CommRing S] (f : R →+* S) (x₀ : R)
    (v : Fin s → ℤ) :
    f (N.X x₀ v) = (N.specialize f).X (f x₀) v := by
  simp only [X]
  rw [N.specialize_denominatorUnit]
  simp [phi, specialize, Function.comp_def, divp]

end QuotientNetData

/-- The canonical normalised EDS, with externally supplied unit denominators. -/
def normEDSData {R : Type*} [CommRing R] {s : ℕ} (b c d : R)
    (u : Fin s → ℤ) (baseUnit : Fin s → Rˣ) (pairUnit : Fin s → Fin s → Rˣ)
    (baseUnit_spec : ∀ i, (baseUnit i : R) = normEDS b c d (u i))
    (pairUnit_spec : ∀ i j, i < j →
      (pairUnit i j : R) = normEDS b c d (u i + u j)) : QuotientNetData R s where
  W := normEDS b c d
  u := u
  baseUnit := baseUnit
  pairUnit := pairUnit
  baseUnit_spec := baseUnit_spec
  pairUnit_spec := pairUnit_spec
  W_zero := normEDS_zero b c d
  W_one := normEDS_one b c d
  W_neg := normEDS_neg b c d
  isNet := IsEllipticNet.normEDS b c d

/-- The bivariate division polynomials of a Weierstrass curve form a full elliptic net. -/
lemma weierstrass_psi_isEllipticNet {R : Type*} [CommRing R]
    (E : WeierstrassCurve R) : IsEllipticNet E.ψ := by
  exact IsEllipticNet.normEDS E.ψ₂ (Polynomial.C E.Ψ₃) (Polynomial.C E.preΨ₄)

namespace QuotientNetData

variable {R : Type u} [CommRing R] {s : ℕ} (N : QuotientNetData R s)

/-- Package the concrete quotient model as the generic kernel interface. -/
def toKernelData (x₀ : R) (d : ℕ) (D : ℤ → (Fin s → ℤ) → R)
    (v w : ℕ → (Fin s → ℤ)) (a : ℕ → ℤ) (trans : ℕ → R) :
    KernelData R (Fin s → ℤ) where
  d := d
  F := N.F
  X := N.X x₀
  D := D
  v := v
  w := w
  a := a
  trans := trans

lemma toKernelData_hnet (x₀ : R) (d : ℕ) (D : ℤ → (Fin s → ℤ) → R)
    (v w : ℕ → (Fin s → ℤ)) (a : ℕ → ℤ) (trans : ℕ → R) :
    ∀ z r, (N.toKernelData x₀ d D v w a trans).X z *
        (N.toKernelData x₀ d D v w a trans).F r ^ 2 -
      (N.toKernelData x₀ d D v w a trans).X r *
        (N.toKernelData x₀ d D v w a trans).F z ^ 2 =
      (N.toKernelData x₀ d D v w a trans).F (r + z) *
        (N.toKernelData x₀ d D v w a trans).F (r - z) := by
  intro z r
  exact N.difference_identity x₀ r z

/-- Kernel cancellation for the concrete quotient model.

The translation, geometric-progression, denominator, endpoint and nonvanishing
inputs remain hypotheses; this theorem does not claim to prove those inputs. -/
theorem quotient_kernel_eq_zero_of_off_solution [IsDomain R]
    (x₀ : R) (d : ℕ) (D : ℤ → (Fin s → ℤ) → R)
    (v w : ℕ → (Fin s → ℤ)) (a : ℕ → ℤ) (trans : ℕ → R) {Fv₀ : R}
    (htrans : ∀ j, j < d →
      Fv₀ * (∏ i ∈ Finset.range j, trans i) = N.F (v j))
    (hrel : ∀ j, j < d → w (j + 1) - w j = a j • v j)
    (hFD : ∀ a v, N.F v * D a v = N.F (a • v))
    (hend : (N.toKernelData x₀ d D v w a trans).telescopeTerm 0 =
      (N.toKernelData x₀ d D v w a trans).telescopeTerm d)
    (hFv₀ : Fv₀ ≠ 0) :
    (N.toKernelData x₀ d D v w a trans).kernel = 0 := by
  exact KernelData.kernel_eq_zero_of_off_solution
    (N.toKernelData x₀ d D v w a trans) htrans hrel hFD
    (N.toKernelData_hnet x₀ d D v w a trans) hend hFv₀

end QuotientNetData

end BourbakiBoxSums
