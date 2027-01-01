import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Exact finite Fourier inversion over a cyclic index set

The positive exponents `κ-j` are representatives of `-j` modulo `κ`.  This
avoids approximate complex exponentials: all cancellation follows from a
primitive root of unity in an arbitrary field.
-/

namespace BourbakiBoxSums

open scoped BigOperators

/-- A primitive root has zero sum along every nonzero cyclic frequency. -/
theorem primitiveRoot_sum_powers {F : Type*} [Field F] {ζ : F} {n k : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hk : ¬ n ∣ k) :
    (∑ b ∈ Finset.range n, ζ ^ (b * k)) = 0 := by
  have hx : ζ ^ k ≠ 1 := fun h => hk ((hζ.pow_eq_one_iff_dvd k).mp h)
  have hpow : (ζ ^ k) ^ n = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hgeom := geom_sum_mul (ζ ^ k) n
  rw [hpow, sub_self] at hgeom
  have hm : (∑ b ∈ Finset.range n, (ζ ^ k) ^ b) = 0 := by
    apply (mul_eq_zero.mp hgeom).resolve_right
    simpa [sub_eq_zero] using hx
  simpa [pow_mul, Nat.mul_comm] using hm

/-- Orthogonality of one finite Fourier frequency. -/
theorem fourier_frequency_sum {F : Type*} [Field F] {ζ : F} {κ j a : ℕ}
    (hζ : IsPrimitiveRoot ζ κ) (_hκ : 0 < κ) (hj : j < κ) (ha : a < κ) :
    (∑ τ ∈ Finset.range κ, ζ ^ (τ * (a + κ - j))) =
      if j = a then (κ : F) else 0 := by
  by_cases hja : j = a
  · subst j
    have hpow : ∀ τ : ℕ, ζ ^ (τ * (a + κ - a)) = 1 := by
      intro τ
      have hsub : a + κ - a = κ := by omega
      rw [hsub, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    simp_rw [hpow]
    simp
  · have hnd : ¬ κ ∣ a + κ - j := by
      intro hd
      have hlow : 0 < a + κ - j := by omega
      have hhigh : a + κ - j < 2 * κ := by omega
      obtain ⟨q, hq⟩ := hd
      have hqpos : 0 < q := by
        by_contra hqzero
        have : q = 0 := by omega
        subst q
        simp at hq
        omega
      have hqone : q = 1 := by
        by_contra hqne
        have hqtwo : 2 ≤ q := by omega
        have : 2 * κ ≤ κ * q := by
          simpa [Nat.mul_comm] using Nat.mul_le_mul_left κ hqtwo
        omega
      subst q
      simp at hq
      omega
    rw [primitiveRoot_sum_powers hζ hnd]
    simp [hja]

/-- The finite Fourier inversion identity in a positive-exponent representation. -/
theorem fourier_inversion_positive {F : Type*} [Field F] {ζ : F} {κ a : ℕ}
    (hζ : IsPrimitiveRoot ζ κ) (hκ : 0 < κ) (ha : a < κ) (d : ℕ → F) :
    (∑ τ ∈ Finset.range κ, ∑ j ∈ Finset.range κ,
      d j * ζ ^ (τ * (a + κ - j))) = (κ : F) * d a := by
  classical
  rw [Finset.sum_comm]
  have hterm : ∀ j ∈ Finset.range κ,
      (∑ τ ∈ Finset.range κ, d j * ζ ^ (τ * (a + κ - j))) =
        if j = a then (κ : F) * d a else 0 := by
    intro j hj
    rw [← Finset.mul_sum, fourier_frequency_sum hζ hκ (Finset.mem_range.mp hj) ha]
    by_cases hja : j = a <;> simp [hja, mul_comm]
  rw [Finset.sum_congr rfl hterm]
  simp [ha]

/-- Equation (13), with `ζ^(τ(κ-j))` representing the negative Fourier character. -/
theorem fourier_inversion_product {F : Type*} [Field F] {ζ : F} {κ a : ℕ}
    (hζ : IsPrimitiveRoot ζ κ) (hκ : 0 < κ) (ha : a < κ) (d : ℕ → F) :
    (∑ τ ∈ Finset.range κ,
      (∑ j ∈ Finset.range κ, d j * ζ ^ (τ * (κ - j))) * ζ ^ (τ * a)) =
        (κ : F) * d a := by
  rw [← fourier_inversion_positive hζ hκ ha d]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjκ : j < κ := Finset.mem_range.mp hj
  calc
    d j * ζ ^ (τ * (κ - j)) * ζ ^ (τ * a) =
        d j * (ζ ^ (τ * (κ - j)) * ζ ^ (τ * a)) := by ring
    _ = d j * ζ ^ (τ * (κ - j) + τ * a) := by rw [pow_add]
    _ = d j * ζ ^ (τ * (a + κ - j)) := by
      congr 2
      rw [← Nat.mul_add]
      congr 1
      omega

end BourbakiBoxSums
