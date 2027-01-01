import BourbakiBoxSums.FormalRecovery
import BourbakiBoxSums.DigitBoxes
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Equation (10b): product rectangles and truncation

The arithmetic threshold for large `h` is stated explicitly.  It is implied by
the manuscript's `M₀` hypothesis, while the independent bound `N < B^(2k₀)`
controls omitted values of `j`.  The final theorem proves actual vanishing in
`R[t]/(t^(N+1))`, rather than merely calling a term "high degree".
-/

namespace BourbakiBoxSums

open Polynomial
open scoped BigOperators PowerSeries

/-- The exponent of `q` in one summand of `H₀`. -/
def productExponent (h j : ℕ) : ℕ := pairedTriangular h + h * j

/-- Membership in rectangle `i` of equation (10b). -/
def productRectangleMem (B k₀ i h j : ℕ) : Prop :=
  B ^ (i - 1) ≤ h ∧ h < B ^ i ∧ j < B ^ (2 * k₀ - i + 1)

/-- The retained pairs in an arbitrary finite partial sum. -/
def lowProductPairs (S : Finset (ℕ × ℕ)) (N : ℕ) : Finset (ℕ × ℕ) :=
  S.filter fun p => productExponent p.1 p.2 ≤ N

/-- The part of a retained finite sum assigned to rectangle `i`. -/
noncomputable def productRectanglePairs (B k₀ : ℕ) (S : Finset (ℕ × ℕ)) (N i : ℕ) :
    Finset (ℕ × ℕ) := by
  classical
  exact (lowProductPairs S N).filter fun p => productRectangleMem B k₀ i p.1 p.2

/-- The canonical logarithmic label of a pair. -/
def productRectangleIndex (B : ℕ) (p : ℕ × ℕ) : ℕ := Nat.log B p.1 + 1

lemma productExponent_gt_of_large_h {B k₀ N h j : ℕ}
    (htri : ∀ h, B ^ k₀ ≤ h → N < pairedTriangular h) (hh : B ^ k₀ ≤ h) :
    N < productExponent h j := by
  exact (htri h hh).trans_le (Nat.le_add_right _ _)

lemma rectangle_exponent_identity {B k₀ i : ℕ} (hi : 1 ≤ i) (hik : i ≤ k₀) :
    B ^ (i - 1) * B ^ (2 * k₀ - i + 1) = B ^ (2 * k₀) := by
  rw [← pow_add]
  congr 1
  omega

lemma productExponent_gt_of_omitted_j {B k₀ N i h j : ℕ}
    (hi : 1 ≤ i) (hik : i ≤ k₀) (hN : N < B ^ (2 * k₀))
    (hlow : B ^ (i - 1) ≤ h) (hj : B ^ (2 * k₀ - i + 1) ≤ j) :
    N < productExponent h j := by
  have hmul : B ^ (2 * k₀) ≤ h * j := by
    calc
      B ^ (2 * k₀) = B ^ (i - 1) * B ^ (2 * k₀ - i + 1) :=
        (rectangle_exponent_identity hi hik).symm
      _ ≤ h * j := Nat.mul_le_mul hlow hj
  unfold productExponent
  omega

lemma productRectangleMem_index_unique {B k₀ i l h j : ℕ}
    (hi : 1 ≤ i) (hl : 1 ≤ l)
    (hi_mem : productRectangleMem B k₀ i h j)
    (hl_mem : productRectangleMem B k₀ l h j) : i = l := by
  have hi_upper : h < B ^ (i - 1 + 1) := by
    simpa [Nat.sub_add_cancel hi] using hi_mem.2.1
  have hl_upper : h < B ^ (l - 1 + 1) := by
    simpa [Nat.sub_add_cancel hl] using hl_mem.2.1
  have hi_log : Nat.log B h = i - 1 :=
    Nat.log_eq_of_pow_le_of_lt_pow hi_mem.1 hi_upper
  have hl_log : Nat.log B h = l - 1 :=
    Nat.log_eq_of_pow_le_of_lt_pow hl_mem.1 hl_upper
  omega

/-- The logarithmic label of a retained pair satisfies its rectangle bounds. -/
lemma productRectangleIndex_spec {B k₀ N h j : ℕ}
    (hB : 2 ≤ B) (hk : 0 < k₀) (hN : N < B ^ (2 * k₀))
    (htri : ∀ h, B ^ k₀ ≤ h → N < pairedTriangular h)
    (hh : 1 ≤ h) (hE : productExponent h j ≤ N) :
    1 ≤ productRectangleIndex B (h, j) ∧
      productRectangleIndex B (h, j) ≤ k₀ ∧
      productRectangleMem B k₀ (productRectangleIndex B (h, j)) h j := by
  have hh0 : h ≠ 0 := by omega
  have hh_upper : h < B ^ k₀ := by
    by_contra! hlarge
    have := productExponent_gt_of_large_h (j := j) htri hlarge
    omega
  let i := Nat.log B h + 1
  have hlog : Nat.log B h < k₀ := Nat.log_lt_of_lt_pow hh0 hh_upper
  have hi : 1 ≤ i := by simp [i]
  have hik : i ≤ k₀ := by dsimp [i]; omega
  have hlow : B ^ (i - 1) ≤ h := by
    simpa [i] using Nat.pow_log_le_self B hh0
  have hhigh : h < B ^ i := by
    simpa [i] using Nat.lt_pow_succ_log_self (by omega : 1 < B) h
  have hpow : B ^ (i - 1) * B ^ (2 * k₀ - i + 1) = B ^ (2 * k₀) :=
    rectangle_exponent_identity hi hik
  have hmul : B ^ (i - 1) * j < B ^ (i - 1) * B ^ (2 * k₀ - i + 1) := by
    calc
      B ^ (i - 1) * j ≤ h * j := Nat.mul_le_mul_right _ hlow
      _ ≤ productExponent h j := by unfold productExponent; omega
      _ ≤ N := hE
      _ < B ^ (2 * k₀) := hN
      _ = _ := hpow.symm
  have hj : j < B ^ (2 * k₀ - i + 1) := Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨hi, hik, hlow, hhigh, hj⟩

/-- Every retained low-exponent pair occurs in exactly one of the `k₀`
 rectangles.  The lower bound `1 ≤ h` is part of the original `H₀` range. -/
lemma exists_unique_productRectangle_of_exponent_le {B k₀ N h j : ℕ}
    (hB : 2 ≤ B) (hk : 0 < k₀) (hN : N < B ^ (2 * k₀))
    (htri : ∀ h, B ^ k₀ ≤ h → N < pairedTriangular h)
    (hh : 1 ≤ h) (hE : productExponent h j ≤ N) :
    ∃! i, 1 ≤ i ∧ i ≤ k₀ ∧ productRectangleMem B k₀ i h j := by
  have hspec := productRectangleIndex_spec hB hk hN htri hh hE
  refine ⟨productRectangleIndex B (h, j), hspec, ?_⟩
  intro l hl
  exact productRectangleMem_index_unique hl.1 hspec.1 hl.2.2 hspec.2.2

/-- On retained pairs, a logarithmic fibre is exactly a product rectangle. -/
lemma filter_productRectangleIndex_eq {B k₀ N i : ℕ} {S : Finset (ℕ × ℕ)}
    (hB : 2 ≤ B) (hk : 0 < k₀) (hN : N < B ^ (2 * k₀))
    (htri : ∀ h, B ^ k₀ ≤ h → N < pairedTriangular h)
    (hpos : ∀ p ∈ S, 1 ≤ p.1) (hi : 1 ≤ i) :
    (lowProductPairs S N).filter (fun p => productRectangleIndex B p = i) =
      productRectanglePairs B k₀ S N i := by
  classical
  ext p
  simp only [productRectanglePairs, Finset.mem_filter]
  constructor
  · rintro ⟨hp, rfl⟩
    have hp' : p ∈ S ∧ productExponent p.1 p.2 ≤ N := by
      simpa only [lowProductPairs, Finset.mem_filter] using hp
    have hspec := productRectangleIndex_spec hB hk hN htri (hpos p hp'.1) hp'.2
    exact ⟨hp, hspec.2.2⟩
  · rintro ⟨hp, hmem⟩
    refine ⟨hp, ?_⟩
    have hp' : p ∈ S ∧ productExponent p.1 p.2 ≤ N := by
      simpa only [lowProductPairs, Finset.mem_filter] using hp
    have hspec := productRectangleIndex_spec hB hk hN htri (hpos p hp'.1) hp'.2
    exact productRectangleMem_index_unique hspec.1 hi hspec.2.2 hmem

lemma productRectangleIndex_mem_Icc {B k₀ N : ℕ} {S : Finset (ℕ × ℕ)}
    (hB : 2 ≤ B) (hk : 0 < k₀) (hN : N < B ^ (2 * k₀))
    (htri : ∀ h, B ^ k₀ ≤ h → N < pairedTriangular h)
    (hpos : ∀ p ∈ S, 1 ≤ p.1) :
    ∀ p ∈ lowProductPairs S N, productRectangleIndex B p ∈ Finset.Icc 1 k₀ := by
  intro p hp
  have hp' : p ∈ S ∧ productExponent p.1 p.2 ≤ N := by
    simpa only [lowProductPairs, Finset.mem_filter] using hp
  have hspec := productRectangleIndex_spec hB hk hN htri (hpos p hp'.1) hp'.2
  exact Finset.mem_Icc.mpr ⟨hspec.1, hspec.2.1⟩

/-- The full retained finite sum is the sum of its rectangle fibres. -/
lemma sum_lowProductPairs_eq_sum_productRectanglePairs
    {M : Type*} [AddCommMonoid M] {B k₀ N : ℕ} {S : Finset (ℕ × ℕ)}
    (hB : 2 ≤ B) (hk : 0 < k₀) (hN : N < B ^ (2 * k₀))
    (htri : ∀ h, B ^ k₀ ≤ h → N < pairedTriangular h)
    (hpos : ∀ p ∈ S, 1 ≤ p.1) (f : ℕ × ℕ → M) :
    (∑ p ∈ lowProductPairs S N, f p) =
      ∑ i ∈ Finset.Icc 1 k₀, ∑ p ∈ productRectanglePairs B k₀ S N i, f p := by
  classical
  calc
    (∑ p ∈ lowProductPairs S N, f p) =
        ∑ i ∈ Finset.Icc 1 k₀,
          ∑ p ∈ (lowProductPairs S N).filter
            (fun p => productRectangleIndex B p = i), f p :=
      (Finset.sum_fiberwise_of_maps_to
        (productRectangleIndex_mem_Icc hB hk hN htri hpos) f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [filter_productRectangleIndex_eq (S := S) (i := i)
        hB hk hN htri hpos (Finset.mem_Icc.mp hi).1]

lemma pairedTriangular_gt_of_sq_gt {N M₀ h : ℕ}
    (hM : 2 * N < M₀ * M₀) (hh : M₀ < h) : N < pairedTriangular h := by
  have hs : 2 * N < h * (h + 1) := by
    calc
      2 * N < M₀ * M₀ := hM
      _ < h * (h + 1) := by nlinarith
  have hdiv : 2 * pairedTriangular h = h * (h + 1) := by
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self h)
  omega

lemma pairedTriangular_gt_of_large_h {B k₀ N M₀ h : ℕ}
    (hM : 2 * N < M₀ * M₀) (hBk : M₀ + 1 < B ^ k₀) (hh : B ^ k₀ ≤ h) :
    N < pairedTriangular h := by
  exact pairedTriangular_gt_of_sq_gt hM (by omega)

/-- The threshold form used in the manuscript, with `M₀` supplying the
 triangular-number bound. -/
lemma exists_unique_productRectangle_of_M₀ {B k₀ N M₀ h j : ℕ}
    (hB : 2 ≤ B) (hk : 0 < k₀) (hN : N < B ^ (2 * k₀))
    (hM : 2 * N < M₀ * M₀) (hBk : M₀ + 1 < B ^ k₀)
    (hh : 1 ≤ h) (hE : productExponent h j ≤ N) :
    ∃! i, 1 ≤ i ∧ i ≤ k₀ ∧ productRectangleMem B k₀ i h j := by
  exact exists_unique_productRectangle_of_exponent_le hB hk hN
    (fun h hh => pairedTriangular_gt_of_large_h hM hBk hh) hh hE

/-- Truncating a power of the formal variable beyond the retained order gives
 zero, including when it is multiplied by an arbitrary formal series. -/
lemma powerSeriesClass_X_pow_mul_of_ge {R : Type*} [CommRing R]
    (N : ℕ) {k : ℕ} (hk : N + 1 ≤ k) (f : R⟦X⟧) :
    powerSeriesClass N ((PowerSeries.X : R⟦X⟧) ^ k * f) = 0 := by
  have hX : powerSeriesClass N (PowerSeries.X : R⟦X⟧) =
      truncate R N (Polynomial.X : R[X]) := by
    simpa only [Polynomial.coe_X, powerSeriesClass] using
      (truncate_trunc_coe R N (Polynomial.X : R[X]))
  rw [powerSeriesClass_mul, powerSeriesClass_pow, hX, ← map_pow,
    truncate_X_pow_of_ge R hk, zero_mul]

/-- If `q(0)=0`, every power `q^e` with `e>N` vanishes after truncation. -/
lemma powerSeriesClass_pow_eq_zero_of_exponent_gt {R : Type*} [CommRing R]
    (N : ℕ) (q : R⟦X⟧) {e : ℕ} (hq : PowerSeries.constantCoeff q = 0)
    (he : N < e) : powerSeriesClass N (q ^ e) = 0 := by
  obtain ⟨g, rfl⟩ := PowerSeries.X_dvd_iff.mpr hq
  rw [mul_pow]
  exact powerSeriesClass_X_pow_mul_of_ge N (by omega) (g ^ e)

/-- Coefficient-wise form of high-exponent disappearance for the two monomials
 in `H₀`, or for any other Laurent-polynomial coefficient. -/
lemma powerSeriesClass_pow_mul_eq_zero_of_exponent_gt {R : Type*} [CommRing R]
    (N : ℕ) (q : R⟦X⟧) {e : ℕ} (hq : PowerSeries.constantCoeff q = 0)
    (he : N < e) (c : R⟦X⟧) : powerSeriesClass N (q ^ e * c) = 0 := by
  rw [powerSeriesClass_mul, powerSeriesClass_pow_eq_zero_of_exponent_gt N q hq he,
    zero_mul]

/-- All terms outside the retained exponent filter disappear after truncation. -/
lemma powerSeriesClass_sum_eq_lowProductPairs {R : Type*} [CommRing R]
    (N : ℕ) (S : Finset (ℕ × ℕ)) (q : R⟦X⟧)
    (hq : PowerSeries.constantCoeff q = 0) (c : ℕ × ℕ → R⟦X⟧) :
    powerSeriesClass N
        (∑ p ∈ S, q ^ productExponent p.1 p.2 * c p) =
      powerSeriesClass N
        (∑ p ∈ lowProductPairs S N, q ^ productExponent p.1 p.2 * c p) := by
  classical
  let term : ℕ × ℕ → R⟦X⟧ := fun p => q ^ productExponent p.1 p.2 * c p
  let high := S.filter fun p => ¬productExponent p.1 p.2 ≤ N
  have hsplit : (∑ p ∈ lowProductPairs S N, term p) + (∑ p ∈ high, term p) =
      ∑ p ∈ S, term p := by
    simpa only [lowProductPairs, high] using
      (Finset.sum_filter_add_sum_filter_not S
        (fun p => productExponent p.1 p.2 ≤ N) term)
  have hhigh : powerSeriesClass N (∑ p ∈ high, term p) = 0 := by
    rw [powerSeriesClass_sum]
    apply Finset.sum_eq_zero
    intro p hp
    have hp' : p ∈ S ∧ ¬productExponent p.1 p.2 ≤ N := by
      simpa only [high, Finset.mem_filter] using hp
    exact powerSeriesClass_pow_mul_eq_zero_of_exponent_gt N q hq (by omega) (c p)
  calc
    powerSeriesClass N (∑ p ∈ S, q ^ productExponent p.1 p.2 * c p) =
        powerSeriesClass N
          ((∑ p ∈ lowProductPairs S N, term p) + ∑ p ∈ high, term p) :=
      congrArg (powerSeriesClass N) hsplit.symm
    _ = powerSeriesClass N (∑ p ∈ lowProductPairs S N, term p) +
        powerSeriesClass N (∑ p ∈ high, term p) := powerSeriesClass_add N _ _
    _ = _ := by rw [hhigh, add_zero]

/-- Equation (10b) as an equality in the actual truncated quotient ring. -/
lemma powerSeriesClass_sum_eq_productRectangles {R : Type*} [CommRing R]
    {B k₀ N : ℕ} {S : Finset (ℕ × ℕ)}
    (hB : 2 ≤ B) (hk : 0 < k₀) (hN : N < B ^ (2 * k₀))
    (htri : ∀ h, B ^ k₀ ≤ h → N < pairedTriangular h)
    (hpos : ∀ p ∈ S, 1 ≤ p.1) (q : R⟦X⟧)
    (hq : PowerSeries.constantCoeff q = 0) (c : ℕ × ℕ → R⟦X⟧) :
    powerSeriesClass N
        (∑ p ∈ S, q ^ productExponent p.1 p.2 * c p) =
      powerSeriesClass N
        (∑ i ∈ Finset.Icc 1 k₀,
          ∑ p ∈ productRectanglePairs B k₀ S N i,
            q ^ productExponent p.1 p.2 * c p) := by
  rw [powerSeriesClass_sum_eq_lowProductPairs N S q hq c]
  exact congrArg (powerSeriesClass N)
    (sum_lowProductPairs_eq_sum_productRectanglePairs hB hk hN htri hpos
      (fun p => q ^ productExponent p.1 p.2 * c p))

end BourbakiBoxSums
