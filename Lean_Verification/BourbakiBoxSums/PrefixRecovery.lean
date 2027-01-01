import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Prefix doubling and recovery from two moments

This module formalizes the arithmetic content of Lemma 1 in `main01_v2.tex`.
The group law is not needed for the recovery argument: `solution n` is an
abstract predicate with the same least-solution and order-gap properties as
`n • P = Q`.  Keeping this interface explicit avoids silently assuming that
the kernel support assertion is available on unsolvable inputs.
-/

namespace BourbakiBoxSums

open scoped BigOperators

/-- Zeroth moment of a finite integer prefix. -/
def zerothMoment {p : ℕ} (K : ℕ → ZMod p) (u : ℕ) : ZMod p :=
  ∑ n ∈ Finset.range u, K n

/-- First moment of a finite integer prefix. -/
def firstMoment {p : ℕ} (K : ℕ → ZMod p) (u : ℕ) : ZMod p :=
  ∑ n ∈ Finset.range u, (n : ZMod p) * K n

/-- The candidate is returned only after an independent validity check. -/
def checkedCandidate {valid : ℕ → Prop} [DecidablePred valid] (k : ℕ) : Option ℕ :=
  if valid k then some k else none

theorem checkedCandidate_eq_some_iff {valid : ℕ → Prop} [DecidablePred valid]
    {k n : ℕ} : checkedCandidate (valid := valid) k = some n ↔ n = k ∧ valid k := by
  by_cases hk : valid k <;> simp [checkedCandidate, hk, eq_comm]

theorem checkedCandidate_sound {valid : ℕ → Prop} [DecidablePred valid]
    {k n : ℕ} (h : checkedCandidate (valid := valid) k = some n) : valid n := by
  have h' := (checkedCandidate_eq_some_iff).mp h
  simpa [h'.1] using h'.2

/-- A weighted moment collapses when the prefix contains exactly one solution. -/
theorem weightedMoment_eq_single {R : Type*} [Ring R]
    {K weight : ℕ → R} {solution : ℕ → Prop} {r u k : ℕ}
    (hsupport : ∀ n, n < r → (K n ≠ 0 ↔ solution n))
    (hur : u ≤ r) (hku : k < u) (_hk : solution k)
    (hunique : ∀ n, n < u → solution n → n = k) :
    (∑ n ∈ Finset.range u, weight n * K n) = weight k * K k := by
  classical
  refine Finset.sum_eq_single k ?_ ?_
  · intro n hn hnk
    have hnu : n < u := Finset.mem_range.mp hn
    have hnr : n < r := lt_of_lt_of_le hnu hur
    have hzero : K n = 0 := by
      by_contra hne
      have hsn : solution n := (hsupport n hnr).mp hne
      exact hnk (hunique n hnu hsn)
    simp [hzero]
  · intro hkmem
    exact (hkmem (Finset.mem_range.mpr hku)).elim

theorem zerothMoment_eq_single {p : ℕ} {K : ℕ → ZMod p}
    {solution : ℕ → Prop} {r u k : ℕ}
    (hsupport : ∀ n, n < r → (K n ≠ 0 ↔ solution n))
    (hur : u ≤ r) (hku : k < u) (hk : solution k)
    (hunique : ∀ n, n < u → solution n → n = k) :
    zerothMoment K u = K k := by
  simpa [zerothMoment] using
    (weightedMoment_eq_single (K := K) (weight := fun _ => (1 : ZMod p))
      hsupport hur hku hk hunique)

theorem firstMoment_eq_single {p : ℕ} {K : ℕ → ZMod p}
    {solution : ℕ → Prop} {r u k : ℕ}
    (hsupport : ∀ n, n < r → (K n ≠ 0 ↔ solution n))
    (hur : u ≤ r) (hku : k < u) (hk : solution k)
    (hunique : ∀ n, n < u → solution n → n = k) :
    firstMoment K u = (k : ZMod p) * K k := by
  simpa [firstMoment] using
    (weightedMoment_eq_single (K := K) (weight := fun n => (n : ZMod p))
      hsupport hur hku hk hunique)

/-- The first successful dyadic prefix is detected by a nonzero zeroth moment. -/
theorem zerothMoment_ne_zero_of_unique_solution {p : ℕ} {K : ℕ → ZMod p}
    {solution : ℕ → Prop} {r u k : ℕ}
    (hsupport : ∀ n, n < r → (K n ≠ 0 ↔ solution n))
    (hur : u ≤ r) (hku : k < u) (hk : solution k)
    (hunique : ∀ n, n < u → solution n → n = k) :
    zerothMoment K u ≠ 0 := by
  rw [zerothMoment_eq_single hsupport hur hku hk hunique]
  exact (hsupport k (lt_of_lt_of_le hku hur)).mpr hk

/-- On the first nonempty prefix, the ratio of the two moments is the solution. -/
theorem moment_ratio_eq_solution {p : ℕ} [Fact p.Prime] {K : ℕ → ZMod p}
    {solution : ℕ → Prop} {r u k : ℕ}
    (hsupport : ∀ n, n < r → (K n ≠ 0 ↔ solution n))
    (hur : u ≤ r) (hku : k < u) (hk : solution k)
    (hunique : ∀ n, n < u → solution n → n = k) :
    firstMoment K u / zerothMoment K u = (k : ZMod p) := by
  have hkr : k < r := lt_of_lt_of_le hku hur
  have hK : K k ≠ 0 := (hsupport k hkr).mpr hk
  rw [firstMoment_eq_single hsupport hur hku hk hunique,
    zerothMoment_eq_single hsupport hur hku hk hunique]
  field_simp

/-- In an additive group, another representation of the same point lies beyond the order gap. -/
theorem solutions_gap_of_addOrderOf {G : Type*} [AddGroup G] (P Q : G) {k : ℕ}
    (hkQ : k • P = Q) (hleast : ∀ n, n < k → ¬ n • P = Q)
    (_hko : k < addOrderOf P) :
    ∀ n, n • P = Q → n ≠ k → k + addOrderOf P ≤ n := by
  intro n hnQ hnk
  have hkn : k < n := by
    by_contra hnot
    have hnk' : n < k := by omega
    exact hleast n hnk' hnQ
  have hmod : n ≡ k [MOD addOrderOf P] :=
    (nsmul_eq_nsmul_iff_modEq).mp (hnQ.trans hkQ.symm)
  have hdvd : addOrderOf P ∣ n - k :=
    (Nat.modEq_iff_dvd' (Nat.le_of_lt hkn)).mp hmod.symm
  have hpos : 0 < n - k := by omega
  have hle : addOrderOf P ≤ n - k := Nat.le_of_dvd hpos hdvd
  omega

/-- Equation (2a): the least nonnegative residue recovers the integer offset. -/
theorem recovered_offset {p : ℕ} [Fact p.Prime] {K : ℕ → ZMod p}
    {solution : ℕ → Prop} {r u k a : ℕ}
    (hsupport : ∀ n, n < r → (K n ≠ 0 ↔ solution n))
    (hur : u ≤ r) (hku : k < u) (hk : solution k)
    (hunique : ∀ n, n < u → solution n → n = k)
    (hak : a ≤ k) (hkp : k - a < p) :
    (firstMoment K u / zerothMoment K u - (a : ZMod p)).val = k - a := by
  rw [moment_ratio_eq_solution hsupport hur hku hk hunique]
  rw [← Nat.cast_sub hak]
  exact ZMod.val_natCast_of_lt hkp

/-- Equation (2a) under the numerical hypotheses stated in Lemma 1. -/
theorem recovered_offset_of_paper_bounds {p : ℕ} [Fact p.Prime] {K : ℕ → ZMod p}
    {solution : ℕ → Prop} {r u k a : ℕ}
    (hsupport : ∀ n, n < r → (K n ≠ 0 ↔ solution n))
    (hur : u ≤ r) (hku : k < u) (hk : solution k)
    (hunique : ∀ n, n < u → solution n → n = k)
    (hak : a ≤ k) (hu₂ : u ≤ 2 * a) (hr : r < 2 * p) :
    (firstMoment K u / zerothMoment K u - (a : ZMod p)).val = k - a := by
  apply recovered_offset hsupport hur hku hk hunique hak
  omega

/-- A later solution cannot occur in the first doubling prefix containing `k`. -/
theorem unique_on_first_prefix {solution : ℕ → Prop} {r o k a u : ℕ}
    (hko : k < o)
    (hnext : ∀ n, n < r → solution n → n ≠ k → k + o ≤ n)
    (hak : a ≤ k) (_hku : k < u) (hu₂ : u ≤ 2 * a) (hur : u ≤ r) :
    ∀ n, n < u → solution n → n = k := by
  intro n hnu hsn
  by_contra hnk
  have hnr : n < r := lt_of_lt_of_le hnu hur
  have hlater := hnext n hnr hsn hnk
  have hu_k : u ≤ 2 * k := by omega
  have hgap : 2 * k < k + o := by omega
  omega

/-- The group-theoretic instantiation of uniqueness on the first successful prefix. -/
theorem unique_group_solution_on_first_prefix {G : Type*} [AddGroup G]
    (P Q : G) {r k a u : ℕ}
    (hkQ : k • P = Q) (hleast : ∀ n, n < k → ¬ n • P = Q)
    (hko : k < addOrderOf P)
    (hak : a ≤ k) (hku : k < u) (hu₂ : u ≤ 2 * a) (hur : u ≤ r) :
    ∀ n, n < u → n • P = Q → n = k := by
  apply unique_on_first_prefix hko _ hak hku hu₂ hur
  intro n _ hnQ hnk
  exact solutions_gap_of_addOrderOf P Q hkQ hleast hko n hnQ hnk

/-- Equation (2a) instantiated directly to a discrete-logarithm equation in an additive group. -/
theorem recovered_group_offset_of_paper_bounds {p : ℕ} [Fact p.Prime]
    {K : ℕ → ZMod p} {G : Type*} [AddGroup G] (P Q : G) {r u k a : ℕ}
    (hsupport : ∀ n, n < r → (K n ≠ 0 ↔ n • P = Q))
    (hkQ : k • P = Q) (hleast : ∀ n, n < k → ¬ n • P = Q)
    (hko : k < addOrderOf P) (hak : a ≤ k) (hku : k < u)
    (hu₂ : u ≤ 2 * a) (hur : u ≤ r) (hr : r < 2 * p) :
    (firstMoment K u / zerothMoment K u - (a : ZMod p)).val = k - a := by
  apply recovered_offset_of_paper_bounds hsupport hur hku hkQ
    (unique_group_solution_on_first_prefix P Q hkQ hleast hko hak hku hu₂ hur)
    hak hu₂ hr

/-- Before the least solution, both moments vanish under the support hypothesis. -/
theorem moments_eq_zero_before_least {p : ℕ} {K : ℕ → ZMod p}
    {solution : ℕ → Prop} {r a k : ℕ}
    (hsupport : ∀ n, n < r → (K n ≠ 0 ↔ solution n))
    (har : a ≤ r) (hak : a ≤ k)
    (hleast : ∀ n, n < k → ¬ solution n) :
    zerothMoment K a = 0 ∧ firstMoment K a = 0 := by
  have hzero : ∀ n, n < a → K n = 0 := by
    intro n hna
    have hnk : n < k := lt_of_lt_of_le hna hak
    have hnr : n < r := lt_of_lt_of_le hna har
    by_contra hne
    exact hleast n hnk ((hsupport n hnr).mp hne)
  constructor
  · apply Finset.sum_eq_zero
    intro n hn
    exact hzero n (Finset.mem_range.mp hn)
  · apply Finset.sum_eq_zero
    intro n hn
    simp [hzero n (Finset.mem_range.mp hn)]

/-- Start of iteration `j` in the equivalent static description of prefix doubling. -/
def prefixStart (r j : ℕ) : ℕ := min (2 ^ j) r

/-- End of iteration `j`; this is also the start of iteration `j + 1`. -/
def prefixEnd (r j : ℕ) : ℕ := prefixStart r (j + 1)

/-- The explicit dyadic prefix at iteration `Nat.log 2 k` has the required shape. -/
theorem doubling_prefix_at_log {r k : ℕ} (hk : 0 < k) (hkr : k < r) :
    let j := Nat.log 2 k
    prefixStart r j ≤ k ∧ k < prefixEnd r j ∧
      prefixEnd r j ≤ 2 * prefixStart r j ∧ prefixEnd r j ≤ r := by
  dsimp only
  have hpow : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 hk.ne'
  have hnext : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by omega) k
  have hstart : prefixStart r (Nat.log 2 k) = 2 ^ Nat.log 2 k := by
    apply min_eq_left
    exact le_trans hpow (Nat.le_of_lt hkr)
  constructor
  · exact le_trans (min_le_left _ _) hpow
  constructor
  · simp [prefixEnd, prefixStart, hnext, hkr]
  constructor
  · rw [hstart]
    calc
      prefixEnd r (Nat.log 2 k) ≤ 2 ^ (Nat.log 2 k + 1) := min_le_left _ _
      _ = 2 * 2 ^ Nat.log 2 k := by rw [pow_succ, Nat.mul_comm]
  · exact min_le_right _ _

/-- All earlier dyadic prefixes end before the least solution. -/
theorem earlier_prefixEnd_le {r k j i : ℕ}
    (hij : i < j) (hpow : 2 ^ j ≤ k) : prefixEnd r i ≤ k := by
  have hsucc : i + 1 ≤ j := Nat.succ_le_of_lt hij
  have hpowi : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hsucc
  exact le_trans (min_le_left _ _) (le_trans hpowi hpow)

/-- Both moments vanish on every dyadic prefix before the first successful one. -/
theorem moments_eq_zero_at_earlier_prefix {p : ℕ} {K : ℕ → ZMod p}
    {solution : ℕ → Prop} {r k j i : ℕ}
    (hsupport : ∀ n, n < r → (K n ≠ 0 ↔ solution n))
    (hij : i < j) (hpow : 2 ^ j ≤ k) (hkr : k < r)
    (hleast : ∀ n, n < k → ¬ solution n) :
    zerothMoment K (prefixEnd r i) = 0 ∧ firstMoment K (prefixEnd r i) = 0 := by
  have hend : prefixEnd r i ≤ k := earlier_prefixEnd_le hij hpow
  exact moments_eq_zero_before_least hsupport (hend.trans (Nat.le_of_lt hkr)) hend hleast

/-- The first successful dyadic prefix is reached within `⌈log₂ r⌉` queries. -/
theorem log_prefix_count_le_clog {r k : ℕ} (hk : 0 < k) (hkr : k < r) :
    Nat.log 2 k + 1 ≤ Nat.clog 2 r := by
  have hpow : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 hk.ne'
  have hlt : 2 ^ Nat.log 2 k < r := lt_of_le_of_lt hpow hkr
  have hlog : Nat.log 2 k < Nat.clog 2 r := by
    exact (Nat.lt_clog_iff_pow_lt (by omega)).mpr hlt
  omega

end BourbakiBoxSums
