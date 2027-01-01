import BourbakiBoxSums.Radix

/-!
# Executable search for the least odd radix

The mathematical definition in `Radix.lean` uses `Nat.find`.  This module gives
an executable linear search on odd integers `L = 2k+1`.  It proves first-hit
soundness, minimality, a linear test-count bound, and equality with the
mathematical radix.  Bit costs of the individual power tests are not asserted.
-/

namespace BourbakiBoxSums

/-- Search indices `n, n+1, ...` for the first odd base with `r < (2k+1)^m`. -/
def oddRadixIndexLoop (r m : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n =>
      if r < (2 * n + 1) ^ m then n else oddRadixIndexLoop r m fuel (n + 1)

/-- Number of power tests made by the search when it starts at index zero. -/
def oddRadixTests (r m : ℕ) : ℕ :=
  if 0 < m then oddRadixIndexLoop r m (r + 1) 0 + 1 else 0

/-- Executable least odd radix.  The zero-exponent branch is unused upstream. -/
def executableRadix (r m : ℕ) : ℕ :=
  if 0 < m then 2 * oddRadixIndexLoop r m (r + 1) 0 + 1 else 1

lemma oddRadixIndexLoop_spec (r m fuel n : ℕ)
    (hexists : ∃ k : ℕ, n ≤ k ∧ k < n + fuel ∧ r < (2 * k + 1) ^ m)
    (hmin : ∀ k : ℕ, k < n → ¬ r < (2 * k + 1) ^ m) :
    n ≤ oddRadixIndexLoop r m fuel n ∧
      oddRadixIndexLoop r m fuel n < n + fuel ∧
      r < (2 * oddRadixIndexLoop r m fuel n + 1) ^ m ∧
      ∀ k : ℕ, k < oddRadixIndexLoop r m fuel n → ¬ r < (2 * k + 1) ^ m := by
  induction fuel generalizing n with
  | zero =>
      obtain ⟨k, hnk, hk, _⟩ := hexists
      omega
  | succ fuel ih =>
      rw [oddRadixIndexLoop]
      split_ifs with hn
      · exact ⟨le_refl n, by omega, hn, hmin⟩
      · have hexists' : ∃ k : ℕ, n + 1 ≤ k ∧ k < (n + 1) + fuel ∧
            r < (2 * k + 1) ^ m := by
          obtain ⟨k, hnk, hk, hpow⟩ := hexists
          have hne : k ≠ n := by
            intro hkn
            subst k
            exact hn hpow
          exact ⟨k, by omega, by omega, hpow⟩
        have hmin' : ∀ k : ℕ, k < n + 1 → ¬ r < (2 * k + 1) ^ m := by
          intro k hk
          by_cases hkn : k = n
          · subst k
            exact hn
          · exact hmin k (by omega)
        have h := ih (n + 1) hexists' hmin'
        exact ⟨(Nat.le_succ n).trans h.1, by omega, h.2.2⟩

lemma oddRadixIndexLoop_top_spec (r m : ℕ) (hm : 0 < m) :
    oddRadixIndexLoop r m (r + 1) 0 ≤ r ∧
      r < (2 * oddRadixIndexLoop r m (r + 1) 0 + 1) ^ m ∧
      ∀ k : ℕ, k < oddRadixIndexLoop r m (r + 1) 0 → ¬ r < (2 * k + 1) ^ m := by
  have hbase : r < 2 * r + 1 := by omega
  have hpow : r < (2 * r + 1) ^ m :=
    hbase.trans_le (Nat.le_pow (a := 2 * r + 1) hm)
  have h := oddRadixIndexLoop_spec r m (r + 1) 0
    ⟨r, by omega, by omega, hpow⟩ (by intro k hk; omega)
  exact ⟨by have := h.2.1; omega, h.2.2.1, h.2.2.2⟩

lemma executableRadix_spec (r m : ℕ) (hm : 0 < m) :
    Odd (executableRadix r m) ∧ r < executableRadix r m ^ m := by
  simp only [executableRadix, hm, ite_true]
  exact ⟨⟨oddRadixIndexLoop r m (r + 1) 0, by ring⟩,
    (oddRadixIndexLoop_top_spec r m hm).2.1⟩

lemma executableRadix_tests_le (r m : ℕ) (hm : 0 < m) :
    oddRadixTests r m ≤ r + 1 := by
  simp only [oddRadixTests, hm, ite_true]
  exact Nat.add_le_add_right (oddRadixIndexLoop_top_spec r m hm).1 1

/-- The executable search returns exactly the `Nat.find` specification. -/
theorem executableRadix_eq_manuscriptRadix (r m : ℕ) (hm : 0 < m) :
    executableRadix r m = manuscriptRadix r m := by
  simp only [manuscriptRadix, hm, dite_true]
  symm
  apply (Nat.find_eq_iff (p := fun L : ℕ => Odd L ∧ r < L ^ m)
    (exists_odd_radix r m hm)).2
  refine ⟨executableRadix_spec r m hm, ?_⟩
  intro L hLT hL
  obtain ⟨k, rfl⟩ := hL.1
  simp only [executableRadix, hm, ite_true] at hLT
  exact (oddRadixIndexLoop_top_spec r m hm).2.2 k (by omega) hL.2

end BourbakiBoxSums
