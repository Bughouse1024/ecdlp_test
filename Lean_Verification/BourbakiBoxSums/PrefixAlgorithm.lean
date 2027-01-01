import BourbakiBoxSums.PrefixRecovery

/-!
# An executable prefix-doubling algorithm

This module turns Lemma 1 into a concrete program.  A moment procedure is an
explicit input to the program, rather than an existential algorithm witness.
Each iteration performs one moment query.  The result records the actual number
of queries, and a candidate is returned only after its range and an independent
validity predicate have been checked.

The theorems below concern the prefix algorithm itself.  A concrete moment
procedure and its bit-cost bound are separate remaining components of the full
manuscript algorithm.
-/

namespace BourbakiBoxSums

/-- The answer of a finite search together with its exact moment-query count. -/
structure PrefixRun where
  answer : Option ℕ
  queries : ℕ

/-- Recover an integer candidate from one pair of moments and the prefix start. -/
def prefixCandidate {p : ℕ} [Fact p.Prime]
    (m : ZMod p × ZMod p) (a : ℕ) : ℕ :=
  a + (m.2 / m.1 - (a : ZMod p)).val

/--
The concrete prefix loop.  Index `j` denotes the prefix `[0, prefixEnd r j)`.
The fuel bound makes termination structural; completeness below shows that
`Nat.clog 2 r` units of fuel suffice on every solvable instance.
-/
def prefixDoublingLoop {p : ℕ} [Fact p.Prime]
    (moments : ℕ → ZMod p × ZMod p)
    (valid : ℕ → Prop) [DecidablePred valid]
    (r j fuel : ℕ) : PrefixRun :=
  match fuel with
  | 0 => ⟨none, 0⟩
  | fuel + 1 =>
      let a := prefixStart r j
      let u := prefixEnd r j
      let m := moments u
      if m.1 = 0 then
        if u < r then
          let tail := prefixDoublingLoop moments valid r (j + 1) fuel
          ⟨tail.answer, tail.queries + 1⟩
        else
          ⟨none, 1⟩
      else
        let k := prefixCandidate m a
        if a ≤ k ∧ k < u ∧ valid k then
          ⟨some k, 1⟩
        else
          ⟨none, 1⟩

/-- The full prefix-doubling search, starting with the prefix of length one. -/
def recoverFromMoments {p : ℕ} [Fact p.Prime]
    (moments : ℕ → ZMod p × ZMod p)
    (valid : ℕ → Prop) [DecidablePred valid]
    (r : ℕ) : PrefixRun :=
  prefixDoublingLoop moments valid r 0 (Nat.clog 2 r)

/-- The executable loop never uses more moment queries than its fuel. -/
theorem prefixDoublingLoop_queries_le {p : ℕ} [Fact p.Prime]
    (moments : ℕ → ZMod p × ZMod p)
    (valid : ℕ → Prop) [DecidablePred valid]
    (r j fuel : ℕ) :
    (prefixDoublingLoop moments valid r j fuel).queries ≤ fuel := by
  induction fuel generalizing j with
  | zero => simp [prefixDoublingLoop]
  | succ fuel ih =>
      simp only [prefixDoublingLoop]
      split_ifs with hm hu haccept
      · have h := ih (j := j + 1)
        dsimp only
        omega
      · simp
      · simp
      · simp

/-- The top-level search makes at most `⌈log₂ r⌉` moment queries. -/
theorem recoverFromMoments_queries_le {p : ℕ} [Fact p.Prime]
    (moments : ℕ → ZMod p × ZMod p)
    (valid : ℕ → Prop) [DecidablePred valid]
    (r : ℕ) :
    (recoverFromMoments moments valid r).queries ≤ Nat.clog 2 r := by
  exact prefixDoublingLoop_queries_le moments valid r 0 (Nat.clog 2 r)

/-- Every answer emitted by the loop passes the independent validity predicate. -/
theorem prefixDoublingLoop_sound {p : ℕ} [Fact p.Prime]
    (moments : ℕ → ZMod p × ZMod p)
    (valid : ℕ → Prop) [DecidablePred valid]
    (r j fuel : ℕ) {n : ℕ}
    (h : (prefixDoublingLoop moments valid r j fuel).answer = some n) :
    valid n := by
  induction fuel generalizing j with
  | zero => simp [prefixDoublingLoop] at h
  | succ fuel ih =>
      simp only [prefixDoublingLoop] at h
      by_cases hm : (moments (prefixEnd r j)).1 = 0
      · by_cases hu : prefixEnd r j < r
        · simp [hm, hu] at h
          exact ih (j := j + 1) h
        · simp [hm, hu] at h
      · by_cases haccept :
          prefixStart r j ≤ prefixCandidate (moments (prefixEnd r j)) (prefixStart r j) ∧
            prefixCandidate (moments (prefixEnd r j)) (prefixStart r j) < prefixEnd r j ∧
              valid (prefixCandidate (moments (prefixEnd r j)) (prefixStart r j))
        · simp [hm, haccept] at h
          subst n
          exact haccept.2.2
        · simp [hm, haccept] at h

/-- Soundness of the top-level search, including on inputs with no solution. -/
theorem recoverFromMoments_sound {p : ℕ} [Fact p.Prime]
    (moments : ℕ → ZMod p × ZMod p)
    (valid : ℕ → Prop) [DecidablePred valid]
    (r : ℕ) {n : ℕ}
    (h : (recoverFromMoments moments valid r).answer = some n) : valid n := by
  exact prefixDoublingLoop_sound moments valid r 0 (Nat.clog 2 r) h

/--
Completeness from a correct moment procedure.  The current prefix is indexed by
`j`; the induction on fuel follows all earlier zero-moment prefixes and then
applies Lemma 1 at `j = Nat.log 2 k`.
-/
theorem prefixDoublingLoop_complete {p : ℕ} [Fact p.Prime]
    {K : ℕ → ZMod p} {G : Type*} [AddGroup G]
    (P Q : G) (moments : ℕ → ZMod p × ZMod p)
    (valid : ℕ → Prop) [DecidablePred valid]
    {r k j fuel : ℕ}
    (hmom : ∀ u, moments u = (zerothMoment K u, firstMoment K u))
    (hvalid : ∀ n, valid n ↔ n • P = Q)
    (hsupport : ∀ n, n < r → (K n ≠ 0 ↔ n • P = Q))
    (hk : 0 < k) (hkr : k < r)
    (hkQ : k • P = Q) (hleast : ∀ n, n < k → ¬ n • P = Q)
    (hko : k < addOrderOf P) (hr : r < 2 * p)
    (hj : j ≤ Nat.log 2 k) (hfuel : Nat.log 2 k - j + 1 ≤ fuel) :
    (prefixDoublingLoop moments valid r j fuel).answer = some k := by
  induction fuel generalizing j with
  | zero => omega
  | succ fuel ih =>
      have hpow : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 hk.ne'
      by_cases hlast : j = Nat.log 2 k
      · subst j
        obtain ⟨hak, hku, hu₂, hur⟩ := doubling_prefix_at_log hk hkr
        have hunique : ∀ n, n < prefixEnd r (Nat.log 2 k) → n • P = Q → n = k :=
          unique_group_solution_on_first_prefix P Q hkQ hleast hko hak hku hu₂ hur
        have hmzero : (moments (prefixEnd r (Nat.log 2 k))).1 ≠ 0 := by
          rw [hmom]
          exact zerothMoment_ne_zero_of_unique_solution
            hsupport hur hku hkQ hunique
        have hoff :
            (firstMoment K (prefixEnd r (Nat.log 2 k)) /
                zerothMoment K (prefixEnd r (Nat.log 2 k)) -
              (prefixStart r (Nat.log 2 k) : ZMod p)).val =
              k - prefixStart r (Nat.log 2 k) := by
          exact recovered_group_offset_of_paper_bounds P Q hsupport hkQ hleast hko
            hak hku hu₂ hur hr
        have hcand : prefixCandidate (moments (prefixEnd r (Nat.log 2 k)))
            (prefixStart r (Nat.log 2 k)) = k := by
          unfold prefixCandidate
          rw [hmom]
          dsimp only
          rw [hoff]
          omega
        have hvalidk : valid k := (hvalid k).mpr hkQ
        simp [prefixDoublingLoop, hmzero, hcand, hak, hku, hvalidk]
      · have hjlt : j < Nat.log 2 k := by omega
        have hmzero : (moments (prefixEnd r j)).1 = 0 := by
          rw [hmom]
          exact (moments_eq_zero_at_earlier_prefix
            hsupport hjlt hpow hkr hleast).1
        have hur : prefixEnd r j < r :=
          lt_of_le_of_lt (earlier_prefixEnd_le hjlt hpow) hkr
        have hrec := ih (j := j + 1) (by omega) (by omega)
        simpa [prefixDoublingLoop, hmzero, hur] using hrec

/-- The concrete search returns the least positive discrete logarithm. -/
theorem recoverFromMoments_complete {p : ℕ} [Fact p.Prime]
    {K : ℕ → ZMod p} {G : Type*} [AddGroup G]
    (P Q : G) (moments : ℕ → ZMod p × ZMod p)
    (valid : ℕ → Prop) [DecidablePred valid]
    {r k : ℕ}
    (hmom : ∀ u, moments u = (zerothMoment K u, firstMoment K u))
    (hvalid : ∀ n, valid n ↔ n • P = Q)
    (hsupport : ∀ n, n < r → (K n ≠ 0 ↔ n • P = Q))
    (hk : 0 < k) (hkr : k < r)
    (hkQ : k • P = Q) (hleast : ∀ n, n < k → ¬ n • P = Q)
    (hko : k < addOrderOf P) (hr : r < 2 * p) :
    (recoverFromMoments moments valid r).answer = some k := by
  apply prefixDoublingLoop_complete P Q moments valid hmom hvalid hsupport
    hk hkr hkQ hleast hko hr (j := 0) (by omega)
  simpa using log_prefix_count_le_clog hk hkr

/--
Discrete-logarithm wrapper with the `Q = 0` special case included.  The only
remaining external computation is the procedure supplying exact prefix moments.
-/
def recoverDiscreteLog {p : ℕ} [Fact p.Prime] {G : Type*} [AddGroup G] [DecidableEq G]
    (P Q : G) (moments : ℕ → ZMod p × ZMod p) (r : ℕ) : PrefixRun :=
  if Q = 0 then
    ⟨some 0, 0⟩
  else
    recoverFromMoments moments (fun n => n • P = Q) r

/-- Every integer returned by the discrete-logarithm program is a valid solution. -/
theorem recoverDiscreteLog_sound {p : ℕ} [Fact p.Prime]
    {G : Type*} [AddGroup G] [DecidableEq G]
    (P Q : G) (moments : ℕ → ZMod p × ZMod p) (r : ℕ) {n : ℕ}
    (h : (recoverDiscreteLog P Q moments r).answer = some n) : n • P = Q := by
  by_cases hQ : Q = 0
  · subst Q
    simp [recoverDiscreteLog] at h
    subst n
    simp
  · apply recoverFromMoments_sound moments (fun n => n • P = Q) r
    simpa [recoverDiscreteLog, hQ] using h

/-- The special case adds no moment queries to the stated logarithmic bound. -/
theorem recoverDiscreteLog_queries_le {p : ℕ} [Fact p.Prime]
    {G : Type*} [AddGroup G] [DecidableEq G]
    (P Q : G) (moments : ℕ → ZMod p × ZMod p) (r : ℕ) :
    (recoverDiscreteLog P Q moments r).queries ≤ Nat.clog 2 r := by
  by_cases hQ : Q = 0
  · simp [recoverDiscreteLog, hQ]
  · simpa [recoverDiscreteLog, hQ] using
      (recoverFromMoments_queries_le moments (fun n => n • P = Q) r)

/--
Completeness for the least nonnegative discrete logarithm, including zero.
No support hypothesis is needed for soundness on unsolvable inputs.
-/
theorem recoverDiscreteLog_complete {p : ℕ} [Fact p.Prime]
    {K : ℕ → ZMod p} {G : Type*} [AddGroup G] [DecidableEq G]
    (P Q : G) (moments : ℕ → ZMod p × ZMod p) {r k : ℕ}
    (hmom : ∀ u, moments u = (zerothMoment K u, firstMoment K u))
    (hsupport : ∀ n, n < r → (K n ≠ 0 ↔ n • P = Q))
    (hkr : k < r) (hkQ : k • P = Q)
    (hleast : ∀ n, n < k → ¬ n • P = Q)
    (hko : k < addOrderOf P) (hr : r < 2 * p) :
    (recoverDiscreteLog P Q moments r).answer = some k := by
  by_cases hQ : Q = 0
  · have hk0 : k = 0 := by
      by_contra hne
      exact hleast 0 (Nat.pos_of_ne_zero hne) (by simp [hQ])
    subst k
    simp [recoverDiscreteLog, hQ]
  · have hk0 : k ≠ 0 := by
      intro hk0
      subst k
      simp at hkQ
      exact hQ hkQ.symm
    have h := recoverFromMoments_complete P Q moments (fun n => n • P = Q)
      hmom (fun _ => Iff.rfl) hsupport (Nat.pos_of_ne_zero hk0) hkr hkQ hleast hko hr
    simpa [recoverDiscreteLog, hQ] using h

end BourbakiBoxSums
