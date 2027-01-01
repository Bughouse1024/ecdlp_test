import BourbakiBoxSums.FormalRecovery
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-!
# Sign inversion on a finite Boolean sign group

The orthogonality proof is valid in every commutative ring.  Division by `2^s`
and by a product of ordinates is replaced in the final theorem by explicitly
supplied multiplicative inverses, so the theorem also applies to truncated rings.
-/

namespace BourbakiBoxSums

open scoped BigOperators

/-- The two signs, with `false = +1` and `true = -1`. -/
def signValue {R : Type*} [CommRing R] (b : Bool) : R := if b then -1 else 1

/-- The character attached to a subset of coordinates. -/
def signCharacter {R : Type*} [CommRing R] {s : ℕ}
    (S : Finset (Fin s)) (ε : Fin s → Bool) : R :=
  ∏ i, if i ∈ S then signValue (R := R) (ε i) else 1

/-- One monomial in a local sign branch. -/
def signedMonomial {R : Type*} [CommRing R] {s : ℕ}
    (y : Fin s → R) (ε : Fin s → Bool) (T : Finset (Fin s)) : R :=
  ∏ i ∈ T, signValue (R := R) (ε i) * y i

/-- The value of an expansion on one local sign branch. -/
def signExpansion {R : Type*} [CommRing R] {s : ℕ}
    (P : Finset (Fin s) → R) (y : Fin s → R) (ε : Fin s → Bool) : R :=
  ∑ T : Finset (Fin s), P T * signedMonomial y ε T

@[simp]
lemma signValue_not {R : Type*} [CommRing R] (b : Bool) :
    signValue (R := R) (!b) = -(signValue (R := R) b) := by
  cases b <;> simp [signValue]

@[simp]
lemma signValue_sq {R : Type*} [CommRing R] (b : Bool) :
    (signValue (R := R) b) ^ 2 = 1 := by
  cases b <;> simp [signValue]

lemma signCharacter_eq_prod {R : Type*} [CommRing R] {s : ℕ}
    (S : Finset (Fin s)) (ε : Fin s → Bool) :
    signCharacter (R := R) S ε = ∏ i ∈ S, signValue (R := R) (ε i) := by
  exact Fintype.prod_ite_mem S (fun i => signValue (R := R) (ε i))

lemma signedMonomial_eq {R : Type*} [CommRing R] {s : ℕ}
    (y : Fin s → R) (ε : Fin s → Bool) (T : Finset (Fin s)) :
    signedMonomial y ε T = signCharacter T ε * ∏ i ∈ T, y i := by
  rw [signCharacter_eq_prod, signedMonomial, Finset.prod_mul_distrib]

lemma signCharacter_update_of_mem {R : Type*} [CommRing R] {s : ℕ}
    {S : Finset (Fin s)} {ε : Fin s → Bool} {i : Fin s} (hi : i ∈ S) :
    signCharacter (R := R) S (Function.update ε i (!(ε i))) =
      -signCharacter (R := R) S ε := by
  classical
  calc
    signCharacter S (Function.update ε i (!(ε i))) =
        signValue (R := R) (!(ε i)) *
          ∏ j ∈ {i}ᶜ, if j ∈ S then signValue (R := R) ((Function.update ε i (!(ε i))) j) else 1 := by
      rw [signCharacter, Fintype.prod_eq_mul_prod_compl i]
      simp [hi]
    _ = signValue (R := R) (!(ε i)) *
          ∏ j ∈ {i}ᶜ, if j ∈ S then signValue (R := R) (ε j) else 1 := by
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := by simpa using hj
      simp [Function.update_of_ne hji]
    _ = -signCharacter S ε := by
      rw [signCharacter, Fintype.prod_eq_mul_prod_compl i]
      simp [hi]

lemma signCharacter_update_of_notMem {R : Type*} [CommRing R] {s : ℕ}
    {S : Finset (Fin s)} {ε : Fin s → Bool} {i : Fin s} (hi : i ∉ S) :
    signCharacter (R := R) S (Function.update ε i (!(ε i))) =
      signCharacter (R := R) S ε := by
  classical
  unfold signCharacter
  apply Finset.prod_congr rfl
  intro j hj
  by_cases hji : j = i
  · subst j
    simp [hi]
  · simp [Function.update_of_ne hji]

@[simp]
lemma signCharacter_mul_self {R : Type*} [CommRing R] {s : ℕ}
    (S : Finset (Fin s)) (ε : Fin s → Bool) :
    signCharacter (R := R) S ε * signCharacter (R := R) S ε = 1 := by
  classical
  calc
    signCharacter S ε * signCharacter S ε =
        ∏ i, (if i ∈ S then signValue (R := R) (ε i) else 1) *
          (if i ∈ S then signValue (R := R) (ε i) else 1) :=
      Finset.prod_mul_distrib.symm
    _ = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      by_cases hiS : i ∈ S <;> simp [hiS, ← pow_two]

/-- Orthogonality of the characters of `(Fin s → Bool)`. -/
lemma sum_signCharacter_mul_signCharacter {R : Type*} [CommRing R] {s : ℕ}
    (T S : Finset (Fin s)) :
    (∑ ε : Fin s → Bool,
      signCharacter (R := R) T ε * signCharacter (R := R) S ε) =
      if T = S then (2 : R) ^ s else 0 := by
  classical
  split_ifs with hTS
  · subst S
    simp
  · obtain ⟨i, hi⟩ : ∃ i, (i ∈ T ∧ i ∉ S) ∨ (i ∈ S ∧ i ∉ T) := by
      by_contra! h
      apply hTS
      ext i
      have hi := h i
      tauto
    have hz : (∑ ε ∈ Finset.univ,
        signCharacter (R := R) T ε * signCharacter (R := R) S ε) = 0 := by
      apply Finset.sum_involution (fun ε _ => Function.update ε i (!(ε i)))
      · intro ε hε
        rcases hi with ⟨hiT, hiS⟩ | ⟨hiS, hiT⟩
        · rw [signCharacter_update_of_mem hiT, signCharacter_update_of_notMem hiS]
          ring
        · rw [signCharacter_update_of_notMem hiT, signCharacter_update_of_mem hiS]
          ring
      · intro ε hε hne heq
        have hcoord := congrFun heq i
        simp at hcoord
      · intro ε hε
        funext j
        by_cases hji : j = i
        · subst j
          cases ε i <;> simp
        · simp [Function.update_of_ne hji]
      · intro ε hε
        exact Finset.mem_univ _
    exact hz

/-- Averaging against a sign character selects exactly its coefficient. -/
lemma signExpansion_average {R : Type*} [CommRing R] {s : ℕ}
    (P : Finset (Fin s) → R) (y : Fin s → R) (S : Finset (Fin s)) :
    (∑ ε : Fin s → Bool, signExpansion P y ε * signCharacter S ε) =
      (2 : R) ^ s * (P S * ∏ i ∈ S, y i) := by
  classical
  calc
    (∑ ε : Fin s → Bool, signExpansion P y ε * signCharacter S ε) =
        ∑ T : Finset (Fin s), (P T * ∏ i ∈ T, y i) *
          ∑ ε : Fin s → Bool, signCharacter T ε * signCharacter S ε := by
      simp_rw [signExpansion, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ε hε
      rw [signedMonomial_eq]
      ring
    _ = _ := by
      simp only [sum_signCharacter_mul_signCharacter, mul_ite, mul_zero]
      simp
      ring

/-- Equation (8), with explicit inverse elements valid in any commutative ring. -/
lemma signExpansion_inversion_of_inverses {R : Type*} [CommRing R] {s : ℕ}
    (P : Finset (Fin s) → R) (y : Fin s → R) (S : Finset (Fin s))
    (twoPowInv yInv : R)
    (htwo : (2 : R) ^ s * twoPowInv = 1)
    (hy : (∏ i ∈ S, y i) * yInv = 1) :
    P S = twoPowInv *
      (∑ ε : Fin s → Bool, signExpansion P y ε * signCharacter S ε) * yInv := by
  rw [signExpansion_average]
  calc
    P S = (2 : R) ^ s * twoPowInv * P S * ((∏ i ∈ S, y i) * yInv) := by
      rw [htwo, hy]
      ring
    _ = twoPowInv * ((2 : R) ^ s * (P S * ∏ i ∈ S, y i)) * yInv := by ring

end BourbakiBoxSums
