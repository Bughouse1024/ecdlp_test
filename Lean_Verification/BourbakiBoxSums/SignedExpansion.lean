import BourbakiBoxSums.RadixAlgorithm
import BourbakiBoxSums.DigitBoxes

/-!
# The signed radix expansion from Section 5

The expansion is executable on natural states and returns integer digits, least
significant first.  A positive even remainder `c` contributes `c - L` and
increments the quotient; every other remainder contributes `c`.  Fuel makes the
definition total.  The proved power bound shows that the fuel never truncates a
valid expansion.
-/

namespace BourbakiBoxSums

/-- The signed digit attached to one nonzero state. -/
def signedDigit (L x : ℕ) : ℤ :=
  let c := x % L
  if 0 < c ∧ Even c then (c : ℤ) - (L : ℤ) else (c : ℤ)

/-- The next state in the signed radix recurrence. -/
def signedNext (L x : ℕ) : ℕ :=
  x / L + if 0 < x % L ∧ Even (x % L) then 1 else 0

/-- Fuel-bounded signed expansion, least significant digit first. -/
def signedExpansionAux (L : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | fuel + 1, x =>
      if x = 0 then []
      else signedDigit L x :: signedExpansionAux L fuel (signedNext L x)

/-- The executable expansion used by the prefix algorithm. -/
def signedExpansion (L r : ℕ) : List ℤ :=
  signedExpansionAux L (r + 1) r

/-- Reconstruction of an integer from digits, least significant first. -/
def signedValue (L : ℕ) : List ℤ → ℤ
  | [] => 0
  | a :: ds => a + (L : ℤ) * signedValue L ds

private lemma even_natCast_int {n : ℕ} (h : Even n) : Even (n : ℤ) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  exact_mod_cast hk

private lemma odd_natCast_int {n : ℕ} (h : Odd n) : Odd (n : ℤ) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  exact_mod_cast hk

lemma signedDigit_add_mul_signedNext (L x : ℕ) :
    signedDigit L x + (L : ℤ) * (signedNext L x : ℤ) = (x : ℤ) := by
  have hdiv : ((x % L : ℕ) : ℤ) + (L : ℤ) * ((x / L : ℕ) : ℤ) = (x : ℤ) := by
    exact_mod_cast Nat.mod_add_div x L
  by_cases h : 0 < x % L ∧ Even (x % L)
  · simp only [signedDigit, signedNext, h, and_true, ite_true, Nat.cast_add, Nat.cast_one]
    calc
      ((x % L : ℕ) : ℤ) - (L : ℤ) + (L : ℤ) * (((x / L : ℕ) : ℤ) + 1) =
          ((x % L : ℕ) : ℤ) + (L : ℤ) * ((x / L : ℕ) : ℤ) := by ring
      _ = (x : ℤ) := hdiv
  · simpa only [signedDigit, signedNext, h, ite_false, Nat.add_zero] using hdiv

lemma signedNext_lt {L x : ℕ} (hL : 1 < L) (hx : 0 < x) :
    signedNext L x < x := by
  by_cases h : 0 < x % L ∧ Even (x % L)
  · have hrem_two : 2 ≤ x % L := by
      obtain ⟨k, hk⟩ := h.2
      omega
    have hdiv := Nat.mod_add_div x L
    have hdouble : 2 * (x / L) ≤ L * (x / L) :=
      Nat.mul_le_mul_right _ (by omega : 2 ≤ L)
    simp only [signedNext, h, and_true, ite_true]
    omega
  · simpa only [signedNext, h, ite_false, Nat.add_zero] using
      Nat.div_lt_self hx hL

lemma abs_signedDigit_lt {L x : ℕ} (hL : 0 < L) :
    |signedDigit L x| < (L : ℤ) := by
  have hrem := Nat.mod_lt x hL
  have hrem_int : ((x % L : ℕ) : ℤ) < (L : ℤ) := by exact_mod_cast hrem
  by_cases h : 0 < x % L ∧ Even (x % L)
  · have hpos : (0 : ℤ) < ((x % L : ℕ) : ℤ) := by exact_mod_cast h.1
    simp only [signedDigit, h, and_true, ite_true]
    rw [abs_of_neg (by omega : ((x % L : ℕ) : ℤ) - (L : ℤ) < 0)]
    omega
  · simp only [signedDigit, h, ite_false]
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact hrem_int

lemma odd_signedDigit {L x : ℕ} (hL : Odd L) (hne : signedDigit L x ≠ 0) :
    Odd (signedDigit L x) := by
  by_cases h : 0 < x % L ∧ Even (x % L)
  · simp only [signedDigit, h, and_true, ite_true] at hne ⊢
    exact (even_natCast_int h.2).sub_odd (odd_natCast_int hL)
  · simp only [signedDigit, h, ite_false] at hne ⊢
    have hrem_pos : 0 < x % L := by
      by_contra hn
      have hzero : x % L = 0 := by omega
      exact hne (by simp [hzero])
    have hrem_not_even : ¬ Even (x % L) := fun he => h ⟨hrem_pos, he⟩
    exact odd_natCast_int (Nat.not_even_iff_odd.mp hrem_not_even)

lemma signedNext_le_pow {L n x : ℕ} (hL : 1 < L) (hx : x ≤ L ^ (n + 1)) :
    signedNext L x ≤ L ^ n := by
  have hL0 : 0 < L := by omega
  have hx' : x ≤ L ^ n * L := by simpa only [pow_succ] using hx
  have hdiv : x / L ≤ L ^ n :=
    Nat.div_le_of_le_mul (m := x) (n := L ^ n) (k := L) (by
      simpa only [Nat.mul_comm] using hx')
  by_cases h : 0 < x % L ∧ Even (x % L)
  · have hstate := Nat.mod_add_div x L
    have hcomm : L * L ^ n = L ^ n * L := Nat.mul_comm _ _
    have hmul : L * (x / L) < L * L ^ n := by omega
    have hstrict : x / L < L ^ n := (Nat.mul_lt_mul_left hL0).mp hmul
    simp only [signedNext, h, and_true, ite_true]
    omega
  · simpa only [signedNext, h, ite_false, Nat.add_zero] using hdiv

lemma signedExpansionAux_zero (L fuel : ℕ) : signedExpansionAux L fuel 0 = [] := by
  cases fuel <;> simp [signedExpansionAux]

lemma signedExpansionAux_length_le_fuel (L fuel x : ℕ) :
    (signedExpansionAux L fuel x).length ≤ fuel := by
  induction fuel generalizing x with
  | zero => simp [signedExpansionAux]
  | succ fuel ih =>
      rw [signedExpansionAux]
      split_ifs with hx
      · simp
      · simp only [List.length_cons]
        have h := ih (signedNext L x)
        omega

/-- With enough fuel, the expansion reconstructs the state and has the power
bound on its length.  This formulation also covers the extra carry digit. -/
lemma signedExpansionAux_spec_of_le_pow {L : ℕ} (hL : 1 < L) :
    ∀ (n fuel x : ℕ), x ≤ L ^ n → n + 1 ≤ fuel →
      signedValue L (signedExpansionAux L fuel x) = (x : ℤ) ∧
        (signedExpansionAux L fuel x).length ≤ n + 1 := by
  intro n
  induction n with
  | zero =>
      intro fuel x hx hfuel
      by_cases hx0 : x = 0
      · subst x
        simp [signedExpansionAux_zero, signedValue]
      · have hx1 : x = 1 := by
          simp only [pow_zero] at hx
          omega
        cases fuel with
        | zero => omega
        | succ fuel =>
            have hnext : signedNext L x = 0 := by
              subst x
              simp [signedNext, Nat.div_eq_of_lt hL, Nat.mod_eq_of_lt hL]
            rw [signedExpansionAux]
            simp only [hx0, ite_false]
            rw [hnext, signedExpansionAux_zero]
            have hstep := signedDigit_add_mul_signedNext L x
            rw [hnext] at hstep
            simp only [Nat.cast_zero, mul_zero, add_zero] at hstep
            simp [signedValue, hstep]
  | succ n ih =>
      intro fuel x hx hfuel
      by_cases hx0 : x = 0
      · subst x
        simp [signedExpansionAux_zero, signedValue]
      · cases fuel with
        | zero => omega
        | succ fuel =>
            have hnext : signedNext L x ≤ L ^ n := signedNext_le_pow hL hx
            have hfuel' : n + 1 ≤ fuel := by omega
            have hrec := ih fuel (signedNext L x) hnext hfuel'
            rw [signedExpansionAux]
            simp only [hx0, ite_false]
            rw [signedValue, hrec.1]
            constructor
            · exact signedDigit_add_mul_signedNext L x
            · simp only [List.length_cons]
              omega

lemma odd_mem_signedExpansionAux {L : ℕ} (hL : Odd L) :
    ∀ (fuel x : ℕ) {a : ℤ}, a ∈ signedExpansionAux L fuel x → a ≠ 0 → Odd a := by
  intro fuel
  induction fuel with
  | zero => simp [signedExpansionAux]
  | succ fuel ih =>
      intro x a ha ha0
      rw [signedExpansionAux] at ha
      split_ifs at ha with hx
      · simp at ha
      · simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact odd_signedDigit hL ha0
        · exact ih (signedNext L x) ha ha0

lemma abs_mem_signedExpansionAux_lt {L : ℕ} (hL : 0 < L) :
    ∀ (fuel x : ℕ) {a : ℤ}, a ∈ signedExpansionAux L fuel x → |a| < (L : ℤ) := by
  intro fuel
  induction fuel with
  | zero => simp [signedExpansionAux]
  | succ fuel ih =>
      intro x a ha
      rw [signedExpansionAux] at ha
      split_ifs at ha with hx
      · simp at ha
      · simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact abs_signedDigit_lt hL
        · exact ih (signedNext L x) ha

/-- The executable expansion reconstructs every input for every radix `L > 1`. -/
theorem signedExpansion_reconstruct {L : ℕ} (hL : 1 < L) (r : ℕ) :
    signedValue L (signedExpansion L r) = (r : ℤ) := by
  apply (signedExpansionAux_spec_of_le_pow hL r (r + 1) r _ (le_refl _)).1
  exact (Nat.le_of_lt Nat.lt_two_pow_self).trans
    (Nat.pow_le_pow_left (by omega : 2 ≤ L) r)

/-- If `r < L^m`, the signed expansion has at most `m + 1` digits. -/
theorem signedExpansion_length_le {L r m : ℕ} (hL : 1 < L) (hr : r < L ^ m) :
    (signedExpansion L r).length ≤ m + 1 := by
  by_cases hmr : m ≤ r
  · exact (signedExpansionAux_spec_of_le_pow hL m (r + 1) r
      (Nat.le_of_lt hr) (by omega)).2
  · exact (signedExpansionAux_length_le_fuel L (r + 1) r).trans (by omega)

theorem odd_mem_signedExpansion {L r : ℕ} (hL : Odd L) {a : ℤ}
    (ha : a ∈ signedExpansion L r) (ha0 : a ≠ 0) : Odd a :=
  odd_mem_signedExpansionAux hL (r + 1) r ha ha0

theorem abs_mem_signedExpansion_lt {L r : ℕ} (hL : 0 < L) {a : ℤ}
    (ha : a ∈ signedExpansion L r) : |a| < (L : ℤ) :=
  abs_mem_signedExpansionAux_lt hL (r + 1) r ha

/-- The ordinary nonnegative digits used for every current prefix endpoint. -/
def ordinaryDigits (L n : ℕ) : ℕ → ℕ := fun i => n / L ^ i % L

lemma ordinaryDigits_lt {L : ℕ} (hL : 0 < L) (n i : ℕ) :
    ordinaryDigits L n i < L := by
  exact Nat.mod_lt _ hL

/-- The first `m` ordinary digits reconstruct `n` modulo `L^m`. -/
lemma value_ordinaryDigits (L n m : ℕ) :
    DigitBox.value (j := m) L (ordinaryDigits L n) = n % L ^ m := by
  induction m with
  | zero => simp [DigitBox.value, Nat.mod_one]
  | succ m ih =>
      rw [value_succ, ih, Nat.mod_pow_succ]
      simp only [ordinaryDigits]
      ring

lemma value_ordinaryDigits_of_lt {L n m : ℕ} (hn : n < L ^ m) :
    DigitBox.value (j := m) L (ordinaryDigits L n) = n := by
  rw [value_ordinaryDigits, Nat.mod_eq_of_lt hn]

/-- Direct instantiation of the existing box-cover theorem for the ordinary
radix digits of an integer below the current endpoint. -/
theorem exists_mem_initialBoxes_ordinaryDigits {L m u n : ℕ}
    (hL : 2 ≤ L) (hm : 0 < m) (hu : u ≤ L ^ m) (hnu : n < u) :
    ∃ b ∈ initialBoxes L u m, DigitBox.Mem (ordinaryDigits L n) b := by
  have hn : n < L ^ m := hnu.trans_le hu
  apply (exists_mem_initialBoxes hL hm (ordinaryDigits L n)
    (fun i _ => ordinaryDigits_lt (by omega) n i)).2
  rw [value_ordinaryDigits_of_lt hn]
  exact hnu

end BourbakiBoxSums
