import BourbakiBoxSums.SignedExpansion

/-!
# Input directions and short relations from Section 5

A coordinate representation selects an integer vector for every group point.
Only `proj (iota R) = R` is assumed.  In particular, the representative map is
not assumed to preserve negation or addition.  The short relations and the
kernel-direction recurrence are explicit coordinate computations.
-/

namespace BourbakiBoxSums

open scoped BigOperators

/-- Signed integer coordinates representing points of an additive group. -/
structure PointCoordinates (G μ : Type*) [AddCommGroup G] where
  iota : G → (μ → ℤ)
  proj : (μ → ℤ) →+ G
  proj_iota : ∀ R, proj (iota R) = R

namespace PointCoordinates

variable {G μ : Type*} [AddCommGroup G]
variable (C : PointCoordinates G μ)

/-- The relation obtained from an adjacent pair `(R, [L]R)`. -/
def shortRelation (L : ℕ) (R : G) : μ → ℤ :=
  C.iota (L • R) - L • C.iota R

@[simp] lemma proj_shortRelation (L : ℕ) (R : G) :
    C.proj (C.shortRelation L R) = 0 := by
  rw [shortRelation, map_sub, C.proj.map_nsmul, C.proj_iota, C.proj_iota, sub_self]

/-- The integer-vector input direction `v_j` for one digit vector. -/
def inputDirection (L m : ℕ) (P Q : G) (j : ℕ) (digits : ℕ → ℕ) : μ → ℤ :=
  (∑ i ∈ Finset.range m, digits i • C.iota ((L ^ (i + j)) • P)) -
    C.iota ((L ^ j) • Q)

/-- The point represented by an input direction at scalar `n`. -/
def translatedPoint (L : ℕ) (P Q : G) (j n : ℕ) : G :=
  L ^ j • (n • P - Q)

/-- Projection of the explicit input direction gives the translated input point. -/
lemma proj_inputDirection (L m : ℕ) (P Q : G) (j : ℕ) (digits : ℕ → ℕ) :
    C.proj (C.inputDirection L m P Q j digits) =
      translatedPoint L P Q j (DigitBox.value (j := m) L digits) := by
  simp only [inputDirection, map_sub, map_sum, C.proj.map_nsmul, C.proj_iota,
    translatedPoint, nsmul_sub, DigitBox.value, Finset.sum_smul, Finset.smul_sum,
    pow_add, mul_nsmul]
  apply congrArg₂ (· - ·)
  · apply Finset.sum_congr rfl
    intro i hi
    calc
      digits i • L ^ j • L ^ i • P = L ^ j • digits i • L ^ i • P :=
        smul_comm (digits i) (L ^ j) (L ^ i • P)
      _ = L ^ j • L ^ i • digits i • P :=
        congrArg (fun R : G => L ^ j • R) (smul_comm (digits i) (L ^ i) P)
  · rfl

lemma shortRelation_pow (L k : ℕ) (R : G) :
    C.shortRelation L (L ^ k • R) =
      C.iota (L ^ (k + 1) • R) - L • C.iota (L ^ k • R) := by
  simp only [shortRelation, pow_succ, mul_nsmul]

/-- The difference `v_(j+1) - L v_j`, before expanding into short relations. -/
def directionDelta (L m : ℕ) (P Q : G) (j : ℕ) (digits : ℕ → ℕ) : μ → ℤ :=
  C.inputDirection L m P Q (j + 1) digits - L • C.inputDirection L m P Q j digits

/-- Entrywise expansion of `δ_j` into the short relations of the original table. -/
theorem directionDelta_eq_shortRelations (L m : ℕ) (P Q : G)
    (j : ℕ) (digits : ℕ → ℕ) :
    C.directionDelta L m P Q j digits =
      (∑ i ∈ Finset.range m,
        digits i • C.shortRelation L ((L ^ (i + j)) • P)) -
        C.shortRelation L ((L ^ j) • Q) := by
  simp only [directionDelta, inputDirection, nsmul_sub, Finset.smul_sum,
    shortRelation_pow, Nat.add_assoc, nsmul_sub]
  rw [Finset.sum_sub_distrib]
  have hcomm : ∀ i : ℕ,
      L • digits i • C.iota (L ^ (i + j) • P) =
        digits i • L • C.iota (L ^ (i + j) • P) := by
    intro i
    exact smul_comm L (digits i) _
  simp_rw [hcomm]
  abel

/-- The recurrence `w_0=e`, `w_(j+1)=w_j+a_j v_j` with signed integer digits. -/
def kernelDirection (e : μ → ℤ) (a : ℕ → ℤ) (v : ℕ → μ → ℤ) : ℕ → μ → ℤ
  | 0 => e
  | j + 1 => kernelDirection e a v j + a j • v j

@[simp] lemma kernelDirection_zero (e : μ → ℤ) (a : ℕ → ℤ) (v : ℕ → μ → ℤ) :
    kernelDirection e a v 0 = e := rfl

@[simp] lemma kernelDirection_succ (e : μ → ℤ) (a : ℕ → ℤ)
    (v : ℕ → μ → ℤ) (j : ℕ) :
    kernelDirection e a v (j + 1) =
      kernelDirection e a v j + a j • v j := rfl

lemma proj_kernelDirection_succ (e : μ → ℤ) (a : ℕ → ℤ)
    (v : ℕ → μ → ℤ) (j : ℕ) :
    C.proj (kernelDirection e a v (j + 1)) =
      C.proj (kernelDirection e a v j) + a j • C.proj (v j) := by
  rw [kernelDirection_succ, map_add, C.proj.map_zsmul]

lemma proj_kernelDirection_eq_sum (e : μ → ℤ) (a : ℕ → ℤ)
    (v : ℕ → μ → ℤ) (d : ℕ) :
    C.proj (kernelDirection e a v d) =
      C.proj e + ∑ j ∈ Finset.range d, a j • C.proj (v j) := by
  induction d with
  | zero => simp [kernelDirection]
  | succ d ih =>
      rw [proj_kernelDirection_succ, ih, Finset.sum_range_succ]
      abel

/-- Positional list value as the sum over the actual digit indices. -/
lemma signedValue_eq_sum_getD (L : ℕ) (ds : List ℤ) :
    signedValue L ds =
      ∑ j ∈ Finset.range ds.length, ds.getD j 0 * (L : ℤ) ^ j := by
  induction ds with
  | nil => simp [signedValue]
  | cons a ds ih =>
      rw [signedValue, ih, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one,
        pow_succ, Finset.mul_sum]
      ring_nf

lemma sum_getD_zsmul_pow {G : Type*} [AddCommGroup G] (L : ℕ) (ds : List ℤ)
    (T : G) :
    (∑ j ∈ Finset.range ds.length, ds.getD j 0 • (L ^ j • T)) =
      signedValue L ds • T := by
  rw [signedValue_eq_sum_getD, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_zsmul, ← Int.natCast_pow, natCast_zsmul]

/-- At every digit vector, the terminal kernel direction projects to `P`.
This is a point equality, not an equality of the integer coordinate vectors. -/
theorem proj_kernelDirection_signedExpansion (L m r : ℕ) (P Q : G)
    (e : μ → ℤ) (digits : ℕ → ℕ) (hL : 1 < L) (he : C.proj e = P)
    (hr : r • (DigitBox.value (j := m) L digits • P - Q) = 0) :
    C.proj (kernelDirection e (fun j => (signedExpansion L r).getD j 0)
      (fun j => C.inputDirection L m P Q j digits) (signedExpansion L r).length) = P := by
  rw [proj_kernelDirection_eq_sum, he]
  simp_rw [proj_inputDirection]
  change P + (∑ j ∈ Finset.range (signedExpansion L r).length,
    (signedExpansion L r).getD j 0 •
      (L ^ j • (DigitBox.value (j := m) L digits • P - Q))) = P
  rw [sum_getD_zsmul_pow, signedExpansion_reconstruct hL, natCast_zsmul, hr,
    add_zero]

/-- Every selected representative has coordinates in `{-1,0,1}`. -/
def RepresentativesBounded : Prop :=
  ∀ R k, |C.iota R k| ≤ 1

/-- Short relations have the coordinate bound `L+1`. -/
lemma abs_shortRelation_le (hC : C.RepresentativesBounded) (L : ℕ) (R : G) (k : μ) :
    |C.shortRelation L R k| ≤ ((L + 1 : ℕ) : ℤ) := by
  change |C.iota (L • R) k - L • C.iota R k| ≤ ((L + 1 : ℕ) : ℤ)
  calc
    |C.iota (L • R) k - L • C.iota R k| ≤
        |C.iota (L • R) k| + |L • C.iota R k| := abs_sub _ _
    _ = |C.iota (L • R) k| + (L : ℤ) * |C.iota R k| := by
      rw [abs_nsmul, nsmul_eq_mul]
    _ ≤ 1 + (L : ℤ) * 1 := by
      apply add_le_add (hC _ _)
      exact mul_le_mul_of_nonneg_left (hC _ _) (Nat.cast_nonneg _)
    _ = ((L + 1 : ℕ) : ℤ) := by simp [add_comm]

/-- The input-direction bound `V = mL+1`, coordinate by coordinate. -/
lemma abs_inputDirection_le (hC : C.RepresentativesBounded)
    (L m : ℕ) (P Q : G) (j : ℕ) (digits : ℕ → ℕ)
    (hdigits : ∀ i < m, digits i < L) (k : μ) :
    |C.inputDirection L m P Q j digits k| ≤ ((m * L + 1 : ℕ) : ℤ) := by
  simp only [inputDirection, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
  have hterm : ∀ i ∈ Finset.range m,
      |digits i • C.iota (L ^ (i + j) • P) k| ≤ (L : ℤ) := by
    intro i hi
    rw [abs_nsmul, nsmul_eq_mul]
    have hd : digits i ≤ L := Nat.le_of_lt (hdigits i (Finset.mem_range.mp hi))
    have hdZ : (digits i : ℤ) ≤ (L : ℤ) := by exact_mod_cast hd
    calc
      (digits i : ℤ) * |C.iota (L ^ (i + j) • P) k| ≤
          (digits i : ℤ) * 1 :=
        mul_le_mul_of_nonneg_left (hC _ _) (Nat.cast_nonneg _)
      _ ≤ (L : ℤ) * 1 := mul_le_mul_of_nonneg_right hdZ zero_le_one
      _ = (L : ℤ) := mul_one _
  calc
    |(∑ i ∈ Finset.range m, digits i • C.iota (L ^ (i + j) • P) k) -
        C.iota (L ^ j • Q) k| ≤
        |∑ i ∈ Finset.range m, digits i • C.iota (L ^ (i + j) • P) k| +
          |C.iota (L ^ j • Q) k| := abs_sub _ _
    _ ≤ (∑ i ∈ Finset.range m, |digits i • C.iota (L ^ (i + j) • P) k|) + 1 :=
      add_le_add (Finset.abs_sum_le_sum_abs _ _) (hC _ _)
    _ ≤ (∑ _i ∈ Finset.range m, (L : ℤ)) + 1 :=
      add_le_add (Finset.sum_le_sum hterm) le_rfl
    _ = ((m * L + 1 : ℕ) : ℤ) := by
      simp [Nat.cast_add, Nat.cast_mul]

/-- A sharp induction bound for the signed kernel-direction recurrence. -/
lemma abs_kernelDirection_le_aux (e : μ → ℤ) (a : ℕ → ℤ) (v : ℕ → μ → ℤ)
    (L V : ℕ) (he : ∀ k, |e k| ≤ 1)
    (ha : ∀ j, |a j| ≤ (L : ℤ)) (hv : ∀ j k, |v j k| ≤ (V : ℤ)) :
    ∀ j k, |kernelDirection e a v j k| ≤ ((1 + j * L * V : ℕ) : ℤ) := by
  intro j
  induction j with
  | zero => simpa [kernelDirection] using he
  | succ j ih =>
      intro k
      have hmul : |a j| * |v j k| ≤ (L : ℤ) * (V : ℤ) :=
        mul_le_mul (ha j) (hv j k) (abs_nonneg _)
          ((abs_nonneg _).trans (ha j))
      change |kernelDirection e a v j k + a j • v j k| ≤ _
      calc
        |kernelDirection e a v j k + a j • v j k| ≤
            |kernelDirection e a v j k| + |a j • v j k| := abs_add_le _ _
        _ = |kernelDirection e a v j k| + |a j| * |v j k| := by
          simp only [zsmul_eq_mul, Int.cast_id, abs_mul]
        _ ≤ ((1 + j * L * V : ℕ) : ℤ) + (L : ℤ) * (V : ℤ) :=
          add_le_add (ih k) hmul
        _ = ((1 + (j + 1) * L * V : ℕ) : ℤ) := by
          push_cast
          ring

/-- The uniform `1+dLV` bound from Section 5. -/
lemma abs_kernelDirection_le (e : μ → ℤ) (a : ℕ → ℤ) (v : ℕ → μ → ℤ)
    (L V d j : ℕ) (he : ∀ k, |e k| ≤ 1)
    (ha : ∀ j, |a j| ≤ (L : ℤ)) (hv : ∀ j k, |v j k| ≤ (V : ℤ))
    (hj : j ≤ d) (k : μ) :
    |kernelDirection e a v j k| ≤ ((1 + d * L * V : ℕ) : ℤ) := by
  apply (abs_kernelDirection_le_aux e a v L V he ha hv j k).trans
  norm_cast
  gcongr

end PointCoordinates
end BourbakiBoxSums
