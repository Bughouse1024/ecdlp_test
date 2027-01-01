import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Digit boxes and integer-valued quadratic exponents

This file contains executable definitions for the boxes in Section 7.  Coverage,
disjointness, size bounds and degree bounds are separate statements.
-/

namespace BourbakiBoxSums

open scoped BigOperators
open Polynomial

/-- A box on `j` base-`B` digit positions.  Coordinates outside `range j` are
 irrelevant.  Using functions on `ℕ` makes the recursive interval split simple. -/
structure DigitBox (j : ℕ) where
  lower : ℕ → ℕ
  upper : ℕ → ℕ

namespace DigitBox

variable {j : ℕ}

/-- Membership in the half-open digit box. -/
def Mem (w : ℕ → ℕ) (b : DigitBox j) : Prop :=
  ∀ i < j, b.lower i ≤ w i ∧ w i < b.upper i

/-- The integer represented by a digit vector, least significant digit first. -/
def value (B : ℕ) (w : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range j, w i * B ^ i

end DigitBox

/-- The full box of `j` digits. -/
def fullDigitBox (B j : ℕ) : DigitBox j where
  lower := fun _ => 0
  upper := fun _ => B

/-- Extend a box by one more digit, fixed to `q`. -/
def extendFixed {j : ℕ} (b : DigitBox j) (q : ℕ) : DigitBox (j + 1) where
  lower := fun i => if i = j then q else b.lower i
  upper := fun i => if i = j then q + 1 else b.upper i

/-- The first box in the recursive split: the leading digit ranges over
 `[0,q)`, and all remaining digits are free. -/
def leadingPrefix (B j q : ℕ) : DigitBox (j + 1) where
  lower := fun _ => 0
  upper := fun i => if i = j then q else B

lemma mem_fullDigitBox {B j : ℕ} {w : ℕ → ℕ} :
    DigitBox.Mem w (fullDigitBox B j) ↔ ∀ i < j, w i < B := by
  simp [DigitBox.Mem, fullDigitBox]

lemma value_succ (B j : ℕ) (w : ℕ → ℕ) :
    DigitBox.value (j := j + 1) (B := B) w =
      DigitBox.value (j := j) (B := B) w + w j * B ^ j := by
  simp [DigitBox.value, Finset.sum_range_succ]

lemma value_lt_pow {B j : ℕ} (w : ℕ → ℕ) (hw : ∀ i < j, w i < B) :
    DigitBox.value (j := j) (B := B) w < B ^ j := by
  induction j with
  | zero => simp [DigitBox.value]
  | succ j ih =>
      have hlow : ∀ i < j, w i < B := fun i hi => hw i (by omega)
      have hlast : w j < B := hw j (by omega)
      rw [value_succ]
      calc
        _ < B ^ j + w j * B ^ j := Nat.add_lt_add_right (ih hlow) _
        _ = (w j + 1) * B ^ j := by ring
        _ ≤ B * B ^ j := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlast)
        _ = B ^ (j + 1) := by rw [pow_succ]; ring

lemma mem_extendFixed {j q : ℕ} {b : DigitBox j} {w : ℕ → ℕ} :
    DigitBox.Mem w (extendFixed b q) ↔ w j = q ∧ DigitBox.Mem w b := by
  constructor
  · intro h
    have hj := h j (by omega)
    have hlo : q ≤ w j := by simpa [extendFixed] using hj.1
    have hhi : w j < q + 1 := by simpa [extendFixed] using hj.2
    refine ⟨by omega, ?_⟩
    intro i hi
    have hij : i ≠ j := by omega
    simpa [extendFixed, hij] using h i (by omega)
  · rintro ⟨rfl, h⟩
    intro i hi
    by_cases hij : i = j
    · subst i
      simp [extendFixed]
    · have hij' : i < j := by omega
      simpa [extendFixed, hij] using h i hij'

lemma mem_leadingPrefix {B j q : ℕ} {w : ℕ → ℕ} :
    DigitBox.Mem w (leadingPrefix B j q) ↔
      w j < q ∧ ∀ i < j, w i < B := by
  constructor
  · intro h
    have hj := h j (by omega)
    refine ⟨by simpa [leadingPrefix] using hj.2, ?_⟩
    intro i hi
    have hij : i ≠ j := by omega
    have hmem := (h i (by omega)).2
    simpa [leadingPrefix, hij] using hmem
  · rintro ⟨hj, hlow⟩
    intro i hi
    constructor
    · simp [leadingPrefix]
    · by_cases hij : i = j
      · subst i
        simpa [leadingPrefix] using hj
      · have hij' : i < j := by omega
        simpa [leadingPrefix, hij] using hlow i hij'

/-- Split `[0,a)` into at most `j` base-`B` digit boxes.  The recursion is on
 the most significant digit; the lower residual interval is handled by the
 same construction. -/
def initialBoxes (B a : ℕ) : (j : ℕ) → List (DigitBox j)
  | 0 => []
  | j + 1 =>
      let block := B ^ j
      let q := a / block
      let r := a % block
      if hq : q = 0 then
        (initialBoxes B r j).map (fun b => extendFixed b q)
      else
        let first := leadingPrefix B j q
        if r = 0 then [first]
        else first :: (initialBoxes B r j).map (fun b => extendFixed b q)

lemma initialBoxes_length_le (B a j : ℕ) :
    (initialBoxes B a j).length ≤ j := by
  induction j generalizing a with
  | zero => simp [initialBoxes]
  | succ j ih =>
      simp only [initialBoxes]
      split_ifs with hq hr
      · simp only [List.length_map]
        exact (ih (a := a % B ^ j)).trans (by omega)
      · simp
      · simp only [List.length_cons, List.length_map]
        have := ih (a := a % B ^ j)
        omega

lemma value_split_iff {B j q r : ℕ} (w : ℕ → ℕ)
    (hw : ∀ i < j, w i < B) (hr : r < B ^ j) :
    DigitBox.value (j := j + 1) B w < q * B ^ j + r ↔
      w j < q ∨ (w j = q ∧ DigitBox.value (j := j) B w < r) := by
  rw [value_succ]
  have hlow : DigitBox.value (j := j) B w < B ^ j := value_lt_pow w hw
  constructor
  · intro h
    rcases lt_trichotomy (w j) q with hx | hx | hx
    · exact Or.inl hx
    · have hmul : w j * B ^ j = q * B ^ j := by rw [hx]
      exact Or.inr ⟨hx, by omega⟩
    · exfalso
      have hmul : (q + 1) * B ^ j ≤ w j * B ^ j :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hx)
      have hqr : q * B ^ j + r < (q + 1) * B ^ j := by
        calc
          _ < q * B ^ j + B ^ j := Nat.add_lt_add_left hr _
          _ = _ := by ring
      omega
  · intro h
    rcases h with hx | ⟨rfl, hx⟩
    · have h₁ : DigitBox.value (j := j) B w + w j * B ^ j <
          (w j + 1) * B ^ j := by
        calc
          _ < B ^ j + w j * B ^ j := Nat.add_lt_add_right hlow _
          _ = _ := by ring
      have h₂ : (w j + 1) * B ^ j ≤ q * B ^ j :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hx)
      omega
    · omega

lemma exists_mem_map {α β : Type*} (f : α → β) (l : List α) (P : β → Prop) :
    (∃ b ∈ l.map f, P b) ↔ ∃ a ∈ l, P (f a) := by
  simp

lemma exists_mem_extendFixed_map {j q : ℕ} (l : List (DigitBox j)) (w : ℕ → ℕ) :
    (∃ b ∈ l.map (fun b => extendFixed b q), DigitBox.Mem w b) ↔
      w j = q ∧ ∃ b ∈ l, DigitBox.Mem w b := by
  simp only [exists_mem_map, mem_extendFixed]
  constructor
  · rintro ⟨b, hb, hwj, hwb⟩
    exact ⟨hwj, b, hb, hwb⟩
  · rintro ⟨hwj, b, hb, hwb⟩
    exact ⟨b, hb, hwj, hwb⟩

lemma mem_leadingPrefix_of_digits {B j q : ℕ} {w : ℕ → ℕ}
    (hw : ∀ i < j, w i < B) :
    DigitBox.Mem w (leadingPrefix B j q) ↔ w j < q := by
  rw [mem_leadingPrefix]
  exact and_iff_left hw

lemma mem_initialBoxes_one (B a : ℕ) (w : ℕ → ℕ) (hw : w 0 < B) :
    (∃ b ∈ initialBoxes B a 1, DigitBox.Mem w b) ↔
      DigitBox.value (j := 1) B w < a := by
  by_cases ha : a = 0
  · subst a
    simp [initialBoxes, DigitBox.value]
  · simp [initialBoxes, ha, Nat.mod_one, DigitBox.value, mem_leadingPrefix, hw]

/-- Exact coverage of `[0,a)` by the recursively generated digit boxes. -/
lemma exists_mem_initialBoxes {B j a : ℕ} (hB : 2 ≤ B) (hj : 0 < j)
    (w : ℕ → ℕ) (hw : ∀ i < j, w i < B) :
    (∃ b ∈ initialBoxes B a j, DigitBox.Mem w b) ↔
      DigitBox.value (j := j) B w < a := by
  induction j generalizing a w with
  | zero => omega
  | succ j ih =>
      by_cases hjzero : j = 0
      · subst j
        exact mem_initialBoxes_one B a w (hw 0 (by omega))
      · have hjpos : 0 < j := by omega
        have hblock : 0 < B ^ j := pow_pos (by omega) _
        have hr : a % B ^ j < B ^ j := Nat.mod_lt _ hblock
        have hqr : a / B ^ j * (B ^ j) + a % B ^ j = a := by
          simpa [Nat.mul_comm] using Nat.div_add_mod a (B ^ j)
        have hwlow : ∀ i < j, w i < B := fun i hi => hw i (by omega)
        have hsplit := value_split_iff (B := B) (j := j) (q := a / B ^ j)
          (r := a % B ^ j) w hwlow hr
        have hsplit_a :
            DigitBox.value (j := j + 1) B w < a ↔
              w j < a / B ^ j ∨
                (w j = a / B ^ j ∧ DigitBox.value (j := j) B w < a % B ^ j) := by
          calc
            DigitBox.value (j := j + 1) B w < a ↔
                DigitBox.value (j := j + 1) B w <
                  a / B ^ j * B ^ j + a % B ^ j := by rw [hqr]
            _ ↔ _ := hsplit
        by_cases hq : a / B ^ j = 0
        · have ha_lt : a < B ^ j := by
            rcases Nat.div_eq_zero_iff.mp hq with hb | ha
            · omega
            · exact ha
          have hra : a % B ^ j = a := Nat.mod_eq_of_lt ha_lt
          have hrec := ih (a := a % B ^ j) (w := w) hjpos hwlow
          calc
            (∃ b ∈ initialBoxes B a (j + 1), DigitBox.Mem w b) ↔
                ∃ b ∈ (initialBoxes B (a % B ^ j) j).map
                  (fun b => extendFixed b (a / B ^ j)), DigitBox.Mem w b := by
              rw [initialBoxes]
              simp only [hq, dif_pos]
            _ ↔ w j = a / B ^ j ∧
                ∃ b ∈ initialBoxes B (a % B ^ j) j, DigitBox.Mem w b :=
              exists_mem_extendFixed_map _ _
            _ ↔ w j = a / B ^ j ∧ DigitBox.value (j := j) B w < a % B ^ j :=
              and_congr_right (fun _ => hrec)
            _ ↔ DigitBox.value (j := j + 1) B w < a := by
              simpa [hq, hra] using hsplit_a.symm
        · by_cases hr0 : a % B ^ j = 0
          · calc
              (∃ b ∈ initialBoxes B a (j + 1), DigitBox.Mem w b) ↔
                  DigitBox.Mem w (leadingPrefix B j (a / B ^ j)) := by
                simp [initialBoxes, hq, hr0]
              _ ↔ w j < a / B ^ j := mem_leadingPrefix_of_digits hwlow
              _ ↔ DigitBox.value (j := j + 1) B w < a := by
                simpa [hr0] using hsplit_a.symm
          · have hrec := ih (a := a % B ^ j) (w := w) hjpos hwlow
            calc
              (∃ b ∈ initialBoxes B a (j + 1), DigitBox.Mem w b) ↔
                  DigitBox.Mem w (leadingPrefix B j (a / B ^ j)) ∨
                    ∃ b ∈ (initialBoxes B (a % B ^ j) j).map
                      (fun b => extendFixed b (a / B ^ j)), DigitBox.Mem w b := by
                simp [initialBoxes, hq, hr0]
              _ ↔ w j < a / B ^ j ∨
                  (w j = a / B ^ j ∧
                    ∃ b ∈ initialBoxes B (a % B ^ j) j, DigitBox.Mem w b) :=
                or_congr (mem_leadingPrefix_of_digits hwlow)
                  (exists_mem_extendFixed_map _ _)
              _ ↔ w j < a / B ^ j ∨
                  (w j = a / B ^ j ∧ DigitBox.value (j := j) B w < a % B ^ j) :=
                or_congr Iff.rfl (and_congr_right (fun _ => hrec))
              _ ↔ DigitBox.value (j := j + 1) B w < a := hsplit_a.symm

/-- Two boxes are disjoint when no digit vector lies in both. -/
def DigitBox.Disjoint {j : ℕ} (b c : DigitBox j) : Prop :=
  ∀ w : ℕ → ℕ, DigitBox.Mem w b → DigitBox.Mem w c → False

lemma disjoint_extendFixed {j q : ℕ} {b c : DigitBox j}
    (h : DigitBox.Disjoint b c) :
    DigitBox.Disjoint (extendFixed b q) (extendFixed c q) := by
  intro w hwb hwc
  exact h w (mem_extendFixed.mp hwb).2 (mem_extendFixed.mp hwc).2

lemma disjoint_leadingPrefix_extendFixed {B j q : ℕ} {b : DigitBox j} :
    DigitBox.Disjoint (leadingPrefix B j q) (extendFixed b q) := by
  intro w hlead hext
  have hlt := (mem_leadingPrefix.mp hlead).1
  have heq := (mem_extendFixed.mp hext).1
  omega

/-- The recursive interval split produces pairwise disjoint boxes. -/
lemma initialBoxes_pairwise (B a j : ℕ) :
    (initialBoxes B a j).Pairwise DigitBox.Disjoint := by
  induction j generalizing a with
  | zero => simp [initialBoxes]
  | succ j ih =>
      simp only [initialBoxes]
      split_ifs with hq hr
      · exact (ih (a := a % B ^ j)).map _ (fun _ _ h => disjoint_extendFixed h)
      · simp
      · rw [List.pairwise_cons]
        constructor
        · intro b hb
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
          exact disjoint_leadingPrefix_extendFixed
        · exact (ih (a := a % B ^ j)).map _ (fun _ _ h => disjoint_extendFixed h)

/-- A box indicator, viewed as a summand at one digit vector. -/
noncomputable def boxIndicator {j : ℕ} {R : Type*} [Zero R] (f : (ℕ → ℕ) → R)
    (b : DigitBox j) (w : ℕ → ℕ) : R := by
  classical
  exact if DigitBox.Mem w b then f w else 0

lemma sum_boxIndicators_of_not_mem {j : ℕ} {R : Type*} [AddCommMonoid R]
    (l : List (DigitBox j)) (w : ℕ → ℕ) (f : (ℕ → ℕ) → R)
    (h : ∀ b ∈ l, ¬DigitBox.Mem w b) :
    (l.map fun b => boxIndicator f b w).sum = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [show boxIndicator f b w = 0 by simp [boxIndicator, h b (by simp)]]
      rw [ih (fun c hc => h c (by simp [hc]))]
      simp

lemma sum_boxIndicators {j : ℕ} {R : Type*} [AddCommMonoid R]
    (l : List (DigitBox j)) (w : ℕ → ℕ) (f : (ℕ → ℕ) → R)
    (hcover : ∃ b ∈ l, DigitBox.Mem w b)
    (hpair : l.Pairwise DigitBox.Disjoint) :
    (l.map fun b => boxIndicator f b w).sum = f w := by
  induction l with
  | nil => simp at hcover
  | cons b l ih =>
      rw [List.pairwise_cons] at hpair
      by_cases hb : DigitBox.Mem w b
      · have hnone : ∀ c ∈ l, ¬DigitBox.Mem w c := by
          intro c hc hmem
          exact hpair.1 c hc w hb hmem
        have hzero : (l.map fun c => boxIndicator f c w).sum = 0 :=
          sum_boxIndicators_of_not_mem l w f hnone
        simp only [List.map_cons, List.sum_cons]
        rw [show boxIndicator f b w = f w by simp only [boxIndicator, if_pos hb]]
        rw [hzero, add_zero]
      · have htail : ∃ c ∈ l, DigitBox.Mem w c := by
          simpa [hb] using hcover
        simp only [List.map_cons, List.sum_cons]
        rw [show boxIndicator f b w = 0 by simp only [boxIndicator, if_neg hb]]
        rw [zero_add]
        exact ih htail hpair.2

lemma finset_sum_list_boxIndicators {j : ℕ} {R : Type*} [AddCommMonoid R]
    (Ω : Finset (ℕ → ℕ)) (l : List (DigitBox j)) (f : (ℕ → ℕ) → R) :
    ∑ w ∈ Ω, (l.map fun b => boxIndicator f b w).sum =
      (l.map fun b => ∑ w ∈ Ω, boxIndicator f b w).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [Finset.sum_add_distrib, ih]

/-- Exact sum splitting over any finite set of digit vectors contained in the
 initial interval.  The sum on the right is a list sum, so no noduplication
 assumption on the representation of boxes is needed. -/
lemma sum_initialBoxes {B j a : ℕ} {R : Type*} [AddCommMonoid R]
    (hB : 2 ≤ B) (hj : 0 < j) (Ω : Finset (ℕ → ℕ)) (f : (ℕ → ℕ) → R)
    (hΩ : ∀ w ∈ Ω, (∀ i < j, w i < B) ∧ DigitBox.value (j := j) B w < a) :
    ∑ w ∈ Ω, f w =
      ((initialBoxes B a j).map (fun b => ∑ w ∈ Ω, boxIndicator f b w)).sum := by
  calc
    ∑ w ∈ Ω, f w = ∑ w ∈ Ω, ((initialBoxes B a j).map fun b =>
        boxIndicator f b w).sum := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [sum_boxIndicators _ w f
        ((exists_mem_initialBoxes hB hj w (hΩ w hw).1).mpr (hΩ w hw).2)
        (initialBoxes_pairwise B a j)]
    _ = _ := finset_sum_list_boxIndicators Ω (initialBoxes B a j) f

/-- The two branches `u=-l` and `u=1+l`, with zero counted exactly once. -/
def bilateralCode (u : ℤ) : Bool × ℕ :=
  if u ≤ 0 then (false, Int.toNat (-u)) else (true, Int.toNat (u - 1))

def bilateralDecode : Bool × ℕ → ℤ
  | (false, l) => -(l : ℤ)
  | (true, l) => 1 + (l : ℤ)

lemma bilateralDecode_code (u : ℤ) : bilateralDecode (bilateralCode u) = u := by
  by_cases hu : u ≤ 0
  · simp only [bilateralCode, hu, if_true, bilateralDecode]
    have h : 0 ≤ -u := by omega
    rw [Int.toNat_of_nonneg h]
    simp
  · have hu' : 0 < u := by omega
    simp only [bilateralCode, hu, if_false, bilateralDecode]
    have h : 0 ≤ u - 1 := by omega
    rw [Int.toNat_of_nonneg h]
    ring

lemma bilateralCode_decode (c : Bool × ℕ) :
    bilateralCode (bilateralDecode c) = c := by
  rcases c with ⟨branch, l⟩
  cases branch <;> simp [bilateralCode, bilateralDecode] <;> omega

/-- The common triangular exponent on the two bilateral branches. -/
def pairedTriangular (l : ℕ) : ℕ := l * (l + 1) / 2

lemma choose_add_two (x y : ℕ) :
    (x + y).choose 2 = x.choose 2 + x * y + y.choose 2 := by
  rw [Nat.add_choose_eq]
  simp [Finset.antidiagonal]
  ring

lemma choose_mul_two (c w : ℕ) :
    (c * w).choose 2 = c ^ 2 * w.choose 2 + c.choose 2 * w := by
  induction w with
  | zero => simp
  | succ w ih =>
      rw [Nat.mul_succ, choose_add_two, ih]
      rw [show (w + 1).choose 2 = w.choose 2 + w by
        rw [choose_add_two]
        simp]
      ring

/-- Number of exponent monomials `1,w_i,binom(w_i,2),w_iw_j`. -/
def exponentMonomialCount (g : ℕ) : ℕ := 1 + 2 * g + g.choose 2

/-- The lifted degree parameter from Section 7. -/
def interpolationDegree (N g B : ℕ) : ℕ := (N + 1) * (exponentMonomialCount g * B ^ 2)

/-- Basic-version dimension bound `g ≤ m+9d`. -/
lemma basic_dimension_bound (m d : ℕ) :
    (2 / 2) * m + 2 * d + (3 * 2 + 1) * d = m + 9 * d := by
  norm_num
  ring

lemma basic_dimension_of_le {m d : ℕ} (h : d ≤ m + 1) :
    m + 9 * d ≤ 10 * m + 9 := by
  omega

lemma fast_dimension_of_le {m d : ℕ} (h : d ≤ m + 1) :
    2 * m + 17 * d ≤ 19 * m + 17 := by
  omega

/-- Product attached to one point of a box after combining equal monomials. -/
noncomputable def liftedBoxTerm {F : Type*} [Field F] {μ : Type*} [Fintype μ]
    (base : μ → F[X]) (Q : μ → (ℕ → ℕ) → ℕ) (w : ℕ → ℕ) : F[X] :=
  ∏ k : μ, base k ^ Q k w

/-- The ordinary-polynomial degree of one lifted term, before quotient reduction. -/
lemma natDegree_liftedBoxTerm_le {F : Type*} [Field F] {μ : Type*} [Fintype μ]
    (base : μ → F[X]) (Q : μ → (ℕ → ℕ) → ℕ) (w : ℕ → ℕ) (N : ℕ)
    (hbase : ∀ k, (base k).natDegree ≤ N + 1) :
    (liftedBoxTerm base Q w).natDegree ≤ (N + 1) * ∑ k : μ, Q k w := by
  classical
  rw [liftedBoxTerm]
  calc
    (∏ k : μ, base k ^ Q k w).natDegree ≤
        ∑ k : μ, (base k ^ Q k w).natDegree :=
      Polynomial.natDegree_prod_le (s := Finset.univ) (fun k : μ => base k ^ Q k w)
    _ ≤ ∑ k : μ, (N + 1) * Q k w := by
      apply Finset.sum_le_sum
      intro k hk
      calc
        (base k ^ Q k w).natDegree ≤ Q k w * (base k).natDegree :=
          Polynomial.natDegree_pow_le
        _ ≤ Q k w * (N + 1) := Nat.mul_le_mul_left _ (hbase k)
        _ = (N + 1) * Q k w := Nat.mul_comm _ _
    _ = (N + 1) * ∑ k : μ, Q k w := by rw [Finset.mul_sum]

lemma natDegree_liftedBoxTerm_le_interpolationDegree {F : Type*} [Field F]
    {μ : Type*} [Fintype μ] (base : μ → F[X]) (Q : μ → (ℕ → ℕ) → ℕ)
    (w : ℕ → ℕ) (N g B : ℕ) (hbase : ∀ k, (base k).natDegree ≤ N + 1)
    (hQ : ∑ k : μ, Q k w ≤ exponentMonomialCount g * B ^ 2) :
    (liftedBoxTerm base Q w).natDegree ≤ interpolationDegree N g B := by
  exact (natDegree_liftedBoxTerm_le base Q w N hbase).trans
    (Nat.mul_le_mul_left _ hQ)

/-- A finite lifted box sum. -/
noncomputable def liftedBoxSum {F : Type*} [Field F] {μ : Type*} [Fintype μ]
    (Ω : Finset (ℕ → ℕ)) (base : μ → F[X]) (Q : μ → (ℕ → ℕ) → ℕ) : F[X] :=
  ∑ w ∈ Ω, liftedBoxTerm base Q w

lemma natDegree_liftedBoxSum_le {F : Type*} [Field F] {μ : Type*} [Fintype μ]
    (Ω : Finset (ℕ → ℕ)) (base : μ → F[X]) (Q : μ → (ℕ → ℕ) → ℕ)
    (N g B : ℕ) (hbase : ∀ k, (base k).natDegree ≤ N + 1)
    (hQ : ∀ w ∈ Ω, ∑ k : μ, Q k w ≤ exponentMonomialCount g * B ^ 2) :
    (liftedBoxSum Ω base Q).natDegree ≤ interpolationDegree N g B := by
  classical
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro w hw
  exact natDegree_liftedBoxTerm_le_interpolationDegree base Q w N g B hbase (hQ w hw)

lemma degree_liftedBoxSum_le {F : Type*} [Field F] {μ : Type*} [Fintype μ]
    (Ω : Finset (ℕ → ℕ)) (base : μ → F[X]) (Q : μ → (ℕ → ℕ) → ℕ)
    (N g B : ℕ) (hbase : ∀ k, (base k).natDegree ≤ N + 1)
    (hQ : ∀ w ∈ Ω, ∑ k : μ, Q k w ≤ exponentMonomialCount g * B ^ 2) :
    (liftedBoxSum Ω base Q).degree ≤ interpolationDegree N g B :=
  Polynomial.degree_le_of_natDegree_le (natDegree_liftedBoxSum_le Ω base Q N g B hbase hQ)

end BourbakiBoxSums
