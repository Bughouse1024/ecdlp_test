import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# The final parameter calculation for the pure-LLL route

This module formalizes the asymptotic calculation following equation (17) of
`main01_v2.tex`.  With `m = max 30 ⌈b^(1/3)⌉`, it proves

* `m² = O(b^(2/3))`;
* `b / m = O(b^(2/3))`;
* `m log₂(b + m + 2) = o(b^(2/3))`.

The combined logarithmic cost model is therefore `O(b^(2/3))`.  For an actual
natural-valued cost function eventually dominated by this model, the theorem
`exists_exp_twoThirds_bound` gives an eventual bound `T b ≤ 2^(C b^(2/3))`.

Equation (17), the box-sum costs, and the LLL/FFT implementations are inputs to
this calculation, not results proved by this module.
-/

namespace BourbakiBoxSums

open Filter Asymptotics
open scoped Topology

/-- The real-valued form of `max 30 ⌈b^(1/3)⌉`. -/
noncomputable def cubeParameter (b : ℝ) : ℝ :=
  max 30 (⌈b ^ (1 / 3 : ℝ)⌉₊ : ℝ)

/-- The parameter `B_* = b + m + 2` under the cube-root choice. -/
noncomputable def auxiliarySize (b : ℝ) : ℝ :=
  b + cubeParameter b + 2

/-- The three logarithmic terms in equation (17), plus a constant term. -/
noncomputable def lllLogCost (C₀ C₁ b : ℝ) : ℝ :=
  C₀ * (cubeParameter b) ^ 2 +
    C₁ * (b / cubeParameter b) +
    C₀ * (cubeParameter b * Real.logb 2 (auxiliarySize b)) + C₁

lemma cubeParameter_nonneg (b : ℝ) : 0 ≤ cubeParameter b := by
  unfold cubeParameter
  positivity

lemma cubeParameter_pos (b : ℝ) : 0 < cubeParameter b := by
  unfold cubeParameter
  positivity

lemma cubeParameter_upper_eventually :
    ∀ᶠ b in atTop, cubeParameter b ≤ 32 * b ^ (1 / 3 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hpow0 : 0 ≤ b ^ (1 / 3 : ℝ) := Real.rpow_nonneg hb0 _
  have hpow1 : 1 ≤ b ^ (1 / 3 : ℝ) := by
    calc
      (1 : ℝ) = 1 ^ (1 / 3 : ℝ) := (Real.one_rpow _).symm
      _ ≤ b ^ (1 / 3 : ℝ) := Real.rpow_le_rpow zero_le_one hb (by norm_num)
  have hceil : ((⌈b ^ (1 / 3 : ℝ)⌉₊ : ℕ) : ℝ) < b ^ (1 / 3 : ℝ) + 1 :=
    Nat.ceil_lt_add_one hpow0
  have hmax : cubeParameter b ≤ b ^ (1 / 3 : ℝ) + 31 := by
    unfold cubeParameter
    exact max_le (by linarith) (by linarith)
  nlinarith

lemma rpow_third_le_cubeParameter_eventually :
    ∀ᶠ b in atTop, b ^ (1 / 3 : ℝ) ≤ cubeParameter b := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with b _hb
  exact (Nat.le_ceil _).trans (le_max_right _ _)

lemma cubeParameter_isBigO :
    cubeParameter =O[atTop] fun b : ℝ => b ^ (1 / 3 : ℝ) := by
  apply IsBigO.of_bound 32
  filter_upwards [cubeParameter_upper_eventually, eventually_ge_atTop (0 : ℝ)]
    with b hupper hb
  rw [Real.norm_of_nonneg (cubeParameter_nonneg b),
    Real.norm_of_nonneg (Real.rpow_nonneg hb _)]
  exact hupper

lemma rpow_third_isBigO_cubeParameter :
    (fun b : ℝ => b ^ (1 / 3 : ℝ)) =O[atTop] cubeParameter := by
  apply IsBigO.of_bound 1
  filter_upwards [rpow_third_le_cubeParameter_eventually,
    eventually_ge_atTop (0 : ℝ)] with b hlower hb
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hb _),
    Real.norm_of_nonneg (cubeParameter_nonneg b), one_mul]
  exact hlower

lemma cubeParameter_sq_isBigO :
    (fun b : ℝ => (cubeParameter b) ^ 2) =O[atTop]
      fun b => b ^ (2 / 3 : ℝ) := by
  have h := IsBigO.mul_atTop_rpow_of_isBigO_rpow
    (1 / 3 : ℝ) (1 / 3 : ℝ) (2 / 3 : ℝ)
    cubeParameter_isBigO cubeParameter_isBigO (by norm_num)
  apply h.congr' ?_ Filter.EventuallyEq.rfl
  exact Filter.Eventually.of_forall fun b => by simp [Pi.mul_apply, pow_two]

lemma div_cubeParameter_isBigO :
    (fun b : ℝ => b / cubeParameter b) =O[atTop]
      fun b => b ^ (2 / 3 : ℝ) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    rpow_third_le_cubeParameter_eventually] with b hb hlower
  have hpowpos : 0 < b ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hb _
  have htarget0 : 0 ≤ b ^ (2 / 3 : ℝ) := Real.rpow_nonneg hb.le _
  have hratio0 : 0 ≤ b / cubeParameter b :=
    div_nonneg hb.le (cubeParameter_nonneg b)
  rw [Real.norm_of_nonneg hratio0, Real.norm_of_nonneg htarget0, one_mul]
  calc
    b / cubeParameter b ≤ b / b ^ (1 / 3 : ℝ) := by
      apply div_le_div_of_nonneg_left hb.le hpowpos hlower
    _ = b ^ (1 - 1 / 3 : ℝ) := by
      rw [Real.rpow_sub hb, Real.rpow_one]
    _ = b ^ (2 / 3 : ℝ) := by
      congr 1
      ring

lemma auxiliarySize_bounds_eventually :
    ∀ᶠ b in atTop, 1 ≤ auxiliarySize b ∧ auxiliarySize b ≤ 35 * b := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), cubeParameter_upper_eventually]
    with b hb hm
  have hpow_le : b ^ (1 / 3 : ℝ) ≤ b := by
    calc
      b ^ (1 / 3 : ℝ) ≤ b ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
      _ = b := Real.rpow_one b
  constructor <;> unfold auxiliarySize <;> nlinarith [cubeParameter_nonneg b]

lemma log_auxiliarySize_le_two_log_eventually :
    ∀ᶠ b in atTop, Real.log (auxiliarySize b) ≤ 2 * Real.log b := by
  filter_upwards [eventually_ge_atTop (35 : ℝ), auxiliarySize_bounds_eventually]
    with b hb hB
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hlogB0 : 0 ≤ Real.log (auxiliarySize b) := Real.log_nonneg hB.1
  have hlogb0 : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hlogle : Real.log (auxiliarySize b) ≤ Real.log (35 * b) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one hB.1) hB.2
  have hlogeq : Real.log (35 * b) = Real.log 35 + Real.log b :=
    Real.log_mul (by norm_num) hb0.ne'
  have hlog35 : Real.log 35 ≤ Real.log b := Real.log_le_log (by norm_num) hb
  linarith

lemma log_auxiliarySize_isBigO_log :
    (fun b : ℝ => Real.log (auxiliarySize b)) =O[atTop] Real.log := by
  apply IsBigO.of_bound 2
  filter_upwards [eventually_ge_atTop (35 : ℝ), auxiliarySize_bounds_eventually,
    log_auxiliarySize_le_two_log_eventually] with b hb hB hlog
  have hb1 : 1 ≤ b := by linarith
  rw [Real.norm_of_nonneg (Real.log_nonneg hB.1),
    Real.norm_of_nonneg (Real.log_nonneg hb1)]
  exact hlog

lemma logb_auxiliarySize_isBigO_log :
    (fun b : ℝ => Real.logb 2 (auxiliarySize b)) =O[atTop] Real.log := by
  apply IsBigO.of_bound (2 * (Real.log 2)⁻¹)
  filter_upwards [eventually_ge_atTop (35 : ℝ), auxiliarySize_bounds_eventually,
    log_auxiliarySize_le_two_log_eventually] with b hb hB hlog
  have hb1 : 1 ≤ b := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogB0 : 0 ≤ Real.log (auxiliarySize b) := Real.log_nonneg hB.1
  have hlogb0 : 0 ≤ Real.log b := Real.log_nonneg hb1
  simp only [Real.logb]
  rw [Real.norm_of_nonneg (div_nonneg hlogB0 hlog2.le),
    Real.norm_of_nonneg hlogb0]
  have h := mul_le_mul_of_nonneg_right hlog (inv_nonneg.mpr hlog2.le)
  simpa [Real.logb, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h

lemma logb_auxiliarySize_isLittleO_third :
    (fun b : ℝ => Real.logb 2 (auxiliarySize b)) =o[atTop]
      fun b => b ^ (1 / 3 : ℝ) := by
  exact logb_auxiliarySize_isBigO_log.trans_isLittleO
    (isLittleO_log_rpow_atTop (by norm_num))

lemma cubeParameter_mul_log_isLittleO :
    (fun b : ℝ => cubeParameter b * Real.logb 2 (auxiliarySize b)) =o[atTop]
      fun b => b ^ (2 / 3 : ℝ) := by
  have hprod := logb_auxiliarySize_isLittleO_third.mul_isBigO cubeParameter_isBigO
  have hpow : (fun b : ℝ => b ^ (1 / 3 : ℝ) * b ^ (1 / 3 : ℝ)) =ᶠ[atTop]
      fun b => b ^ (2 / 3 : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    rw [← Real.rpow_add hb]
    congr 1
    ring
  exact hprod.congr' (Filter.Eventually.of_forall fun b => mul_comm _ _) hpow

lemma constant_isBigO_twoThirds (C : ℝ) :
    (fun _ : ℝ => C) =O[atTop] fun b => b ^ (2 / 3 : ℝ) := by
  have h := (isLittleO_const_id_atTop C).comp_tendsto
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3))
  simpa [Function.comp_def, id] using h.isBigO

/-- The complete parameter calculation following equation (17). -/
theorem lllLogCost_isBigO (C₀ C₁ : ℝ) :
    lllLogCost C₀ C₁ =O[atTop] fun b : ℝ => b ^ (2 / 3 : ℝ) := by
  have h₁ := cubeParameter_sq_isBigO.const_mul_left C₀
  have h₂ := div_cubeParameter_isBigO.const_mul_left C₁
  have h₃ := cubeParameter_mul_log_isLittleO.isBigO.const_mul_left C₀
  have h := ((h₁.add h₂).add h₃).add (constant_isBigO_twoThirds C₁)
  apply h.congr' ?_ Filter.EventuallyEq.rfl
  exact Filter.Eventually.of_forall fun _ => rfl

/-- Logarithmic domination by the equation-(17) model on natural bit lengths. -/
def DominatedByLLLCostModel (T : ℕ → ℕ) (C₀ C₁ : ℝ) : Prop :=
  ∀ᶠ b : ℕ in atTop,
    ‖Real.logb 2 (T b)‖ ≤ lllLogCost C₀ C₁ ((b : ℝ))

/--
The logarithmic form of equation (17) after using
`log₂ L ≤ C₁ * (1 + b/m)`.  The final expression is definitionally the same
cost model, up to commutative-ring rearrangement.
-/
def Equation17LogBound (T : ℕ → ℕ) (C₀ C₁ : ℝ) : Prop :=
  ∀ᶠ b : ℕ in atTop,
    0 ≤ Real.logb 2 (T b) ∧
      Real.logb 2 (T b) ≤
        C₀ * (cubeParameter (b : ℝ)) ^ 2 +
          C₁ * (1 + (b : ℝ) / cubeParameter (b : ℝ)) +
          C₀ * (cubeParameter (b : ℝ) *
            Real.logb 2 (auxiliarySize (b : ℝ)))

lemma dominated_of_equation17LogBound {T : ℕ → ℕ} {C₀ C₁ : ℝ}
    (hT : Equation17LogBound T C₀ C₁) : DominatedByLLLCostModel T C₀ C₁ := by
  filter_upwards [hT] with b hb
  rw [Real.norm_of_nonneg hb.1]
  unfold lllLogCost
  convert hb.2 using 1
  ring

/-- The natural-input form of `log₂ T = O(b^(2/3))`. -/
theorem logb_isBigO_twoThirds {T : ℕ → ℕ} {C₀ C₁ : ℝ}
    (hT : DominatedByLLLCostModel T C₀ C₁) :
    (fun b : ℕ => Real.logb 2 (T b)) =O[atTop]
      fun b => (b : ℝ) ^ (2 / 3 : ℝ) := by
  have hmodel := (lllLogCost_isBigO C₀ C₁).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hleft : (fun b : ℕ => Real.logb 2 (T b)) =O[atTop]
      fun b => lllLogCost C₀ C₁ (b : ℝ) := Eventually.isBigO hT
  exact hleft.trans (by simpa [Function.comp_def] using hmodel)

/--
An actual positive cost function dominated by the model is eventually bounded by
an exponential with exponent `C * b^(2/3)`.  This is the formal content of the
final `2^(O(b^(2/3)))` step; equation (17) remains an external prerequisite.
-/
theorem exists_exp_twoThirds_bound {T : ℕ → ℕ} {C₀ C₁ : ℝ}
    (hT : DominatedByLLLCostModel T C₀ C₁)
    (hpos : ∀ᶠ b in atTop, 0 < T b) :
    ∃ C : ℝ, ∀ᶠ b : ℕ in atTop,
      (T b : ℝ) ≤ 2 ^ (C * (b : ℝ) ^ (2 / 3 : ℝ)) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp (logb_isBigO_twoThirds hT)
  refine ⟨max C 0, ?_⟩
  filter_upwards [hC, hpos, eventually_ge_atTop (1 : ℕ)] with b hb hTb hb1
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
  have htarget0 : 0 ≤ (b : ℝ) ^ (2 / 3 : ℝ) :=
    Real.rpow_nonneg (Nat.cast_nonneg b) _
  have hlog : Real.logb 2 (T b) ≤ max C 0 * (b : ℝ) ^ (2 / 3 : ℝ) := by
    calc
      Real.logb 2 (T b) ≤ |Real.logb 2 (T b)| := le_abs_self _
      _ = ‖Real.logb 2 (T b)‖ := (Real.norm_eq_abs _).symm
      _ ≤ C * ‖(b : ℝ) ^ (2 / 3 : ℝ)‖ := hb
      _ = C * (b : ℝ) ^ (2 / 3 : ℝ) := by rw [Real.norm_of_nonneg htarget0]
      _ ≤ max C 0 * (b : ℝ) ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) htarget0
  apply (Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hTb)).mp
  exact hlog

/-- Direct corollary using the logarithmic form of equation (17). -/
theorem exists_exp_twoThirds_of_equation17LogBound {T : ℕ → ℕ} {C₀ C₁ : ℝ}
    (hT : Equation17LogBound T C₀ C₁) (hpos : ∀ᶠ b in atTop, 0 < T b) :
    ∃ C : ℝ, ∀ᶠ b : ℕ in atTop,
      (T b : ℝ) ≤ 2 ^ (C * (b : ℝ) ^ (2 / 3 : ℝ)) :=
  exists_exp_twoThirds_bound (dominated_of_equation17LogBound hT) hpos

end BourbakiBoxSums
