import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Formal implicit solutions in a discrete coefficient ring

If `f : A⟦Z⟧`, the constant coefficient of `f` is nilpotent, and its linear
coefficient is a unit, composition inversion gives a unique nilpotent `z : A`
with `f(z)=0`.  Taking `A = F[t]/(t^(N+1))` later gives coefficient-wise formal
path recovery at every fixed precision.
-/

namespace BourbakiBoxSums

open scoped PowerSeries

/-- Evaluation commutes with substitution in a discrete coefficient ring. -/
lemma eval₂_subst_discrete {A : Type*} [CommRing A] [UniformSpace A]
    [DiscreteUniformity A] (g Q : A⟦X⟧) (hQ : PowerSeries.constantCoeff Q = 0)
    (a : A) (ha : IsNilpotent a) :
    PowerSeries.eval₂ (RingHom.id A) a (g.subst Q) =
      PowerSeries.eval₂ (RingHom.id A) (PowerSeries.eval₂ (RingHom.id A) a Q) g := by
  have hQ' : MvPowerSeries.HasSubst (fun _ : Unit => Q) :=
    (PowerSeries.HasSubst.of_constantCoeff_zero' hQ).const
  have ha' : MvPowerSeries.HasEval (fun _ : Unit => a) :=
    PowerSeries.hasEval ha.isTopologicallyNilpotent
  have hId : algebraMap A A = RingHom.id A := by
    ext
    rfl
  simpa only [PowerSeries.eval₂, PowerSeries.subst, hId, RingHom.id_apply] using
    (MvPowerSeries.eval₂_subst (R := A) (S := A) (T := A) hQ' ha' g)

/-- Evaluation of a series with zero constant term preserves nilpotence in a
 discrete ring, where the sum has only finitely many potentially nonzero terms. -/
lemma isNilpotent_eval₂_of_constantCoeff_zero {A : Type*} [CommRing A]
    [UniformSpace A] [DiscreteUniformity A] (H : A⟦X⟧)
    (hH : PowerSeries.constantCoeff H = 0) {a : A} (ha : IsNilpotent a) :
    IsNilpotent (PowerSeries.eval₂ (RingHom.id A) a H) := by
  have ha' := ha
  obtain ⟨r, hr⟩ := ha
  have hzero : ∀ d ∉ Finset.range r,
      (RingHom.id A) (PowerSeries.coeff d H) * a ^ d = 0 := by
    intro d hd
    have hrd : r ≤ d := by simpa [Finset.mem_range] using hd
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrd
    rw [pow_add, hr, zero_mul, mul_zero]
  have heval := PowerSeries.hasSum_eval₂ (φ := RingHom.id A) (a := a)
    continuous_id ha'.isTopologicallyNilpotent H
  have hfinite : HasSum
      (fun d : ℕ => (RingHom.id A) (PowerSeries.coeff d H) * a ^ d)
      (∑ d ∈ Finset.range r, (RingHom.id A) (PowerSeries.coeff d H) * a ^ d) :=
    hasSum_sum_of_ne_finset_zero
      (L := SummationFilter.unconditional ℕ) (s := Finset.range r) hzero
  have heq : PowerSeries.eval₂ (RingHom.id A) a H =
      ∑ d ∈ Finset.range r, (RingHom.id A) (PowerSeries.coeff d H) * a ^ d :=
    heval.unique hfinite
  rw [heq]
  apply isNilpotent_sum
  intro d hd
  by_cases hd0 : d = 0
  · subst d
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hH]
    simp
  · simpa only [RingHom.id_apply, smul_eq_mul] using
      (IsNilpotent.pow_of_pos ⟨r, hr⟩ hd0).smul (PowerSeries.coeff d H)

/-- The scalar formal implicit-function theorem at nilpotent order. -/
theorem existsUnique_nilpotent_eval₂_eq_zero {A : Type*} [CommRing A]
    [UniformSpace A] [DiscreteUniformity A] (f : A⟦X⟧)
    (hf₀ : IsNilpotent (PowerSeries.constantCoeff f))
    (hf₁ : IsUnit (PowerSeries.coeff 1 f)) :
    ∃! z : A, IsNilpotent z ∧ PowerSeries.eval₂ (RingHom.id A) z f = 0 := by
  let g : A⟦X⟧ := f - PowerSeries.C (PowerSeries.constantCoeff f)
  have hg₀ : PowerSeries.constantCoeff g = 0 := by simp [g]
  have hg₁ : IsUnit (PowerSeries.coeff 1 g) := by simpa [g] using hf₁
  let Q : A⟦X⟧ := g.substInvOfIsUnit hg₁
  have hQ₀ : PowerSeries.constantCoeff Q = 0 := by
    simp [Q]
  let a : A := -PowerSeries.constantCoeff f
  have ha : IsNilpotent a := hf₀.neg
  let z : A := PowerSeries.eval₂ (RingHom.id A) a Q
  have hz : IsNilpotent z := isNilpotent_eval₂_of_constantCoeff_zero Q hQ₀ ha
  have hright : g.subst Q = PowerSeries.X := by
    exact g.subst_substInvOfIsUnit_right hg₀ hg₁
  have hgz : PowerSeries.eval₂ (RingHom.id A) z g = a := by
    calc
      PowerSeries.eval₂ (RingHom.id A) z g =
          PowerSeries.eval₂ (RingHom.id A) a (g.subst Q) :=
        (eval₂_subst_discrete g Q hQ₀ a ha).symm
      _ = PowerSeries.eval₂ (RingHom.id A) a PowerSeries.X := by rw [hright]
      _ = a := PowerSeries.eval₂_X (RingHom.id A) a
  have heval_sub (w : A) (hw : IsNilpotent w) :
      PowerSeries.eval₂ (RingHom.id A) w g =
        PowerSeries.eval₂ (RingHom.id A) w f - PowerSeries.constantCoeff f := by
    change PowerSeries.eval₂ (RingHom.id A) w
      (f - PowerSeries.C (PowerSeries.constantCoeff f)) = _
    rw [← PowerSeries.coe_eval₂Hom (φ := RingHom.id A) (a := w) continuous_id
      hw.isTopologicallyNilpotent]
    simp only [map_sub, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C,
      RingHom.id_apply]
  have hzroot : PowerSeries.eval₂ (RingHom.id A) z f = 0 := by
    have h := hgz
    rw [heval_sub z hz] at h
    calc
      PowerSeries.eval₂ (RingHom.id A) z f =
          (PowerSeries.eval₂ (RingHom.id A) z f - PowerSeries.constantCoeff f) +
            PowerSeries.constantCoeff f := by ring
      _ = a + PowerSeries.constantCoeff f := by rw [h]
      _ = 0 := by simp [a]
  refine ⟨z, ⟨hz, hzroot⟩, ?_⟩
  intro w hw
  have hwg : PowerSeries.eval₂ (RingHom.id A) w g = a := by
    rw [heval_sub w hw.1, hw.2]
    simp [a]
  have hleft : Q.subst g = PowerSeries.X := by
    exact g.subst_substInvOfIsUnit_left hg₀ hg₁
  calc
    w = PowerSeries.eval₂ (RingHom.id A) w PowerSeries.X :=
      (PowerSeries.eval₂_X (RingHom.id A) w).symm
    _ = PowerSeries.eval₂ (RingHom.id A) w (Q.subst g) := by rw [hleft]
    _ = PowerSeries.eval₂ (RingHom.id A) (PowerSeries.eval₂ (RingHom.id A) w g) Q :=
      eval₂_subst_discrete Q g hg₀ w hw.1
    _ = z := by rw [hwg]

end BourbakiBoxSums
