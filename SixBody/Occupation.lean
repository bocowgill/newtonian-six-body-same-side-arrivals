module

public import SixBody.Model
public import Mathlib.Analysis.Calculus.MeanValue
public import FiveBodyGlobalMotion.Conserved
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Occupation on regular six-body trajectories

The underlying volume estimate is the general Newtonian occupation theorem from Tanaka's
five-body formalization. The lemma below adapts it to the encounter set of this project.
-/

@[expose] public section

namespace SixBody

open Filter MeasureTheory Set
open scoped ENNReal

/-- The force used here agrees with Tanaka's force. The summand at the particle itself is zero. -/
theorem acceleration_eq_force (m : Label → ℝ) (q : Config) :
    acceleration m q = FiveBodyGlobalMotion.force m q := by
  classical
  ext i : 1
  unfold acceleration FiveBodyGlobalMotion.force FiveBodyGlobalMotion.field
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp [FiveBodyGlobalMotion.grav, smul_smul, div_eq_mul_inv]

/-- Convert the collision-free trajectory predicate to the general occupation library. -/
theorem IsRegularOn.toRegular {m : Label → ℝ} {q v : ℝ → Config} {J : Set ℝ}
    (h : IsRegularOn m q v J) : FiveBodyGlobalMotion.Regular m q v J :=
  ⟨fun t ht ↦ (h t ht).2.1,
    fun t ht ↦ acceleration_eq_force m (q t) ▸ (h t ht).2.2,
    fun t ht ↦ (h t ht).1⟩

/-- Initial conditions spending a full interval of length \(\delta\) in a measurable set
satisfy the indicated occupation estimate. The initial set can be given by outer measure. -/
theorem interval_occupation {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    {S A : Set Phase} (hA : MeasurableSet A) {T δ : ℝ}
    (h : ∀ z ∈ S, ∃ (τ a : ℝ) (q v : ℝ → Config), τ ∈ Icc 0 T ∧
      (q 0, v 0) = z ∧ IsRegularOn m q v (Icc 0 τ) ∧
      Icc a (a + δ) ⊆ Icc 0 τ ∧ ∀ t ∈ Icc a (a + δ), (q t, v t) ∈ A) :
    ENNReal.ofReal δ * volume S ≤ volume A * ENNReal.ofReal T := by
  rw [← lintegral_indicator_one hA]
  refine FiveBodyGlobalMotion.newton_occupation hm (measurable_const.indicator hA) ?_
  intro z hz
  obtain ⟨τ, a, q, v, hτ, hz₀, hreg, hsub, hin⟩ := h z hz
  refine ⟨τ, q, v, hτ, hz₀, hreg.toRegular, ?_⟩
  refine le_trans ?_ (lintegral_mono_set hsub)
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ 1) ?_, lintegral_one,
    Measure.restrict_apply_univ, Real.volume_Icc]
  · simp
  · intro t ht
    exact indicator_of_mem (hin t ht) _

/-- Momentum is constant on a regular trajectory from time zero. -/
theorem momentum_eq_initial {m : Label → ℝ} {q v : ℝ → Config} {T t : ℝ}
    (hr : IsRegularOn m q v (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    FiveBodyGlobalMotion.moment m (v t) = FiveBodyGlobalMotion.moment m (v 0) := by
  apply constant_of_has_deriv_right_zero _ _ t ht
  · intro s hs
    exact (hr.toRegular.momentum_deriv hs).continuousAt.continuousWithinAt
  · intro s hs
    exact (hr.toRegular.momentum_deriv (Ico_subset_Icc_self hs)).hasDerivWithinAt

/-- Angular momentum is constant on a regular trajectory from time zero. -/
theorem angular_eq_initial {m : Label → ℝ} {q v : ℝ → Config} {T t : ℝ}
    (hr : IsRegularOn m q v (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    FiveBodyGlobalMotion.totalSpin m (q t) (v t) =
      FiveBodyGlobalMotion.totalSpin m (q 0) (v 0) := by
  apply constant_of_has_deriv_right_zero _ _ t ht
  · intro s hs
    exact (hr.toRegular.spin_deriv hs).continuousAt.continuousWithinAt
  · intro s hs
    exact (hr.toRegular.spin_deriv (Ico_subset_Icc_self hs)).hasDerivWithinAt

end SixBody
