module

public import TwoArrivals.ReplaySpin

/-! # Angular saving after both replacements at fixed arrival records -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set MeasureTheory
open scoped ENNReal
open FiveBodyGlobalMotion (spin spin_swap)

theorem volume_of_spin_fibers {S : Set (Space × Space)} (hS : MeasurableSet S)
    {R U J : ℝ} (hR : 0 < R) (hU : 0 ≤ U) (hJ : 0 ≤ J)
    (hSize : ∀ v q, (v, q) ∈ S → ‖v‖ ≤ R ∧ ‖q‖ ≤ U)
    (hFiber : ∀ v : Space, ∃ b : Space, ∀ q, (v, q) ∈ S → ‖spin q v - b‖ ≤ J) :
    volume S ≤ ENNReal.ofReal (512 * R * U * J ^ 2) := by
  choose b hb using hFiber
  apply angular_window_variable_center S hS (fun v ↦ -b v) hR hU hJ
  intro v q hv
  refine ⟨(hSize v q hv).1, (hSize v q hv).2, ?_⟩
  have hh := hb v q hv
  rw [spin_swap q v, show -spin v q - b v = -(spin v q - -b v) by abel, norm_neg] at hh
  exact hh

/-- A uniform diameter bound on the undetermined shift for each fixed
velocity suffices to transfer the spin condition to the last position. -/
theorem volume_of_spin_with_uncertain_shift {S : Set (Space × Space)} (hS : MeasurableSet S)
    {R U J M μ : ℝ} (hR : 0 < R) (hU : 0 ≤ U) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hμ : 0 < μ)
    (hSize : ∀ v q, (v, q) ∈ S → ‖v‖ ≤ R ∧ ‖q‖ ≤ U)
    (s : Space × Space → Space)
    (hBound : ∀ v q, (v, q) ∈ S → ‖s (v, q) + μ • spin q v‖ ≤ J)
    (hShift : ∀ v q p, (v, q) ∈ S → (v, p) ∈ S → ‖s (v, q) - s (v, p)‖ ≤ M) :
    volume S ≤ ENNReal.ofReal (512 * R * U * ((J + M) / μ) ^ 2) := by
  classical
  apply volume_of_spin_fibers hS hR hU (by positivity) hSize
  intro v
  by_cases he : ∃ q, (v, q) ∈ S
  · obtain ⟨p, hp⟩ := he
    refine ⟨-μ⁻¹ • s (v, p), ?_⟩
    intro q hq
    have hh := norm_sub_le (s (v, q) + μ • spin q v) (s (v, q) - s (v, p))
    rw [show s (v, q) + μ • spin q v - (s (v, q) - s (v, p)) =
      μ • spin q v + s (v, p) by abel] at hh
    have hw := hh.trans (add_le_add (hBound v q hq) (hShift v q p hq hp))
    rw [show spin q v - -μ⁻¹ • s (v, p) = μ⁻¹ • (μ • spin q v + s (v, p)) by
      rw [smul_add, inv_smul_smul₀ hμ.ne', neg_smul, sub_neg_eq_add],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hμ.le)
  · exact ⟨0, fun q hq ↦ (he ⟨q, hq⟩).elim⟩

end TwoArrivals
