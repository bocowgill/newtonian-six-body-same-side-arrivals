module

public import SixBody.AngularVolume

/-! # Angular windows with a center that may depend on the fixed velocity -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace TwoArrivals

open FiveBodyGlobalMotion (Space spin volume_bounded volume_spin_tube
  measure_dyadic zero_product slice_bound)

/-- Slice in velocity, so the unknown part of the angular window can depend on
the fixed velocity. The function supplying its center need not be measurable. -/
theorem angular_window_variable_center (S : Set (Space × Space)) (hS : MeasurableSet S)
    (z : Space → Space) {R V J : ℝ} (hR : 0 < R) (hV : 0 ≤ V) (hJ : 0 ≤ J)
    (h : ∀ x p, (x, p) ∈ S → ‖x‖ ≤ R ∧ ‖p‖ ≤ V ∧ ‖spin x p - z x‖ ≤ J) :
    volume S ≤ ENNReal.ofReal (512 * R * V * J ^ 2) := by
  rw [show 512 * R * V * J ^ 2 = (256 * V * J ^ 2) * R * 2 by ring]
  apply measure_dyadic (fun xp ↦ ‖xp.1‖) hR (by positivity)
  · rintro ⟨x, p⟩ hx
    exact ⟨norm_nonneg _, (h x p hx).1⟩
  · apply zero_product (t := ({0} : Set Space)) (measure_singleton 0)
    intro x p hx
    exact mem_singleton_iff.mpr (norm_eq_zero.mp hx.2)
  · intro r hr _
    let A : Set Space := {x | r / 2 < ‖x‖ ∧ ‖x‖ ≤ r}
    let S' : Set (Space × Space) := S ∩ Prod.fst ⁻¹' A
    change volume S' ≤ _
    have hA : MeasurableSet A :=
      (measurableSet_lt measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    have hS' : MeasurableSet S' := hS.inter (measurable_fst hA)
    rw [show 256 * V * J ^ 2 * r = (8 * r ^ 3) * (8 * (J / (r / 2)) ^ 2 * V) by
      field_simp; ring]
    apply slice_bound hS' hA (by positivity) (by positivity)
      (volume_bounded hr.le A fun _ hx ↦ hx.2)
    · intro x p hp
      exact hp.2
    · intro x hx
      have hxr : 0 < ‖x‖ := (half_pos hr).trans hx.1
      refine (volume_spin_tube (norm_pos_iff.mp hxr) (z x) hV hJ _ ?_).trans ?_
      · intro p hp
        exact (h x p hp.1).2
      · rw [show 8 * (J / ‖x‖) * (J / ‖x‖) * V =
          8 * (J / ‖x‖) ^ 2 * V by ring]
        apply ENNReal.ofReal_le_ofReal
        gcongr
        exact hx.1.le

end TwoArrivals
