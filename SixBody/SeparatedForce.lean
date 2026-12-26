module

public import FiveBodyGlobalMotion.NewtonField

/-!
# Force estimates on separated data
-/

@[expose] public section

namespace SixBody

open FiveBodyGlobalMotion (Space grav)

/-- The force has a uniform Lipschitz bound between any two separated arguments. The line
segment between the two arguments is allowed to meet zero. -/
theorem grav_lipschitz_away {x y : Space} {d : ℝ} (hd : 0 < d)
    (hx : d ≤ ‖x‖) (hy : d ≤ ‖y‖) :
    ‖grav y - grav x‖ ≤ (22 / d ^ 3) * ‖y - x‖ := by
  have hx₀ : 0 < ‖x‖ := hd.trans_le hx
  by_cases h : ‖y - x‖ ≤ ‖x‖ / 2
  · have hv := FiveBodyGlobalMotion.grav_variation (norm_pos_iff.mp hx₀) h
    rw [add_sub_cancel] at hv
    refine hv.trans ?_
    rw [div_mul_eq_mul_div]
    gcongr
  · have hfar : d / 2 ≤ ‖y - x‖ := by linarith
    have hbound (w : Space) (hw : d ≤ ‖w‖) : ‖grav w‖ ≤ 1 / d ^ 2 := by
      rw [FiveBodyGlobalMotion.grav_norm]
      gcongr
    calc
      _ ≤ ‖grav y‖ + ‖grav x‖ := norm_sub_le _ _
      _ ≤ 1 / d ^ 2 + 1 / d ^ 2 := add_le_add (hbound y hy) (hbound x hx)
      _ ≤ (22 / d ^ 3) * (d / 2) := by
        field_simp
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hfar (by positivity)

/-- Acceleration at a point due to a finite collection of sources. -/
noncomputable def externalField {ι : Type*} (s : Finset ι) (m : ι → ℝ)
    (q : ι → Space) (x : Space) : Space :=
  ∑ j ∈ s, m j • grav (q j - x)

/-- The same sources produce a tidal acceleration bounded by inverse distance cubed. -/
theorem externalField_variation {ι : Type*} {s : Finset ι} {m : ι → ℝ}
    {q : ι → Space} {x y : Space} {d : ℝ} (hd : 0 < d)
    (hm : ∀ j ∈ s, 0 ≤ m j) (hx : ∀ j ∈ s, d ≤ ‖q j - x‖)
    (hy : ∀ j ∈ s, d ≤ ‖q j - y‖) :
    ‖externalField s m q x - externalField s m q y‖ ≤
      (∑ j ∈ s, m j) * ((22 / d ^ 3) * ‖x - y‖) := by
  unfold externalField
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hm j hj)]
  apply mul_le_mul_of_nonneg_left _ (hm j hj)
  have h := grav_lipschitz_away hd (hy j hj) (hx j hj)
  rwa [show q j - x - (q j - y) = y - x by abel, norm_sub_rev y x] at h

end SixBody
