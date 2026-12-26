module

public import SixBody.VolumeCoordinates

/-!
# Ray-volume bounds in physical relative length units
-/

@[expose] public noncomputable section

namespace SixBody

open Set MeasureTheory Metric
open scoped ENNReal

def unscaleRayPosition (L : ℝ) (a : RayPair) : RayPair := (a.1, L⁻¹ • a.2)

theorem volume_unscaleRayPosition {L : ℝ} (hL : 0 < L) {S : Set RayPair}
    (hS : MeasurableSet S) :
    volume (unscaleRayPosition L ⁻¹' S) = ENNReal.ofReal (L ^ 3) * volume S := by
  have h := volume_scaled_product_preimage (E := E3) (F := E3) (by norm_num : (0 : ℝ) < 1)
    (inv_pos.mpr hL) hS
  simp only [one_smul, inv_one, one_pow, inv_inv, finrank_euclideanSpace_fin, one_mul] at h
  unfold unscaleRayPosition
  exact h

def lengthScaledRay (L B C d : ℝ) (u : E3) : Set RayPair :=
  unscaleRayPosition L ⁻¹' raySet B C d u

theorem measurableSet_lengthScaledRay (L B C d : ℝ) (u : E3) :
    MeasurableSet (lengthScaledRay L B C d u) :=
  (isClosed_raySet B C d u).measurableSet.preimage
    (show Continuous (unscaleRayPosition L) by unfold unscaleRayPosition; fun_prop).measurable

theorem lengthScaledRay_volume {L B C d : ℝ} {u : E3}
    (hL : 0 < L) (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : 0 < d) (hd₁ : d ≤ 1) :
    volume (lengthScaledRay L B C d u) ≤ ENNReal.ofReal
      (L ^ 3 * ((8 * B ^ 3) * (4 * Real.pi * (1 + C * (B + ‖u‖)) ^ 3 * d ^ 2))) := by
  rw [lengthScaledRay, volume_unscaleRayPosition hL (isClosed_raySet B C d u).measurableSet,
    ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right (raySet_volume hB hC hd hd₁) _

/-- Same-edge quartic bound at an arbitrary physical position scale. -/
theorem lengthScaledSameEdge_volume {S : Set RayPair} (hS : MeasurableSet S)
    {L c C d M : ℝ} {u v : E3} (hL : 0 < L) (hc : 0 < c) (hC : 0 < C)
    (hd : 0 < d) (hd₁ : d ≤ 1) (hdc : d / c ≤ 1) (hM : 0 ≤ M)
    (h : ∀ p x, (p, x) ∈ S → ‖p + u‖ ≤ M ∧
      ∃ a ∈ Icc c C, ∃ b ∈ Icc c C,
      ‖L⁻¹ • x + a • (p + u)‖ ≤ d ∧ ‖L⁻¹ • x - b • (p + v)‖ ≤ d) :
    volume S ≤ ENNReal.ofReal
      (L ^ 3 * ((4 * Real.pi * (1 + ‖v - u‖) ^ 3 * (d / c) ^ 2) *
        (4 * Real.pi * (1 + C * M) ^ 3 * d ^ 2))) := by
  let T : Set RayPair := (fun a : RayPair ↦ (a.1, L • a.2)) ⁻¹' S
  have hT : MeasurableSet T := hS.preimage
    (show Continuous (fun a : RayPair ↦ (a.1, L • a.2)) by fun_prop).measurable
  have he : S = unscaleRayPosition L ⁻¹' T := by
    ext a
    simp only [T, unscaleRayPosition, mem_preimage, smul_inv_smul₀ hL.ne', Prod.eta]
  have hbound := same_edge_volume (S := T) hT hc hC hd hd₁ hdc hM fun p x hx ↦ by
    obtain ⟨hp, a, ha, b, hb, h₁, h₂⟩ := h p (L • x) hx
    exact ⟨hp, a, ha, b, hb, by simpa only [inv_smul_smul₀ hL.ne'] using h₁,
      by simpa only [inv_smul_smul₀ hL.ne'] using h₂⟩
  rw [he, volume_unscaleRayPosition hL hT, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right hbound _

end SixBody

