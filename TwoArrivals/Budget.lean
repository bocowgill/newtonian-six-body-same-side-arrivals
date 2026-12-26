module

public import TwoArrivals.WindowVolume
public import SixBody.ScaleCount

/-! # The snapshot and occupation exponents -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set Metric MeasureTheory SixBody
open scoped ENNReal

def box (r : ℝ) : Set Space := closedBall 0 r

def replayPrefixBox (A W C U Y : ℝ) : Set (Fixed × Space × Space) :=
  (siteBox (A * W ^ 2) (A / W) ×ˢ ((box C ×ˢ box C) ×ˢ closedBall 0 U)) ×ˢ (box Y ×ˢ box Y)

private theorem box_volume {r : ℝ} (hr : 0 ≤ r) :
    volume (box r) ≤ ENNReal.ofReal (8 * r ^ 3) :=
  FiveBodyGlobalMotion.volume_bounded hr _ (fun _ hx ↦ by simpa only [box, mem_closedBall, dist_zero_right] using hx)

set_option synthInstance.maxSize 512 in
theorem replayPrefixBox_volume {A W C U Y : ℝ}
    (hA : 0 ≤ A) (hW : 0 < W) (hC : 0 ≤ C) (hU : 0 ≤ U) (hY : 0 ≤ Y) :
    volume (replayPrefixBox A W C U Y) ≤
      ENNReal.ofReal (64 * A ^ 6 * (8 * C ^ 3) ^ 2 * (8 * U ^ 3) ^ 4 * (8 * Y ^ 3) ^ 2 * W ^ 3) := by
  have hSite := siteBox_volume (show 0 ≤ A * W ^ 2 by positivity) (show 0 ≤ A / W by positivity)
  have hUvol : volume (closedBall (0 : Fin 4 → Space) U) ≤ ENNReal.ofReal ((8 * U ^ 3) ^ 4) := by
    rw [volume_pi_closedBall _ hU]
    simp only [Pi.zero_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left' (box_volume hU) _
  unfold replayPrefixBox
  simp only [Measure.volume_eq_prod, Measure.prod_prod]
  refine (mul_le_mul' (mul_le_mul' hSite (mul_le_mul' (mul_le_mul' (box_volume hC) (box_volume hC)) hUvol))
    (mul_le_mul' (box_volume hY) (box_volume hY))).trans_eq ?_
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem occupation_scale_exponent {W L B : ℝ} (hW : 0 < W) (hL : 0 ≤ L)
    (h : L ≤ B * W ^ 3) : W ^ 3 * (W⁻¹ ^ 18 * W ^ 5 * L ^ 3) ≤ B ^ 3 / W := by
  calc
    _ = L ^ 3 / W ^ 10 := by field_simp
    _ ≤ (B * W ^ 3) ^ 3 / W ^ 10 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hL h 3) (by positivity)
    _ = B ^ 3 / W := by field_simp

end TwoArrivals
