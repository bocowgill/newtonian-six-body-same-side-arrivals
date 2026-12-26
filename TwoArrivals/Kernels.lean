module

public import SixBody.Stability

/-! # Inverse-distance kernels on a flight -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set MeasureTheory intervalIntegral

def outKernel (a t : ℝ) : ℝ := (a + t)⁻¹

def inKernel (a k t : ℝ) : ℝ := (a + (k - t))⁻¹

theorem outKernel_nonneg {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    0 ≤ outKernel a t := by unfold outKernel; positivity

theorem inKernel_nonneg {a k t : ℝ} (ha : 0 < a) (ht : t ≤ k) :
    0 ≤ inKernel a k t := by
  exact inv_nonneg.mpr (add_nonneg ha.le (sub_nonneg.mpr ht))

theorem outKernel_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    outKernel a t ≤ a⁻¹ :=
  (inv_le_inv₀ (add_pos_of_pos_of_nonneg ha ht) ha).mpr (le_add_of_nonneg_right ht)

theorem inKernel_le {a k t : ℝ} (ha : 0 < a) (ht : t ≤ k) :
    inKernel a k t ≤ a⁻¹ :=
  (inv_le_inv₀ (add_pos_of_pos_of_nonneg ha (sub_nonneg.mpr ht)) ha).mpr
    (le_add_of_nonneg_right (sub_nonneg.mpr ht))

theorem inKernel_mono {a k s t : ℝ} (ha : 0 < a) (hst : s ≤ t) (htk : t ≤ k) :
    inKernel a k s ≤ inKernel a k t := by
  exact (inv_le_inv₀ (show 0 < a + (k - s) by linarith)
    (show 0 < a + (k - t) by linarith)).mpr (by linarith)

theorem outKernel_continuousOn {a k : ℝ} (ha : 0 < a) :
    ContinuousOn (outKernel a) (Icc 0 k) := by
  apply ((continuous_const.add continuous_id).continuousOn.inv₀)
  intro t ht
  exact (add_pos_of_pos_of_nonneg ha ht.1).ne'

theorem inKernel_continuousOn {a k : ℝ} (ha : 0 < a) :
    ContinuousOn (inKernel a k) (Icc 0 k) := by
  apply ((continuous_const.add (continuous_const.sub continuous_id)).continuousOn.inv₀)
  intro t ht
  exact (add_pos_of_pos_of_nonneg ha (sub_nonneg.mpr ht.2)).ne'

theorem mul_outKernel_le_one {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    t * outKernel a t ≤ 1 := by
  rw [outKernel, ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left ha.le)

theorem sub_mul_inKernel_le_one {a k t : ℝ} (ha : 0 < a) (ht : t ≤ k) :
    (k - t) * inKernel a k t ≤ 1 := by
  rw [inKernel, ← div_eq_mul_inv]
  exact (div_le_one (by positivity [sub_nonneg.mpr ht])).mpr (le_add_of_nonneg_left ha.le)

theorem integral_out_sq_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    (∫ u in 0..t, outKernel a u ^ 2) ≤ a⁻¹ := by
  rw [show (∫ u in 0..t, outKernel a u ^ 2) = a⁻¹ - (a + t)⁻¹
    from SixBody.inverse_square_integral ha ht]
  exact sub_le_self _ (inv_nonneg.mpr (add_nonneg ha.le ht))

theorem integral_in_sq {a k s t : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ k) :
    (∫ u in s..t, inKernel a k u ^ 2) = inKernel a k t - inKernel a k s := by
  apply integral_eq_sub_of_hasDerivAt (f := inKernel a k)
  · rw [uIcc_of_le hst]
    intro u hu
    have hn : a + (k - u) ≠ 0 := by linarith [hu.2]
    have hd := ((hasDerivAt_const u a).fun_add ((hasDerivAt_const u k).fun_sub
      (hasDerivAt_id' u))).inv hn
    convert hd using 1
    · rfl
    · simp only [inKernel, zero_add, zero_sub, neg_neg, one_div, inv_pow]
  · exact ((inKernel_continuousOn ha).mono (Icc_subset_Icc hs ht)).pow 2
      |>.intervalIntegrable_of_Icc hst

theorem integral_in_sq_le {a k s t : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ k) :
    (∫ u in s..t, inKernel a k u ^ 2) ≤ inKernel a k t := by
  rw [integral_in_sq ha hs hst ht]
  exact sub_le_self _ (inKernel_nonneg ha (hst.trans ht))

theorem integral_out_cube_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    (∫ u in 0..t, outKernel a u ^ 3) ≤ a⁻¹ ^ 2 := by
  have hc := outKernel_continuousOn (k := t) ha
  calc
    _ ≤ ∫ u in 0..t, a⁻¹ * outKernel a u ^ 2 := by
      refine integral_mono_on ht ((hc.pow 3).intervalIntegrable_of_Icc ht)
        ((continuousOn_const.mul (hc.pow 2)).intervalIntegrable_of_Icc ht) fun u hu ↦ ?_
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right (outKernel_le ha hu.1) (sq_nonneg _)
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul, pow_two]
      exact mul_le_mul_of_nonneg_left (integral_out_sq_le ha ht) (inv_nonneg.mpr ha.le)

theorem integral_in_cube_le {a k t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (htk : t ≤ k) :
    (∫ u in 0..t, inKernel a k u ^ 3) ≤ inKernel a k t ^ 2 := by
  have hc := (inKernel_continuousOn ha).mono (Icc_subset_Icc_right htk)
  calc
    _ ≤ ∫ u in 0..t, inKernel a k t * inKernel a k u ^ 2 := by
      refine integral_mono_on ht ((hc.pow 3).intervalIntegrable_of_Icc ht)
        ((continuousOn_const.mul (hc.pow 2)).intervalIntegrable_of_Icc ht) fun u hu ↦ ?_
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right (inKernel_mono ha hu.2 htk) (sq_nonneg _)
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul, pow_two]
      exact mul_le_mul_of_nonneg_left (integral_in_sq_le ha le_rfl ht htk) (inKernel_nonneg ha htk)

end TwoArrivals

