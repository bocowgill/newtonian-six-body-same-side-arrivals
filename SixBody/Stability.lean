module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.Tactic

/-!
# An integrable comparison bound for long flights

The endpoint of the interval is unrestricted. The coefficient of the error is made
small by starting the comparison after a fixed interval.
-/

@[expose] public section

namespace SixBody

open MeasureTheory Set intervalIntegral

theorem inverse_square_integral {A t : ℝ} (hA : 0 < A) (ht : 0 ≤ t) :
    (∫ s in 0..t, (A + s)⁻¹ ^ 2) = A⁻¹ - (A + t)⁻¹ := by
  rw [show A⁻¹ - (A + t)⁻¹ = -(A + t)⁻¹ - (-(A + 0)⁻¹) by ring_nf]
  apply integral_eq_sub_of_hasDerivAt (f := fun s ↦ -(A + s)⁻¹)
  · rw [uIcc_of_le ht]
    intro s hs
    have hn : A + s ≠ 0 := by linarith [hs.1]
    have hd := (((hasDerivAt_const s A).fun_add (hasDerivAt_id' s)).inv hn).neg
    convert hd using 1
    simp [inv_pow, neg_div]
  · apply ContinuousOn.intervalIntegrable_of_Icc ht
    apply ContinuousOn.pow
    apply ContinuousOn.inv₀ (continuous_const.add continuous_id).continuousOn
    intro s hs
    change A + s ≠ 0
    linarith [hs.1]

/-- Absorption for a nonnegative error with an integrable inverse-square coefficient.
All constants are independent of the upper limit of integration. -/
theorem stability_of_integrable_kernel {E : ℝ → ℝ} {A S B κ : ℝ}
    (hA : 0 < A) (hS : 0 ≤ S) (hκ : 0 ≤ κ) (hsmall : 2 * κ ≤ A)
    (hE : ContinuousOn E (Icc 0 S)) (hE₀ : ∀ t ∈ Icc 0 S, 0 ≤ E t)
    (h : ∀ t ∈ Icc 0 S,
      E t ≤ B + ∫ s in 0..t, (κ * (A + s)⁻¹ ^ 2) * E s) :
    ∀ t ∈ Icc 0 S, E t ≤ 2 * B := by
  obtain ⟨x, hx, hxmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hS) hE
  have hm : 0 ≤ E x := hE₀ x hx
  have hk : ContinuousOn (fun s : ℝ ↦ (A + s)⁻¹ ^ 2) (Icc 0 x) := by
    apply ContinuousOn.pow
    apply ContinuousOn.inv₀ (continuous_const.add continuous_id).continuousOn
    intro s hs
    change A + s ≠ 0
    linarith [hs.1]
  have hInt : (∫ s in 0..x, (κ * (A + s)⁻¹ ^ 2) * E s) ≤ (κ * (1 / A)) * E x := by
    calc
      _ ≤ ∫ s in 0..x, (κ * (A + s)⁻¹ ^ 2) * E x := by
        apply integral_mono_on hx.1
        · apply ContinuousOn.intervalIntegrable_of_Icc hx.1
          exact (continuousOn_const.mul hk).mul (hE.mono (Icc_subset_Icc_right hx.2))
        · apply ContinuousOn.intervalIntegrable_of_Icc hx.1
          exact (continuousOn_const.mul hk).mul continuousOn_const
        · intro s hs
          exact mul_le_mul_of_nonneg_left (hxmax (Icc_subset_Icc_right hx.2 hs)) (by positivity)
      _ ≤ _ := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
          inverse_square_integral hA hx.1]
        gcongr
        rw [one_div]
        exact sub_le_self _ (inv_nonneg.mpr (add_nonneg hA.le hx.1))
  have hhalf : κ * (1 / A) ≤ 1 / 2 := by
    rw [mul_one_div]
    exact (div_le_iff₀ hA).mpr (by linarith)
  have hbound : E x ≤ 2 * B := by
    have hvalue := h x hx
    have habs := mul_le_mul_of_nonneg_right hhalf hm
    linarith
  exact fun t ht ↦ (hxmax ht).trans hbound

section Coupled

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Long-flight comparison when a difference of positions is the time integral of a bounded
multiple of the difference of slow states and relative velocities. -/
theorem coupled_stability {D D' : ℝ → E} {Y Y' : ℝ → F}
    {A S k g ε : ℝ} (hA : 0 < A) (hS : 0 ≤ S) (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hε : 0 ≤ ε) (hsmall : 2 * k * (1 + g) ≤ A)
    (hD : ∀ t ∈ Icc 0 S, HasDerivAt D (D' t) t)
    (hY : ∀ t ∈ Icc 0 S, HasDerivAt Y (Y' t) t)
    (hy : ∀ t ∈ Icc 0 S, ‖Y' t‖ ≤ g * ‖D t‖)
    (hd : ∀ t ∈ Icc 0 S,
      ‖D' t‖ ≤ k * (A + t)⁻¹ ^ 2 * ‖D t‖ + k * (A + t)⁻¹ ^ 3 * ‖Y t‖ + ε) :
    ∀ t ∈ Icc 0 S, ‖D t‖ ≤ 2 * (‖D 0‖ + k * ‖Y 0‖ / A ^ 2 + ε * S) := by
  let E₀ := fun t ↦ ‖D t‖
  have hcont : ContinuousOn E₀ (Icc 0 S) :=
    (fun t ht ↦ (hD t ht).continuousAt.continuousWithinAt.norm)
  obtain ⟨q, hq, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hS) hcont
  let M := ‖D q‖
  have hM : 0 ≤ M := norm_nonneg _
  have hmax' : ∀ t ∈ Icc 0 S, ‖D t‖ ≤ M := fun t ht ↦ hmax ht
  have hpos : ∀ t ∈ Icc 0 S, ‖Y t‖ ≤ ‖Y 0‖ + (g * M) * t := by
    intro t ht
    have ho : ∀ a ∈ Icc 0 t, HasDerivWithinAt Y (Y' a) (Icc 0 t) a :=
      fun s hs ↦ (hY s (Icc_subset_Icc_right ht.2 hs)).hasDerivWithinAt
    have hh := norm_image_sub_le_of_norm_deriv_le_segment' ho
      (fun u hu ↦ (hy u (Icc_subset_Icc_right ht.2 (Ico_subset_Icc_self hu))).trans
        (mul_le_mul_of_nonneg_left
          (hmax' u (Icc_subset_Icc_right ht.2 (Ico_subset_Icc_self hu))) hg))
      t ⟨ht.1, le_rfl⟩
    linarith [norm_sub_norm_le (Y t) (Y 0)]
  let B : ℝ := k * ((1 + g) * M + ‖Y 0‖ / A)
  have hB : 0 ≤ B := by unfold B; positivity
  have hkernel : ∀ t ∈ Icc 0 S, ‖D' t‖ ≤ B * (A + t)⁻¹ ^ 2 + ε := by
    intro t ht
    have hs : 0 < A + t := add_pos_of_pos_of_nonneg hA ht.1
    have hy' : (A + t)⁻¹ * ‖Y t‖ ≤ ‖Y 0‖ / A + g * M := by
      have hy₀ := mul_le_mul_of_nonneg_left (hpos t ht) (inv_nonneg.mpr hs.le)
      rw [mul_add] at hy₀
      refine hy₀.trans (add_le_add ?_ ?_)
      · rw [mul_comm, ← div_eq_mul_inv]
        gcongr
        exact le_add_of_nonneg_right ht.1
      · have h := (div_le_one hs).mpr (le_add_of_nonneg_left hA.le)
        rw [mul_left_comm, mul_comm (A + t)⁻¹ t, ← div_eq_mul_inv]
        exact mul_le_of_le_one_right (mul_nonneg hg hM) h
    calc
      _ ≤ k * (A + t)⁻¹ ^ 2 * ‖D t‖ + k * (A + t)⁻¹ ^ 3 * ‖Y t‖ + ε := hd t ht
      _ = k * (A + t)⁻¹ ^ 2 * (‖D t‖ + (A + t)⁻¹ * ‖Y t‖) + ε := by ring
      _ ≤ k * (A + t)⁻¹ ^ 2 * (M + (‖Y 0‖ / A + g * M)) + ε := by
        gcongr
        exact hmax' t ht
      _ = B * (A + t)⁻¹ ^ 2 + ε := by unfold B; ring
  have hsub : Icc (0 : ℝ) q ⊆ Icc 0 S := Icc_subset_Icc_right hq.2
  have hdiff : ‖D q - D 0‖ ≤ ∫ t in 0..q, (B * (A + t)⁻¹ ^ 2 + ε) := by
    apply norm_sub_le_integral_of_norm_deriv_le_of_le hq.1
    · exact fun t ht ↦ (hD t (hsub ht)).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hD t (hsub (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
    · exact Filter.Eventually.of_forall fun t ht ↦ by
        have hmem := hsub (Ioo_subset_Icc_self ht)
        rw [(hD t hmem).deriv]
        exact hkernel t hmem
    · apply ContinuousOn.intervalIntegrable_of_Icc hq.1
      unfold B
      apply ContinuousOn.add _ continuousOn_const
      apply continuousOn_const.mul
      apply ContinuousOn.pow
      apply ContinuousOn.inv₀ (continuous_const.add continuous_id).continuousOn
      intro t ht
      change A + t ≠ 0
      linarith [ht.1]
  have hki : IntervalIntegrable (fun t : ℝ ↦ (A + t)⁻¹ ^ 2) volume 0 q := by
    apply ContinuousOn.intervalIntegrable_of_Icc hq.1
    apply ContinuousOn.pow
    apply ContinuousOn.inv₀ (continuous_const.add continuous_id).continuousOn
    intro t ht
    change A + t ≠ 0
    linarith [ht.1]
  have hMass : M ≤ ‖D 0‖ + B / A + ε * S := by
    rw [intervalIntegral.integral_add (hki.const_mul B) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, inverse_square_integral hA hq.1,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm q ε] at hdiff
    have hs := mul_le_mul_of_nonneg_left (sub_le_self A⁻¹
      (inv_nonneg.mpr (add_nonneg hA.le hq.1))) hB
    have hs' := mul_le_mul_of_nonneg_left hq.2 hε
    rw [← div_eq_mul_inv] at hs
    linarith [norm_sub_norm_le (D q) (D 0)]
  have hr : k * (1 + g) / A ≤ 1 / 2 := (div_le_iff₀ hA).mpr (by linarith)
  have hMM := mul_le_mul_of_nonneg_right hr hM
  have hrewrite : B / A = (k * (1 + g) / A) * M + k * ‖Y 0‖ / A ^ 2 := by
    unfold B
    field_simp
  rw [hrewrite] at hMass
  exact fun t ht ↦ (hmax' t ht).trans (by linarith)

end Coupled

end SixBody
