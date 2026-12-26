module

public import SixBody.CoreComparison
public import SixBody.Occupation

/-! # Comparing a bounded interaction interval at fixed elapsed time -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set Finset SixBody
open FiveBodyGlobalMotion (grav force field)

variable {m : Label → ℝ} {D : Finset Label} {i₀ : Label}

/-- A normed error state for a delay. The internal positions have full weight
and the whole configuration is weighted by the size of the external force derivative. -/
def delayState (D : Finset Label) (i₀ : Label) (L : ℝ) (z : Phase) :
    ((i : D) → Space) × Config × Config :=
  (internalConfig D i₀ z.1, z.2, L⁻¹ ^ 3 • z.1)

private theorem delayState_deriv (D : Finset Label) (i₀ : Label) (L : ℝ)
    {q v a : ℝ → Config} {t : ℝ} (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (a t) t) :
    HasDerivAt (fun s ↦ delayState D i₀ L (q s, v s)) (delayState D i₀ L (v t, a t)) t := by
  have hd : HasDerivAt (fun s ↦ internalConfig D i₀ (q s)) (internalConfig D i₀ (v t)) t := by
    apply hasDerivAt_pi.mpr
    exact fun i ↦ ((hasDerivAt_pi.mp hq) i).fun_sub ((hasDerivAt_pi.mp hq) i₀)
  exact hd.prodMk (hv.prodMk (hq.fun_const_smul _))

private theorem delay_acceleration_difference (hm : ∀ i, 0 < m i)
    {q p : Config} {c f L : ℝ} (hc : 0 < c) (hf : 0 < f) (hL : 0 < L)
    (hindQ : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → c ≤ ‖q j - q i‖)
    (hindP : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → c ≤ ‖p j - p i‖)
    (hfarQ : ∀ i j, i ≠ j → (i ∉ D ∨ j ∉ D) → f * L ≤ ‖q j - q i‖)
    (hfarP : ∀ i j, i ≠ j → (i ∉ D ∨ j ∉ D) → f * L ≤ ‖p j - p i‖)
    {U : ℝ} (hU : 0 ≤ U)
    (hi : ‖internalConfig D i₀ q - internalConfig D i₀ p‖ ≤ U)
    (hx : L⁻¹ ^ 3 * ‖q - p‖ ≤ U) :
    ‖acceleration m q - acceleration m p‖ ≤
      (∑ j, m j) * (44 / c ^ 3 + 44 / f ^ 3) * U := by
  let R := (44 / c ^ 3 + 44 / f ^ 3) * U
  have hR : 0 ≤ R := by unfold R; positivity
  have hfield (i j : Label) :
      ‖grav (q j - q i) - grav (p j - p i)‖ ≤ R := by
    by_cases he : i = j
    · simpa only [he, sub_self, norm_zero] using hR
    by_cases hmem : i ∈ D ∧ j ∈ D
    · have heq : (q j - q i) - (p j - p i) =
          (internalConfig D i₀ q - internalConfig D i₀ p) ⟨j, hmem.2⟩ -
          (internalConfig D i₀ q - internalConfig D i₀ p) ⟨i, hmem.1⟩ := by
        simp only [internalConfig, Pi.sub_apply]
        abel
      have hl : ‖(q j - q i) - (p j - p i)‖ ≤ U + U := by
        rw [heq]
        exact (norm_sub_le _ _).trans (add_le_add
          ((norm_le_pi_norm _ _).trans hi) ((norm_le_pi_norm _ _).trans hi))
      refine (grav_lipschitz_away hc (hindP i hmem.1 j hmem.2 he) (hindQ i hmem.1 j hmem.2 he)).trans ?_
      calc
        _ ≤ (22 / c ^ 3) * (U + U) := mul_le_mul_of_nonneg_left hl (by positivity)
        _ = (44 / c ^ 3) * U := by ring
        _ ≤ R := by unfold R; rw [add_mul]; exact le_add_of_nonneg_right (by positivity)
    · have hn : i ∉ D ∨ j ∉ D := by
        by_cases hi : i ∈ D
        · exact Or.inr (fun hj ↦ hmem ⟨hi, hj⟩)
        · exact Or.inl hi
      have heq : (q j - q i) - (p j - p i) = (q - p) j - (q - p) i := by
        simp only [Pi.sub_apply]
        abel
      have hl : ‖(q j - q i) - (p j - p i)‖ ≤ ‖q - p‖ + ‖q - p‖ := by
        rw [heq]
        exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _))
      refine (grav_lipschitz_away (mul_pos hf hL) (hfarP i j he hn) (hfarQ i j he hn)).trans ?_
      calc
        _ ≤ (22 / (f * L) ^ 3) * (‖q - p‖ + ‖q - p‖) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
        _ = (44 / f ^ 3) * (L⁻¹ ^ 3 * ‖q - p‖) := by field_simp; ring
        _ ≤ (44 / f ^ 3) * U := mul_le_mul_of_nonneg_left hx (by positivity)
        _ ≤ R := by unfold R; rw [add_mul]; exact le_add_of_nonneg_left (by positivity)
  rw [acceleration_eq_force, acceleration_eq_force]
  have hsum : 0 ≤ (∑ j, m j) * R := by positivity [sum_nonneg (s := (univ : Finset Label)) fun j _ ↦ (hm j).le]
  have hnorm : ‖force m q - force m p‖ ≤ (∑ j, m j) * R := by
    rw [pi_norm_le_iff_of_nonneg hsum]
    intro i
    simp only [Pi.sub_apply, force, field, ← sum_sub_distrib, ← smul_sub]
    refine (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun j _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (hm j).le]
    exact mul_le_mul_of_nonneg_left (hfield i j) (hm j).le
  exact hnorm.trans_eq (by unfold R; ring)

set_option maxHeartbeats 350000 in
theorem delay_comparison (hm : ∀ i, 0 < m i) {i₀ : Label} {D : Finset Label}
    {c f T : ℝ} (hc : 0 < c) (hf : 0 < f) (hT : 0 ≤ T) :
    ∃ J ≥ (1 : ℝ),
      ∀ {L u : ℝ} {q p v w : ℝ → Config}, 1 ≤ L → u ∈ Icc 0 T →
      IsRegularOn m q v (Icc 0 u) → IsRegularOn m p w (Icc 0 u) →
      (∀ t ∈ Icc 0 u, ∀ i ∈ D, ∀ j ∈ D, i ≠ j →
        c ≤ ‖q t j - q t i‖ ∧ c ≤ ‖p t j - p t i‖) →
      (∀ t ∈ Icc 0 u, ∀ i j, i ≠ j → (i ∉ D ∨ j ∉ D) →
        f * L ≤ ‖q t j - q t i‖ ∧ f * L ≤ ‖p t j - p t i‖) →
      let E₀ := ‖delayState D i₀ L (q 0, v 0) - delayState D i₀ L (p 0, w 0)‖
      ‖internalConfig D i₀ (q u) - internalConfig D i₀ (p u)‖ ≤ J * E₀ ∧
      ‖v u - w u‖ ≤ J * E₀ ∧
      ‖(q u - p u) - (q 0 - p 0)‖ ≤ J * E₀ := by
  let B := max 2 ((∑ j, m j) * (44 / c ^ 3 + 44 / f ^ 3))
  have hB : 2 ≤ B := le_max_left _ _
  have hB₀ : 0 ≤ B := by linarith
  let C := Real.exp (B * T)
  have hC : 1 ≤ C := Real.one_le_exp (mul_nonneg hB₀ hT)
  let J := (1 + T) * C
  have hJ : C ≤ J := le_mul_of_one_le_left (zero_le_one.trans hC)
    (le_add_of_nonneg_right hT)
  refine ⟨J, hC.trans hJ, ?_⟩
  intro L u q p v w hL hu hq hp hinside hfar
  dsimp only
  let e := fun t ↦ delayState D i₀ L (q t, v t) - delayState D i₀ L (p t, w t)
  let e' := fun t ↦ delayState D i₀ L (v t, acceleration m (q t)) -
    delayState D i₀ L (w t, acceleration m (p t))
  have hder (t : ℝ) (ht : t ∈ Icc 0 u) : HasDerivAt e (e' t) t := by
    have hqD := delayState_deriv D i₀ L (q := q) (v := v)
      (a := fun s ↦ acceleration m (q s)) (hq t ht).2.1 (hq t ht).2.2
    have hpD := delayState_deriv D i₀ L (q := p) (v := w)
      (a := fun s ↦ acceleration m (p s)) (hp t ht).2.1 (hp t ht).2.2
    exact hqD.fun_sub hpD
  have hinfo (t : ℝ) :
      ‖internalConfig D i₀ (q t) - internalConfig D i₀ (p t)‖ ≤ ‖e t‖ ∧
      ‖v t - w t‖ ≤ ‖e t‖ ∧ L⁻¹ ^ 3 * ‖q t - p t‖ ≤ ‖e t‖ := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [e, delayState, Prod.fst_sub] using (norm_fst_le (e t))
    · simpa only [e, delayState, Prod.snd_sub, Prod.fst_sub] using
        (norm_fst_le (e t).2).trans (norm_snd_le (e t))
    · have hh := (norm_snd_le (e t).2).trans (norm_snd_le (e t))
      change ‖L⁻¹ ^ 3 • q t - L⁻¹ ^ 3 • p t‖ ≤ ‖e t‖ at hh
      rwa [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)] at hh
  have hbnd (t : ℝ) (ht : t ∈ Icc 0 u) : ‖e' t‖ ≤ B * ‖e t‖ := by
    have hslow := hinfo t
    have hacc := delay_acceleration_difference hm (i₀ := i₀) hc hf (by linarith : 0 < L)
      (fun i hi j hj hn ↦ (hinside t ht i hi j hj hn).1)
      (fun i hi j hj hn ↦ (hinside t ht i hi j hj hn).2)
      (fun i j hn he ↦ (hfar t ht i j hn he).1) (fun i j hn he ↦ (hfar t ht i j hn he).2)
      (norm_nonneg _) hslow.1 hslow.2.2
    rw [Prod.norm_def, max_le_iff]
    constructor
    · change ‖internalConfig D i₀ (v t) - internalConfig D i₀ (w t)‖ ≤ _
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB₀ (norm_nonneg _))).mpr
      intro i
      change ‖(v t i - v t i₀) - (w t i - w t i₀)‖ ≤ _
      rw [show (v t i - v t i₀) - (w t i - w t i₀) =
        (v t - w t) i - (v t - w t) i₀ by simp only [Pi.sub_apply]; abel]
      refine (norm_sub_le _ _).trans ((add_le_add
        ((norm_le_pi_norm _ _).trans hslow.2.1) ((norm_le_pi_norm _ _).trans hslow.2.1)).trans ?_)
      linarith only [mul_le_mul_of_nonneg_right hB (norm_nonneg (e t))]
    · rw [Prod.norm_def, max_le_iff]
      constructor
      · exact hacc.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      · change ‖L⁻¹ ^ 3 • v t - L⁻¹ ^ 3 • w t‖ ≤ _
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
        have h1 : L⁻¹ ≤ 1 := by rw [inv_le_one₀ (by linarith : 0 < L)]; exact hL
        have h3 := pow_le_one₀ (by positivity : 0 ≤ L⁻¹) h1 (n := 3)
        exact (mul_le_mul h3 hslow.2.1 (norm_nonneg _) zero_le_one).trans
          (by rw [one_mul]; exact le_mul_of_one_le_left (norm_nonneg _) (by linarith))
  have hnorm (t : ℝ) (ht : t ∈ Icc 0 u) : ‖e t‖ ≤ C * ‖e 0‖ := by
    have hh := norm_le_gronwallBound_of_norm_deriv_right_le
      (fun s hs ↦ (hder s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hder s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (δ := ‖e 0‖) (K := B) (ε := 0) le_rfl
      (fun s hs ↦ by simpa only [add_zero] using hbnd s (Ico_subset_Icc_self hs)) t ht
    rw [sub_zero, gronwallBound_of_K_ne_0 (by linarith : B ≠ 0), zero_div] at hh
    simp only [zero_mul, add_zero] at hh
    have htT := ht.2.trans hu.2
    exact hh.trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT hB₀)) (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hs := hinfo u
  refine ⟨hs.1.trans ((hnorm u ⟨hu.1, le_rfl⟩).trans
    (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))),
    hs.2.1.trans ((hnorm u ⟨hu.1, le_rfl⟩).trans
      (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))), ?_⟩
  have hpos (t : ℝ) (ht : t ∈ Icc 0 u) : HasDerivAt (fun t ↦ q t - p t) (v t - w t) t :=
    (hq t ht).2.1.fun_sub (hp t ht).2.1
  refine (norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht ↦ (hpos t ht).hasDerivWithinAt)
    (fun t ht ↦ (hinfo t).2.1.trans (hnorm t (Ico_subset_Icc_self ht))) u ⟨hu.1, le_rfl⟩).trans ?_
  rw [sub_zero]
  calc
    _ ≤ (C * ‖e 0‖) * T := mul_le_mul_of_nonneg_left hu.2 (by positivity [zero_le_one.trans hC])
    _ = (T * C) * ‖e 0‖ := by ring
    _ ≤ J * ‖e 0‖ := mul_le_mul_of_nonneg_right (by unfold J; rw [add_mul, one_mul]; exact le_add_of_nonneg_left (zero_le_one.trans hC)) (norm_nonneg _)

end TwoArrivals

