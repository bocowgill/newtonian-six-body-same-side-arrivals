module

public import TwoArrivals.EventBounds

/-! # From normalized conserved quantities and ordinary geometry to chart bounds -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set Metric Finset SixBody
open FiveBodyGlobalMotion (spin norm_spin_le totalSpin)

theorem snapshotConstraint_of_geometry {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : Itinerary)
    {A W C D Y L : ℝ} (hA : 0 ≤ A) (hW : 0 < W) (hC : 0 ≤ C) {z : Phase} {y₁ y₂ : Space}
    (hcenterQ : ‖center m univ z.1‖ ≤ A * W ^ 2)
    (hcenterV : ‖center m univ z.2‖ ≤ A / W)
    (hspin : ‖totalSpin m z.1 z.2‖ ≤ A * W)
    (hInternal : ‖z.1 I.second - z.1 I.first‖ ≤ C ∧ ‖z.1 I.departure - z.1 I.first‖ ≤ C)
    (hVel : ∀ i, ‖z.2 i‖ ≤ C)
    (hExterior : ∀ i, ‖z.1 i - z.1 I.first‖ ≤ D * L)
    (hY₁ : ‖y₁‖ ≤ Y) (hY₂ : ‖y₂‖ ≤ Y) :
    snapshotConstraint m I A W C (2 * C) D (A + (∑ i, m i) * A ^ 2) Y L
      (replayChart m hm I z, y₁, y₂) := by
  let p := replayChart m hm I z
  have hCen : ‖center m univ z.2‖ ≤ C := center_norm_le m hm _ univ_nonempty fun i _ ↦ hVel i
  have hRelVel (i : Label) : ‖z.2 i - center m univ z.2‖ ≤ 2 * C :=
    (norm_sub_le _ _).trans ((add_le_add (hVel _) hCen).trans_eq (by ring))
  have hV₀ : ‖p.1.1.2.2‖ ≤ 2 * C := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    exact hRelVel (I.order (Fin.succ i.castSucc))
  have hSite : p.1.1.1 ∈ siteBox (A * W ^ 2) (A / W) := by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      exact hcenterQ
    · rw [mem_closedBall, dist_zero_right]
      exact hcenterV
  have hPrefix : (p.1.1, y₁, y₂) ∈ replayPrefixBox A W C (2 * C) Y := by
    refine ⟨⟨hSite, ⟨⟨?_, ?_⟩, ?_⟩⟩, ⟨?_, ?_⟩⟩
    · rw [box, mem_closedBall, dist_zero_right]
      exact hInternal.1
    · rw [box, mem_closedBall, dist_zero_right]
      exact hInternal.2
    · rwa [mem_closedBall, dist_zero_right]
    · rwa [box, mem_closedBall, dist_zero_right]
    · rwa [box, mem_closedBall, dist_zero_right]
  have hSum : 0 ≤ ∑ i, m i := sum_nonneg fun i _ ↦ (hm i).le
  have hSpinTerm :
      ‖(∑ i, m i) • spin (center m univ z.1) (center m univ z.2)‖ ≤
        (∑ i, m i) * A ^ 2 * W := by
    rw [norm_smul, Real.norm_of_nonneg hSum]
    refine (mul_le_mul_of_nonneg_left ((norm_spin_le _ _).trans
      (mul_le_mul hcenterQ hcenterV (norm_nonneg _) (by positivity))) hSum).trans_eq ?_
    field_simp
  have htSpin :
      ‖spinShift m I p + m I.last • spin p.1.2.2 p.1.2.1‖ ≤
        (A + (∑ i, m i) * A ^ 2) * W := by
    have hEq := relativeSpin_eq_chart hm I z
    change (∑ i : Label, m i • spin (anchor I z.1 i) (z.2 i - center m univ z.2)) = _ at hEq
    rw [totalSpin_about_anchor hm I z] at hEq
    change ‖_‖ ≤ _
    unfold spinShift
    rw [← hEq]
    exact (norm_sub_le _ _).trans ((add_le_add hspin hSpinTerm).trans_eq (by ring))
  obtain ⟨hp₁, hp₂, hp₀⟩ := replayChart_at_arrivals m hm I z
  refine ⟨hPrefix, hRelVel I.last, ?_, ?_, ?_, htSpin⟩
  · change ‖(replayChart m hm I z).1.2.2‖ ≤ _
    rw [hp₀, anchor_apply]
    exact hExterior I.last
  · change ‖(replayChart m hm I z).2.1‖ ≤ _
    rw [hp₁, anchor_apply]
    exact hExterior I.target₁
  · change ‖(replayChart m hm I z).2.2‖ ≤ _
    rw [hp₂, anchor_apply]
    exact hExterior I.target₂

end TwoArrivals
