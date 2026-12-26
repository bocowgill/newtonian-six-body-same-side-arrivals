module

public import TwoArrivals.Leg

/-! # Conditional inverse comparison through a binary exchange -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody

/-- Two legs share the first terminal phase point. Their ordinary durations may
differ from those of a second trajectory, while the tick and delay parameters
of the comparison agree. -/
structure TwoLegs (m : Label → ℝ) (hm : ∀ i, 0 < m i) (I₁ I₂ : TripleLabels)
    (a₁ a₂ : Label) (c C σ f L A₁ A₂ K₁ K₂ u₁ u₂ : ℝ) where
  first : Leg m hm I₁ a₁ c C σ f L A₁ K₁ u₁
  second : Leg m hm I₂ a₂ c C σ f L A₂ K₂ u₂
  join : first.finish = second.start

theorem record_initial_le {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    {B : Finset Label} (hB : B.Nonempty) {a : Label} {e e' : Config} {R y : ℝ}
    (hB₀ : ∀ i ∈ B, e i = 0) (hDrift : ‖e' - e‖ ≤ R)
    (hy : ‖record m B a e'‖ ≤ y) : ‖e a‖ ≤ 2 * R + y := by
  have hh := exterior_position_from_record hm hB (e₀ := e) (e₁ := e) (e₂ := e')
    (P := 0) (Q := R) (R := 0) (by simp) hDrift
    (by rw [center_zero_of_zero B hB₀, norm_zero]) hy
  simpa only [zero_add, add_zero] using hh

set_option maxHeartbeats 950000 in
theorem exists_two_leg_conditional_bounds {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    (I₁ I₂ : TripleLabels) {a₁ a₂ : Label} (ha₁ : a₁ ∉ I₁.binary) (ha₂ : a₂ ∉ I₂.binary)
    (hMid : I₂.labels ⊆ insert a₁ I₁.binary)
    {c C σ : ℝ} (hc : 0 < c) (hC : 0 < C) (hσ : 0 < σ) :
    ∃ A₁ A₂ : ℝ, 1 ≤ A₁ ∧ 1 ≤ A₂ ∧
      ∀ {f T ρ : ℝ}, 0 < f → 0 ≤ T → 1 ≤ ρ →
      ∃ B ≥ (1 : ℝ), ∀ {L K₁ K₂ u₁ u₂}, 1 ≤ L →
      A₁ ≤ K₁ → L ≤ ρ * K₁ → K₁ ≤ ρ * L → u₁ ∈ Icc 0 T →
      A₂ ≤ K₂ → L ≤ ρ * K₂ → K₂ ≤ ρ * L → u₂ ∈ Icc 0 T →
      ∀ (F G : TwoLegs m hm I₁ I₂ a₁ a₂ c C σ f L A₁ A₂ K₁ K₂ u₁ u₂) {D : ℝ},
        F.first.start.2 = G.first.start.2 →
        (∀ i ∈ I₁.labels, F.first.start.1 i = G.first.start.1 i) →
        ‖F.first.start.1 - G.first.start.1‖ ≤ D →
        let e := F.first.start.1 - G.first.start.1
        let r₁ := ‖F.first.arrival - G.first.arrival‖
        let r₂ := ‖F.second.arrival - G.second.arrival‖
        ‖e a₁‖ ≤ B * (D / L + r₁) ∧ (r₁ = 0 → ‖e a₂‖ ≤ B * (D / L + r₂)) := by
  obtain ⟨A₁, hA₁, hFirst⟩ := exists_leg_estimates hm I₁ hc hC hσ
  obtain ⟨A₂, hA₂, hSecond⟩ := exists_leg_estimates hm I₂ hc hC hσ
  refine ⟨A₁, A₂, hA₁, hA₂, ?_⟩
  intro f T ρ hf hT hρ
  obtain ⟨H₁, hH₁, hLeg₁⟩ := hFirst hf hT hρ
  obtain ⟨H₂, hH₂, hLeg₂⟩ := hSecond hf hT hρ
  have hH₁₀ := zero_le_one.trans hH₁
  have hH₂₀ := zero_le_one.trans hH₂
  let M := 1 + 3 * H₁
  let B := 1 + 2 * (2 * H₁ + H₂ * M + H₂)
  have hM : 1 ≤ M := by unfold M; linarith
  have hM₀ := zero_le_one.trans hM
  have hB : 1 ≤ B := by
    unfold B
    linarith only [hH₁₀, hH₂₀, mul_nonneg hH₂₀ hM₀]
  refine ⟨B, hB, ?_⟩
  intro L K₁ K₂ u₁ u₂ hL hK₁ hLK₁ hK₁L hu₁ hK₂ hLK₂ hK₂L hu₂ F G D hvel hpos hD
  dsimp only
  let e := F.first.start.1 - G.first.start.1
  let e₁ := F.first.finish.1 - G.first.finish.1
  let e₂ := F.second.finish.1 - G.second.finish.1
  let r₁ := ‖F.first.arrival - G.first.arrival‖
  let r₂ := ‖F.second.arrival - G.second.arrival‖
  let S := D * L⁻¹ ^ 2
  have hD₀ := (norm_nonneg e).trans hD
  have hS₀ : 0 ≤ S := mul_nonneg hD₀ (sq_nonneg _)
  have hL₀ := zero_lt_one.trans_le hL
  have hSL : L * S = D / L := by
    unfold S
    field_simp
  have he (i : Label) (hi : i ∈ I₁.labels) : e i = 0 := by
    simp [e, hpos i hi]
  have hB₀ : ∀ i ∈ I₁.binary, e i = 0 := by
    intro i hi
    apply he
    simp only [TripleLabels.binary, TripleLabels.labels, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    tauto
  have hrel : RelativeError I₁.labels e 0 := by
    intro i hi j hj
    rw [he i hi, he j hj, sub_self, norm_zero]
  obtain ⟨hMove₁, hVel₁, hRel₁⟩ := hLeg₁ ha₁ hL hK₁ hLK₁ hK₁L hu₁ F.first G.first
    (by norm_num : 0 ≤ (0 : ℝ)) hrel (S := S) (by
      rw [hvel, sub_self, norm_zero, add_zero, zero_add]
      exact mul_le_mul_of_nonneg_right hD (sq_nonneg _))
  have hR₁ : ‖record m I₁.binary a₁ e₁‖ = r₁ := by
    unfold r₁ e₁
    rw [Leg.arrival, Leg.arrival, record_sub]
  have hR₂ : ‖record m I₂.binary a₂ e₂‖ = r₂ := by
    unfold r₂ e₂
    rw [Leg.arrival, Leg.arrival, record_sub]
  have hd : 0 ≤ D / L := div_nonneg hD₀ hL₀.le
  have hz₁ : ‖e a₁‖ ≤ B * (D / L + r₁) := by
    have hh := record_initial_le hm (PhaseFlight.binary_nonempty (I := I₁)) hB₀ hMove₁ hR₁.le
    change ‖e a₁‖ ≤ 2 * (H₁ * (L * S + r₁)) + r₁ at hh
    rw [hSL] at hh
    unfold B
    nlinarith only [hh, hd, norm_nonneg (F.first.arrival - G.first.arrival),
      mul_nonneg hH₂₀ hd, mul_nonneg hH₂₀ (norm_nonneg (F.first.arrival - G.first.arrival)),
      mul_nonneg (mul_nonneg hH₂₀ hM₀) hd,
      mul_nonneg (mul_nonneg hH₂₀ hM₀) (norm_nonneg (F.first.arrival - G.first.arrival)),
      mul_nonneg hH₁₀ hd, mul_nonneg hH₁₀ (norm_nonneg (F.first.arrival - G.first.arrival))]
  refine ⟨hz₁, ?_⟩
  intro hr
  change r₁ = 0 at hr
  change ‖e₁ - e‖ ≤ H₁ * (L * S + r₁) at hMove₁
  change ‖F.first.finish.2 - G.first.finish.2‖ ≤ H₁ * (S + r₁) at hVel₁
  rw [hr, add_zero, hSL] at hMove₁
  rw [hr, add_zero] at hVel₁
  have hAbs : ‖e₁‖ ≤ (1 + H₁) * D := by
    have hh := norm_add_le (e₁ - e) e
    rw [sub_add_cancel] at hh
    have hsmall : D / L ≤ D := div_le_self hD₀ hL
    nlinarith only [hh, hD, hMove₁, mul_le_mul_of_nonneg_left hsmall hH₁₀]
  have hE₂ : F.second.start.1 - G.second.start.1 = e₁ := by
    rw [← F.join, ← G.join]
  have hRel₂ : RelativeError I₂.labels (F.second.start.1 - G.second.start.1) (H₁ * S) := by
    rw [hE₂]
    exact (hRel₁ hr).mono hMid
  have hBudget : H₁ * S + ‖F.second.start.2 - G.second.start.2‖ +
      ‖F.second.start.1 - G.second.start.1‖ * L⁻¹ ^ 2 ≤ M * S := by
    have hVel₂ : ‖F.second.start.2 - G.second.start.2‖ ≤ H₁ * S := by
      rw [← F.join, ← G.join]
      exact hVel₁
    rw [hE₂]
    calc
      _ ≤ (H₁ * S + H₁ * S) + ((1 + H₁) * D) * L⁻¹ ^ 2 :=
        add_le_add (add_le_add le_rfl hVel₂) (mul_le_mul_of_nonneg_right hAbs (sq_nonneg L⁻¹))
      _ = M * S := by unfold S M; ring
  obtain ⟨hMove₂, _, _⟩ := hLeg₂ ha₂ hL hK₂ hLK₂ hK₂L hu₂ F.second G.second
    (mul_nonneg hH₁₀ hS₀) hRel₂ hBudget
  rw [hE₂, show L * (M * S) = M * (D / L) by rw [← hSL]; ring] at hMove₂
  change ‖e₂ - e₁‖ ≤ H₂ * (M * (D / L) + r₂) at hMove₂
  have hnet : ‖e₂ - e‖ ≤ H₂ * (M * (D / L) + r₂) + H₁ * (D / L) := by
    rw [show e₂ - e = (e₂ - e₁) + (e₁ - e) by abel]
    exact (norm_add_le _ _).trans (add_le_add hMove₂ hMove₁)
  -- Recover the exterior position relative to the initial, rather than the
  -- exchanged, binary. The exchanged binary's observation-time error is
  -- accounted for by the first arrival equation.
  have hCenter : ‖center m I₂.binary e‖ ≤ 2 * H₁ * (D / L) := by
    apply center_norm_le m hm _ (PhaseFlight.binary_nonempty (I := I₂))
    intro i hi
    have hi' : i ∈ I₂.labels := by
      simp only [TripleLabels.binary, TripleLabels.labels, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto
    rcases Finset.mem_insert.mp (hMid hi') with hit | hib
    · subst i
      have hbnd := record_initial_le hm (PhaseFlight.binary_nonempty (I := I₁)) hB₀ hMove₁ hR₁.le
      change ‖e a₁‖ ≤ 2 * (H₁ * (D / L)) + r₁ at hbnd
      rw [hr, add_zero] at hbnd
      exact hbnd.trans_eq (by ring)
    · rw [hB₀ _ hib, norm_zero]
      positivity
  have hfin := exterior_position_from_record hm (PhaseFlight.binary_nonempty (I := I₂))
    (e₀ := e) (e₁ := e) (e₂ := e₂) (P := 0) (by simp) hnet hCenter hR₂.le
  simp only [zero_add] at hfin
  unfold B
  have hr₂ := norm_nonneg (F.second.arrival - G.second.arrival)
  nlinarith only [hfin, hd, hr₂, mul_nonneg hH₁₀ hr₂, mul_nonneg hH₂₀ hd,
    mul_nonneg (mul_nonneg hH₂₀ hM₀) hr₂]

end TwoArrivals
