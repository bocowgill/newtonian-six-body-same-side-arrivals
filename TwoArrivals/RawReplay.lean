module

public import TwoArrivals.ShiftedTick

/-! # Encoding both fixed-delay flights from the original scaled trajectory -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody
open scoped NNReal

def scheduledSlice {m : Label → ℝ} {hm : ∀ i, 0 < m i} {I : Itinerary} {c C H σ A₁ A₂ : ℝ}
    (J : CutSchedule m hm I c C H σ A₁ A₂) (L f R : ℝ) (N : ℝ≥0) (k₁ k₂ : ℕ) : EventSlice :=
  ⟨c, C, σ, f, L, A₁, A₂, k₁, k₂, J.buffer, 2 * J.buffer + J.radius, 1, 2 * C * L, R, N⟩

set_option maxHeartbeats 1200000 in
theorem raw_path_observed {m : Label → ℝ} {hm : ∀ i, 0 < m i} {I : Itinerary}
    {c C H σ A₁ A₂ L : ℝ} (J : CutSchedule m hm I c C H σ A₁ A₂)
    (hc : 0 < c) (hC : 0 < C) (hσ : 0 < σ) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂)
    (hL : J.threshold ≤ L) {q v : ℝ → Config} {s₁ s₂ ζ f R : ℝ} {N : ℝ≥0}
    (hζ : ζ ∈ Icc (0 : ℝ) 1) (hs₁ : s₁ ∈ Icc (c * L) (C * L))
    (hs₂ : s₂ - s₁ ∈ Icc (c * L) (C * L))
    (hRaw₁ : regularFlight m q v I.first I.second I.departure I.target₁ c C H L 0 s₁)
    (hRaw₂ : regularFlight m q v I.nextFirst I.nextSecond I.nextDeparture I.target₂ c C H L s₁ s₂)
    (hReg : IsRegularOn m q v (Icc 0 s₂)) (hSpeed : ∀ t ∈ Icc 0 s₂, ‖v t‖ ≤ C)
    (hSep : ∀ t ∈ Icc 0 s₂, ∀ i j, i ≠ j → c ≤ ‖q t j - q t i‖)
    (hRange : ∀ t ∈ Icc 0 s₂, ‖(q t, v t)‖ ≤ R)
    (hLips : ∀ t ∈ Icc 0 s₂, ‖(2 * C * L) • ((v t, acceleration m (q t)) : Phase)‖ ≤ (N : ℝ))
    (hDelay : f * L + 2 * C * (2 * J.buffer + J.radius) ≤ σ * (L / J.ratio)) :
    ∃ k₁ k₂ : ℕ, A₁ ≤ k₁ ∧ A₂ ≤ k₂ ∧
      L ≤ J.ratio * k₁ ∧ L ≤ J.ratio * k₂ ∧ (k₁ : ℝ) ≤ J.ratio * L ∧ (k₂ : ℝ) ≤ J.ratio * L ∧
      ∃ b₁ b₂ : ℝ, b₁ ∈ Icc (ζ + J.buffer) (s₁ - J.buffer) ∧
        b₂ ∈ Icc (b₁ + (2 * J.buffer + J.radius)) (s₂ - J.buffer) ∧
        s₁ - b₁ ≤ J.buffer + J.radius ∧ s₂ - b₂ ≤ J.buffer + J.radius ∧
        ((q ζ, v ζ), record m I.firstLeg.binary I.target₁ (q b₁),
          record m I.secondLeg.binary I.target₂ (q b₂)) ∈
            (scheduledSlice J L f R N k₁ k₂).observations m I := by
  obtain ⟨F, ⟨G⟩⟩ := choose_both_scheduled_cuts J hc hC hσ hA₁ hA₂ hL hζ hs₁ hs₂
    hRaw₁ hRaw₂ hReg hSpeed
  let b₁ := F.time
  let b₂ := G.time
  let u := 2 * J.buffer + J.radius
  let τ := b₂ - ζ
  let E := scheduledSlice J L f R N F.tick G.tick
  have hB₀ : 0 ≤ J.buffer := zero_le_one.trans J.nearBuffer
  have hr : 0 < rateLower c C := by unfold rateLower; positivity
  have hRad : 0 ≤ J.radius := (inv_nonneg.mpr hr.le).trans J.firstRate
  have hu : 0 ≤ u := by unfold u; positivity
  have h₁ : ζ + J.buffer ≤ b₁ := F.time_mem.1
  have h₂ : b₁ + u ≤ b₂ := G.time_mem.1
  have hb₁ : b₁ ≤ s₁ - J.buffer := F.time_mem.2
  have hb₂ : b₂ ≤ s₂ - J.buffer := G.time_mem.2
  have hs₁₂ : s₁ ≤ s₂ := by linarith [hs₂.1, mul_nonneg hc.le (zero_le_one.trans (J.scaleLower.trans hL))]
  have hτ : τ ∈ Icc (1 : ℝ) (2 * C * L) :=
    ⟨by unfold τ; linarith [h₁, h₂, hu, J.nearBuffer],
      by unfold τ; linarith [hb₂, hζ.1, hB₀, hs₁.2, hs₂.2]⟩
  have hτ₀ := zero_lt_one.trans_le hτ.1
  have hOn (t : ℝ) (ht : t ∈ Icc 0 τ) : ζ + t ∈ Icc 0 s₂ :=
    ⟨add_nonneg hζ.1 ht.1, by unfold τ at ht; linarith [ht.2, hb₂, hB₀]⟩
  have hregShift : IsRegularOn m (fun t ↦ q (ζ + t)) (fun t ↦ v (ζ + t)) (Icc 0 τ) :=
    time_translate_regular (fun t ht ↦ hReg t ⟨hζ.1.trans ht.1, by unfold τ at ht; linarith [ht.2, hb₂, hB₀]⟩)
  have h₁Gap (t : ℝ) (ht : t ∈ Icc ζ (ζ + J.buffer)) :
      ∀ i j, i ≠ j → (i ∉ I.firstLeg.labels ∨ j ∉ I.firstLeg.labels) →
      f * L ≤ ‖q t j - q t i‖ := by
    have hsub : Icc ζ (ζ + J.buffer) ⊆ Icc 0 s₂ :=
      Icc_subset_Icc hζ.1 (by linarith [h₁, hb₁, hs₁₂, hB₀])
    apply launch_gap_from_endpoint (fun t ht ↦ hReg t (hsub ht))
      (fun t ht ↦ hSpeed t (hsub ht)) ⟨by linarith, le_rfl⟩ (F.gap_at_start hσ.le (zero_le_one.trans hA₁)) _ t ht
    have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀' (zero_lt_one.trans_le J.ratio_one)).mpr
      F.lower_length) hσ.le
    change f * L + 2 * C * (ζ + J.buffer - ζ) ≤ σ * (F.tick : ℝ)
    nlinarith only [hh, hDelay, mul_nonneg hC.le (add_nonneg hB₀ hRad)]
  have h₂Gap (t : ℝ) (ht : t ∈ Icc b₁ (b₁ + u)) :
      ∀ i j, i ≠ j → (i ∉ I.secondLeg.labels ∨ j ∉ I.secondLeg.labels) →
      f * L ≤ ‖q t j - q t i‖ := by
    have hsub : Icc b₁ (b₁ + u) ⊆ Icc 0 s₂ :=
      Icc_subset_Icc ((add_nonneg hζ.1 hB₀).trans h₁) (by linarith [h₂, hb₂, hB₀])
    have hBase := F.gap_at_end hσ.le (zero_le_one.trans hA₁)
    rw [I.firstLeg_arrival, ← I.secondLeg_labels] at hBase
    apply launch_gap_from_endpoint (fun t ht ↦ hReg t (hsub ht))
      (fun t ht ↦ hSpeed t (hsub ht)) ⟨le_rfl, by linarith⟩ hBase _ t ht
    have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀' (zero_lt_one.trans_le J.ratio_one)).mpr
      F.lower_length) hσ.le
    rw [add_sub_cancel_left]
    exact hDelay.trans hh
  have hk₁ := F.physicalTickCondition (H := H) (lo := 0) (hi := s₁)
    (by linarith [J.insideFlight, hζ.1]) (sub_le_sub_left J.insideFlight _) hRaw₁
  have hStart₂ : s₁ + H ≤ b₁ + u := by
    have hTail := F.tail.trans J.firstRate
    unfold b₁ u
    linarith [J.insideFlight]
  have hk₂ := G.physicalTickCondition hStart₂ (sub_le_sub_left J.insideFlight _) hRaw₂
  refine ⟨F.tick, G.tick, F.above_cutoff, G.above_cutoff, F.lower_length, G.lower_length,
    F.upper_length, G.upper_length, b₁, b₂, F.time_mem, G.time_mem,
    by linarith [F.tail.trans J.firstRate], by linarith [G.tail.trans J.firstRate], ?_⟩
  have ht₂ : b₁ - ζ + u ≤ τ := by unfold τ; linarith
  have hObs := E.encode_replay hm I (q := fun t ↦ q (ζ + t)) (v := fun t ↦ v (ζ + t))
    (b := b₁ - ζ) (τ := τ) hc hτ₀ hτ hB₀ (by change J.buffer ≤ b₁ - ζ; linarith)
    hu ht₂ hregShift (fun s hs ↦ hSpeed _ (hOn s hs)) (fun s hs ↦ hSep _ (hOn s hs))
    (fun s hs ↦ hRange _ (hOn s hs)) ?_ ?_ ?_ ?_ ?_
  · simpa only [add_zero, add_sub_cancel, τ] using hObs
  · intro s hs
    rw [norm_smul, Real.norm_of_nonneg hτ₀.le]
    have h := hLips _ (hOn s hs)
    rw [norm_smul, Real.norm_of_nonneg (hτ₀.le.trans hτ.2)] at h
    exact (mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg _)).trans h
  · intro t ht
    change t ∈ Icc 0 J.buffer at ht
    exact h₁Gap (ζ + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro t ht
    change t ∈ Icc (b₁ - ζ) (b₁ - ζ + u) at ht
    exact h₂Gap (ζ + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · have hk := physicalTickCondition_shift (ζ := ζ) hk₁
    rw [show ζ + J.buffer - ζ = J.buffer by ring] at hk
    exact hk
  · have hk := physicalTickCondition_shift (ζ := ζ) hk₂
    change physicalTickCondition m hm I.secondLeg I.target₂ _ _ c C σ A₂ G.tick (b₁ - ζ + u) τ
    rw [show b₁ - ζ + u = b₁ + u - ζ by ring]
    exact hk

end TwoArrivals
