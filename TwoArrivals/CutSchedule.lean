module

public import TwoArrivals.DelayGeometry

/-! # A shared schedule for both bounded launch intervals -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody

/-- A launch occurs a fixed time after an observation or a preceding tick. The
terminal buffer is large enough for the phase and particle-separation tests. -/
structure CutSchedule (m : Label → ℝ) (hm : ∀ i, 0 < m i) (I : Itinerary)
    (c C H σ A₁ A₂ : ℝ) where
  buffer : ℝ
  radius : ℝ
  threshold : ℝ
  ratio : ℝ
  nearBuffer : 1 ≤ buffer
  insideFlight : H ≤ buffer
  firstPad : A₁ / rateUpper hm I.firstLeg c ≤ buffer
  secondPad : A₂ / rateUpper hm I.secondLeg c ≤ buffer
  bufferSize : 4 * C ≤ c * buffer
  firstRate : (rateLower c C)⁻¹ ≤ radius
  ratio_one : 1 ≤ ratio
  ratioUpper₁ : rateUpper hm I.firstLeg c * C ≤ ratio
  ratioUpper₂ : rateUpper hm I.secondLeg c * C ≤ ratio
  ratioLower : 4 / (rateLower c C * c) ≤ ratio
  scaleLower : 1 ≤ threshold
  thresholdLength : 2 * (2 * buffer + radius + 1) ≤ c * threshold
  thresholdPhase : max A₁ A₂ + 1 ≤ rateLower c C * (c * threshold / 2)
  thresholdPhase' : 4 ≤ rateLower c C * (c * threshold)
  thresholdFar : 4 * C ≤ c * threshold
  firstSigma : 2 * σ * rateUpper hm I.firstLeg c ≤ c
  secondSigma : 2 * σ * rateUpper hm I.secondLeg c ≤ c
  firstFarSigma : 2 * σ * (rateUpper hm I.firstLeg c * C) ≤ c
  secondFarSigma : 2 * σ * (rateUpper hm I.secondLeg c * C) ≤ c

theorem exists_schedule {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : Itinerary)
    {c C H σ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hσ₁ : 2 * σ * rateUpper hm I.firstLeg c ≤ c)
    (hσ₂ : 2 * σ * rateUpper hm I.secondLeg c ≤ c)
    (hσ₃ : 2 * σ * (rateUpper hm I.firstLeg c * C) ≤ c)
    (hσ₄ : 2 * σ * (rateUpper hm I.secondLeg c * C) ≤ c)
    (A₁ A₂ : ℝ) : Nonempty (CutSchedule m hm I c C H σ A₁ A₂) := by
  let r := rateLower c C
  let R₁ := rateUpper hm I.firstLeg c
  let R₂ := rateUpper hm I.secondLeg c
  let b := max (max 1 H) (max (max (A₁ / R₁) (A₂ / R₂)) (4 * C / c))
  let u := r⁻¹
  let ρ := max 1 (max (max (R₁ * C) (R₂ * C)) (4 / (r * c)))
  let D := max 1 (max (2 * (2 * b + u + 1) / c)
    (max (2 * (max A₁ A₂ + 1) / (r * c)) (max (4 / (r * c)) (4 * C / c))))
  have hr : 0 < r := by unfold r rateLower; positivity
  have hrc : 0 < r * c := mul_pos hr hc
  refine ⟨⟨b, u, D, ρ, ?_, ?_, ?_, ?_, ?_, le_rfl, le_max_left _ _, ?_, ?_, ?_,
    le_max_left _ _, ?_, ?_, ?_, ?_, hσ₁, hσ₂, hσ₃, hσ₄⟩⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (div_le_iff₀' hc).mp ((le_max_right _ _).trans (le_max_right _ _))
  · exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (div_le_iff₀' hc).mp ((le_max_left _ _).trans (le_max_right _ _))
  · have h : 2 * (max A₁ A₂ + 1) ≤ (r * c) * D :=
      (div_le_iff₀' hrc).mp ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    change max A₁ A₂ + 1 ≤ r * (c * D / 2)
    nlinarith only [h]
  · have h : 4 ≤ (r * c) * D := (div_le_iff₀' hrc).mp ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    change 4 ≤ r * (c * D)
    simpa only [mul_assoc] using h
  · exact (div_le_iff₀' hc).mp ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))

theorem CutSchedule.cut_bounds {m : Label → ℝ} {hm : ∀ i, 0 < m i} {I : Itinerary}
    {c C H σ A₁ A₂ : ℝ} (J : CutSchedule m hm I c C H σ A₁ A₂) (hc : 0 < c) (hC : 0 < C)
    {a b u L : ℝ} (hL : J.threshold ≤ L) (hD : b - a ∈ Icc (c * L) (C * L))
    (hU : u ∈ Icc (a + J.buffer) (a + J.buffer + J.radius + 1)) :
    let d := b - J.buffer
    u ≤ d ∧ c * L / 2 ≤ d - u ∧ d - u ≤ C * L ∧
      max A₁ A₂ + 1 ≤ rateLower c C * (d - u) ∧
      L ≤ J.ratio * (rateLower c C * (d - u) - 1) := by
  dsimp only
  let r := rateLower c C
  have hr : 0 < r := by unfold r rateLower; positivity
  have hradius : 0 ≤ J.radius := (inv_nonneg.mpr hr.le).trans J.firstRate
  have hL₀ : 0 ≤ L := zero_le_one.trans (J.scaleLower.trans hL)
  have hB₀ : 0 ≤ J.buffer := zero_le_one.trans J.nearBuffer
  have hLong := J.thresholdLength.trans (mul_le_mul_of_nonneg_left hL hc.le)
  have hmin : c * L / 2 ≤ b - J.buffer - u := by
    linarith only [hLong, hU.2, hD.1]
  have hmax : b - J.buffer - u ≤ C * L := by
    linarith only [hD.2, hU.1, hB₀]
  have hmin₀ := (by positivity : 0 ≤ c * L / 2).trans hmin
  have hmPhase : max A₁ A₂ + 1 ≤ r * (b - J.buffer - u) := by
    refine J.thresholdPhase.trans (mul_le_mul_of_nonneg_left ?_ hr.le)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL hc.le) (by norm_num)).trans hmin
  refine ⟨sub_nonneg.mp hmin₀, hmin, hmax, hmPhase, ?_⟩
  have hLen : 4 ≤ r * (c * L) :=
    J.thresholdPhase'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hc.le) hr.le)
  have hR : 4 ≤ J.ratio * (r * c) := (div_le_iff₀ (mul_pos hr hc)).mp J.ratioLower
  have hquarter : r * c * L / 4 ≤ r * (b - J.buffer - u) - 1 := by
    have h := mul_le_mul_of_nonneg_left hmin hr.le
    nlinarith only [h, hLen]
  calc
    L = (4 : ℝ) * L / 4 := by ring
    _ ≤ (J.ratio * (r * c)) * L / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hR hL₀) (by norm_num)
    _ = J.ratio * (r * c * L / 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hquarter (zero_le_one.trans J.ratio_one)

end TwoArrivals
