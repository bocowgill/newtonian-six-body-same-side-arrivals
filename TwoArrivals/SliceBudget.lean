module

public import TwoArrivals.Budget

/-! # The volume budget for one fixed pair of replay ticks -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set MeasureTheory Metric SixBody
open scoped ENNReal NNReal

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 900000 in
theorem volume_of_one_tick_pair {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : Itinerary)
    {B : ℝ≥0} {A C R D J Y : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hR : 0 < R) (hD : 0 ≤ D)
    (hJ : 0 ≤ J) (hY : 0 ≤ Y) :
    ∃ M ≥ (0 : ℝ), ∀ {W L : ℝ}, 1 ≤ W → 1 ≤ L → 2 * (B : ℝ) ≤ L →
    ∀ {S : Set ReplayCoordinates}, IsCompact S → ∀ {f g : ReplayCoordinates → Space},
      ContinuousOn f S → ContinuousOn g S →
      (∀ p ∈ S, (p.1.1, f p, g p) ∈ replayPrefixBox A W C R Y) →
      (∀ p ∈ S, ‖p.1.2.1‖ ≤ R ∧ ‖p.1.2.2‖ ≤ D * L ∧
        ‖p.2.1‖ ≤ D * L ∧ ‖p.2.2‖ ≤ D * L) →
      (∀ p ∈ S, ‖spinShift m I p + m I.last • FiveBodyGlobalMotion.spin p.1.2.2 p.1.2.1‖ ≤ J * W) →
      (∀ p ∈ S, ∀ q ∈ S, p.1.1 = q.1.1 → p.1.2.1 = q.1.2.1 →
        let D := positionDiscrepancy p q
        dist (positionOne p) (positionOne q) ≤ B * (D / L + dist (f p) (f q)) ∧
        (f p = f q → dist (positionTwo p) (positionTwo q) ≤ B * (D / L + dist (g p) (g q)))) →
      volume S ≤ ENNReal.ofReal (M * W ^ 5 * L) := by
  let P := 64 * A ^ 6 * (8 * C ^ 3) ^ 2 * (8 * R ^ 3) ^ 4 * (8 * Y ^ 3) ^ 2
  let Δ := (B : ℝ) * (2 * D)
  let μ := m I.last
  let G := (J + (m I.target₁ + m I.target₂) * Δ * R) / μ
  let M := (2 * (B : ℝ)) ^ (6 : ℕ) * (P * (512 * R * D * G ^ 2))
  have hμ : 0 < μ := hm I.last
  have hP : 0 ≤ P := by unfold P; positivity
  have hΔ : 0 ≤ Δ := by unfold Δ; positivity
  have hG : 0 ≤ G := by unfold G; positivity [(hm I.target₁).le, (hm I.target₂).le]
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨M, hM, ?_⟩
  intro W L hW hL hWide S hS f g hf hg hPrefix hSize hSpin hPair
  have hW₀ := zero_lt_one.trans_le hW
  have hL₀ := zero_lt_one.trans_le hL
  have hPrefixMeas : MeasurableSet (replayPrefixBox A W C R Y) :=
    isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet |>.prod
      (isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet |>.prod
        isClosed_closedBall.measurableSet) |>.prod
        (isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet)
  have hSize' (p : ReplayCoordinates) (hp : p ∈ S) :
      ‖p.1.2.1‖ ≤ R ∧ ‖p.1.2.2‖ ≤ D * L ∧ ‖p.1.1.2.2 2‖ ≤ R ∧ ‖p.1.1.2.2 3‖ ≤ R := by
    have hPfx := (hPrefix p hp).1.2.2
    rw [mem_closedBall, dist_zero_right] at hPfx
    exact ⟨(hSize p hp).1, (hSize p hp).2.1,
      (norm_le_pi_norm _ _).trans hPfx, (norm_le_pi_norm _ _).trans hPfx⟩
  have hDist (p q : ReplayCoordinates) (hp : p ∈ S) (hq : q ∈ S) :
      positionDiscrepancy p q ≤ (2 * D) * L := by
    have h {x y : Space} (hx : ‖x‖ ≤ D * L) (hy : ‖y‖ ≤ D * L) :
        dist x y ≤ (2 * D) * L := by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans ((add_le_add hx hy).trans_eq (by ring))
    exact max_le (h (hSize p hp).2.1 (hSize q hq).2.1)
      (max_le (h (hSize p hp).2.2.1 (hSize q hq).2.2.1) (h (hSize p hp).2.2.2 (hSize q hq).2.2.2))
  have hDiam (p : ReplayCoordinates) (hp : p ∈ S) (q : ReplayCoordinates) (hq : q ∈ S)
      (h : p.1.1 = q.1.1) (hv : p.1.2.1 = q.1.2.1) (hf' : f p = f q) (hg' : g p = g q) :
      dist (positionOne p) (positionOne q) ≤ Δ ∧ dist (positionTwo p) (positionTwo q) ≤ Δ :=
    record_fiber_diameter B.coe_nonneg hL₀ hPair hp hq h hv hf' hg' (hDist p q hp hq)
  have hWindow := volume_window_image hm I hS hf hg hPrefixMeas (P := P * W ^ 3)
    (by positivity) hR (mul_nonneg hD hL₀.le) (mul_nonneg hJ hW₀.le) hΔ
    (replayPrefixBox_volume hA hW₀ hC hR.le hY) hPrefix hSize' hSpin hDiam
  dsimp only at hWindow
  have hJ' : (J * W + (m I.target₁ + m I.target₂) * Δ * R) / μ ≤ G * W := by
    unfold G
    have hh : 0 ≤ (m I.target₁ + m I.target₂) * Δ * R := by
      positivity [(hm I.target₁).le, (hm I.target₂).le]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hμ]
    nlinarith only [le_mul_of_one_le_right hh hW]
  have hβ : 0 ≤ (2 * B : ℝ≥0) := zero_le
  refine (volume_le_arrival_records_of_pair_estimates hS hf hg hL₀ hWide hPair).trans
    ((mul_le_mul_right hWindow _).trans ?_)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (by exact_mod_cast hβ),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change ((2 * B : ℝ)) ^ (6 : ℕ) * (P * W ^ 3 *
      (512 * R * (D * L) * ((J * W + (m I.target₁ + m I.target₂) * Δ * R) / μ) ^ 2)) ≤ _
  calc
    _ ≤ (2 * (B : ℝ)) ^ (6 : ℕ) * (P * W ^ 3 * (512 * R * (D * L) * (G * W) ^ 2)) := by
      gcongr
      positivity [(hm I.target₁).le, (hm I.target₂).le]
    _ = M * W ^ 5 * L := by unfold M; ring

end TwoArrivals
