module

public import TwoArrivals.ChartComparison

/-! # Conditional inverse Lipschitz bounds for the two arriving labels -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody

/-- The two inverse Lipschitz tests on a fixed discrete replay. The first fixes
the second starting position. The second fixes the first arrival record. Both
fix the initial triple data, the velocities, and the last exterior position. -/
theorem exists_arrivals_inverse_lipschitz {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : Itinerary)
    {c C σ : ℝ} (hc : 0 < c) (hC : 0 < C) (hσ : 0 < σ) :
    ∃ A₁ A₂ : ℝ, 1 ≤ A₁ ∧ 1 ≤ A₂ ∧
      ∀ {f T ρ : ℝ}, 0 < f → 0 ≤ T → 1 ≤ ρ →
      ∃ J ≥ (1 : ℝ), ∀ {L K₁ K₂ u₁ u₂}, J ≤ L →
      A₁ ≤ K₁ → L ≤ ρ * K₁ → K₁ ≤ ρ * L → u₁ ∈ Icc 0 T →
      A₂ ≤ K₂ → L ≤ ρ * K₂ → K₂ ≤ ρ * L → u₂ ∈ Icc 0 T →
      ∀ (F G : Arrivals m hm I c C σ f L A₁ A₂ K₁ K₂ u₁ u₂),
        let p := replayChart m hm I F.first.start
        let q := replayChart m hm I G.first.start
        p.1 = q.1 →
        (p.2.2 = q.2.2 → dist p.2.1 q.2.1 ≤ J * dist F.first.arrival G.first.arrival) ∧
        (F.first.arrival = G.first.arrival →
          dist p.2.2 q.2.2 ≤ J * dist F.second.arrival G.second.arrival) := by
  obtain ⟨A₁, A₂, hA₁, hA₂, hComparison⟩ := exists_arrivals_chart_estimates hm I hc hC hσ
  refine ⟨A₁, A₂, hA₁, hA₂, ?_⟩
  intro f T ρ hf hT hρ
  obtain ⟨B, hB, hBnd⟩ := hComparison hf hT hρ
  have hJ : 1 ≤ 2 * B := by linarith
  refine ⟨2 * B, hJ, ?_⟩
  intro L K₁ K₂ u₁ u₂ hL hK₁ hLK₁ hK₁L hu₁ hK₂ hLK₂ hK₂L hu₂ F G
  dsimp only
  intro he
  let p := replayChart m hm I F.first.start
  let q := replayChart m hm I G.first.start
  change p.1 = q.1 at he
  have hh := hBnd (hJ.trans hL) hK₁ hLK₁ hK₁L hu₁ hK₂ hLK₂ hK₂L hu₂ F G
    (congrArg Prod.fst he) (congrArg (fun x : Fixed × Site ↦ x.2.1) he)
  dsimp only at hh
  have hD : positionDiscrepancy p q = max (dist p.2.1 q.2.1) (dist p.2.2 q.2.2) := by
    unfold positionDiscrepancy lastPosition positionOne positionTwo
    rw [he, dist_self, max_eq_right (le_trans dist_nonneg (le_max_left _ _))]
  have hD₀ : 0 ≤ positionDiscrepancy p q := hD ▸ dist_nonneg.trans (le_max_left _ _)
  obtain ⟨h₁, h₂⟩ := conditional_inverse hD₀ (zero_le_one.trans hB)
    (zero_lt_one.trans_le (hJ.trans hL)) hL hD hh.1
    (fun hz ↦ hh.2 (dist_eq_zero.mp hz))
  exact ⟨fun hz ↦ h₁ (dist_eq_zero.mpr hz) dist_nonneg,
    fun hz ↦ ((le_max_right _ _).trans hD.symm.le).trans (h₂ (dist_eq_zero.mpr hz) dist_nonneg)⟩

end TwoArrivals
