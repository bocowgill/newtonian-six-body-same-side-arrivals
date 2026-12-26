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
  sorry

end TwoArrivals
