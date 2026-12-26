module

public import TwoArrivals.ReplayFibers

/-! # The Newtonian comparison in chart coordinates -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody

def Arrivals (m : Label → ℝ) (hm : ∀ i, 0 < m i) (I : Itinerary)
    (c C σ f L A₁ A₂ K₁ K₂ u₁ u₂ : ℝ) :=
  TwoLegs m hm I.firstLeg I.secondLeg I.target₁ I.target₂ c C σ f L A₁ A₂ K₁ K₂ u₁ u₂

set_option maxHeartbeats 650000 in
theorem exists_arrivals_chart_estimates {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : Itinerary)
    {c C σ : ℝ} (hc : 0 < c) (hC : 0 < C) (hσ : 0 < σ) :
    ∃ A₁ A₂ : ℝ, 1 ≤ A₁ ∧ 1 ≤ A₂ ∧
      ∀ {f T ρ : ℝ}, 0 < f → 0 ≤ T → 1 ≤ ρ →
      ∃ B ≥ (1 : ℝ), ∀ {L K₁ K₂ u₁ u₂}, 1 ≤ L →
      A₁ ≤ K₁ → L ≤ ρ * K₁ → K₁ ≤ ρ * L → u₁ ∈ Icc 0 T →
      A₂ ≤ K₂ → L ≤ ρ * K₂ → K₂ ≤ ρ * L → u₂ ∈ Icc 0 T →
      ∀ (F G : Arrivals m hm I c C σ f L A₁ A₂ K₁ K₂ u₁ u₂),
        let p := replayChart m hm I F.first.start
        let q := replayChart m hm I G.first.start
        p.1.1 = q.1.1 →
        p.1.2.1 = q.1.2.1 →
        let D := positionDiscrepancy p q
        dist (positionOne p) (positionOne q) ≤ B * (D / L + dist F.first.arrival G.first.arrival) ∧
        (F.first.arrival = G.first.arrival →
          dist (positionTwo p) (positionTwo q) ≤ B * (D / L + dist F.second.arrival G.second.arrival)) := by
  have hMid : I.secondLeg.labels ⊆ insert I.target₁ I.firstLeg.binary := by
    rw [I.secondLeg_labels, I.firstLeg_arrival]
  obtain ⟨A₁, A₂, hA₁, hA₂, hEst⟩ := exists_two_leg_conditional_bounds hm I.firstLeg I.secondLeg
    I.target₁_notMem_firstBinary I.target₂_notMem_secondBinary hMid hc hC hσ
  refine ⟨A₁, A₂, hA₁, hA₂, ?_⟩
  intro f T ρ hf hT hρ
  obtain ⟨B, hB, hBnd⟩ := hEst hf hT hρ
  refine ⟨B, hB, ?_⟩
  intro L K₁ K₂ u₁ u₂ hL hK₁ hLK₁ hK₁L hu₁ hK₂ hLK₂ hK₂L hu₂ F G
  dsimp only
  let p := replayChart m hm I F.first.start
  let q := replayChart m hm I G.first.start
  intro hFix hLast
  change p.1.1 = q.1.1 at hFix
  change p.1.2.1 = q.1.2.1 at hLast
  have hVel : F.first.start.2 = G.first.start.2 := by
    apply (velocityCoordinates m hm I.order).injective
    refine Prod.ext (congrArg (fun x : Fixed ↦ x.1.2) hFix) ?_
    funext i
    fin_cases i
    · exact congrArg (fun x : Fixed ↦ x.2.2 0) hFix
    · exact congrArg (fun x : Fixed ↦ x.2.2 1) hFix
    · exact congrArg (fun x : Fixed ↦ x.2.2 2) hFix
    · exact congrArg (fun x : Fixed ↦ x.2.2 3) hFix
    · exact hLast
  let F' := F.shift (-F.first.start.1 I.first)
  let G' := G.shift (-G.first.start.1 I.first)
  have hF : F'.first.start.1 = anchor I F.first.start.1 := rfl
  have hG : G'.first.start.1 = anchor I G.first.start.1 := rfl
  have hD : ‖F'.first.start.1 - G'.first.start.1‖ = positionDiscrepancy p q :=
    anchor_error_norm hFix
  have hSame (i : Label) (hi : i ∈ I.firstLeg.labels) : F'.first.start.1 i = G'.first.start.1 i := by
    rw [hF, hG]
    exact anchor_eq_on_triple_of_replayChart_fixed hFix i hi
  have hh := hBnd hL hK₁ hLK₁ hK₁L hu₁ hK₂ hLK₂ hK₂L hu₂ F' G'
    (D := positionDiscrepancy p q) hVel hSame hD.le
  dsimp only at hh
  have h₁ : F'.first.arrival = F.first.arrival := F.first.shift_arrival _
  have h₁' : G'.first.arrival = G.first.arrival := G.first.shift_arrival _
  have h₂ : F'.second.arrival = F.second.arrival := F.second.shift_arrival _
  have h₂' : G'.second.arrival = G.second.arrival := G.second.shift_arrival _
  rw [h₁, h₁', h₂, h₂', hF, hG, Pi.sub_apply, Pi.sub_apply] at hh
  rcases replayChart_at_arrivals m hm I F.first.start with ⟨hp₁, hp₂, _⟩
  rcases replayChart_at_arrivals m hm I G.first.start with ⟨hq₁, hq₂, _⟩
  change dist p.2.1 q.2.1 ≤ B * (positionDiscrepancy p q / L + dist F.first.arrival G.first.arrival) ∧
    (F.first.arrival = G.first.arrival → dist p.2.2 q.2.2 ≤
      B * (positionDiscrepancy p q / L + dist F.second.arrival G.second.arrival))
  rw [dist_eq_norm p.2.1, dist_eq_norm p.2.2, hp₁, hp₂, hq₁, hq₂,
    dist_eq_norm F.first.arrival, dist_eq_norm F.second.arrival]
  exact ⟨hh.1, fun he ↦ hh.2 (by simp [he])⟩

end TwoArrivals
