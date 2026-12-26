module

public import TwoArrivals.EventUnique

/-! # Replacing both arrival coordinates on the compact replay event -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set MeasureTheory SixBody
open scoped ENNReal NNReal

def EventSlice.chartGraph (Q : EventSlice) {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : Itinerary) :
    Set (ReplayCoordinates × Space × Space) :=
  Prod.map (replayChart m hm I) id '' Q.observations m I

theorem EventSlice.isCompact_chartGraph (Q : EventSlice) {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    (I : Itinerary) (hc : 0 < Q.c) : IsCompact (Q.chartGraph hm I) :=
  (Q.isCompact_observations m I hc).image ((replayChart m hm I).toContinuousLinearEquiv.continuous.prodMap
    continuous_id)

theorem EventSlice.chartGraph_injOn (Q : EventSlice) {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    (I : Itinerary) (hc : 0 < Q.c) (hC : 0 < Q.C) (hmin : 0 < Q.lowerDuration) :
    InjOn Prod.fst (Q.chartGraph hm I) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ he
  exact congrArg (Prod.map (replayChart m hm I) id) (Q.observations_injOn hm I hc hC hmin hp hq
    ((replayChart m hm I).injective he))

def EventSlice.imageOfRecords (Q : EventSlice) {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : Itinerary) :
    Set ReplayCoordinates :=
  (fun p : ReplayCoordinates × Space × Space ↦ (p.1.1, p.2.1, p.2.2)) '' Q.chartGraph hm I

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 650000 in
theorem exists_eventVolume_estimate {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : Itinerary)
    {c C σ : ℝ} (hc : 0 < c) (hC : 0 < C) (hσ : 0 < σ) :
    ∃ A₁ A₂ : ℝ, 1 ≤ A₁ ∧ 1 ≤ A₂ ∧
      ∀ {f T ρ : ℝ}, 0 < f → 0 ≤ T → 1 ≤ ρ →
      ∃ B : ℝ≥0, ∀ (Q : EventSlice), Q.c = c → Q.C = C → Q.σ = σ → Q.f = f →
        Q.A₁ = A₁ → Q.A₂ = A₂ → 0 < Q.lowerDuration → 1 ≤ Q.L → 2 * (B : ℝ) ≤ Q.L →
        A₁ ≤ Q.K₁ → Q.L ≤ ρ * Q.K₁ → Q.K₁ ≤ ρ * Q.L → Q.u₁ ∈ Icc 0 T →
        A₂ ≤ Q.K₂ → Q.L ≤ ρ * Q.K₂ → Q.K₂ ≤ ρ * Q.L → Q.u₂ ∈ Icc 0 T →
        volume (Prod.fst '' Q.chartGraph hm I) ≤
          ((2 * B : ℝ≥0) : ℝ≥0∞) ^ (6 : ℕ) * volume (Q.imageOfRecords hm I) := by
  obtain ⟨A₁, A₂, hA₁, hA₂, hComparison⟩ := exists_arrivals_chart_estimates hm I hc hC hσ
  refine ⟨A₁, A₂, hA₁, hA₂, ?_⟩
  intro f T ρ hf hT hρ
  obtain ⟨B, hB, hBound⟩ := hComparison hf hT hρ
  refine ⟨⟨B, zero_le_one.trans hB⟩, ?_⟩
  intro Q hqc hqC hqσ hqf hqA₁ hqA₂ hmin hL hwide hk₁ hlk₁ hk₁l hu₁ hk₂ hlk₂ hk₂l hu₂
  have hqc₀ : 0 < Q.c := hqc ▸ hc
  have hqC₀ : 0 < Q.C := hqC ▸ hC
  let G := Q.chartGraph hm I
  let S := Prod.fst '' G
  have hG : IsCompact G := Q.isCompact_chartGraph hm I hqc₀
  obtain ⟨f₁, f₂, hf₁, hf₂, hRecords⟩ :=
    continuous_records_of_compact_graph hG (Q.chartGraph_injOn hm I hqc₀ hqC₀ hmin)
  have hWitness (p : ReplayCoordinates) (hp : p ∈ S) :
      ∃ F : Arrivals m hm I Q.c Q.C Q.σ Q.f Q.L Q.A₁ Q.A₂ Q.K₁ Q.K₂ Q.u₁ Q.u₂,
        p = replayChart m hm I F.first.start ∧ f₁ p = F.first.arrival ∧ f₂ p = F.second.arrival := by
    obtain ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩ := hp
    obtain ⟨F, h₀, h₁, h₂⟩ := Q.realizes_witness hm I hqc₀ hqC₀ hmin hr
    have hg : (replayChart m hm I (r.state 0),
        record m I.firstLeg.binary I.target₁ (r.state r.end₁).1,
        record m I.secondLeg.binary I.target₂ (r.state 1).1) ∈ G :=
      ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    have he := hRecords _ hg
    exact ⟨F, congrArg (replayChart m hm I) h₀.symm,
      (congrArg Prod.fst he).trans h₁.symm, (congrArg Prod.snd he).trans h₂.symm⟩
  have hPair : ∀ p ∈ S, ∀ q ∈ S, p.1.1 = q.1.1 → p.1.2.1 = q.1.2.1 →
      let D := positionDiscrepancy p q
      dist (positionOne p) (positionOne q) ≤ B * (D / Q.L + dist (f₁ p) (f₁ q)) ∧
      (f₁ p = f₁ q → dist (positionTwo p) (positionTwo q) ≤ B * (D / Q.L + dist (f₂ p) (f₂ q))) := by
    intro p hp q hq he hv
    obtain ⟨F, rfl, hF₁, hF₂⟩ := hWitness p hp
    obtain ⟨E, rfl, hE₁, hE₂⟩ := hWitness q hq
    rw [hF₁, hF₂, hE₁, hE₂]
    rw [← hqc, ← hqC, ← hqσ, ← hqf, ← hqA₁, ← hqA₂] at hBound
    exact hBound hL (hqA₁ ▸ hk₁) hlk₁ hk₁l hu₁ (hqA₂ ▸ hk₂) hlk₂ hk₂l hu₂ F E he hv
  have hImage : replaceBoth f₁ f₂ '' S = Q.imageOfRecords hm I := by
    ext r
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, Prod.ext rfl (hRecords p hp).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, mem_image_of_mem _ hp, Prod.ext rfl (hRecords p hp)⟩
  rw [← hImage]
  exact volume_le_arrival_records_of_pair_estimates (hG.image continuous_fst) hf₁ hf₂
    (B := ⟨B, zero_le_one.trans hB⟩) (zero_lt_one.trans_le hL) hwide hPair

end TwoArrivals
