module

public import SixBody.ObservationChart

/-!
# Labeled Borel observations and their signed edge tests
-/

@[expose] public noncomputable section

namespace SixBody

open Set MeasureTheory
open FiveBodyGlobalMotion (Space)

def labeledObserved (m : Label → ℝ) (D : Finset Label) (f g : FlightLabels)
    (c C s₀ L : ℝ) : Set Phase :=
  ⋃ n : ℕ, observed (f.flight 0) (g.flight 0) m D (1 / ((n : ℝ) + 1)) c C s₀ L (n + 1) (n + 1)

theorem measurableSet_labeledObserved (m : Label → ℝ) (D : Finset Label) (f g : FlightLabels)
    (c C : ℝ) {s₀ : ℝ} (h₀ : 0 < s₀) (L : ℝ) :
    MeasurableSet (labeledObserved m D f g c C s₀ L) :=
  MeasurableSet.iUnion fun n ↦
    (isCompact_observed (f.flight 0) (g.flight 0) m D (by positivity) c C h₀ L
      (n + 1) (n + 1)).measurableSet

theorem allObserved_eq_union_labeled (m : Label → ℝ) (c C s₀ L : ℝ) :
    allObserved m c C s₀ L =
      ⋃ (D : Finset Label) (f : FlightLabels) (g : FlightLabels), labeledObserved m D f g c C s₀ L := by
  ext z
  simp only [allObserved, labeledObserved, mem_iUnion]
  exact ⟨fun ⟨n, D, f, g, h⟩ ↦ ⟨D, f, g, n, h⟩, fun ⟨D, f, g, n, h⟩ ↦ ⟨n, D, f, g, h⟩⟩

theorem labels_of_labeledObserved {m : Label → ℝ} {D : Finset Label} {f g : FlightLabels}
    {c C s₀ L : ℝ} {z : Phase} (hz : z ∈ labeledObserved m D f g c C s₀ L) :
    D.card = 3 ∧ (f.flight 0).LabelsValid D ∧ (g.flight 0).LabelsValid D := by
  obtain ⟨_, ph, ⟨⟨hf, hg⟩, hD, _⟩, _⟩ := mem_iUnion.mp hz
  exact ⟨hD, hf.2.1, hg.2.1⟩

theorem geometry_of_labeledObserved {m : Label → ℝ} {D : Finset Label} {f g : FlightLabels}
    {c C s₀ L : ℝ} {z : Phase} (hz : z ∈ labeledObserved m D f g c C s₀ L) :
    SnapshotGeometry D C L z := by
  obtain ⟨_, h⟩ := mem_iUnion.mp hz
  exact geometry_of_observed h

theorem two_signed_rays_on_labeled_fiber (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (D : Finset Label) (hD : D.card = 3) (f g : FlightLabels)
    (hf : (f.flight 0).LabelsValid D) (hg : (g.flight 0).LabelsValid D)
    {c C s₀ : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (hs₀ : 2 ≤ s₀) :
    ∃ J L₀ : ℝ, 0 ≤ J ∧ 2 ≤ L₀ ∧
      ∀ L ≥ L₀, ∀ (z₀ : Phase) (i₀ : Label), ∃ b₁ b₂ : Space,
        ‖b₁‖ ≤ 4 * C ∧ ‖b₂‖ ≤ 4 * C ∧
        ∀ z ∈ labeledObserved m D f g c C s₀ L,
        internalPhase D i₀ z = internalPhase D i₀ z₀ →
        ∃ a₁ ∈ Icc c C, ∃ a₂ ∈ Icc c C,
          ‖L⁻¹ • (f.flight 0).collapsedEdge m D z.1 +
            a₁ • ((f.flight 0).collapsedEdge m D z.2 + b₁)‖ ≤ J * (1 + Real.log (1 + C * L)) / L ∧
          ‖L⁻¹ • (g.flight 0).collapsedEdge m D z.1 -
            a₂ • ((g.flight 0).collapsedEdge m D z.2 + b₂)‖ ≤ J * (1 + Real.log (1 + C * L)) / L := by
  obtain ⟨J, L₀, hJ, hL₀, hh⟩ := two_signed_rays_on_observed_fiber m hm hc hC hs₀ D hD f g hf hg
  refine ⟨J, L₀, hJ, hL₀, fun L hL z₀ i₀ ↦ ?_⟩
  obtain ⟨u, v, hu, hv, h⟩ := hh L hL z₀ i₀
  refine ⟨u, v, hu, hv, fun z hz hf ↦ ?_⟩
  obtain ⟨n, hz⟩ := mem_iUnion.mp hz
  exact h (1 / ((n : ℝ) + 1)) (n + 1) (n + 1) (by positivity) z hz hf

def unitEdgeSign (s : ℝ) : Prop := s = 1 ∨ s = -1

theorem unitEdgeSign_norm {s : ℝ} (h : unitEdgeSign s) : ‖s‖ = 1 := by
  rcases h with rfl | rfl <;> norm_num

theorem unitEdgeSign_square {s : ℝ} (h : unitEdgeSign s) : s * s = 1 := by
  rcases h with rfl | rfl <;> norm_num

theorem orient_contact_edge {D : Finset Label} {f : Flight} (m : Label → ℝ)
    {i j x y : Vertex D} (hi : vertexGroup D i = collapsed D f.contact₁)
    (hj : vertexGroup D j = collapsed D f.contact₂)
    (h : SameEdge i j x y) :
    ∃ σ : ℝ, unitEdgeSign σ ∧ ∀ z : Phase,
      f.collapsedEdge m D z.1 = σ • ((vertexState D m z y).1 - (vertexState D m z x).1) ∧
      f.collapsedEdge m D z.2 = σ • ((vertexState D m z y).2 - (vertexState D m z x).2) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨-1, Or.inr rfl, fun z ↦ by
      simp [Flight.collapsedEdge, vertexState, hi, hj, neg_sub]⟩
  · exact ⟨1, Or.inl rfl, fun z ↦ by
      simp [Flight.collapsedEdge, vertexState, hi, hj]⟩

theorem orient_ray {x p b : Space} {σ a L d : ℝ} (hσ : unitEdgeSign σ)
    (h : ‖L⁻¹ • (σ • x) + a • (σ • p + b)‖ ≤ d) :
    ‖L⁻¹ • x + a • (p + σ • b)‖ ≤ d := by
  have he : L⁻¹ • x + a • (p + σ • b) = σ • (L⁻¹ • (σ • x) + a • (σ • p + b)) := by
    rcases hσ with rfl | rfl
    · simp
    · simp only [neg_one_smul, smul_neg, smul_add, neg_neg]
  rwa [he, norm_smul, unitEdgeSign_norm hσ, one_mul]

theorem orient_ray_backward {x p b : Space} {σ a L d : ℝ} (hσ : unitEdgeSign σ)
    (h : ‖L⁻¹ • (σ • x) - a • (σ • p + b)‖ ≤ d) :
    ‖L⁻¹ • x - a • (p + σ • b)‖ ≤ d := by
  rw [sub_eq_add_neg, ← neg_smul] at h ⊢
  exact orient_ray hσ h

def scaledConserved (m : Label → ℝ) (A W : ℝ) : Set Phase :=
  {z | ‖center m Finset.univ z.1‖ ≤ A * W ^ 2 ∧
    ‖center m Finset.univ z.2‖ ≤ A / W ∧ ‖FiveBodyGlobalMotion.totalSpin m z.1 z.2‖ ≤ A * W}

theorem isClosed_scaledConserved (m : Label → ℝ) (A W : ℝ) : IsClosed (scaledConserved m A W) :=
  (isClosed_le ((continuous_center m Finset.univ).comp continuous_fst).norm continuous_const).inter
    ((isClosed_le ((continuous_center m Finset.univ).comp continuous_snd).norm continuous_const).inter
      (isClosed_le (continuous_totalSpin m).norm continuous_const))

theorem observationChart_scaled_prefix (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (p : Fin 4 ≃ Vertex I.labels) (disjoint : Bool) {z : Phase} {C L W A : ℝ}
    (hz : SnapshotGeometry I.labels C L z) (h : z ∈ scaledConserved m A W) :
    (observationChart I m hm p disjoint z).1 ∈
      siteBox (A * W ^ 2) (A / W) ×ˢ (siteBox C (2 * C) ×ˢ siteBox C (2 * C)) := by
  have hp := I.innerCoordinates_box m hm hz
  refine ⟨?_, ?_⟩
  · rw [observationChart_center]
    exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using h.1,
      by simpa only [Metric.mem_closedBall, dist_zero_right] using h.2.1⟩
  · rw [observationChart_inner]
    exact hp

theorem observationChart_scaled_spin (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (p : Fin 4 ≃ Vertex I.labels) (disjoint : Bool) {z : Phase} {W A : ℝ}
    (hcons : z ∈ scaledConserved m A W) :
    let M := orderedMass p ⟨I.first, by simp [TripleLabels.labels]⟩ m hm
    let μ := (M.r disjoint).μ
    let x := observationChart I m hm p disjoint z
    ‖FiveBodyGlobalMotion.spin x.2.2.1 x.2.2.2 -
      (-μ⁻¹) • chartSpinShift I m hm p disjoint x.1 x.2.1‖ ≤ (A / μ) * W := by
  dsimp only
  let M := orderedMass p ⟨I.first, by simp [TripleLabels.labels]⟩ m hm
  let μ := (M.r disjoint).μ
  let x := observationChart I m hm p disjoint z
  let s := chartSpinShift I m hm p disjoint x.1 x.2.1
  let a := FiveBodyGlobalMotion.spin x.2.2.1 x.2.2.2
  have hμ : 0 < μ := (M.r disjoint).μ_pos
  have hspin := observationChart_spin I m hm p disjoint z
  change FiveBodyGlobalMotion.totalSpin m z.1 z.2 = s + μ • a at hspin
  have h := hcons.2.2
  rw [hspin] at h
  change ‖a - (-μ⁻¹) • s‖ ≤ (A / μ) * W
  rw [show a - (-μ⁻¹) • s = μ⁻¹ • (s + μ • a) by
    rw [smul_add, inv_smul_smul₀ hμ.ne', neg_smul, sub_neg_eq_add, add_comm]]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hμ.le)).trans_eq (by ring)

end SixBody

