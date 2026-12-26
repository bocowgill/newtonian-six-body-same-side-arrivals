module

public import TwoArrivals.FlightIntegration
public import TwoArrivals.Exchange

/-! # Initial state and terminal record estimates for one leg -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody SixBody.Kepler

namespace PhaseFlight

variable {m : Label → ℝ} {hm : ∀ i, 0 < m i} {I : TripleLabels} {arr : Label} {c C σ A K : ℝ}

theorem incomingError_eq_record (F G : PhaseFlight m hm I arr c C σ A K)
    (harr : arr ∉ I.binary) :
    F.incomingError G = ‖record m I.binary arr (F.fullPositionError G K)‖ := by
  have hf : I.first ∈ I.binary := by simp [TripleLabels.binary]
  simp only [incomingError, centerError, centerPosition, Pi.sub_apply, collapseBinary,
    ite_eq_right harr, ite_eq_left hf, record, fullPositionError, center_sub]

theorem relativeError_binary (F G : PhaseFlight m hm I arr c C σ A K) (t : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ‖F.binaryError G t‖ ≤ δ) :
    RelativeError I.binary (F.fullPositionError G t) δ := by
  have he : F.fullPositionError G t I.second - F.fullPositionError G t I.first =
      F.binaryError G t := by
    simp only [binaryError, fullPositionError, Pi.sub_apply]
    abel
  intro i hi j hj
  simp only [TripleLabels.binary, Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · simpa only [sub_self, norm_zero] using hδ
  · rwa [norm_sub_rev, he]
  · rwa [he]
  · simpa only [sub_self, norm_zero] using hδ

theorem relativeError_arrival (F G : PhaseFlight m hm I arr c C σ A K)
    (harr : arr ∉ I.binary) {δ : ℝ} (hδ : 0 ≤ δ)
    (he : F.incomingError G = 0) (h : ‖F.binaryError G K‖ ≤ δ) :
    RelativeError (insert arr I.binary) (F.fullPositionError G K) δ := by
  rw [F.incomingError_eq_record G harr, norm_eq_zero, record, sub_eq_zero] at he
  exact relativeError_at_arrival hm (binary_nonempty (I := I)) hδ
    (F.relativeError_binary G K hδ h) he

end PhaseFlight

set_option maxHeartbeats 450000 in
theorem exists_launch_estimate {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : TripleLabels)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ B ≥ (1 : ℝ), ∀ {arr σ A K} (F G : PhaseFlight m hm I arr c C σ A K),
      0 ≤ K → ∀ {δ}, 0 ≤ δ → RelativeError I.labels (F.fullPositionError G 0) δ →
      F.initialError G ≤
        B * (δ + ‖F.velocity 0 - G.velocity 0‖ + ‖F.fullPositionError G 0‖ * K⁻¹ ^ 2) := by
  obtain ⟨_, _, _, _, N, _, _, _, _, hN, _, hInit⟩ := exists_chartBounds (I.pair m hm) hc hC
  refine ⟨3 + 2 * N, by linarith, fun {arr σ A K} F G hK δ hδ hRel ↦ ?_⟩
  let v := ‖F.velocity 0 - G.velocity 0‖
  let e := F.fullPositionError G 0
  have hv : 0 ≤ v := norm_nonneg _
  have ht : 0 ∈ Icc (0 : ℝ) K := ⟨le_rfl, hK⟩
  have hf : I.first ∈ I.labels := by simp [TripleLabels.labels]
  have hg : I.second ∈ I.labels := by simp [TripleLabels.labels]
  have hd : I.third ∈ I.labels := by simp [TripleLabels.labels]
  have hArgs := error_of_new_binary hm hf hg hd hRel
  have hb : F.outgoingError G ≤ δ := by
    have h₁ : I.first ∈ I.binary := by simp [TripleLabels.binary]
    simp only [PhaseFlight.outgoingError, PhaseFlight.centerError, PhaseFlight.centerPosition,
      Pi.sub_apply, collapseBinary, ite_eq_right I.third_notMem_binary, ite_eq_left h₁]
    rw [← center_sub]
    exact hArgs.2
  let X := I.motion m hm F.q F.v
  let Y := I.motion m hm G.q G.v
  let t := F.clock.symm 0
  let s := G.clock.symm 0
  let z : Space × Space := (X.x t, X.u t)
  let w : Space × Space := (Y.x s, Y.u s)
  have hX := F.elliptic t (mem_image_of_mem F.clock.symm ht)
  have hY := G.elliptic s (mem_image_of_mem G.clock.symm ht)
  have hz : ‖z‖ ≤ 2 * C := by
    rw [Prod.norm_def]
    exact max_le (hX.1.2.trans (by linarith)) hX.2.2.1
  have hw : ‖w‖ ≤ 2 * C := by
    rw [Prod.norm_def]
    exact max_le (hY.1.2.trans (by linarith)) hY.2.2.1
  have hzw : ‖z - w‖ ≤ δ + 2 * v := by
    rw [Prod.norm_def, max_le_iff]
    constructor
    · change ‖(F.position 0 I.second - F.position 0 I.first) -
          (G.position 0 I.second - G.position 0 I.first)‖ ≤ _
      rw [show (F.position 0 I.second - F.position 0 I.first) -
          (G.position 0 I.second - G.position 0 I.first) = e I.second - e I.first by
          simp only [e, PhaseFlight.fullPositionError, Pi.sub_apply]; abel]
      linarith only [hArgs.1, hv]
    · change ‖(F.velocity 0 I.second - F.velocity 0 I.first) -
          (G.velocity 0 I.second - G.velocity 0 I.first)‖ ≤ _
      rw [show (F.velocity 0 I.second - F.velocity 0 I.first) -
          (G.velocity 0 I.second - G.velocity 0 I.first) =
          (F.velocity 0 - G.velocity 0) I.second - (F.velocity 0 - G.velocity 0) I.first by
          simp only [Pi.sub_apply]; abel]
      exact (norm_sub_le _ _).trans (by linarith only [hδ,
        (norm_le_pi_norm (F.velocity 0 - G.velocity 0) I.first),
        (norm_le_pi_norm (F.velocity 0 - G.velocity 0) I.second)])
  have hchart : ‖F.chart 0 - G.chart 0‖ ≤ N * (δ + 2 * v) :=
    (hInit z w hz hw hX.1.1 hY.1.1 hX.2.1 hY.2.1).trans (mul_le_mul_of_nonneg_left hzw hN)
  have hcen : ‖F.centerVelocity 0 - G.centerVelocity 0‖ ≤ v := by
    unfold PhaseFlight.centerVelocity
    rw [← collapse_sub]
    exact collapse_norm hm (PhaseFlight.binary_nonempty (I := I)) _
  have hstate : F.error G 0 ≤ N * (δ + 2 * v) + v := by
    unfold PhaseFlight.error PhaseFlight.slowState
    rw [Prod.norm_def]
    exact max_le (hchart.trans (le_add_of_nonneg_right hv))
      (hcen.trans (le_add_of_nonneg_left (by positivity)))
  have hpos : ‖F.centerError G 0‖ ≤ ‖e‖ := by
    unfold PhaseFlight.centerError PhaseFlight.centerPosition
    rw [← collapse_sub]
    exact collapse_norm hm (PhaseFlight.binary_nonempty (I := I)) _
  have hsq : 0 ≤ K⁻¹ ^ 2 := sq_nonneg _
  have hprod := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpos (by norm_num : 0 ≤ (2 : ℝ))) hsq
  unfold PhaseFlight.initialError
  change F.error G 0 + F.outgoingError G + 2 * ‖F.centerError G 0‖ * K⁻¹ ^ 2 ≤
    (3 + 2 * N) * (δ + v + ‖e‖ * K⁻¹ ^ 2)
  nlinarith only [hstate, hb, hprod, hδ, hv, (mul_nonneg hN hδ), (mul_nonneg (norm_nonneg e) hsq),
    (mul_nonneg hN (mul_nonneg (norm_nonneg e) hsq))]

end TwoArrivals
