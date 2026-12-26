module

public import TwoArrivals.PhaseFlight

/-! # Comparing the differential equations at equal binary phase -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set Finset SixBody SixBody.Kepler

variable {m : Label → ℝ} {hm : ∀ i, 0 < m i} {I : TripleLabels}
  {arr : Label} {c C σ A K : ℝ}

namespace PhaseFlight

def error (F G : PhaseFlight m hm I arr c C σ A K) (t : ℝ) : ℝ :=
  ‖F.slowState t - G.slowState t‖

def centerError (F G : PhaseFlight m hm I arr c C σ A K) (t : ℝ) : Config :=
  F.centerPosition t - G.centerPosition t

def binaryError (F G : PhaseFlight m hm I arr c C σ A K) (t : ℝ) : Space :=
  (F.position t I.second - F.position t I.first) - (G.position t I.second - G.position t I.first)

def relativeVelocityError (F G : PhaseFlight m hm I arr c C σ A K) (t : ℝ) : Space :=
  (F.velocity t I.second - F.velocity t I.first) - (G.velocity t I.second - G.velocity t I.first)

theorem error_nonneg (F G : PhaseFlight m hm I arr c C σ A K) (t : ℝ) :
    0 ≤ F.error G t := norm_nonneg _

theorem centerVelocity_error (F G : PhaseFlight m hm I arr c C σ A K) (t : ℝ) :
    ‖F.centerVelocity t - G.centerVelocity t‖ ≤ F.error G t := by
  simpa only [error, slowState, Prod.snd_sub] using norm_snd_le (F.slowState t - G.slowState t)

theorem centerError_deriv (hc : 0 < c) (F G : PhaseFlight m hm I arr c C σ A K)
    {t : ℝ} (ht : t ∈ Icc 0 K) :
    HasDerivAt (F.centerError G)
      (F.clockFactor t • F.centerVelocity t - G.clockFactor t • G.centerVelocity t) t :=
  (F.centerPosition_deriv hc ht).fun_sub (G.centerPosition_deriv hc ht)

theorem exists_uniform_chart {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    (I : TripleLabels) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ N ≥ (1 : ℝ), ∀ {arr σ A K} (F G : PhaseFlight m hm I arr c C σ A K), ∀ t ∈ Icc 0 K,
      ‖F.clockFactor t‖ ≤ N ∧ ‖G.clockFactor t‖ ≤ N ∧
      ‖F.clockFactor t - G.clockFactor t‖ ≤ N * F.error G t ∧
      ‖F.binaryError G t‖ ≤ N * F.error G t ∧
      ‖F.relativeVelocityError G t‖ ≤ N * F.error G t ∧
      ‖phaseOperator (F.parameters t)‖ ≤ N ∧ ‖phaseOperator (G.parameters t)‖ ≤ N ∧
      ‖phaseOperator (F.parameters t) - phaseOperator (G.parameters t)‖ ≤ N * F.error G t := by
  obtain ⟨R, M, H, B, _, hR, hM, hH, hB, _, hChart, _⟩ := exists_chartBounds (I.pair m hm) hc hC
  let N := 1 + R + M + 2 * H + 2 * B
  have hN : 1 ≤ N := by unfold N; linarith
  refine ⟨N, hN, fun {arr σ A K} F G t ht ↦ ?_⟩
  let X := I.motion m hm F.q F.v
  let Y := I.motion m hm G.q G.v
  have h := hChart X Y F.clock G.clock _ _ t F.elliptic G.elliptic
    (mem_image_of_mem F.clock.symm ht) (mem_image_of_mem G.clock.symm ht)
  dsimp only at h
  have he := chart_pair_error F G t
  have hmul {U : ℝ} (hU : 0 ≤ U) (hUN : 2 * U ≤ N) :
      U * ‖X.slow (I.pair m hm) F.clock t - Y.slow (I.pair m hm) G.clock t‖ ≤ N * F.error G t :=
    (mul_le_mul_of_nonneg_left he hU).trans
      ((le_of_eq (by ring : U * (2 * F.error G t) = (2 * U) * F.error G t)).trans
        (mul_le_mul_of_nonneg_right hUN (F.error_nonneg G t)))
  exact ⟨h.1.trans (by unfold N; linarith), h.2.1.trans (by unfold N; linarith),
    h.2.2.1.trans (hmul hB (by unfold N; linarith)),
    h.2.2.2.1.trans (hmul hH (by unfold N; linarith)),
    h.2.2.2.2.1.trans (hmul hH (by unfold N; linarith)),
    h.2.2.2.2.2.1.trans (by unfold N; linarith),
    h.2.2.2.2.2.2.1.trans (by unfold N; linarith),
    h.2.2.2.2.2.2.2.trans (hmul hB (by unfold N; linarith))⟩

end PhaseFlight

private theorem norm_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r s : ℝ} {v w : E} {N M a E₀ : ℝ}
    (hN : 0 ≤ N) (hr : ‖r‖ ≤ N) (hd : ‖r - s‖ ≤ N * E₀)
    (hvw : ‖v - w‖ ≤ a) (hw : ‖w‖ ≤ M) :
    ‖r • v - s • w‖ ≤ N * a + (N * E₀) * M := by
  rw [show r • v - s • w = r • (v - w) + (r - s) • w by module]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul]
  exact add_le_add (mul_le_mul hr hvw (norm_nonneg _) hN)
    (mul_le_mul hd hw (norm_nonneg _) ((norm_nonneg _).trans hd))

private theorem norm_operator_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P Q : E →L[ℝ] F} {u v : E} {N M a E₀ : ℝ}
    (hN : 0 ≤ N) (hP : ‖P‖ ≤ N) (hPQ : ‖P - Q‖ ≤ N * E₀)
    (huv : ‖u - v‖ ≤ a) (hv : ‖v‖ ≤ M) :
    ‖P u - Q v‖ ≤ N * a + (N * E₀) * M := by
  rw [show P u - Q v = P (u - v) + (P - Q) v by simp only [map_sub, sub_apply]; abel]
  exact (norm_add_le _ _).trans (add_le_add ((P.le_opNorm _).trans
    (mul_le_mul hP huv (norm_nonneg _) hN)) (((P - Q).le_opNorm _).trans
      (mul_le_mul hPQ hv (norm_nonneg _) ((norm_nonneg _).trans hPQ))))

/-- Constants for the pointwise comparison, before integrating the position errors. -/
theorem exists_phase_estimates (hm : ∀ i, 0 < m i) (I : TripleLabels)
    {c C σ : ℝ} (hc : 0 < c) (hC : 0 < C) (hσ : 0 < σ) :
    ∃ J ≥ (1 : ℝ), ∀ {arr A K}, 1 ≤ A → A ≤ K →
      ∀ (F G : PhaseFlight m hm I arr c C σ A K), ∀ t ∈ Icc 0 K,
      ‖F.binaryError G t‖ ≤ J * F.error G t ∧
      ‖F.relativeVelocityError G t‖ ≤ J * F.error G t ∧
      ‖F.clockFactor t • F.centerVelocity t - G.clockFactor t • G.centerVelocity t‖ ≤ J * F.error G t ∧
      ∀ {b y d : ℝ}, 0 ≤ b → 0 ≤ y → 0 ≤ d →
        (∀ i j, ‖F.centerError G t j - F.centerError G t i‖ ≤ onEdge I.binary I.third arr b y d i j) →
        ‖F.stateDeriv t - G.stateDeriv t‖ ≤
          J * flightVariation (outKernel A t) (inKernel A K t) K⁻¹ (F.error G t) b y d := by
  obtain ⟨N, hN, hChart⟩ := PhaseFlight.exists_uniform_chart hm I hc hC
  let B := (∑ j, m j) / σ ^ 2
  let M := (∑ j, m j) * (22 / σ ^ 3 * (1 + 2 * N))
  let J := 1 + N + (N + N * C) + 2 * N * (B + M)
  have hmass : 0 ≤ ∑ j, m j := sum_nonneg fun i _ ↦ (hm i).le
  have hN₀ := zero_le_one.trans hN
  have hB : 0 ≤ B := by unfold B; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hNC : 0 ≤ N + N * C := by positivity
  have hsum : 0 ≤ 2 * N * (B + M) := by positivity
  refine ⟨J, by unfold J; linarith, fun {arr A K} hA hAK F G t ht ↦ ?_⟩
  obtain ⟨hF, _, hcF, hX, hU, hP, _, hFG⟩ := hChart F G t ht
  let e := F.error G t
  have hE := F.error_nonneg G t
  have hpos := norm_smul_sub_le hN₀ hF hcF (F.centerVelocity_error G t) (G.centerVelocity_norm ht)
  have hJN : N ≤ J := by unfold J; linarith
  refine ⟨hX.trans (mul_le_mul_of_nonneg_right hJN hE), hU.trans
    (mul_le_mul_of_nonneg_right hJN hE), ?_, ?_⟩
  · refine hpos.trans ((le_of_eq (show _ = (N + N * C) * e by ring)).trans ?_)
    exact mul_le_mul_of_nonneg_right (by unfold J; linarith) hE
  · intro b y d hb hy hd hCenter
    have hAp := zero_lt_one.trans_le hA
    have hKp := hAp.trans_le hAK
    have hrp : 0 < outKernel A t := by unfold outKernel; positivity [ht.1]
    have hhp : 0 < inKernel A K t := inv_pos.mpr (add_pos_of_pos_of_nonneg hAp (sub_nonneg.mpr ht.2))
    have hAinv : A⁻¹ ≤ 1 := (inv_le_one₀ hAp).mpr hA
    have hKinv : K⁻¹ ≤ 1 := (inv_le_one₀ hKp).mpr (hA.trans hAK)
    let f := flightVariation (outKernel A t) (inKernel A K t) K⁻¹ e b y d
    let s := flightRate (outKernel A t) (inKernel A K t) K⁻¹
    have hf : 0 ≤ f := by unfold f flightVariation flightRate; positivity
    have hfs : s * e ≤ f := by
      unfold f flightVariation s
      exact le_trans (le_add_of_nonneg_right (by positivity))
        ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
    have hOffset : ‖binaryOffset m I.binary (F.position t) - binaryOffset m I.binary (G.position t)‖ ≤ N * e := by
      rw [← offset_sub]
      refine (offset_norm hm I _).trans ?_
      change ‖(F.position t - G.position t) I.second - (F.position t - G.position t) I.first‖ ≤ _
      rw [show (F.position t - G.position t) I.second - (F.position t - G.position t) I.first =
        F.binaryError G t by simp only [Pi.sub_apply, PhaseFlight.binaryError]; abel]
      exact hX
    have hCenter' (i j : Label) :
        ‖(collapseBinary m I.binary (F.position t) - collapseBinary m I.binary (G.position t)) j -
          (collapseBinary m I.binary (F.position t) - collapseBinary m I.binary (G.position t)) i‖ ≤
          onEdge I.binary I.third arr b y d i j := hCenter i j
    have ⟨hVal, hDiff⟩ := field_flight_bounds hm hσ hrp hhp (inv_pos.mpr hKp)
      ((outKernel_le hAp ht.1).trans hAinv) ((inKernel_le hAp ht.2).trans hAinv) hKinv
      hN₀ hE hb hy hd (F.separated t ht) (G.separated t ht) hOffset hCenter'
    have hVal' : ‖G.field t‖ ≤ B * s := hVal
    have hDiff' : ‖F.field t - G.field t‖ ≤ M * f := hDiff
    have hvd : ‖collapseBinary m I.binary (F.field t) -
        collapseBinary m I.binary (G.field t)‖ ≤ M * f := by
      rw [← collapse_sub]
      exact (collapse_norm hm (PhaseFlight.binary_nonempty (I := I)) _).trans hDiff'
    have hvv := (collapse_norm hm (PhaseFlight.binary_nonempty (I := I)) (G.field t)).trans hVal'
    have h₁ := norm_smul_sub_le hN₀ hF hcF hvd hvv
    let u := F.field t I.second - F.field t I.first
    let v := G.field t I.second - G.field t I.first
    have huv : ‖u - v‖ ≤ 2 * (M * f) := by
      rw [show u - v = (F.field t - G.field t) I.second -
          (F.field t - G.field t) I.first by simp only [u, v, Pi.sub_apply]; abel]
      exact (norm_sub_le _ _).trans
        ((add_le_add ((norm_le_pi_norm _ _).trans hDiff') ((norm_le_pi_norm _ _).trans hDiff')).trans_eq (by ring))
    have hv : ‖v‖ ≤ 2 * (B * s) :=
      (norm_sub_le _ _).trans
        ((add_le_add ((norm_le_pi_norm _ _).trans hVal') ((norm_le_pi_norm _ _).trans hVal')).trans_eq (by ring))
    have h₂ := norm_operator_sub_le hN₀ hP hFG huv hv
    have hJ' : 2 * N * (B + M) ≤ J := by unfold J; linarith
    have hbase := mul_le_mul_of_nonneg_right hJ' hf
    have hcoef := mul_le_mul_of_nonneg_right hfs (by positivity : 0 ≤ 2 * N * B)
    have hcoef' := mul_le_mul_of_nonneg_right hfs (by positivity : 0 ≤ N * B)
    change max ‖phaseOperator (F.parameters t) u - phaseOperator (G.parameters t) v‖
      ‖F.clockFactor t • collapseBinary m I.binary (F.field t) -
        G.clockFactor t • collapseBinary m I.binary (G.field t)‖ ≤ J * f
    apply max_le
    · linarith only [h₂, hcoef, hbase]
    · nlinarith only [h₁, hcoef', hbase, mul_nonneg hN₀ (mul_nonneg hM hf),
        mul_nonneg hN₀ (mul_nonneg hB hf)]

end TwoArrivals

