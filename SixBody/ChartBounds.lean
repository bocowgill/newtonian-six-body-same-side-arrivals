module

public import SixBody.TripleMotion

/-!
# Uniform comparison bounds for two normalized elliptic binaries
-/

@[expose] public noncomputable section

namespace SixBody

open Set Kepler
open FiveBodyGlobalMotion (Space PairMass)

set_option maxHeartbeats 800000 in
theorem exists_chartBounds (p : PairMass) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ R M H K K₀ : ℝ, 0 ≤ R ∧ 0 ≤ M ∧ 0 ≤ H ∧ 0 ≤ K ∧ 0 ≤ K₀ ∧
    (∀ (X Y : TripleMotion) (clockX clockY : ℝ ≃o ℝ) (I J : Set ℝ) θ,
      X.Elliptic p c C I → Y.Elliptic p c C J →
      clockX.symm θ ∈ I → clockY.symm θ ∈ J →
      let t := clockX.symm θ
      let s := clockY.symm θ
      let Xs := X.slow p clockX θ
      let Ys := Y.slow p clockY θ
      let r := X.inverseRate p clockX θ
      let r' := Y.inverseRate p clockY θ
      let Xp := X.parameters p clockX θ
      let Yp := Y.parameters p clockY θ
      ‖r‖ ≤ R ∧ ‖r'‖ ≤ R ∧ ‖r - r'‖ ≤ K * ‖Xs - Ys‖ ∧
      ‖X.x t - Y.x s‖ ≤ H * ‖Xs - Ys‖ ∧ ‖X.u t - Y.u s‖ ≤ H * ‖Xs - Ys‖ ∧
      ‖phaseOperator Xp‖ ≤ M ∧ ‖phaseOperator Yp‖ ≤ M ∧
      ‖phaseOperator Xp - phaseOperator Yp‖ ≤ K * ‖Xs - Ys‖) ∧
    (∀ (z w : Space × Space), ‖z‖ ≤ 2 * C → ‖w‖ ≤ 2 * C →
      c ≤ ‖z.1‖ → c ≤ ‖w.1‖ → energy p.total z.1 z.2 ≤ -c → energy p.total w.1 w.2 ≤ -c →
      ‖slowBinary p.total 0 z.1 z.2 - slowBinary p.total 0 w.1 w.2‖ ≤ K₀ * ‖z - w‖) := by
  obtain ⟨N, K₀, hN, hK₀, hSize, hZero⟩ := exists_slowBinary_bounds p.total (H := 2 * C) hc
  obtain ⟨H, hH⟩ := exists_restore_lipschitz (M := N) hc
  let N' := max 1 (max N (2 * C))
  obtain ⟨M, K', hM, hK', hForce, hForceDiff⟩ := exists_phaseOperator_bounds (M := N') hc
  let R := C / Real.sqrt (2 * c)
  let K := max (H : ℝ) (K' * max 1 (H : ℝ))
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hK : 0 ≤ K := H.coe_nonneg.trans (le_max_left _ _)
  refine ⟨R, M, H, K, K₀, hR, hM, H.coe_nonneg, hK, hK₀, ?_, ?_⟩
  · intro X Y clockX clockY I J θ hX hY ht hs
    dsimp only
    let t := clockX.symm θ
    let s := clockY.symm θ
    let a := (X.slow p clockX θ).1
    let b := (Y.slow p clockY θ).1
    let d := ‖X.slow p clockX θ - Y.slow p clockY θ‖
    have hd : ‖a - b‖ ≤ d := norm_fst_le (X.slow p clockX θ - Y.slow p clockY θ)
    have hX' := hX t ht
    have hY' := hY s hs
    have hnorm {x u : Space} (hx : ‖x‖ ≤ C) (hu : ‖u‖ ≤ 2 * C) : ‖(x, u)‖ ≤ 2 * C := by
      rw [Prod.norm_def]
      exact max_le (hx.trans (by linarith)) hu
    have hAN := hSize θ _ (hnorm hX'.1.2 hX'.2.2.1) hX'.1.1 hX'.2.1
    have hBN := hSize θ _ (hnorm hY'.1.2 hY'.2.2.1) hY'.1.1 hY'.2.1
    have hrestX := restore_slowBinary p.total θ (X.x t) (X.u t)
      (norm_pos_iff.mp (hc.trans_le hX'.1.1)) (hX'.2.1.trans_lt (neg_lt_zero.mpr hc))
    have hrestY := restore_slowBinary p.total θ (Y.x s) (Y.u s)
      (norm_pos_iff.mp (hc.trans_le hY'.1.1)) (hY'.2.1.trans_lt (neg_lt_zero.mpr hc))
    change restore ((Real.cos θ, Real.sin θ), a) = _ at hrestX
    change restore ((Real.cos θ, Real.sin θ), b) = _ at hrestY
    have hradX := congrArg Prod.fst hrestX
    have hradY := congrArg Prod.fst hrestY
    have hrest := hH θ a b hAN hBN hX'.2.1 hY'.2.1
      (by change c ≤ ‖(restore ((Real.cos θ, Real.sin θ), a)).1‖; rw [hradX]; exact hX'.1.1)
      (by change c ≤ ‖(restore ((Real.cos θ, Real.sin θ), b)).1‖; rw [hradY]; exact hY'.1.1)
    rw [hrestX, hrestY] at hrest
    let V : Space × Space × ℝ :=
      (X.x t, X.u t, X.inverseRate p clockX θ) - (Y.x s, Y.u s, Y.inverseRate p clockY θ)
    have hdiff : ‖V‖ ≤ (H : ℝ) * d := hrest.trans (mul_le_mul_of_nonneg_left hd H.coe_nonneg)
    have hxx : ‖X.x t - Y.x s‖ ≤ (H : ℝ) * d := (norm_fst_le V).trans hdiff
    have huu : ‖X.u t - Y.u s‖ ≤ (H : ℝ) * d :=
      (norm_fst_le V.2).trans ((norm_snd_le V).trans hdiff)
    have hrr : ‖X.inverseRate p clockX θ - Y.inverseRate p clockY θ‖ ≤ (H : ℝ) * d :=
      (norm_snd_le V.2).trans ((norm_snd_le V).trans hdiff)
    have hEn : ‖a.1 - b.1‖ ≤ d := (norm_fst_le (a - b)).trans hd
    have hB : ‖a.2.1 - b.2.1‖ ≤ d := (norm_fst_le (a - b).2).trans ((norm_snd_le (a - b)).trans hd)
    have hParam (W : TripleMotion) (clock : ℝ ≃o ℝ) (J : Set ℝ)
        (hW : W.Elliptic p c C J) (hw : clock.symm θ ∈ J)
        (hn : ‖(W.slow p clock θ).1‖ ≤ N) :
        ‖W.parameters p clock θ‖ ≤ N' := by
      have hEq := hW _ hw
      have hN' : N ≤ N' := (le_max_left _ _).trans (le_max_right _ _)
      have hNC : 2 * C ≤ N' := (le_max_right _ _).trans (le_max_right _ _)
      have hNe : ‖(W.slow p clock θ).1.1‖ ≤ N' := ((norm_fst_le _).trans hn).trans hN'
      have hNb : ‖(W.slow p clock θ).1.2.1‖ ≤ N' :=
        ((norm_fst_le _).trans ((norm_snd_le _).trans hn)).trans hN'
      simp only [TripleMotion.parameters, Prod.norm_def, max_le_iff]
      exact ⟨⟨(Real.abs_cos_le_one θ).trans (le_max_left _ _),
        (Real.abs_sin_le_one θ).trans (le_max_left _ _)⟩, hNe, hNb,
        hEq.1.2.trans (by linarith), hEq.2.2.1.trans hNC⟩
    have hParamDiff : ‖X.parameters p clockX θ - Y.parameters p clockY θ‖ ≤ max 1 (H : ℝ) * d := by
      have h₁ : d ≤ max 1 (H : ℝ) * d := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (H : ℝ)) (norm_nonneg _)
      have h₂ : (H : ℝ) * d ≤ max 1 (H : ℝ) * d :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      simp only [TripleMotion.parameters, Prod.sub_def, Prod.norm_def, max_le_iff, sub_self, norm_zero]
      exact ⟨(norm_nonneg _).trans h₁, hEn.trans h₁, hB.trans h₁, hxx.trans h₂, huu.trans h₂⟩
    have hRX (W : TripleMotion) (clock : ℝ ≃o ℝ) (J : Set ℝ)
        (hW : W.Elliptic p c C J) (hw : clock.symm θ ∈ J) :
        ‖W.inverseRate p clock θ‖ ≤ R := by
      have hE := hW _ hw
      unfold TripleMotion.inverseRate R
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
      exact div_le_div₀ hC.le hE.1.2 (Real.sqrt_pos_of_pos (by positivity))
        (Real.sqrt_le_sqrt (by linarith [hE.2.1]))
    have hFX := hParam X clockX I hX ht hAN
    have hFY := hParam Y clockY J hY hs hBN
    refine ⟨hRX X clockX I hX ht, hRX Y clockY J hY hs,
      hrr.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
      hxx, huu, hForce _ hFX hX'.2.1 hX'.1.1, hForce _ hFY hY'.2.1 hY'.1.1, ?_⟩
    exact (hForceDiff _ _ hFX hX'.2.1 hX'.1.1 hFY hY'.2.1 hY'.1.1).trans
      ((mul_le_mul_of_nonneg_left hParamDiff hK').trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  · exact fun z w hz hw hzr hwr hze hwe ↦ hZero z w hz hzr hze hw hwr hwe

end SixBody

