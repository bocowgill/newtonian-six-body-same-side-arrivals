module

public import SixBody.PhaseDynamics
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Uniform bounds for the coefficients of the perturbing acceleration
-/

@[expose] public noncomputable section

namespace SixBody.Kepler

open FiveBodyGlobalMotion (Space spin spinMap)
open Set Metric
open scoped RealInnerProductSpace NNReal

/-- Angle coordinates, energy, Runge–Lenz vector, relative position and relative velocity. -/
abbrev ForcingInput := (ℝ × ℝ) × ℝ × Space × Space × Space

/-- Forcing in the eccentric phase variable, linear in the relative external acceleration. -/
def phaseOperator (z : ForcingInput) : Space →L[ℝ] SlowBinary :=
  let e := z.2.1
  let B := z.2.2.1
  let x := z.2.2.2.1
  let u := z.2.2.2.2
  let ν := Real.sqrt (-2 * e)
  let de := innerSL ℝ u
  let dB := -spinMap (spin x u) + (spinMap u).comp (spinMap x)
  let dX := -((2 * e)⁻¹ • dB - (2 / (2 * e) ^ 2) • de.smulRight B)
  let dY := (‖x‖ / ν) • ContinuousLinearMap.id ℝ Space +
    (ν ^ 3)⁻¹ • de.smulRight (‖x‖ • u)
  (‖x‖ / ν) • de.prod (dB.prod
    ((z.1.1 • dX - z.1.2 • dY).prod (z.1.2 • dX + z.1.1 • dY)))

theorem phaseOperator_apply (a b e : ℝ) (B x u f : Space) :
    phaseOperator ((a, b), e, B, x, u) f =
      (‖x‖ / Real.sqrt (-2 * e)) • physicalForcing a b e B x u f := by
  unfold phaseOperator physicalForcing
  simp only [smul_apply, ContinuousLinearMap.prod_apply,
    add_apply, sub_apply, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, smul_smul]
  have hspin (v w : Space) : spinMap v w = spin v w := rfl
  simp only [hspin, ← FiveBodyGlobalMotion.spin_swap f (spin x u)]
  simp only [div_eq_mul_inv]
  rw [show 2 * ((2 * e) ^ 2)⁻¹ * ⟪u, f⟫ = 2 * ⟪u, f⟫ * ((2 * e) ^ 2)⁻¹ by ring,
    show (Real.sqrt (-2 * e) ^ 3)⁻¹ * (⟪u, f⟫ * ‖x‖) =
      ⟪u, f⟫ * (Real.sqrt (-2 * e) ^ 3)⁻¹ * ‖x‖ by ring]

private theorem contDiffAt_spin_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Space} {z : E} (hf : ContDiffAt ℝ 1 f z) (hg : ContDiffAt ℝ 1 g z) :
    ContDiffAt ℝ 1 (fun w ↦ spin (f w) (g w)) z := by
  have hl := spinMap.contDiff.contDiffAt.comp z hf
  exact hl.clm_apply hg

private theorem contDiffAt_operator_prod {F G E : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Space →L[ℝ] F} {g : E → Space →L[ℝ] G} {x : E}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) :
    ContDiffAt ℝ 1 (fun w ↦ (f w).prod (g w)) x := by
  let L := (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := Space) (F := F) (G := G) ℝ).toContinuousLinearEquiv
  exact L.toContinuousLinearMap.contDiff.contDiffAt.comp x (hf.prodMk hg)

private theorem contDiffAt_phaseOperator {z : ForcingInput} (he : z.2.1 < 0)
    (hx : z.2.2.2.1 ≠ 0) : ContDiffAt ℝ 1 phaseOperator z := by
  let e := fun p : ForcingInput ↦ p.2.1
  let B := fun p : ForcingInput ↦ p.2.2.1
  let x := fun p : ForcingInput ↦ p.2.2.2.1
  let u := fun p : ForcingInput ↦ p.2.2.2.2
  let ν := fun p ↦ Real.sqrt (-2 * e p)
  have hν : ContDiffAt ℝ 1 ν z :=
    (by fun_prop : ContDiffAt ℝ 1 (fun p ↦ -2 * e p) z).sqrt (by dsimp [e]; linarith)
  have hν₀ : ν z ≠ 0 := (Real.sqrt_pos_of_pos (by dsimp [e]; linarith)).ne'
  have hr : ContDiffAt ℝ 1 (fun p ↦ ‖x p‖) z :=
    (by fun_prop : ContDiffAt ℝ 1 x z).norm ℝ hx
  have hrate := hr.div hν hν₀
  have hdB : ContDiffAt ℝ 1
      (fun p ↦ -spinMap (spin (x p) (u p)) + (spinMap (u p)).comp (spinMap (x p))) z := by
    apply ContDiffAt.add
    · exact (spinMap.contDiff.contDiffAt.comp z (contDiffAt_spin_comp (by fun_prop) (by fun_prop))).neg
    · apply ContDiffAt.clm_comp
      · exact spinMap.contDiff.contDiffAt.comp z (by fun_prop)
      · exact spinMap.contDiff.contDiffAt.comp z (by fun_prop)
  have hdE : ContDiffAt ℝ 1 (fun p ↦ innerSL ℝ (u p)) z :=
    (innerSL ℝ).contDiff.contDiffAt.comp z (by fun_prop)
  have he₂ : 2 * e z ≠ 0 := mul_ne_zero (by norm_num) he.ne
  have hdX : ContDiffAt ℝ 1 (fun p ↦ -((2 * e p)⁻¹ •
      (-spinMap (spin (x p) (u p)) + (spinMap (u p)).comp (spinMap (x p))) -
      (2 / (2 * e p) ^ 2) • (innerSL ℝ (u p)).smulRight (B p))) z := by
    apply ContDiffAt.neg
    apply ContDiffAt.sub
    · exact ((by fun_prop : ContDiffAt ℝ 1 (fun p ↦ 2 * e p) z).inv he₂).fun_smul hdB
    · have hp := (by fun_prop : ContDiffAt ℝ 1 (fun p ↦ 2 * e p) z).pow 2
      exact (contDiffAt_const.div hp (pow_ne_zero 2 he₂)).fun_smul
        (hdE.smulRight (by fun_prop))
  have hdY : ContDiffAt ℝ 1 (fun p ↦ (‖x p‖ / ν p) • ContinuousLinearMap.id ℝ Space +
      (ν p ^ 3)⁻¹ • (innerSL ℝ (u p)).smulRight (‖x p‖ • u p)) z := by
    apply ContDiffAt.add (hrate.fun_smul contDiffAt_const)
    exact ((hν.pow 3).inv (pow_ne_zero 3 hν₀)).fun_smul
      (hdE.smulRight (hr.fun_smul (by fun_prop)))
  unfold phaseOperator
  dsimp only
  apply hrate.fun_smul
  apply contDiffAt_operator_prod hdE
  apply contDiffAt_operator_prod hdB
  apply contDiffAt_operator_prod
  · exact ((by fun_prop : ContDiffAt ℝ 1 (fun p : ForcingInput ↦ p.1.1) z).fun_smul hdX).sub
      ((by fun_prop : ContDiffAt ℝ 1 (fun p : ForcingInput ↦ p.1.2) z).fun_smul hdY)
  · exact ((by fun_prop : ContDiffAt ℝ 1 (fun p : ForcingInput ↦ p.1.2) z).fun_smul hdX).add
      ((by fun_prop : ContDiffAt ℝ 1 (fun p : ForcingInput ↦ p.1.1) z).fun_smul hdY)

/-- Uniform operator and Lipschitz bounds on the compact set of allowed coefficients. -/
theorem exists_phaseOperator_bounds {c M : ℝ} (hc : 0 < c) :
    ∃ A K : ℝ, 0 ≤ A ∧ 0 ≤ K ∧
      (∀ z : ForcingInput, ‖z‖ ≤ M → z.2.1 ≤ -c → c ≤ ‖z.2.2.2.1‖ →
        ‖phaseOperator z‖ ≤ A) ∧
      (∀ z w : ForcingInput,
        ‖z‖ ≤ M → z.2.1 ≤ -c → c ≤ ‖z.2.2.2.1‖ →
        ‖w‖ ≤ M → w.2.1 ≤ -c → c ≤ ‖w.2.2.2.1‖ →
        ‖phaseOperator z - phaseOperator w‖ ≤ K * ‖z - w‖) := by
  let D : Set ForcingInput := closedBall 0 M ∩
    ({z | z.2.1 ≤ -c} ∩ {z | c ≤ ‖z.2.2.2.1‖})
  have hD : IsCompact D := (isCompact_closedBall _ _).inter_right
    ((isClosed_le (by fun_prop) continuous_const).inter (isClosed_le continuous_const (by fun_prop)))
  have hloc : LocallyLipschitzOn D phaseOperator := by
    intro z hz
    have he : z.2.1 < 0 := hz.2.1.trans_lt (neg_lt_zero.mpr hc)
    have hx : z.2.2.2.1 ≠ 0 := norm_ne_zero_iff.mp (hc.trans_le hz.2.2).ne'
    obtain ⟨K, t, ht, hft⟩ := (contDiffAt_phaseOperator he hx).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hft⟩
  obtain ⟨A, hA⟩ := hD.exists_bound_of_continuousOn hloc.continuousOn
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact hD
  have hm (z : ForcingInput) (hz : ‖z‖ ≤ M) (he : z.2.1 ≤ -c) (hx : c ≤ ‖z.2.2.2.1‖) :
      z ∈ D :=
    ⟨by simpa only [mem_closedBall, dist_zero_right] using hz, he, hx⟩
  refine ⟨max A 0, K, le_max_right _ _, K.coe_nonneg, ?_, ?_⟩
  · exact fun z hz he hx ↦ (hA z (hm z hz he hx)).trans (le_max_left _ _)
  · intro z w hz he hx hw he' hx'
    simpa only [dist_eq_norm] using hK.dist_le_mul z (hm z hz he hx) w (hm w hw he' hx')

private theorem contDiffAt_slowBinary_zero (m : ℝ) {w : Space × Space}
    (hx : w.1 ≠ 0) (he : energy m w.1 w.2 < 0) :
    ContDiffAt ℝ 1 (fun z : Space × Space ↦ slowBinary m 0 z.1 z.2) w := by
  have hr := (contDiffAt_fst : ContDiffAt ℝ 1 (fun z : Space × Space ↦ z.1) w).norm ℝ hx
  have hp : ContDiffAt ℝ 1 (fun z : Space × Space ↦ m * FiveBodyGlobalMotion.newton z.1) w := by
    simpa only [FiveBodyGlobalMotion.newton, one_div, Pi.inv_apply] using
      (contDiffAt_const (c := m)).mul ((hr.inv (norm_ne_zero_iff.mpr hx)).neg)
  have hE : ContDiffAt ℝ 1 (fun z : Space × Space ↦ energy m z.1 z.2) w :=
    ((contDiffAt_snd.norm_sq (𝕜 := ℝ)).div_const 2).add hp
  have hB : ContDiffAt ℝ 1 (fun z : Space × Space ↦ eccentricityVector m z.1 z.2) w :=
    (contDiffAt_spin_comp contDiffAt_snd (contDiffAt_spin_comp contDiffAt_fst contDiffAt_snd)).add
      (hp.fun_smul contDiffAt_fst)
  have hX : ContDiffAt ℝ 1 (fun z : Space × Space ↦ chartX m z.1 z.2) w :=
    contDiffAt_fst.sub (((contDiffAt_const.mul hE).inv (mul_ne_zero (by norm_num) he.ne)).fun_smul hB)
  have hν : ContDiffAt ℝ 1 (fun z : Space × Space ↦ Real.sqrt (-2 * energy m z.1 z.2)) w :=
    (contDiffAt_const.mul hE).sqrt (by linarith)
  have hY : ContDiffAt ℝ 1 (fun z : Space × Space ↦ chartY m z.1 z.2) w :=
    (hν.inv (Real.sqrt_pos_of_pos (by linarith)).ne').fun_smul (hr.fun_smul contDiffAt_snd)
  simpa only [slowBinary, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, sub_zero, zero_add]
    using hE.prodMk (hB.prodMk (hX.prodMk hY))

/-- A single compact domain controls the size of the rotating chart for every angle
and its Lipschitz constant at phase zero. -/
theorem exists_slowBinary_bounds (m : ℝ) {c H : ℝ} (hc : 0 < c) :
    ∃ A K : ℝ, 0 ≤ A ∧ 0 ≤ K ∧
      (∀ θ (z : Space × Space), ‖z‖ ≤ H → c ≤ ‖z.1‖ → energy m z.1 z.2 ≤ -c →
        ‖slowBinary m θ z.1 z.2‖ ≤ A) ∧
      (∀ z w : Space × Space, ‖z‖ ≤ H → c ≤ ‖z.1‖ → energy m z.1 z.2 ≤ -c →
        ‖w‖ ≤ H → c ≤ ‖w.1‖ → energy m w.1 w.2 ≤ -c →
        ‖slowBinary m 0 z.1 z.2 - slowBinary m 0 w.1 w.2‖ ≤ K * ‖z - w‖) := by
  let S : Set (Space × Space) := closedBall 0 H ∩ {z | c ≤ ‖z.1‖}
  have hS : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))
  have he : ContinuousOn (fun z : Space × Space ↦ energy m z.1 z.2) S := by
    unfold energy FiveBodyGlobalMotion.newton
    apply ContinuousOn.add (by fun_prop)
    have hr : ContinuousOn (fun z : Space × Space ↦ ‖z.1‖) S := by fun_prop
    exact continuousOn_const.mul
      (continuousOn_const.div hr fun z hz ↦ (hc.trans_le hz.2).ne').neg
  let D := S ∩ {z | energy m z.1 z.2 ≤ -c}
  have hD : IsCompact D := hS.of_isClosed_subset
    (he.preimage_isClosed_of_isClosed hS.isClosed (isClosed_Iic (a := -c))) inter_subset_left
  have hlocal : LocallyLipschitzOn D (fun z : Space × Space ↦ slowBinary m 0 z.1 z.2) := by
    intro z hz
    have hh := contDiffAt_slowBinary_zero m (norm_ne_zero_iff.mp (hc.trans_le hz.1.2).ne')
      (hz.2.trans_lt (neg_lt_zero.mpr hc))
    obtain ⟨K, t, ht, hft⟩ := hh.exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hft⟩
  obtain ⟨A, hA⟩ := hD.exists_bound_of_continuousOn hlocal.continuousOn
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hD
  have hm (z : Space × Space) (hz : ‖z‖ ≤ H) (hrz : c ≤ ‖z.1‖) (hez : energy m z.1 z.2 ≤ -c) :
      z ∈ D := ⟨⟨by simpa only [mem_closedBall, dist_zero_right] using hz, hrz⟩, hez⟩
  refine ⟨2 * max A 0, K, by positivity, K.coe_nonneg, ?_, ?_⟩
  · intro θ z hz hrz hez
    have hb := (hA z (hm z hz hrz hez)).trans (le_max_left A 0)
    simp only [slowBinary, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, sub_zero,
      zero_add, Prod.norm_def] at hb
    have hE := (le_max_left ‖energy m z.1 z.2‖ _).trans hb
    have hB := (le_max_left ‖eccentricityVector m z.1 z.2‖ _).trans ((le_max_right _ _).trans hb)
    have hX := (le_max_left ‖chartX m z.1 z.2‖ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
    have hY := (le_max_right _ ‖chartY m z.1 z.2‖).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
    have hScale {r : ℝ} (hr : |r| ≤ 1) {x : Space} (hx : ‖x‖ ≤ max A 0) :
        ‖r • x‖ ≤ max A 0 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans hx
    simp only [slowBinary, Prod.norm_def, max_le_iff]
    exact ⟨hE.trans (by linarith [le_max_right A 0] : max A 0 ≤ 2 * max A 0),
      hB.trans (by linarith [le_max_right A 0]),
      (norm_sub_le _ _).trans ((add_le_add (hScale (Real.abs_cos_le_one θ) hX)
        (hScale (Real.abs_sin_le_one θ) hY)).trans_eq (by ring)),
      (norm_add_le _ _).trans ((add_le_add (hScale (Real.abs_sin_le_one θ) hX)
        (hScale (Real.abs_cos_le_one θ) hY)).trans_eq (by ring))⟩
  · intro z w hz hrz hez hw hrw hew
    simpa only [dist_eq_norm] using hK.dist_le_mul z (hm z hz hrz hez) w (hm w hw hrw hew)

end SixBody.Kepler

