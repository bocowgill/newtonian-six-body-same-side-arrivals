module

public import SixBody.JacobiCoordinates
public import SixBody.PhaseVolume

/-!
# Volume under phase changes of coordinates
-/

@[expose] public noncomputable section

namespace SixBody

open Set MeasureTheory Metric
open scoped ENNReal NNReal

scoped instance productHaar {X Y : Type*} [AddGroup X] [AddGroup Y]
    [TopologicalSpace X] [TopologicalSpace Y] [MeasureSpace X] [MeasureSpace Y]
    [MeasurableAdd₂ X] [MeasurableAdd₂ Y] [SFinite (volume : Measure Y)]
    [Measure.IsAddHaarMeasure (volume : Measure X)] [Measure.IsAddHaarMeasure (volume : Measure Y)] :
    Measure.IsAddHaarMeasure (volume : Measure (X × Y)) := by
  rw [Measure.volume_eq_prod]
  infer_instance

scoped instance configHaar : Measure.IsAddHaarMeasure (volume : Measure Config) := by
  change Measure.IsAddHaarMeasure (Measure.pi fun _ : Label ↦ (volume : Measure Space))
  infer_instance

theorem exists_volume_linear_image_factor {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F]
    [Measure.IsAddHaarMeasure (volume : Measure F)] (j : E ≃ₗ[ℝ] F) :
    ∃ κ : ℝ≥0, ∀ S : Set E, MeasurableSet S → volume S = (κ : ℝ≥0∞) * volume (j '' S) := by
  let μ := (volume : Measure E).map j
  let κ := Measure.addHaarScalarFactor μ (volume : Measure F)
  have hμ : μ = κ • volume := Measure.isAddLeftInvariant_eq_smul μ volume
  refine ⟨κ, fun S hS ↦ ?_⟩
  have hM : MeasurableSet (j '' S) :=
    j.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hS
  have hmap := Measure.map_apply (μ := volume) j.toContinuousLinearEquiv.continuous.measurable hM
  change μ (j '' S) = volume (j ⁻¹' (j '' S)) at hmap
  rw [preimage_image_eq _ j.injective, hμ] at hmap
  change (κ : ℝ≥0∞) * volume (j '' S) = volume S at hmap
  exact hmap.symm

theorem volume_scaled_product_preimage {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F]
    [Measure.IsAddHaarMeasure (volume : Measure F)]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {S : Set (E × F)} (hS : MeasurableSet S) :
    volume ((fun z : E × F ↦ (a • z.1, b • z.2)) ⁻¹' S) =
      ENNReal.ofReal (a⁻¹ ^ Module.finrank ℝ E * b⁻¹ ^ Module.finrank ℝ F) * volume S := by
  have hmap := Measure.map_apply (μ := volume) (f := fun z : E × F ↦ (a • z.1, b • z.2))
    (by fun_prop) hS
  change (Measure.map (Prod.map (a • ·) (b • ·)) volume) S = _ at hmap
  rw [Measure.volume_eq_prod] at hmap
  rw [← Measure.map_prod_map volume volume (measurable_const_smul a) (measurable_const_smul b),
    Measure.map_addHaar_smul volume ha.ne', Measure.map_addHaar_smul volume hb.ne',
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, smul_apply,
    smul_eq_mul, ← ENNReal.ofReal_mul (abs_nonneg _),
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), ← inv_pow, ← inv_pow,
    ← Measure.volume_eq_prod] at hmap
  exact hmap.symm

theorem config_finrank : Module.finrank ℝ Config = 18 := by
  rw [Module.finrank_pi_fintype, finrank_euclideanSpace_fin]
  norm_num

theorem volume_normalized_phase_preimage {W : ℝ} (hW : 0 < W) {S : Set Phase}
    (hS : MeasurableSet S) :
    volume ((fun z : Phase ↦ (W ^ 2 • z.1, W⁻¹ • z.2)) ⁻¹' S) =
      ENNReal.ofReal (W⁻¹ ^ 18) * volume S := by
  rw [volume_scaled_product_preimage (by positivity : 0 < W ^ 2) (by positivity : 0 < W⁻¹) hS,
    config_finrank, inv_inv, ← inv_pow, ← pow_mul]
  have h : W⁻¹ ^ (2 * 18) * W ^ 18 = W⁻¹ ^ 18 := by
    rw [show 2 * 18 = 18 + 18 by decide, pow_add, mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hW.ne', one_pow, mul_one]
  rw [h]

def siteBox (A B : ℝ) : Set Site := Metric.closedBall 0 A ×ˢ Metric.closedBall 0 B

theorem siteBox_volume {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    volume (siteBox A B) ≤ ENNReal.ofReal (64 * A ^ 3 * B ^ 3) := by
  have hBall {R : ℝ} (hR : 0 ≤ R) :
      volume (Metric.closedBall (0 : Space) R) ≤ ENNReal.ofReal (8 * R ^ 3) :=
    FiveBodyGlobalMotion.volume_bounded hR _ fun x hx ↦
      by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  rw [siteBox, Measure.volume_eq_prod, Measure.prod_prod]
  exact (mul_le_mul' (hBall hA) (hBall hB)).trans_eq (by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring)

end SixBody

