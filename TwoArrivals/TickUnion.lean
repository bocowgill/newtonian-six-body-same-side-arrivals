module

public import TwoArrivals.SliceBudget
public import SixBody.SnapshotBounds

/-! # Finite summation over the two phase tick indices -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set MeasureTheory SixBody
open scoped ENNReal NNReal BigOperators SixBody

set_option synthInstance.maxSize 512 in
theorem volume_replay_union {P : Type*} [MeasureSpace P] {N : ℕ} {W L R K : ℝ} (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hK : 0 ≤ K) (hN : (N : ℝ) ≤ R * L)
    (S : Fin N × Fin N → Set P)
    (h : ∀ i, volume (S i) ≤ ENNReal.ofReal (K * W ^ 5 * L)) :
    volume (⋃ i, S i) ≤ ENNReal.ofReal (K * R ^ 2 * W ^ 5 * L ^ 3) := by
  calc
    _ ≤ ∑ i, volume (S i) := by simpa only [tsum_fintype] using measure_iUnion_le S
    _ ≤ ∑ _ : Fin N × Fin N, ENNReal.ofReal (K * W ^ 5 * L) :=
      Finset.sum_le_sum fun i _ ↦ h i
    _ = ENNReal.ofReal ((N : ℝ) ^ 2 * (K * W ^ 5 * L)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      push_cast
      ring_nf
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      calc
        _ ≤ (R * L) ^ 2 * (K * W ^ 5 * L) := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2) (by positivity)
        _ = _ := by ring)

local instance replay_velocityHaar : Measure.IsAddHaarMeasure (volume : Measure (Fin 4 → Space)) := by
  change Measure.IsAddHaarMeasure (Measure.pi fun _ : Fin 4 ↦ (volume : Measure Space))
  infer_instance

set_option synthInstance.maxSize 2048 in
theorem exists_replay_chart_volumeFactor {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : Itinerary) :
    ∃ B : ℝ≥0, ∀ S : Set Phase, MeasurableSet S → volume S = (B : ℝ≥0∞) *
      volume (replayChart m hm I '' S) := by
  exact exists_volume_linear_image_factor (replayChart m hm I)

set_option synthInstance.maxSize 512 in
theorem physical_snapshot_volume {W L K : ℝ} (hW : 0 < W)
    {S : Set Phase} (hS : MeasurableSet S) (hvol : volume S ≤ ENNReal.ofReal (K * W ^ 5 * L ^ 3)) :
    volume (normalizePhase W ⁻¹' S) ≤ ENNReal.ofReal (K * W⁻¹ ^ 13 * L ^ 3) := by
  change volume ((fun z : Phase ↦ (W ^ 2 • z.1, W⁻¹ • z.2)) ⁻¹' S) ≤ _
  rw [volume_normalized_phase_preimage hW hS]
  refine (mul_le_mul_right hvol _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end TwoArrivals
