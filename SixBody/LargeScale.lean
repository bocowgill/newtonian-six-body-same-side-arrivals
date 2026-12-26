module

public import SixBody.ObservedVolume
public import SixBody.BoundedScale

/-!
# Phase volume at large dyadic length
-/

@[expose] public noncomputable section

namespace SixBody

open Filter MeasureTheory Set
open scoped ENNReal

private theorem exists_rayThreshold {J C c : ℝ} (hJ : 0 < J) (hC : 1 ≤ C) (hc : 0 < c) :
    ∃ Λ ≥ (1 : ℝ), ∀ L ≥ Λ,
      let d := J * (1 + Real.log (1 + C * L)) / L
      d ≤ 1 ∧ d / c ≤ 1 := by
  let δ := min 1 c
  let ε := δ / (2 * J)
  have hδ : 0 < δ := lt_min (by norm_num) hc
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨L₁, hlog⟩ := eventually_atTop.mp
    (Asymptotics.isLittleO_iff.mp Real.isLittleO_log_id_atTop hε)
  let M := 1 + Real.log (1 + C)
  refine ⟨max 1 (max L₁ (M / ε)), le_max_left _ _, fun L hL ↦ ?_⟩
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hLp : 0 < L := zero_lt_one.trans_le hL₁
  have hC' : 0 ≤ C := zero_le_one.trans hC
  have hlogL := hlog L ((le_max_of_le_right (le_max_left _ _)).trans hL)
  simp only [id_eq] at hlogL
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL₁),
    abs_of_pos hLp] at hlogL
  have hM := (div_le_iff₀ hε).mp ((le_max_of_le_right (le_max_right L₁ (M / ε))).trans hL)
  have hlogCL : Real.log (1 + C * L) ≤ Real.log (1 + C) + Real.log L := by
    rw [← Real.log_mul (by positivity : 1 + C ≠ 0) hLp.ne']
    apply Real.log_le_log (by positivity)
    linarith
  have hd : J * (1 + Real.log (1 + C * L)) / L ≤ δ := by
    apply (div_le_iff₀ hLp).mpr
    have hb : 1 + Real.log (1 + C * L) ≤ 2 * ε * L := by dsimp [M] at hM; linarith
    refine (mul_le_mul_of_nonneg_left hb hJ.le).trans_eq ?_
    dsimp [ε]
    field_simp
  exact ⟨hd.trans (min_le_left _ _), (div_le_one hc).mpr (hd.trans (min_le_right _ _))⟩

private abbrev ObservationLabel := Finset Label × FlightLabels × FlightLabels

/-- The large-length estimate after taking the finite union over all flight labels. -/
theorem exists_observed_volumeBound (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    {c C s₀ A : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (hs₀ : 2 ≤ s₀) (hA : 0 ≤ A) :
    ∃ Λ ≥ (1 : ℝ), ∃ K ≥ (0 : ℝ), ∀ L ≥ Λ, ∀ W > (0 : ℝ),
      volume (allObserved m c C s₀ L ∩ scaledConserved m A W) ≤
        ENNReal.ofReal (K * W ^ 5 * L ^ 3 * (1 + Real.log (1 + C * L)) ^ 4) := by
  classical
  let S (i : ObservationLabel) (L W : ℝ) :=
    labeledObserved m i.1 i.2.1 i.2.2 c C s₀ L ∩ scaledConserved m A W
  have hsingle (i : ObservationLabel) :
      ∃ Λ ≥ (1 : ℝ), ∃ K ≥ (0 : ℝ), ∀ L ≥ Λ, ∀ W > (0 : ℝ),
        volume (S i L W) ≤ ENNReal.ofReal (K * W ^ 5 * L ^ 3 * (1 + Real.log (1 + C * L)) ^ 4) := by
    by_cases hv : i.1.card = 3 ∧ (i.2.1.flight 0).LabelsValid i.1 ∧
        (i.2.2.flight 0).LabelsValid i.1
    · obtain ⟨J, L₀, K, hJ, hL₀, hK, hest⟩ :=
        labeled_observed_volume m hm i.1 hv.1 i.2.1 i.2.2 hv.2.1 hv.2.2 hc hC hs₀ hA
      obtain ⟨Λ, hΛ, hRay⟩ := exists_rayThreshold hJ hC hc
      refine ⟨max Λ L₀, hΛ.trans (le_max_left _ _), K * J ^ 4, by positivity, ?_⟩
      intro L hL W hW
      have hLp : 0 < L := zero_lt_one.trans_le (hΛ.trans ((le_max_left _ _).trans hL))
      obtain ⟨hd, hdc⟩ := hRay L ((le_max_left _ _).trans hL)
      refine (hest L ((le_max_right _ _).trans hL) W hW hd hdc).trans_eq ?_
      congr 1
      field_simp
    · refine ⟨1, le_rfl, 0, le_rfl, fun L _ W _ ↦ ?_⟩
      have hEmpty : S i L W = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun _ hz ↦ hv (labels_of_labeledObserved hz.1))
      rw [hEmpty, measure_empty]
      exact zero_le
  choose Λ hΛ K hK hest using hsingle
  let Λ₀ : ℝ := 1 + ∑ i, Λ i
  refine ⟨Λ₀, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ zero_le_one.trans (hΛ i)),
    ∑ i, K i, Finset.sum_nonneg fun i _ ↦ hK i, ?_⟩
  intro L hL W hW
  have hΛi (i : ObservationLabel) : Λ i ≤ L := by
    refine (Finset.single_le_sum (fun j _ ↦ zero_le_one.trans (hΛ j))
      (Finset.mem_univ i)).trans (le_trans ?_ hL)
    exact le_add_of_nonneg_left zero_le_one
  have hsets : allObserved m c C s₀ L ∩ scaledConserved m A W = ⋃ i, S i L W := by
    ext z
    simp only [allObserved_eq_union_labeled, mem_inter_iff, mem_iUnion, S]
    exact ⟨fun ⟨⟨D, f, g, hz⟩, hz'⟩ ↦ ⟨⟨D, f, g⟩, hz, hz'⟩,
      fun ⟨i, hz, hz'⟩ ↦ ⟨⟨i.1, i.2.1, i.2.2, hz⟩, hz'⟩⟩
  rw [hsets]
  calc
    _ ≤ ∑ i, volume (S i L W) := by simpa only [tsum_fintype] using measure_iUnion_le (S · L W)
    _ ≤ ∑ i, ENNReal.ofReal (K i * W ^ 5 * L ^ 3 * (1 + Real.log (1 + C * L)) ^ 4) :=
      Finset.sum_le_sum fun i _ ↦ hest i L (hΛi i) W hW
    _ = _ := by
      have hLp : 0 ≤ L := zero_le_one.trans
        ((le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ zero_le_one.trans (hΛ i))).trans hL)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (hK i)
        (pow_nonneg hW.le _)) (pow_nonneg hLp _)) (by positivity))]
      simp only [Finset.sum_mul]

/-- An observable dyadic region in the original phase coordinates. -/
def largeDyadicRegion (m : Label → ℝ) (A c C s₀ : ℝ) (n k : ℕ) : Set Phase :=
  normalizePhase ((2 : ℝ) ^ n) ⁻¹'
    (allObserved m c C s₀ ((2 : ℝ) ^ k) ∩ scaledConserved m A ((2 : ℝ) ^ n))

theorem measurableSet_largeDyadicRegion (m : Label → ℝ) (A c C : ℝ) {s₀ : ℝ}
    (h₀ : 0 < s₀) (n k : ℕ) : MeasurableSet (largeDyadicRegion m A c C s₀ n k) := by
  refine ((measurableSet_allObserved m c C h₀ _).inter
    (isClosed_scaledConserved m A _).measurableSet).preimage ?_
  unfold normalizePhase
  fun_prop

theorem exists_largeDyadic_volumeBound (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    {A c C s₀ : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (hs₀ : 2 ≤ s₀) (hA : 0 ≤ A) :
    ∃ Λ ≥ (1 : ℝ), ∃ K ≥ (0 : ℝ), ∀ (n k : ℕ), Λ ≤ (2 : ℝ) ^ k →
      let W := (2 : ℝ) ^ n
      let L := (2 : ℝ) ^ k
      volume (largeDyadicRegion m A c C s₀ n k) ≤
        ENNReal.ofReal (K * W⁻¹ ^ 13 * L ^ 3 * (1 + Real.log (1 + C * L)) ^ 4) := by
  obtain ⟨Λ, hΛ, K, hK, hbound⟩ := exists_observed_volumeBound m hm hc hC hs₀ hA
  refine ⟨Λ, hΛ, K, hK, fun n k hk ↦ ?_⟩
  let W := (2 : ℝ) ^ n
  let L := (2 : ℝ) ^ k
  have hW : 0 < W := by positivity
  have hS : MeasurableSet (allObserved m c C s₀ L ∩ scaledConserved m A W) :=
    (measurableSet_allObserved m c C (by linarith) _).inter
      (isClosed_scaledConserved m A _).measurableSet
  change volume ((fun z : Phase ↦ (W ^ 2 • z.1, W⁻¹ • z.2)) ⁻¹' _) ≤ _
  rw [volume_normalized_phase_preimage hW hS]
  refine (mul_le_mul_right (hbound L hk W hW) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  change _ = K * W⁻¹ ^ 13 * L ^ 3 * (1 + Real.log (1 + C * L)) ^ 4
  field_simp

end SixBody

