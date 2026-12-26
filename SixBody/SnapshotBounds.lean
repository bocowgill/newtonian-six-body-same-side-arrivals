module

public import SixBody.CollapsedCoordinates
public import SixBody.PhysicalBounds

/-!
# Position, velocity and conserved bounds at an observation point
-/

@[expose] public noncomputable section

namespace SixBody

open Set Finset Metric
open FiveBodyGlobalMotion (Space totalSpin)

structure SnapshotGeometry (D : Finset Label) (C L : ℝ) (z : Phase) : Prop where
  inside : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ‖z.1 i - z.1 j‖ ≤ C
  outside : ∀ i j : Label, i ≠ j → i ∉ D ∨ j ∉ D → ‖z.1 i - z.1 j‖ ≤ C * L
  speed : ∀ i, ‖z.2 i‖ ≤ C

theorem geometry_of_observed {D : Finset Label} {m : Label → ℝ} {c C s₀ L δ R : ℝ}
    {f b : Flight} {N : NNReal} {z : Phase}
    (h : z ∈ observed f b m D δ c C s₀ L R N) :
    SnapshotGeometry D C L z := by
  obtain ⟨⟨pa, pb⟩, ⟨⟨hpa, _⟩, _, hExt, _, _⟩, hz⟩ := h
  change evalArc pa.2 0 = z at hz
  have hCore := hpa.2.2.2.1
  have hSpeeds := hpa.2.2.2.2
  have he : evalArc pa.2 0 = pa.2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
    unfold evalArc unitTime
    rw [projIcc_of_mem _ (left_mem_Icc.mpr zero_le_one)]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj hij
    have hh := (hCore ⟨0, left_mem_Icc.mpr zero_le_one⟩ i hi j hj hij).2
    simpa only [coreState, Subtype.coe_mk, mul_zero, zero_div, hz] using hh
  · exact fun i j hij hout ↦ by simpa only [hz] using (hExt i j hij hout).2
  · intro i
    rw [← hz, he]
    exact (hSpeeds ⟨0, left_mem_Icc.mpr zero_le_one⟩).1 i

def normalizePhase (W : ℝ) (z : Phase) : Phase := (W ^ 2 • z.1, W⁻¹ • z.2)

theorem normalizePhase_spin (m : Label → ℝ) {W : ℝ} (hW : 0 < W) (z : Phase) :
    totalSpin m (normalizePhase W z).1 (normalizePhase W z).2 = W • totalSpin m z.1 z.2 := by
  unfold normalizePhase totalSpin
  simp only [Pi.smul_apply, FiveBodyGlobalMotion.spin_smul_left, FiveBodyGlobalMotion.spin_smul_right,
    smul_smul, Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  congr 1
  field_simp

theorem normalizePhase_conserved_bounds {m : Label → ℝ} {W A : ℝ} (hW : 0 < W) {z : Phase}
    (hz : z ∈ conservedRegion m A) :
    let w := normalizePhase W z
    ‖center m Finset.univ w.1‖ ≤ A * W ^ 2 ∧
    ‖center m Finset.univ w.2‖ ≤ A / W ∧ ‖totalSpin m w.1 w.2‖ ≤ A * W := by
  have h1 := hz.1
  have h2 := hz.2.1
  have h3 := hz.2.2
  have hS := normalizePhase_spin m hW z
  dsimp only [normalizePhase]
  refine ⟨?_, ?_, ?_⟩
  · rw [center_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg W), mul_comm A]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg W)
  · rw [center_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hW.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hW.le)
  · change ‖totalSpin m (normalizePhase W z).1 (normalizePhase W z).2‖ ≤ A * W
    rw [hS, norm_smul, Real.norm_of_nonneg hW.le, mul_comm A]
    exact mul_le_mul_of_nonneg_left h3 hW.le

theorem TripleLabels.innerCoordinates_box (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    {C L : ℝ} {z : Phase} (hz : SnapshotGeometry I.labels C L z) :
    ((I.innerCoordinates m hm z).2).1 ∈ siteBox C (2 * C) ∧
    ((I.innerCoordinates m hm z).2).2 ∈ siteBox C (2 * C) := by
  let B := I.binary
  have hib : I.first ∈ B := by simp [B, TripleLabels.binary]
  have hjb : I.second ∈ B := by simp [B, TripleLabels.binary]
  have hthird : I.third ∈ I.labels := by simp [TripleLabels.labels]
  have hp : B.Nonempty := ⟨I.first, hib⟩
  have hM : 0 < ∑ i ∈ B, m i := sum_pos (fun i _ ↦ hm i) hp
  have hh : ‖z.1 I.third - center m B z.1‖ ≤ C := by
    rw [← center_const m B hM.ne' (z.1 I.third), ← center_sub]
    refine center_norm_le m hm _ hp fun j hj ↦ hz.inside I.third hthird j (I.binary_subset hj) ?_
    exact fun he ↦ I.third_notMem_binary (he.symm ▸ hj)
  have hu : ‖z.2 I.third - center m B z.2‖ ≤ 2 * C := by
    exact (norm_sub_le _ _).trans ((add_le_add (hz.speed I.third)
      (center_norm_le m hm _ hp (fun i _ ↦ hz.speed i))).trans_eq (by ring))
  rw [I.innerCoordinates_apply m hm]
  simp only [siteBox, Prod.fst_sub, Prod.snd_sub, mem_prod, mem_closedBall, dist_zero_right]
  refine ⟨⟨?_, ?_⟩, hz.inside _ (I.binary_subset hjb) _ (I.binary_subset hib) I.first_ne_second.symm, ?_⟩
  · change ‖z.1 I.third - (I.pair m hm).center (z.1 I.first) (z.1 I.second)‖ ≤ C
    rwa [I.center_binary m hm] at hh
  · change ‖z.2 I.third - (I.pair m hm).center (z.2 I.first) (z.2 I.second)‖ ≤ 2 * C
    rwa [I.center_binary m hm] at hu
  · exact (norm_sub_le _ _).trans ((add_le_add (hz.speed I.second) (hz.speed I.first)).trans_eq (by ring))

end SixBody

