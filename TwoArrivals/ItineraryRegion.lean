module

public import TwoArrivals.RawSnapshot

/-! # Summing the observed volume for one itinerary -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set MeasureTheory SixBody
open scoped ENNReal

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1500000 in
theorem exists_itinerary_regions {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : Itinerary)
    {c C H A : ℝ} (hc : 0 < c) (hC : 0 < C) (hA : 0 ≤ A) :
    ∃ Λ ≥ (1 : ℝ), ∃ K ≥ (0 : ℝ), ∃ S : ℝ → ℝ → Set Phase,
      (∀ W L, MeasurableSet (S W L)) ∧
      (∀ W ≥ (1 : ℝ), ∀ L ≥ Λ, volume (S W L) ≤ ENNReal.ofReal (K * W ^ 5 * L ^ 3)) ∧
      ∀ {W L}, 1 ≤ W → Λ ≤ L → ∀ (P : RawSnapshot m I c C H L),
      (∀ s ∈ Icc 0 P.s₂, ‖center m Finset.univ (P.q s)‖ ≤ A * W ^ 2 ∧
        ‖center m Finset.univ (P.v s)‖ ≤ A / W ∧
        ‖FiveBodyGlobalMotion.totalSpin m (P.q s) (P.v s)‖ ≤ A * W) →
      ∀ ζ ∈ Icc (0 : ℝ) 1, (P.q ζ, P.v ζ) ∈ S W L := by
  let R₁ := rateUpper hm I.firstLeg c
  let R₂ := rateUpper hm I.secondLeg c
  have hR₁ : 0 ≤ R₁ := by unfold R₁ rateUpper; positivity
  have hR₂ : 0 ≤ R₂ := by unfold R₂ rateUpper; positivity
  let F := 1 + (R₁ + R₂) * (1 + C)
  have hF : 0 < F := by unfold F; positivity
  let σ := c / (2 * F)
  have hσ : 0 < σ := by unfold σ; positivity
  have hσF : 2 * σ * F = c := by unfold σ; field_simp
  have hSig₁ : 2 * σ * R₁ ≤ c := by
    have h := le_mul_of_one_le_right (add_nonneg hR₁ hR₂) (by linarith : 1 ≤ 1 + C)
    have h' : R₁ ≤ F := by unfold F; linarith
    exact (mul_le_mul_of_nonneg_left h' (by positivity)).trans_eq hσF
  have hSig₂ : 2 * σ * R₂ ≤ c := by
    have h := le_mul_of_one_le_right (add_nonneg hR₁ hR₂) (by linarith : 1 ≤ 1 + C)
    have h' : R₂ ≤ F := by unfold F; linarith
    exact (mul_le_mul_of_nonneg_left h' (by positivity)).trans_eq hσF
  have hSig₃ : 2 * σ * (R₁ * C) ≤ c := by
    have h' : R₁ * C ≤ F := by unfold F; nlinarith only [hR₁, hR₂, mul_nonneg hR₂ hC.le]
    exact (mul_le_mul_of_nonneg_left h' (by positivity)).trans_eq hσF
  have hSig₄ : 2 * σ * (R₂ * C) ≤ c := by
    have h' : R₂ * C ≤ F := by unfold F; nlinarith only [hR₁, hR₂, mul_nonneg hR₁ hC.le]
    exact (mul_le_mul_of_nonneg_left h' (by positivity)).trans_eq hσF
  obtain ⟨A₁, A₂, hA₁, hA₂, hVol⟩ := exists_normalized_snapshot_volume hm I hc hC hσ
  obtain ⟨J⟩ := exists_schedule hm I (H := H) hc hC hSig₁ hSig₂ hSig₃ hSig₄ A₁ A₂
  let u := 2 * J.buffer + J.radius
  have hRad : 0 ≤ J.radius := (inv_nonneg.mpr (by unfold rateLower; positivity)).trans J.firstRate
  have hB₀ : 0 ≤ J.buffer := zero_le_one.trans J.nearBuffer
  have hu : 0 ≤ u := by unfold u; positivity
  have hρ : 0 < J.ratio := zero_lt_one.trans_le J.ratio_one
  let f := σ / (2 * J.ratio)
  have hf : 0 < f := by unfold f; positivity
  let Y := C + 2 * C * (J.buffer + J.radius)
  have hY : 0 ≤ Y := by unfold Y; positivity
  obtain ⟨B, hB, hVol⟩ := hVol hf
    (show 0 ≤ max J.buffer u by exact hB₀.trans (le_max_left _ _)) J.ratio_one
  have hMass : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ ↦ (hm i).le
  obtain ⟨M, hM, hVol⟩ := hVol hA (show 0 ≤ 3 * C by positivity)
    (show 0 < 6 * C by positivity) (show 0 ≤ 3 * C by positivity)
    (show 0 ≤ snapshotSpin m A by unfold snapshotSpin; positivity [hMass]) hY
  let Λ := max (max J.threshold (2 * B)) (2 * C * u / f)
  have hΛ : 1 ≤ Λ := J.scaleLower.trans ((le_max_left _ _).trans (le_max_left _ _))
  let N (L : ℝ) : ℕ := ⌊J.ratio * L⌋₊ + 1
  let slice (W L : ℝ) (k : Fin (N L) × Fin (N L)) :=
    scheduledSlice J L f (snapshotRange A W C L) (snapshotLipschitz m c C L) k.1 k.2
  let eligible (L : ℝ) (k : Fin (N L) × Fin (N L)) : Prop :=
    A₁ ≤ (k.1.val : ℝ) ∧ L ≤ J.ratio * (k.1.val : ℝ) ∧
    A₂ ≤ (k.2.val : ℝ) ∧ L ≤ J.ratio * (k.2.val : ℝ)
  classical
  let T (W L : ℝ) (k : Fin (N L) × Fin (N L)) : Set Phase :=
    if eligible L k then
      (slice W L k).normalizedSnapshot hm I A W (3 * C) (6 * C) (3 * C) (snapshotSpin m A) Y
    else ∅
  let S (W L : ℝ) := ⋃ k, T W L k
  let K := M * (J.ratio + 1) ^ 2
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨Λ, hΛ, K, hK, S, ?_, ?_, ?_⟩
  · intro W L
    apply MeasurableSet.iUnion
    intro k
    unfold T
    split
    · exact ((slice W L k).isCompact_normalizedSnapshot hm I hc _ _ _ _ _ _ _).measurableSet
    · exact MeasurableSet.empty
  · intro W hW L hL
    have hL₁ := hΛ.trans hL
    have hL₀ := zero_le_one.trans hL₁
    have hWide : 2 * B ≤ L := (le_max_right J.threshold (2 * B)).trans ((le_max_left _ _).trans hL)
    have hk (k : Fin (N L)) : (k.val : ℝ) ≤ J.ratio * L := by
      have hh : k.val ≤ ⌊J.ratio * L⌋₊ := by have he := k.isLt; unfold N at he; omega
      exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (mul_nonneg hρ.le hL₀))
    have hN : (N L : ℝ) ≤ (J.ratio + 1) * L := by
      unfold N
      push_cast
      have hh := Nat.floor_le (mul_nonneg hρ.le hL₀)
      nlinarith only [hh, hL₁]
    apply volume_replay_union (zero_le_one.trans hW) hL₀ hM hN (T W L)
    intro k
    unfold T
    split
    next h =>
      exact hVol (slice W L k) rfl rfl rfl rfl rfl rfl zero_lt_one hL₁ hWide
        h.1 h.2.1 (hk k.1) ⟨hB₀, le_max_left _ _⟩
        h.2.2.1 h.2.2.2 (hk k.2) ⟨hu, le_max_right _ _⟩ hW
    next _ =>
      simp
  · intro W L hW hL P hZ ζ hζ
    have hThr : J.threshold ≤ L := (le_max_left J.threshold (2 * B)).trans ((le_max_left _ _).trans hL)
    have hDelay : f * L + 2 * C * (2 * J.buffer + J.radius) ≤ σ * (L / J.ratio) := by
      have h := (div_le_iff₀ hf).mp ((le_max_right _ _).trans hL)
      change 2 * C * u ≤ _ at h
      have he : (2 * f) * L = σ * (L / J.ratio) := by unfold f; field_simp
      rw [← he]
      linarith only [h]
    obtain ⟨k₁, k₂, hK₁, hK₂, hl₁, hl₂, hU₁, hU₂, hObs⟩ := P.choose_observation J hc hC hσ hA₁ hA₂
      hThr (zero_lt_one.trans_le hW) hζ hDelay hZ
    have hmem (k : ℕ) (hk : (k : ℝ) ≤ J.ratio * L) : k < N L := by
      unfold N
      have hh := Nat.le_floor hk
      omega
    let k : Fin (N L) × Fin (N L) := (⟨k₁, hmem k₁ hU₁⟩, ⟨k₂, hmem k₂ hU₂⟩)
    apply mem_iUnion.mpr
    refine ⟨k, ?_⟩
    have he : eligible L k := ⟨hK₁, hl₁, hK₂, hl₂⟩
    unfold T
    rw [ite_eq_left he]
    exact hObs

end TwoArrivals
