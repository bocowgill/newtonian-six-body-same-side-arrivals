module

public import TwoArrivals.Model
public import SixBody.DyadicRounding

/-! # Changing to dyadic speed and exterior length units -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody

private theorem norm_smul_config_difference {a : ℝ} (ha : 0 ≤ a) (q : Config) (i j : Label) :
    ‖(a • q) i - (a • q) j‖ = a * ‖q i - q j‖ := by
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg ha]

theorem half_scale_bounds {a : ℝ} (ha : a ∈ Icc (1 / 2 : ℝ) 1) :
    0 < a ∧ (1 / 4 : ℝ) ≤ a ^ 2 ∧ a ^ 2 ≤ 1 ∧
      (1 / 8 : ℝ) ≤ a ^ 3 ∧ a ^ 3 ≤ 1 ∧ 1 ≤ a⁻¹ ∧ a⁻¹ ≤ 2 := by
  have ha₀ := (by norm_num : 0 < (1 / 2 : ℝ)).trans_le ha.1
  have h₂ := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) ha.1 2
  have h₃ := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) ha.1 3
  norm_num at h₂ h₃
  exact ⟨ha₀, h₂, pow_le_one₀ ha₀.le ha.2, h₃, pow_le_one₀ ha₀.le ha.2,
    (one_le_inv_iff₀).mpr ⟨ha₀, ha.2⟩,
    (inv_le_comm₀ ha₀ (by norm_num)).mpr (by norm_num; exact ha.1)⟩

set_option maxHeartbeats 650000 in
theorem regularFlight_rescale {m : Label → ℝ} {q v : ℝ → Config} {i j dep arr : Label}
    {c C H L L' a b u : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hH : 0 ≤ H) (hL0 : 0 ≤ L) (hL' : L' ≤ L)
    (ha : u ∈ Icc (1 / 2 : ℝ) 1)
    (h : regularFlight m q v i j dep arr c C H L a b) :
    regularFlight m (fun t ↦ u ^ 2 • q (t / u ^ 3)) (fun t ↦ u⁻¹ • v (t / u ^ 3))
      i j dep arr (c / 8) (8 * C) H L' (u ^ 3 * a) (u ^ 3 * b) := by
  obtain ⟨hu, hu₂, hu₂', _, hu₃', hinv, _⟩ := half_scale_bounds ha
  have hu₃ : 0 < u ^ 3 := by positivity
  intro t ht
  let s := t / u ^ 3
  have hsE : u ^ 3 * s = t := mul_div_cancel₀ _ hu₃.ne'
  have hs₁ : a + H ≤ s := (le_div_iff₀' hu₃).mpr (by
    rw [mul_add]
    linarith only [ht.1, mul_le_of_le_one_left hH hu₃'])
  have hs₂ : s ≤ b - H := (div_le_iff₀' hu₃).mpr (by
    rw [mul_sub]
    linarith only [ht.2, mul_le_of_le_one_left hH hu₃'])
  obtain ⟨hr, he, hspin, hsep⟩ := h s ⟨hs₁, hs₂⟩
  change ‖(u ^ 2 • q s) i - (u ^ 2 • q s) j‖ ∈ Icc (c / 8) (8 * C) ∧
    pairEnergy m i j (u ^ 2 • q s) (u⁻¹ • v s) ≤ -(c / 8) ∧
    c / 8 ≤ ‖cross ((u ^ 2 • q s) i - (u ^ 2 • q s) j)
      ((u⁻¹ • v s) i - (u⁻¹ • v s) j)‖ ∧ _
  rw [norm_smul_config_difference (sq_nonneg _), energy_scale m i j hu, angular_scale hu]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have hh := mul_le_mul hu₂ hr.1 hc.le (sq_nonneg u)
    linarith only [hh, hc.le]
  · have hh := (mul_le_of_le_one_left (norm_nonneg (q s i - q s j)) hu₂').trans hr.2
    linarith only [hh, hC]
  · exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans
      ((mul_le_mul_of_nonpos_right (one_le_pow₀ hinv) (neg_nonpos.mpr hc.le)).trans (by linarith))
  · have hh := mul_le_mul ha.1 hspin hc.le hu.le
    linarith only [hh, hc.le]
  · dsimp only
    intro E G hE hG hne
    have h₀ := hsep E G hE hG hne
    change c / 8 * flightSeparation {i, j} dep arr E G (u ^ 3 * a) (u ^ 3 * b) L' t ≤
      ‖center m E (u ^ 2 • q s) - center m G (u ^ 2 • q s)‖
    rw [center_smul, center_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (sq_nonneg u)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀ (sq_nonneg u))
    unfold flightSeparation
    by_cases hdep : (E = {i, j} ∧ G = {dep}) ∨ (G = {i, j} ∧ E = {dep})
    · rw [ite_eq_left hdep, ite_eq_left hdep, ← hsE, ← mul_sub]
      have hsa : 0 ≤ s - a := sub_nonneg.mpr (le_trans (le_add_of_nonneg_right hH) hs₁)
      have hh := mul_le_of_le_one_left hsa hu₃'
      have hh' := mul_le_mul_of_nonneg_right hu₂ (mul_nonneg hc.le hsa)
      linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ c / 8 by positivity), hh',
        mul_nonneg hc.le hsa]
    · rw [ite_eq_right hdep, ite_eq_right hdep]
      by_cases harr : (E = {i, j} ∧ G = {arr}) ∨ (G = {i, j} ∧ E = {arr})
      · rw [ite_eq_left harr, ite_eq_left harr, ← hsE, ← mul_sub]
        have hbs : 0 ≤ b - s := sub_nonneg.mpr (hs₂.trans (sub_le_self _ hH))
        have hh := mul_le_of_le_one_left hbs hu₃'
        have hh' := mul_le_mul_of_nonneg_right hu₂ (mul_nonneg hc.le hbs)
        linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ c / 8 by positivity), hh',
          mul_nonneg hc.le hbs]
      · rw [ite_eq_right harr, ite_eq_right harr]
        have hh := mul_le_mul_of_nonneg_left hL' (show 0 ≤ c / 8 by positivity)
        have hh' := mul_le_mul_of_nonneg_right hu₂ (mul_nonneg hc.le hL0)
        linarith only [hh, hh', mul_nonneg hc.le hL0]

set_option maxHeartbeats 1000000 in
theorem hasTwoArrivals_rescale {m : Label → ℝ} {T c C H V L W L' : ℝ} {z : Phase}
    (hc : 0 < c) (hC : 0 ≤ C) (hH : 0 ≤ H) (hW : 2 ≤ W) (hL' : 1 ≤ L')
    (hLengths : L' ∈ Icc (L / 8) L) (ha : W / V ∈ Icc (1 / 2 : ℝ) 1)
    (h : HasTwoArrivals m T c C H V L z) :
    HasTwoArrivals m T (c / 8) (8 * C) H W L' z := by
  obtain ⟨hV, hL, q, v, t₀, s₁, s₂, I, ht₀, hT, h₁, h₂, hz, hreg, hGeometry⟩ := h
  let a := W / V
  change (2 : ℝ) ≤ V at hV
  have hV₀ : 0 < V := by linarith
  have hW₀ : 0 < W := by linarith
  obtain ⟨ha₀, ha₂, ha₂', ha₃, ha₃', _, haInv⟩ := half_scale_bounds ha
  let Q := fun s ↦ V ^ 2 • q (t₀ + s / V ^ 3)
  let U := fun s ↦ V⁻¹ • v (t₀ + s / V ^ 3)
  let Q' := fun s ↦ a ^ 2 • Q (s / a ^ 3)
  let U' := fun s ↦ a⁻¹ • U (s / a ^ 3)
  have htime (s : ℝ) : s / a ^ 3 / V ^ 3 = s / W ^ 3 := by
    unfold a
    field_simp
  have hQS (s : ℝ) : W ^ 2 • q (t₀ + s / W ^ 3) = Q' s := by
    unfold Q' Q
    rw [htime, smul_smul, show a ^ 2 * V ^ 2 = W ^ 2 by unfold a; field_simp]
  have hUS (s : ℝ) : W⁻¹ • v (t₀ + s / W ^ 3) = U' s := by
    unfold U' U
    rw [htime, smul_smul, show a⁻¹ * V⁻¹ = W⁻¹ by unfold a; field_simp]
  have hphys : t₀ + (a ^ 3 * s₂) / W ^ 3 = t₀ + s₂ / V ^ 3 := by
    unfold a
    field_simp
  have hScaled {s : ℝ} (hs : s ∈ Icc (c * L) (C * L)) :
      a ^ 3 * s ∈ Icc ((c / 8) * L') ((8 * C) * L') := by
    have hs₀ : 0 ≤ s := (mul_nonneg hc.le (zero_le_one.trans hL)).trans hs.1
    refine ⟨?_, ?_⟩
    · have h₁ := mul_le_mul_of_nonneg_left hLengths.2 (by positivity : 0 ≤ c / 8)
      have h₂ := mul_le_mul ha₃ hs.1 (by positivity : 0 ≤ c * L) (by positivity : 0 ≤ a ^ 3)
      linarith only [h₁, h₂]
    · have h₁ := (mul_le_of_le_one_left hs₀ ha₃').trans hs.2
      have h₂ := mul_le_mul_of_nonneg_left hLengths.1 (by positivity : 0 ≤ 8 * C)
      linarith only [h₁, h₂]
  refine ⟨hW, hL', q, v, t₀, a ^ 3 * s₁, a ^ 3 * s₂, I, ht₀,
    hphys.symm ▸ hT, hScaled h₁, by rw [← mul_sub]; exact hScaled h₂, hz,
    hphys.symm ▸ hreg, ?_⟩
  dsimp only at hGeometry ⊢
  simp only [hQS, hUS]
  change (∀ i j, ‖Q' 0 i - Q' 0 j‖ ≤ 8 * C * L') ∧
    (∀ s ∈ Icc 0 (a ^ 3 * s₂), ∀ i, ‖U' s i‖ ≤ 8 * C) ∧
    (∀ s ∈ Icc 0 (a ^ 3 * s₂), ∀ i j, i ≠ j → c / 8 ≤ ‖Q' s i - Q' s j‖) ∧
    smallTriple I.firstTriple (Q' 0) (8 * C) ∧
    smallTriple I.middleTriple (Q' (a ^ 3 * s₁)) (8 * C) ∧
    smallTriple I.lastTriple (Q' (a ^ 3 * s₂)) (8 * C) ∧
    regularFlight m Q' U' I.first I.second I.departure I.target₁ (c / 8) (8 * C) H L' 0 (a ^ 3 * s₁) ∧
    regularFlight m Q' U' I.nextFirst I.nextSecond I.nextDeparture I.target₂ (c / 8) (8 * C) H L'
      (a ^ 3 * s₁) (a ^ 3 * s₂)
  have hOld (s : ℝ) (hs : s ∈ Icc 0 (a ^ 3 * s₂)) : s / a ^ 3 ∈ Icc 0 s₂ :=
    ⟨div_nonneg hs.1 (pow_nonneg ha₀.le _), (div_le_iff₀' (pow_pos ha₀ _)).mpr hs.2⟩
  have hTr {D : Finset Label} {s : ℝ} (hD : smallTriple D (Q s) C) :
      smallTriple D (a ^ 2 • Q s) (8 * C) := by
    intro i hi j hj
    rw [norm_smul_config_difference (sq_nonneg _)]
    have hh := (mul_le_of_le_one_left (norm_nonneg (Q s i - Q s j)) ha₂').trans (hD i hi j hj)
    linarith only [hh, hC]
  obtain ⟨hd, hv, hs, hTr₀, hTr₁, hTr₂, hFly₁, hFly₂⟩ := hGeometry
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    unfold Q'
    rw [zero_div, norm_smul_config_difference (sq_nonneg _)]
    have hh := (mul_le_of_le_one_left (norm_nonneg (Q 0 i - Q 0 j)) ha₂').trans (hd i j)
    have hL'' := mul_le_mul_of_nonneg_left hLengths.1 (show 0 ≤ 8 * C by positivity)
    linarith only [hh, hL'']
  · intro s hs i
    unfold U'
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha₀.le)]
    linarith only [mul_le_mul haInv (hv _ (hOld s hs) i) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), hC]
  · intro s ht i j hn
    unfold Q'
    rw [norm_smul_config_difference (sq_nonneg _)]
    linarith only [mul_le_mul ha₂ (hs _ (hOld s ht) i j hn) hc.le (sq_nonneg a), hc.le]
  · simpa only [Q', zero_div] using hTr hTr₀
  · unfold Q'
    rw [show a ^ 3 * s₁ / a ^ 3 = s₁ by field_simp [show a ≠ 0 from ha₀.ne']]
    exact hTr hTr₁
  · unfold Q'
    rw [show a ^ 3 * s₂ / a ^ 3 = s₂ by field_simp [show a ≠ 0 from ha₀.ne']]
    exact hTr hTr₂
  · simpa only [mul_zero] using regularFlight_rescale hc hC hH (zero_le_one.trans hL) hLengths.2 ha hFly₁
  · exact regularFlight_rescale hc hC hH (zero_le_one.trans hL) hLengths.2 ha hFly₂

theorem hasTwoArrivals_dyadic {m : Label → ℝ} {T c C H V L : ℝ} {z : Phase}
    (hc : 0 < c) (hC : 0 ≤ C) (hH : 0 ≤ H) (hL₄ : 4 ≤ L)
    (h : HasTwoArrivals m T c C H V L z) :
    ∃ n k : ℕ, V < 2 * (2 : ℝ) ^ n ∧ L / 8 ≤ (2 : ℝ) ^ k ∧
      HasTwoArrivals m T (c / 8) (8 * C) H ((2 : ℝ) ^ n) ((2 : ℝ) ^ k) z := by
  obtain ⟨n, k, _, hVW, hW, ha, hK⟩ := exists_dyadic_rounding h.1 hL₄
  exact ⟨n, k, hVW, hK.1, hasTwoArrivals_rescale hc hC hH hW
    (one_le_pow₀ (by norm_num)) hK ha h⟩

theorem hasTwoArrivals_length_le {m : Label → ℝ} {T c C H V L : ℝ} {z : Phase}
    (hc : 0 < c) (h : HasTwoArrivals m T c C H V L z) :
    L ≤ (T / c) * V ^ 3 := by
  obtain ⟨hV, hL, q, v, t₀, s₁, s₂, I, h₀, hT, h₁, h₂, _⟩ := h
  change (2 : ℝ) ≤ V at hV
  have hV₀ : 0 < V := by linarith
  have hst : s₁ ≤ s₂ := by
    nlinarith only [h₂.1, mul_nonneg hc.le (zero_le_one.trans hL)]
  have hUpper : s₂ ≤ T * V ^ 3 := (div_le_iff₀ (pow_pos hV₀ 3)).mp (by linarith)
  have h₁' : L * c ≤ s₁ := by simpa only [mul_comm] using h₁.1
  calc
    L ≤ s₂ / c := (le_div_iff₀ hc).mpr (h₁'.trans hst)
    _ ≤ T * V ^ 3 / c := div_le_div_of_nonneg_right hUpper hc.le
    _ = _ := by ring

end TwoArrivals
