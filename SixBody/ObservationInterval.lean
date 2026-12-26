module

public import SixBody.DyadicRounding

/-!
# A whole observation interval at fixed dyadic scales
-/

@[expose] public noncomputable section

namespace SixBody

open Set

/-- A physical encounter gives regular normalized trajectories in both time directions. -/
theorem encounter_normalized_data {m : Label → ℝ} {T c C s₀ V R : ℝ} {z : Phase}
    (h₀ : 2 ≤ s₀) (h : HasEncounter m T c C s₀ V R z) :
    ∃ (q v : ℝ → Config) (t₀ : ℝ) (D : Finset Label) (f b : Flight),
      let L := V ^ 2 * R
      let τ := t₀ + f.endpoint / V ^ 3
      let Q := fun s ↦ V ^ 2 • q (t₀ + s / V ^ 3)
      let U := fun s ↦ V⁻¹ • v (t₀ + s / V ^ 3)
      2 ≤ V ∧ 1 ≤ L ∧ D.card = 3 ∧ 0 ≤ t₀ - b.endpoint / V ^ 3 ∧ τ ≤ T ∧
      (q 0, v 0) = z ∧ IsRegularOn m q v (Icc 0 τ) ∧
      IsRegularOn m Q U (Icc (-b.endpoint) f.endpoint) ∧
      Outbound m D c C s₀ L f Q U ∧
      Outbound m D c C s₀ L b (fun s ↦ Q (-s)) (fun s ↦ -U (-s)) := by
  obtain ⟨hV, _, hL, q, v, t₀, D, f, b, hD, hleft, hright, hq, hv, hReg, hCore, hExt, hVel, hF, hB⟩ := h
  let L := V ^ 2 * R
  let τ := t₀ + f.endpoint / V ^ 3
  let Q := fun s ↦ V ^ 2 • q (t₀ + s / V ^ 3)
  let U := fun s ↦ V⁻¹ • v (t₀ + s / V ^ 3)
  let BQ := fun s ↦ Q (-s)
  let BU := fun s ↦ -U (-s)
  have hV' : 0 < V := by linarith
  have hVp : 0 < V ^ 3 := by positivity
  have hf : 0 ≤ f.endpoint := (show 0 ≤ s₀ by linarith).trans hF.2.2.1
  have hb : 0 ≤ b.endpoint := (show 0 ≤ s₀ by linarith).trans hB.2.2.1
  have ht₀ : 0 ≤ t₀ := by linarith [div_nonneg hb hVp.le]
  have hscale : IsRegularOn m Q U (Icc (-b.endpoint) f.endpoint) := by
    have hs := regular_rescale hReg t₀ V 1 hV' (by norm_num)
    dsimp only at hs
    simp only [one_div, inv_mul_eq_div] at hs
    intro s he
    apply hs
    change t₀ + s / V ^ 3 ∈ Icc 0 τ
    refine ⟨?_, by linarith [div_le_div_of_nonneg_right he.2 hVp.le]⟩
    have hneg : -(b.endpoint / V ^ 3) ≤ s / V ^ 3 := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right he.1 hVp.le
    linarith
  have hScaleB : IsRegularOn m BQ BU (Icc 0 b.endpoint) := by
    have hScale := regular_rescale hReg t₀ V (-1) hV' (by norm_num)
    dsimp only at hScale
    simp only [neg_div, one_div, neg_mul, inv_mul_eq_div, neg_smul] at hScale
    intro s hs
    have hs' : t₀ + -(s / V ^ 3) ∈ Icc 0 τ := by
      constructor
      · linarith [div_le_div_of_nonneg_right hs.2 hVp.le]
      · dsimp [τ]
        linarith [div_nonneg hs.1 hVp.le, div_nonneg hf hVp.le]
    simpa only [BQ, BU, Q, U, neg_div] using hScale s hs'
  have hOutF : Outbound m D c C s₀ L f Q U := by
    refine ⟨?_, hF, ?_, ?_, ?_⟩
    · exact fun t ht ↦ hscale t ⟨by linarith [ht.1], ht.2⟩
    · exact fun t ht i ↦ hVel t ⟨by linarith [ht.1], ht.2⟩ i
    · exact fun t ht i hi j hj hij ↦ hCore t ⟨by linarith [ht.1], ht.2⟩ j hj i hi hij.symm
    · exact fun i j hij he ↦ hExt j i hij.symm he.symm
  have hOutB : Outbound m D c C s₀ L b BQ BU := by
    refine ⟨hScaleB, Flight.admissible_neg_velocity hB, ?_, ?_, ?_⟩
    · intro t ht i
      simpa only [BU, Pi.neg_apply, norm_neg] using hVel (-t)
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ i
    · intro t ht i hi j hj hij
      exact hCore (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ j hj i hi hij.symm
    · intro i j hij he
      simpa only [BQ, neg_zero] using hExt j i hij.symm he.symm
  exact ⟨q, v, t₀, D, f, b, hV, hL, hD, hleft, hright, Prod.ext hq hv, hReg,
    hscale, hOutF, hOutB⟩

/-- Each large-scale encounter provides a time interval of length at least
\(2^{-3n}/4\) inside one measurable dyadic observation event. -/
theorem encounter_dyadic_interval {m : Label → ℝ} {T c C s₀ V R : ℝ} {z : Phase}
    (hc : 0 < c) (hC : 1 ≤ C) (h₀ : 2 ≤ s₀) (h : HasEncounter m T c C s₀ V R z)
    (hL : 4 ≤ V ^ 2 * R) (hfar : 4 * C ≤ c * (V ^ 2 * R))
    (hlarge : 16 * (s₀ + 2) ≤ c * (V ^ 2 * R)) :
    ∃ (n k : ℕ) (q v : ℝ → Config) (t τ : ℝ),
      let W := (2 : ℝ) ^ n
      let τobs := W⁻¹ ^ 3 / 4
      W ≤ V ∧ V < 2 * W ∧ V ^ 2 * R / 8 ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ T * V ^ 3 / c ∧
      τ ∈ Icc 0 T ∧ Icc t (t + τobs) ⊆ Icc 0 τ ∧
      IsRegularOn m q v (Icc 0 τ) ∧ (q 0, v 0) = z ∧
      ∀ u ∈ Icc t (t + τobs),
        (q u, v u) ∈ dyadicObserved m (c / 32) (64 * C * (s₀ + 2)) (s₀ + 2) n k := by
  obtain ⟨q, v, t₀, D, f, b, hV, _, hD, hleft, hright, hinit, hReg, hscale, hOutF, hOutB⟩ :=
    encounter_normalized_data h₀ h
  let L := V ^ 2 * R
  let τ := t₀ + f.endpoint / V ^ 3
  let Q := fun s ↦ V ^ 2 • q (t₀ + s / V ^ 3)
  let U := fun s ↦ V⁻¹ • v (t₀ + s / V ^ 3)
  have hV' : 0 < V := by linarith
  have hVp : 0 < V ^ 3 := by positivity
  have hf₀ := hOutF.admissible.2.2.1
  have hb₀ := hOutB.admissible.2.2.1
  have hf : 0 ≤ f.endpoint := by linarith
  have hb : 0 ≤ b.endpoint := by linarith
  have ht₀ : 0 ≤ t₀ := by linarith [div_nonneg hb hVp.le]
  have htτ : t₀ ≤ τ := le_add_of_nonneg_right (div_nonneg hf hVp.le)
  have hτ : τ ∈ Icc 0 T := ⟨ht₀.trans htτ, hright⟩
  obtain ⟨n, k, hW, hVW, hW₂, ha, hL'⟩ := exists_dyadic_rounding hV hL
  let W := (2 : ℝ) ^ n
  let a := W / V
  let t := t₀ - 1 / V ^ 3
  let τobs := W⁻¹ ^ 3 / 4
  have hW' : 0 < W := by linarith
  have htime : τobs ≤ 2 / V ^ 3 := by
    have hp : V ^ 3 ≤ (2 * W) ^ 3 := pow_le_pow_left₀ hV'.le hVW.le 3
    calc
      _ = 2 / (2 * W) ^ 3 := by dsimp [τobs]; field_simp; norm_num
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hVp hp
  have hB1 : 1 ≤ b.endpoint := by linarith
  have hF1 : 1 ≤ f.endpoint := by linarith
  have htleft : 0 ≤ t := by
    dsimp [t]
    linarith [div_le_div_of_nonneg_right hB1 hVp.le]
  have htright : t + τobs ≤ τ := by
    dsimp [t, τ]
    have htF : 1 / V ^ 3 ≤ f.endpoint / V ^ 3 := div_le_div_of_nonneg_right hF1 hVp.le
    have htO : τobs ≤ (1 / V ^ 3) + 1 / V ^ 3 := htime.trans_eq (by ring)
    linarith
  have hK : (2 : ℝ) ^ k ≤ T * V ^ 3 / c := by
    refine hL'.2.trans ((le_div_iff₀ hc).mpr ?_)
    have h : f.endpoint / V ^ 3 ≤ T := by linarith
    have h' := (div_le_iff₀ hVp).mp h
    exact (mul_comm _ _).le.trans (hOutF.admissible.2.2.2.1.1.trans h')
  refine ⟨n, k, q, v, t, τ, hW, hVW, hL'.1, hK, hτ, Icc_subset_Icc htleft htright, hReg,
    hinit, ?_⟩
  intro u hu
  let ζ := V ^ 3 * (u - t₀)
  have hζ₁ : -(1 / V ^ 3) ≤ u - t₀ := by dsimp [t] at hu; linarith [hu.1]
  have hζ₂ : u - t₀ ≤ 1 / V ^ 3 := by
    have htO : τobs ≤ (1 / V ^ 3) + 1 / V ^ 3 := htime.trans_eq (by ring)
    have hu' : u ≤ t₀ - 1 / V ^ 3 + τobs := hu.2
    linarith
  have hmul : V ^ 3 * (1 / V ^ 3) = 1 := by field_simp
  have hζ : ζ ∈ Icc (-1 : ℝ) 1 := by
    exact ⟨by simpa only [mul_neg, hmul] using mul_le_mul_of_nonneg_left hζ₁ hVp.le,
      by simpa only [hmul] using mul_le_mul_of_nonneg_left hζ₂ hVp.le⟩
  have hr := rounded_observation_of_outbound hD hc hC h₀ (by linarith : 1 ≤ L)
    (a := a) ha hζ hL' hlarge hfar hscale hOutF hOutB
  have htu : t₀ + ζ / V ^ 3 = u := by dsimp [ζ]; field_simp; ring
  have hQ : a ^ 2 • Q ζ = W ^ 2 • q u := by
    dsimp [Q]
    rw [htu, smul_smul, show a ^ 2 * V ^ 2 = W ^ 2 by dsimp [a]; field_simp]
  have hU : a⁻¹ • U ζ = W⁻¹ • v u := by
    dsimp [U]
    rw [htu, smul_smul, show a⁻¹ * V⁻¹ = W⁻¹ by dsimp [a]; field_simp]
  rw [hQ, hU] at hr
  change ((2 : ℝ) ^ (2 * n) • q u, W⁻¹ • v u) ∈ allObserved _ _ _ _ _
  rwa [mul_comm 2 n, pow_mul]

end SixBody

