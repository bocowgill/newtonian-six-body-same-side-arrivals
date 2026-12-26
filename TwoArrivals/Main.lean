module

public import TwoArrivals.ItineraryRegion
public import TwoArrivals.DyadicOccupation
public import TwoArrivals.Dyadic

/-! # The six-body same-side two-arrival null theorem -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set MeasureTheory Filter SixBody
open scoped ENNReal

private theorem distance_scales {B : ℝ} (hB : 1 ≤ B) :
    ∃ M : ℕ, ∀ n k : ℕ, (2 : ℝ) ^ k ≤ B * ((2 : ℝ) ^ n) ^ 3 → k < M * (n + 1) := by
  obtain ⟨b, _, hb⟩ := exists_nat_pow_near hB (by norm_num : (1 : ℝ) < 2)
  refine ⟨b + 4, fun n k hk ↦ ?_⟩
  have hpow : (2 : ℝ) ^ k < (2 : ℝ) ^ (b + 1 + 3 * n) := by
    refine hk.trans_lt ?_
    rw [pow_add, ← pow_mul, Nat.mul_comm 3 n]
    exact mul_lt_mul_of_pos_right hb (by positivity)
  have h := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow
  have hmul := Nat.mul_le_mul_left b (Nat.succ_le_succ (Nat.zero_le n))
  change b * 1 ≤ b * (n + 1) at hmul
  rw [Nat.mul_one] at hmul
  rw [Nat.add_mul, Nat.mul_add 4, Nat.mul_one]
  omega

set_option maxHeartbeats 2000000 in
theorem occupied_of_scaled_encounter {m : Label → ℝ} {c C H A T W L : ℝ} {z : Phase}
    (hc : 0 < c) (hW : 0 < W) (hLong : 1 ≤ c * L)
    {K : Set Phase} (hzK : z ∈ K)
    (hCons : ∀ (q v : ℝ → Config) (τ : ℝ), τ ≤ T → (q 0, v 0) ∈ K →
      IsRegularOn m q v (Icc 0 τ) → ∀ t ∈ Icc 0 τ, (q t, v t) ∈ conservedRegion m A)
    {S : Itinerary → Set Phase}
    (hCover : ∀ (I : Itinerary) (P : RawSnapshot m I c C H L),
      (∀ s ∈ Icc 0 P.s₂, ‖center m Finset.univ (P.q s)‖ ≤ A * W ^ 2 ∧
        ‖center m Finset.univ (P.v s)‖ ≤ A / W ∧
        ‖FiveBodyGlobalMotion.totalSpin m (P.q s) (P.v s)‖ ≤ A * W) →
      ∀ ζ ∈ Icc (0 : ℝ) 1, (P.q ζ, P.v ζ) ∈ S I)
    (h : HasTwoArrivals m T c C H W L z) :
    Occupies m (normalizePhase W ⁻¹' (⋃ I, S I)) T (W⁻¹ ^ 3 / 4) z := by
  obtain ⟨_, hL, q, v, t₀, s₁, s₂, I, ht₀, hT, h₁, h₂, hz, hreg, hData⟩ := h
  let τ := t₀ + s₂ / W ^ 3
  let δ := W⁻¹ ^ 3 / 4
  let Q := fun s ↦ W ^ 2 • q (t₀ + s / W ^ 3)
  let U := fun s ↦ W⁻¹ • v (t₀ + s / W ^ 3)
  have hW₃ := pow_pos hW 3
  have hs₁ : 1 ≤ s₁ := hLong.trans h₁.1
  have hs₁₂ : s₁ ≤ s₂ := by
    linarith only [h₂.1, mul_nonneg hc.le (zero_le_one.trans hL)]
  have hτ₀ : 0 ≤ τ := add_nonneg ht₀ (div_nonneg (zero_le_one.trans (hs₁.trans hs₁₂)) hW₃.le)
  have hsMem (s : ℝ) (hs : s ∈ Icc 0 s₂) : t₀ + s / W ^ 3 ∈ Icc 0 τ :=
    ⟨add_nonneg ht₀ (div_nonneg hs.1 hW₃.le),
      add_le_add le_rfl (div_le_div_of_nonneg_right hs.2 hW₃.le)⟩
  have hReg : IsRegularOn m Q U (Icc 0 s₂) := by
    have hr := regular_rescale hreg t₀ W 1 hW (by norm_num)
    dsimp only at hr
    intro s hs
    have hw : t₀ + (1 / W ^ 3) * s = t₀ + s / W ^ 3 := by ring
    have hh := hr s (show t₀ + (1 / W ^ 3) * s ∈ Icc 0 τ from hw.symm ▸ hsMem s hs)
    simpa only [Q, U, one_div, div_eq_mul_inv, mul_comm, mul_one, one_mul] using hh
  obtain ⟨hDiam, hSpeed, hSep, hSmall₀, hSmall₁, hSmall₂, hFly₁, hFly₂⟩ := hData
  let P : RawSnapshot m I c C H L :=
    ⟨Q, U, s₁, s₂, h₁, h₂, hReg,
      (fun s hs ↦ (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hSpeed s hs 0))).mpr (hSpeed s hs)),
      (fun s hs i j hn ↦ hSep s hs j i hn.symm),
      (fun i j ↦ hDiam j i), hSmall₀, hSmall₁, hSmall₂, hFly₁, hFly₂⟩
  have hCons' (s : ℝ) (hs : s ∈ Icc 0 P.s₂) :
      ‖center m Finset.univ (P.q s)‖ ≤ A * W ^ 2 ∧
      ‖center m Finset.univ (P.v s)‖ ≤ A / W ∧
      ‖FiveBodyGlobalMotion.totalSpin m (P.q s) (P.v s)‖ ≤ A * W := by
    have hcon : (q (t₀ + s / W ^ 3), v (t₀ + s / W ^ 3)) ∈ conservedRegion m A :=
      hCons q v τ hT (hz.symm ▸ hzK) hreg (t₀ + s / W ^ 3) (hsMem s hs)
    have hN := normalizePhase_conserved_bounds
      (z := (q (t₀ + s / W ^ 3), v (t₀ + s / W ^ 3))) hW hcon
    dsimp only [normalizePhase] at hN
    simpa only [P, Q, U] using hN
  have hδ : δ = (1 / 4 : ℝ) / W ^ 3 := by unfold δ; field_simp
  have hWin : Icc t₀ (t₀ + δ) ⊆ Icc 0 τ := Icc_subset_Icc ht₀
    (add_le_add le_rfl (hδ.symm ▸ div_le_div_of_nonneg_right (by linarith [hs₁, hs₁₂]) hW₃.le))
  refine ⟨τ, t₀, q, v, ⟨hτ₀, hT⟩, hz, hreg, hWin, ?_⟩
  intro t ht
  let ζ := W ^ 3 * (t - t₀)
  have ht' : t - t₀ ≤ δ := sub_le_iff_le_add.mpr (by simpa only [add_comm] using ht.2)
  have hζ₁ : ζ ≤ 1 / 4 := by
    unfold ζ
    refine (mul_le_mul_of_nonneg_left ht' hW₃.le).trans_eq ?_
    rw [hδ, mul_div_cancel₀ _ hW₃.ne']
  have htEq : t₀ + ζ / W ^ 3 = t := by
    unfold ζ
    rw [mul_div_cancel_left₀ _ hW₃.ne']
    abel
  have hHit := hCover I P hCons' ζ ⟨mul_nonneg hW₃.le (sub_nonneg.mpr ht.1),
    hζ₁.trans (by norm_num)⟩
  refine mem_preimage.mpr (mem_iUnion.mpr ⟨I, ?_⟩)
  change (Q ζ, U ζ) ∈ S I at hHit
  simpa only [Q, U, htEq, normalizePhase] using hHit

set_option maxHeartbeats 1200000 in
theorem null_of_two_same_side_arrivals : NullTheorem := by
  intro m hm K hK _ T c C H hT hc _ hC hH
  classical
  obtain ⟨A, hA, hCons⟩ := exists_conservedRegion (m := m) hK hT.le
  let c' := c / 8
  let C' := 8 * C
  have hc' : 0 < c' := by unfold c'; positivity
  have hC' : 0 < C' := by unfold C'; positivity [zero_lt_one.trans hC]
  have hEx (I : Itinerary) := exists_itinerary_regions hm I (H := H) hc' hC' hA.le
  choose Λ hΛ B hB S hMeas hVol hCover using hEx
  let Λ₀ := max (1 / c') (1 + ∑ I, Λ I)
  let D := max 1 (T / c')
  have hD := le_max_left 1 (T / c')
  obtain ⟨M, hCount⟩ := distance_scales hD
  let E (n k : ℕ) : Set Phase :=
    if Λ₀ ≤ (2 : ℝ) ^ k then normalizePhase ((2 : ℝ) ^ n) ⁻¹' (⋃ I, S I ((2 : ℝ) ^ n) ((2 : ℝ) ^ k))
    else ∅
  have hE (n k) : MeasurableSet (E n k) := by
    unfold E
    split
    · unfold normalizePhase
      exact (show Continuous (fun z : Phase ↦ (((2 : ℝ) ^ n) ^ 2 • z.1, ((2 : ℝ) ^ n)⁻¹ • z.2)) by
        fun_prop).measurable (MeasurableSet.iUnion (fun I ↦ hMeas I _ _))
    · exact MeasurableSet.empty
  have hΛ₀ (I : Itinerary) : Λ I ≤ Λ₀ :=
    (Finset.single_le_sum (fun J _ ↦ zero_le_one.trans (hΛ J)) (Finset.mem_univ I)).trans
      ((le_add_of_nonneg_left zero_le_one).trans (le_max_right _ _))
  have hV (n k : ℕ) : volume (E n k) ≤
      ENNReal.ofReal ((∑ I, B I) * (((2 : ℝ) ^ n)⁻¹ ^ 18 * ((2 : ℝ) ^ n) ^ 5 * ((2 : ℝ) ^ k) ^ 3)) := by
    let W := (2 : ℝ) ^ n
    let L := (2 : ℝ) ^ k
    unfold E
    split
    next hL =>
      rw [show normalizePhase W = (fun z : Phase ↦ (W ^ 2 • z.1, W⁻¹ • z.2)) from rfl,
        volume_normalized_phase_preimage (by positivity : 0 < W) (MeasurableSet.iUnion (fun I : Itinerary ↦ hMeas I W L))]
      have hUnion : volume (⋃ I, S I W L) ≤ ENNReal.ofReal ((∑ I, B I) * W ^ 5 * L ^ 3) := by
        calc
          _ ≤ ∑ I, volume (S I W L) := by simpa only [tsum_fintype] using measure_iUnion_le (fun I : Itinerary ↦ S I W L)
          _ ≤ ∑ I, ENNReal.ofReal (B I * W ^ 5 * L ^ 3) :=
            Finset.sum_le_sum fun I _ ↦ hVol I W (one_le_pow₀ (by norm_num)) L ((hΛ₀ I).trans hL)
          _ = _ := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun I _ ↦ by positivity [hB I])]
            simp only [Finset.sum_mul]
      refine (mul_le_mul_right hUnion _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    next _ =>
      simp
  apply null_of_dyadic_occupied_cover hm hT.le (Finset.sum_nonneg fun I _ ↦ hB I)
    (zero_le_one.trans hD) E hE (fun n k _ ↦ hV n k) (M := M)
  intro z hz
  apply frequently_atTop.mpr
  intro n₀
  let L₀ := max 4 (8 * Λ₀)
  have hL₀ : 4 ≤ L₀ := le_max_left _ _
  obtain ⟨V, hV, L, hL, hEnc⟩ := hz.2 (max ((2 : ℝ) ^ n₀) L₀)
  have hL₄ := hL₀.trans ((le_max_right _ _).trans hL)
  obtain ⟨n, k, hVW, hLlo, hRaw⟩ := hasTwoArrivals_dyadic hc
    (zero_le_one.trans hC.le) (zero_le_one.trans hH) hL₄ hEnc
  let W := (2 : ℝ) ^ n
  let ℓ := (2 : ℝ) ^ k
  have hΛℓ : Λ₀ ≤ ℓ := (show Λ₀ ≤ L / 8 by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    linarith only [(le_max_right 4 (8 * Λ₀)).trans ((le_max_right _ _).trans hL)]).trans hLlo
  have hn : n₀ ≤ n := by
    by_contra hn
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show n + 1 ≤ n₀ by omega)
    rw [pow_succ, mul_comm] at hp
    exact (hVW.trans_le (hp.trans ((le_max_left _ _).trans hV))).false
  have hUpper : ℓ ≤ D * W ^ 3 := (hasTwoArrivals_length_le hc' hRaw).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  refine ⟨n, hn, k, hCount n k hUpper, hUpper, ?_⟩
  have hLong : 1 ≤ c' * ℓ := (div_le_iff₀' hc').mp ((le_max_left _ _).trans hΛℓ)
  have hOcc := occupied_of_scaled_encounter hc' (by positivity : 0 < W) hLong hz.1 hCons
    (fun I P hh ζ hζ ↦ hCover I (one_le_pow₀ (by norm_num)) ((hΛ₀ I).trans hΛℓ) P hh ζ hζ) hRaw
  change Occupies m (E n k) T (W⁻¹ ^ 3 / 4) z
  unfold E
  rw [ite_eq_left hΛℓ]
  exact hOcc

end TwoArrivals
