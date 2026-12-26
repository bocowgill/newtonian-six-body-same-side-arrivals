module

public import SixBody.LargeScale

/-!
# Nullity of the initial conditions for two-sided encounters
-/

@[expose] public noncomputable section

namespace SixBody

open Filter MeasureTheory Set
open scoped ENNReal

private theorem dyadic_log_bound {C B L : ℝ} (hC : 0 ≤ C) (hB : 1 ≤ B) (hL : 0 ≤ L)
    (n : ℕ) (hBL : L ≤ B * ((2 : ℝ) ^ n) ^ 3) :
    1 + Real.log (1 + C * L) ≤ (1 + Real.log (1 + C * B) + 3 * Real.log 2) * ((n : ℝ) + 1) := by
  let W := (2 : ℝ) ^ n
  have hW : 0 < W := by positivity
  have hW₁ : 1 ≤ W := one_le_pow₀ (by norm_num)
  have hB' : 0 ≤ B := zero_le_one.trans hB
  have hOne : 1 ≤ W ^ 3 := one_le_pow₀ hW₁
  have hlog : Real.log (1 + C * L) ≤ Real.log (1 + C * B) + 3 * (n : ℝ) * Real.log 2 := by
    calc
      _ ≤ Real.log ((1 + C * B) * W ^ 3) := by
        refine Real.log_le_log (by positivity) ?_
        have hmul := mul_le_mul_of_nonneg_left hBL hC
        rw [add_mul, one_mul, mul_assoc]
        exact add_le_add hOne hmul
      _ = _ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        dsimp [W]
        rw [Real.log_pow]
        ring
  have hCB0 := Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hC hB'))
  have h2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg hCB0 hn]

private theorem dyadic_distance_count {B : ℝ} (hB : 1 ≤ B) :
    ∃ H : ℕ, ∀ n k : ℕ, (2 : ℝ) ^ k ≤ B * ((2 : ℝ) ^ n) ^ 3 → k < H * (n + 1) := by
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

/-- Initial states whose regular trajectory spends a full time window in the given event.
The restriction to the allowed dyadic length interval is included in the definition. -/
def largeOccupied (m : Label → ℝ) (A c C s₀ T Λ B : ℝ) (n k : ℕ) : Set Phase :=
  let W := (2 : ℝ) ^ n
  let L := (2 : ℝ) ^ k
  let δ := W⁻¹ ^ 3 / 4
  {z | Λ ≤ L ∧ L ≤ B * W ^ 3 ∧
    ∃ (τ t : ℝ) (q v : ℝ → Config), τ ∈ Icc 0 T ∧ (q 0, v 0) = z ∧
      IsRegularOn m q v (Icc 0 τ) ∧ Icc t (t + δ) ⊆ Icc 0 τ ∧
      ∀ u ∈ Icc t (t + δ), (q u, v u) ∈ largeDyadicRegion m A c C s₀ n k}

private theorem largeOccupied_volume {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    {A c C s₀ T Λ B K : ℝ} (hC : 0 ≤ C) (hs₀ : 0 < s₀) (hT : 0 ≤ T)
    (hB : 1 ≤ B) (hK : 0 ≤ K)
    (hbound : ∀ n k : ℕ, Λ ≤ (2 : ℝ) ^ k →
      let W := (2 : ℝ) ^ n
      let L := (2 : ℝ) ^ k
      volume (largeDyadicRegion m A c C s₀ n k) ≤
        ENNReal.ofReal (K * W⁻¹ ^ 13 * L ^ 3 * (1 + Real.log (1 + C * L)) ^ 4))
    (n k : ℕ) :
    let E := 1 + Real.log (1 + C * B) + 3 * Real.log 2
    volume (largeOccupied m A c C s₀ T Λ B n k) ≤
      ENNReal.ofReal ((4 * K * T * B ^ 3 * E ^ 4) * ((n : ℝ) + 1) ^ 4 * (1 / 2 : ℝ) ^ n) := by
  let W := (2 : ℝ) ^ n
  let L := (2 : ℝ) ^ k
  let δ := W⁻¹ ^ 3 / 4
  let region := largeDyadicRegion m A c C s₀ n k
  let S := largeOccupied m A c C s₀ T Λ B n k
  let D := 1 + Real.log (1 + C * L)
  let E := 1 + Real.log (1 + C * B) + 3 * Real.log 2
  change volume S ≤ ENNReal.ofReal
    ((4 * K * T * B ^ 3 * E ^ 4) * ((n : ℝ) + 1) ^ 4 * (1 / 2 : ℝ) ^ n)
  have hW : 0 < W := by positivity
  have hLp : 0 < L := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hB' : 0 ≤ B := zero_le_one.trans hB
  by_cases hscales : Λ ≤ L ∧ L ≤ B * W ^ 3
  · have hocc := interval_occupation hm (S := S) (A := region) (T := T) (δ := δ)
      (measurableSet_largeDyadicRegion m A c C hs₀ n k) (fun _ hz ↦ hz.2.2)
    have hvol : volume region ≤ ENNReal.ofReal (K * W⁻¹ ^ 13 * L ^ 3 * D ^ 4) :=
      hbound n k hscales.1
    have hmul := hocc.trans (mul_le_mul_left hvol (ENNReal.ofReal T))
    have hinv : ENNReal.ofReal δ⁻¹ * ENNReal.ofReal δ = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le), inv_mul_cancel₀ hδ.ne', ENNReal.ofReal_one]
    have hbase : volume S ≤ ENNReal.ofReal (4 * K * T * (L ^ 3 * D ^ 4 / W ^ 10)) := by
      calc
        _ = ENNReal.ofReal δ⁻¹ * (ENNReal.ofReal δ * volume S) := by
          rw [← mul_assoc, hinv, one_mul]
        _ ≤ ENNReal.ofReal δ⁻¹ * (ENNReal.ofReal (K * W⁻¹ ^ 13 * L ^ 3 * D ^ 4) *
            ENNReal.ofReal T) := mul_le_mul_right hmul _
        _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le)]
          congr 1
          change δ⁻¹ * _ = 4 * K * T * (L ^ 3 * D ^ 4 / W ^ 10)
          dsimp only [δ]
          field_simp
    have hbudget : L ^ 3 * D ^ 4 / W ^ 10 ≤ B ^ 3 * D ^ 4 / W := by
      calc
        _ = W ^ 3 * ((W⁻¹) ^ 6 * (L / W) ^ 7 * (D / L) ^ 4) := by field_simp
        _ ≤ _ := large_exterior_budget hW hLp hscales.2
    have hD₀ : 0 ≤ D := by
      dsimp only [D]
      exact add_nonneg zero_le_one (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    have hD₄ : D ^ 4 ≤ (E * ((n : ℝ) + 1)) ^ 4 :=
      pow_le_pow_left₀ hD₀ (dyadic_log_bound hC hB hLp.le n hscales.2) 4
    refine hbase.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ 4 * K * T * (B ^ 3 * D ^ 4 / W) :=
        mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ ≤ 4 * K * T * (B ^ 3 * (E * ((n : ℝ) + 1)) ^ 4 / W) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hD₄ (by positivity)) hW.le) (by positivity)
      _ = _ := by
        have he : (1 / 2 : ℝ) ^ n = W⁻¹ := by rw [one_div, inv_pow]
        rw [he, mul_pow, div_eq_mul_inv]
        ring
  · have hEmpty : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ hz ↦ hscales ⟨hz.1, hz.2.1⟩)
    rw [hEmpty, measure_empty]
    exact zero_le

/-- The complement of the bounded-length case, with the same uniform encounter constants. -/
def LargeLengthExceptional (m : Label → ℝ) (K : Set Phase) (T c C s₀ Λ : ℝ) : Set Phase :=
  {z | z ∈ K ∧ ∀ M : ℝ, ∃ V ≥ M, ∃ R, Λ < V ^ 2 * R ∧ HasEncounter m T c C s₀ V R z}

theorem exists_largeLength_null (m : Label → ℝ) (hm : ∀ i, 0 < m i) {K : Set Phase}
    (hK : IsCompact K) {T c C s₀ : ℝ} (hT : 0 < T) (hc : 0 < c) (hC : 1 ≤ C)
    (hs₀ : 2 ≤ s₀) : ∃ Λ ≥ (1 : ℝ), volume (LargeLengthExceptional m K T c C s₀ Λ) = 0 := by
  obtain ⟨A, hA, hCons⟩ := exists_conservedRegion (m := m) hK hT.le
  let c' := c / 32
  let C' := 64 * C * (s₀ + 2)
  let s' := s₀ + 2
  let B := max 1 (8 * T / c)
  have hc' : 0 < c' := by dsimp [c']; positivity
  have hC' : 1 ≤ C' := by dsimp [C']; nlinarith
  have hs' : 2 ≤ s' := by dsimp [s']; linarith
  have hB : 1 ≤ B := le_max_left _ _
  obtain ⟨Λ, hΛ, K₀, hK₀, hbound⟩ :=
    exists_largeDyadic_volumeBound m hm hc' hC' hs' hA.le
  let Γ := max 4 (max (4 * C / c) (max (16 * (s₀ + 2) / c) (8 * Λ)))
  have hΓ : 4 ≤ Γ := le_max_left _ _
  refine ⟨Γ, (by norm_num : (1 : ℝ) ≤ 4).trans hΓ, ?_⟩
  obtain ⟨H, hH⟩ := dyadic_distance_count hB
  let S := largeOccupied m A c' C' s' T Λ B
  have hsum := null_of_two_dyadic_scales volume (S := S) (K := H)
    (fun n k _ ↦ largeOccupied_volume hm (zero_le_one.trans hC') (by linarith : 0 < s') hT.le
      hB hK₀ hbound n k)
  refine measure_mono_null ?_ hsum
  intro z hz
  apply frequently_atTop.mpr
  intro N
  obtain ⟨V, hV, R, hLR, hEnc⟩ := hz.2 ((2 : ℝ) ^ N)
  have hfar : 4 * C ≤ c * (V ^ 2 * R) := by
    rw [mul_comm c]
    exact (div_le_iff₀ hc).mp
      ((le_max_of_le_right (le_max_left _ _)).trans hLR.le)
  have hlarge : 16 * (s₀ + 2) ≤ c * (V ^ 2 * R) := by
    rw [mul_comm c]
    exact (div_le_iff₀ hc).mp
      ((le_max_of_le_right (le_max_of_le_right (le_max_left _ _))).trans hLR.le)
  obtain ⟨n, k, q, v, t, τ, hW, hVW, hLlo, hLhi, hτ, hsub, hreg, hinit, hobs⟩ :=
    encounter_dyadic_interval hc hC hs₀ hEnc (hΓ.trans hLR.le) hfar hlarge
  let W := (2 : ℝ) ^ n
  have hW' : 0 < W := by positivity
  have hN : N ≤ n := by
    by_contra hnN
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show n + 1 ≤ N by omega)
    rw [pow_succ, mul_comm] at hpow
    exact (hVW.trans_le (hpow.trans hV)).false
  have hkmin : Λ ≤ (2 : ℝ) ^ k := by
    have hΓ' : 8 * Λ ≤ Γ :=
      le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
    exact le_trans ((le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
      (by linarith [hΓ'.trans hLR.le])) hLlo
  have hkmax : (2 : ℝ) ^ k ≤ B * W ^ 3 := by
    have hpow : V ^ 3 ≤ (2 * W) ^ 3 :=
      pow_le_pow_left₀ (hW'.le.trans hW) hVW.le 3
    calc
      _ ≤ T * V ^ 3 / c := hLhi
      _ ≤ T * (2 * W) ^ 3 / c :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hT.le) hc.le
      _ = (8 * T / c) * W ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine ⟨n, hN, k, hH n k hkmax, hkmin, hkmax, τ, t, q, v, hτ, hinit, hreg, hsub, ?_⟩
  intro u hu
  have hcons := hCons q v τ hτ.2 (hinit.symm ▸ hz.1) hreg u (hsub hu)
  refine ⟨?_, normalizePhase_conserved_bounds hW' hcons⟩
  have ho := hobs u hu
  change ((2 : ℝ) ^ (2 * n) • q u, W⁻¹ • v u) ∈ allObserved m c' C' s' ((2 : ℝ) ^ k) at ho
  rw [mul_comm 2 n, pow_mul] at ho
  exact ho

/-- For fixed positive masses and uniform encounter bounds, almost every initial phase point
has bounded encounter speed in the two-sided uniformly nondegenerate class. -/
theorem null_of_two_sided_encounters : NullTheorem := by
  intro m hm K hK _ T c C s₀ hT hc _ hC hs₀
  obtain ⟨Λ, hΛ, hlarge⟩ := exists_largeLength_null m hm hK hT hc hC.le hs₀
  have hsmall := boundedLength_null m hm hK (c := c) hT.le hC.le hs₀ hΛ
  apply measure_mono_null _ (measure_union_null hsmall hlarge)
  intro z hz
  by_cases hs : z ∈ BoundedLengthExceptional m K T c C s₀ Λ
  · exact Or.inl hs
  · refine Or.inr ⟨hz.1, fun M ↦ ?_⟩
    have hb : ¬ (∀ M : ℝ, ∃ V ≥ M, ∃ R, V ^ 2 * R ≤ Λ ∧ HasEncounter m T c C s₀ V R z) :=
      fun h ↦ hs ⟨hz.1, h⟩
    push Not at hb
    obtain ⟨M₀, hM₀⟩ := hb
    obtain ⟨V, hV, R, hEnc⟩ := hz.2 (max M M₀)
    have hR : Λ < V ^ 2 * R := lt_of_not_ge fun hle ↦
      hM₀ V ((le_max_right _ _).trans hV) R hle hEnc
    exact ⟨V, (le_max_left _ _).trans hV, R, hR, hEnc⟩

end SixBody

