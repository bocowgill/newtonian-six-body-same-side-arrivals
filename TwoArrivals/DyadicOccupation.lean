module

public import TwoArrivals.Budget
public import SixBody.Occupation

/-! # Summation once the physical snapshots satisfy the dyadic volume bound -/

@[expose] public noncomputable section

namespace TwoArrivals

open Filter MeasureTheory Set SixBody
open scoped ENNReal

def Occupies (m : Label → ℝ) (A : Set Phase) (T δ : ℝ) (z : Phase) : Prop :=
  ∃ (τ a : ℝ) (q v : ℝ → Config), τ ∈ Icc 0 T ∧
    (q 0, v 0) = z ∧ IsRegularOn m q v (Icc 0 τ) ∧
    Icc a (a + δ) ⊆ Icc 0 τ ∧ ∀ t ∈ Icc a (a + δ), (q t, v t) ∈ A

theorem occupied_volume {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    {A : Set Phase} (hA : MeasurableSet A) {T W L K B : ℝ}
    (hT : 0 ≤ T) (hW : 0 < W) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hscale : L ≤ B * W ^ 3)
    (hvol : volume A ≤ ENNReal.ofReal (K * (W⁻¹ ^ 18 * W ^ 5 * L ^ 3))) :
    volume {z | Occupies m A T (W⁻¹ ^ 3 / 4) z} ≤ ENNReal.ofReal (4 * K * T * B ^ 3 / W) := by
  let δ := W⁻¹ ^ 3 / 4
  let S := {z | Occupies m A T δ z}
  have hδ : 0 < δ := by unfold δ; positivity
  have hocc : ENNReal.ofReal δ * volume S ≤ volume A * ENNReal.ofReal T :=
    interval_occupation hm hA (fun _ hs ↦ hs)
  have hInv : ENNReal.ofReal δ⁻¹ * ENNReal.ofReal δ = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le), inv_mul_cancel₀ hδ.ne', ENNReal.ofReal_one]
  calc
    volume S = ENNReal.ofReal δ⁻¹ * (ENNReal.ofReal δ * volume S) := by
      rw [← mul_assoc, hInv, one_mul]
    _ ≤ ENNReal.ofReal δ⁻¹ * (ENNReal.ofReal (K * (W⁻¹ ^ 18 * W ^ 5 * L ^ 3)) *
        ENNReal.ofReal T) := mul_le_mul_right (hocc.trans (mul_le_mul_left hvol _)) _
    _ = ENNReal.ofReal ((4 * K * T) * (W ^ 3 * (W⁻¹ ^ 18 * W ^ 5 * L ^ 3))) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le)]
      congr 1
      unfold δ
      field_simp
    _ ≤ ENNReal.ofReal (4 * K * T * B ^ 3 / W) := by
      rw [mul_div_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (occupation_scale_exponent hW hL hscale) (by positivity))

theorem null_of_dyadic_occupied_cover {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    {T K B : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (A : ℕ → ℕ → Set Phase) (hMeas : ∀ n k, MeasurableSet (A n k))
    (hBound : ∀ n k, let W := (2 : ℝ) ^ n
      let L := (2 : ℝ) ^ k
      L ≤ B * W ^ 3 → volume (A n k) ≤ ENNReal.ofReal (K * (W⁻¹ ^ 18 * W ^ 5 * L ^ 3)))
    {M : ℕ} {E : Set Phase}
    (hCover : ∀ z ∈ E, ∃ᶠ n in atTop, ∃ k < M * (n + 1),
      (2 : ℝ) ^ k ≤ B * ((2 : ℝ) ^ n) ^ 3 ∧
      Occupies m (A n k) T (((2 : ℝ) ^ n)⁻¹ ^ 3 / 4) z) :
    volume E = 0 := by
  let S (n k : ℕ) := {z | (2 : ℝ) ^ k ≤ B * ((2 : ℝ) ^ n) ^ 3 ∧
    Occupies m (A n k) T (((2 : ℝ) ^ n)⁻¹ ^ 3 / 4) z}
  apply measure_mono_null (t := {z | ∃ᶠ n in atTop, ∃ k < M * (n + 1), z ∈ S n k})
    (fun z hz ↦ hCover z hz)
  apply null_of_two_dyadic_scales _ (C := 4 * K * T * B ^ 3)
  intro n k _
  by_cases hscale : (2 : ℝ) ^ k ≤ B * ((2 : ℝ) ^ n) ^ 3
  · have hS : S n k = {z | Occupies m (A n k) T (((2 : ℝ) ^ n)⁻¹ ^ 3 / 4) z} := by
      ext z
      simp [S, hscale]
    rw [hS]
    refine (occupied_volume hm (hMeas n k) hT (by positivity) (by positivity) hK hscale
      (hBound n k hscale)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hn : 1 ≤ ((n : ℝ) + 1) ^ 4 := one_le_pow₀ (by exact le_add_of_nonneg_left (Nat.cast_nonneg n))
    rw [div_eq_mul_inv, ← inv_pow, ← one_div]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hn) (by positivity)
  · simp [S, hscale]

end TwoArrivals
