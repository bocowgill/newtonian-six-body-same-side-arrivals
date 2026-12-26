module

public import SixBody.Occupation
public import SixBody.SeparatedForce
public import Mathlib.Tactic.Module

/-!
# Newtonian motion of group centers
-/

@[expose] public noncomputable section

namespace SixBody

open Finset
open FiveBodyGlobalMotion (grav grav_neg grav_norm force field)

theorem center_hasDerivAt (m : Label → ℝ) (E : Finset Label) {q : ℝ → Config}
    {v : Config} {s : ℝ} (hq : HasDerivAt q v s) :
    HasDerivAt (fun t ↦ center m E (q t)) (center m E v) s := by
  unfold center
  apply HasDerivAt.fun_const_smul
  exact HasDerivAt.fun_sum fun i _ ↦ ((hasDerivAt_pi.mp hq) i).fun_const_smul (m i)

theorem center_sub (m : Label → ℝ) (E : Finset Label) (q v : Config) :
    center m E (q - v) = center m E q - center m E v := by
  simp only [center, Pi.sub_apply, smul_sub, sum_sub_distrib]

private theorem inside_force_cancel (m : Label → ℝ) (q : Config) (E : Finset Label) :
    ∑ i ∈ E, ∑ j ∈ E, (m i * m j) • grav (q j - q i) = 0 := by
  let f : Label → Label → Space := fun i j ↦ (m i * m j) • grav (q j - q i)
  have hf (i j : Label) : f i j + f j i = 0 := by
    unfold f
    rw [show q i - q j = -(q j - q i) by abel, grav_neg, mul_comm (m j) (m i)]
    simp
  have hh : (∑ i ∈ E, ∑ j ∈ E, f i j) + ∑ j ∈ E, ∑ i ∈ E, f j i = 0 := by
    conv_lhs => rhs; rw [Finset.sum_comm]
    simp only [← sum_add_distrib, hf, sum_const_zero]
  exact (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp
    (by simpa only [two_smul] using hh)

theorem center_acceleration (m : Label → ℝ) (q : Config) (E : Finset Label) :
    center m E (acceleration m q) =
      (∑ i ∈ E, m i)⁻¹ • ∑ i ∈ E, m i • externalField Eᶜ m q (q i) := by
  rw [acceleration_eq_force]
  simp only [center, force, field, externalField]
  congr 1
  simp only [Finset.smul_sum, smul_smul]
  conv_lhs => enter [2, i]; rw [← E.sum_add_sum_compl]
  rw [sum_add_distrib, inside_force_cancel, zero_add]

theorem norm_center_acceleration_le (m : Label → ℝ) (hm : ∀ i, 0 < m i) (q : Config)
    {E : Finset Label} (hE : E.Nonempty) {d : ℝ} (hd : 0 < d)
    (hsep : ∀ i ∈ E, ∀ j ∉ E, d ≤ ‖q j - q i‖) :
    ‖center m E (acceleration m q)‖ ≤ (∑ j, m j) / d ^ 2 := by
  have hmass : 0 < ∑ i ∈ E, m i := sum_pos (fun i _ ↦ hm i) hE
  have hcomp : (∑ j ∈ Eᶜ, m j) ≤ ∑ j, m j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ ↦ (hm j).le
  have hfield (i : Label) (hi : i ∈ E) :
      ‖externalField Eᶜ m q (q i)‖ ≤ (∑ j, m j) / d ^ 2 := by
    unfold externalField
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ Eᶜ, m j / d ^ 2 := by
        apply sum_le_sum
        intro j hj
        rw [norm_smul, Real.norm_of_nonneg (hm j).le, grav_norm, div_eq_mul_one_div (m j)]
        have hj' := hsep i hi j (mem_compl.mp hj)
        gcongr
        exact (hm j).le
      _ ≤ _ := by rw [← sum_div]; gcongr
  rw [center_acceleration, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hmass.le)]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hmass.le))
  calc
    _ ≤ (∑ i ∈ E, m i)⁻¹ * ∑ i ∈ E, m i * ((∑ j, m j) / d ^ 2) := by
      gcongr with i hi
      rw [norm_smul, Real.norm_of_nonneg (hm i).le]
      exact mul_le_mul_of_nonneg_left (hfield i hi) (hm i).le
    _ = _ := by rw [← sum_mul, ← mul_assoc, inv_mul_cancel₀ hmass.ne', one_mul]

theorem center_add (m : Label → ℝ) (P : Finset Label) (x y : Config) :
    center m P (x + y) = center m P x + center m P y := by
  simp only [center, Pi.add_apply, smul_add, sum_add_distrib]

theorem center_smul (m : Label → ℝ) (P : Finset Label) (r : ℝ) (x : Config) :
    center m P (r • x) = r • center m P x := by
  unfold center
  rw [smul_comm r ((∑ i ∈ P, m i)⁻¹), Finset.smul_sum (r := r)]
  congr 1
  exact sum_congr rfl fun i _ ↦ smul_comm (m i) r (x i)

theorem center_const (m : Label → ℝ) (P : Finset Label) (h : ∑ i ∈ P, m i ≠ 0) (q : Space) :
    center m P (fun _ ↦ q) = q := by
  unfold center
  rw [← Finset.sum_smul, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem center_singleton (m : Label → ℝ) (q : Config) {i : Label} (hi : m i ≠ 0) :
    center m {i} q = q i := by
  simp only [center, sum_singleton, smul_smul, inv_mul_cancel₀ hi, one_smul]

theorem center_norm_le (m : Label → ℝ) (hm : ∀ i, 0 < m i) (x : Config)
    {P : Finset Label} (hP : P.Nonempty) {R : ℝ} (h : ∀ i ∈ P, ‖x i‖ ≤ R) :
    ‖center m P x‖ ≤ R := by
  have hM : 0 < ∑ i ∈ P, m i := sum_pos (fun i _ ↦ hm i) hP
  rw [center, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le)]
  calc
    _ ≤ (∑ i ∈ P, m i)⁻¹ * ∑ i ∈ P, m i * R := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hM.le)
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (hm i).le]
      exact mul_le_mul_of_nonneg_left (h i hi) (hm i).le
    _ = _ := by rw [← sum_mul, ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]

theorem center_difference_bound (m : Label → ℝ) (hm : ∀ i, 0 < m i) (q : Config)
    {P D : Finset Label} (hPD : P ⊆ D) (hP : P.Nonempty) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ‖q i - q j‖ ≤ R) :
    ‖center m P q - center m D q‖ ≤ R := by
  have hD := hP.mono hPD
  have hMP : 0 < ∑ i ∈ P, m i := sum_pos (fun i _ ↦ hm i) hP
  have hMD : 0 < ∑ i ∈ D, m i := sum_pos (fun i _ ↦ hm i) hD
  have hi (i : Label) (hi : i ∈ D) : ‖q i - center m D q‖ ≤ R := by
    rw [← center_const m D hMD.ne' (q i), ← center_sub]
    apply center_norm_le m hm _ hD
    intro j hj
    by_cases hij : i = j
    · simpa [hij] using hR
    · exact h i hi j hj hij
  rw [← center_const m P hMP.ne' (center m D q), ← center_sub]
  exact center_norm_le m hm _ hP fun i hiP ↦ hi i (hPD hiP)

end SixBody

