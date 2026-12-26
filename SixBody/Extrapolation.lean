module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.Module
public import SixBody.Stability

/-!
# Error of extrapolation from a velocity sampled during a flight
-/

@[expose] public section

namespace SixBody

open Set MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- With the velocity sampled at \(h\), errors near the beginning and end of the flight
are weighted by the respective distances in time from those endpoints. -/
theorem extrapolation_identity {q v a : ℝ → E} {h S : ℝ} (hh : 0 ≤ h) (hS : h ≤ S)
    (hq : ∀ t ∈ Icc 0 S, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ Icc 0 S, HasDerivAt v (a t) t) (ha : ContinuousOn a (Icc 0 S)) :
    q S - q 0 - S • v h =
      (∫ t in h..S, (S - t) • a t) - (∫ t in 0..h, t • a t) := by
  have hint₁ : IntervalIntegrable (fun t ↦ t • a t) volume 0 h :=
    (continuous_id.continuousOn.smul
      (ha.mono (Icc_subset_Icc_right hS))).intervalIntegrable_of_Icc hh
  have left : (∫ t in 0..h, t • a t) = h • v h - q h + q 0 := by
    convert (integral_eq_sub_of_hasDerivAt (f := fun t ↦ t • v t - q t) ?_ hint₁)
      using 1
    · simp only [zero_smul, zero_sub, sub_neg_eq_add]
    · rw [uIcc_of_le hh]
      intro t ht
      have ht' := Icc_subset_Icc_right hS ht
      simpa only [one_smul, add_sub_cancel_right] using
        (((hasDerivAt_id' t).fun_smul (hv t ht')).fun_sub (hq t ht'))
  have hint₂ : IntervalIntegrable (fun t ↦ (S - t) • a t) volume h S :=
    ((continuous_const.sub continuous_id).continuousOn.smul
      (ha.mono (Icc_subset_Icc_left hh))).intervalIntegrable_of_Icc hS
  have right : (∫ t in h..S, (S - t) • a t) = q S - ((S - h) • v h + q h) := by
    convert (integral_eq_sub_of_hasDerivAt (f := fun t ↦ (S - t) • v t + q t) ?_ hint₂)
      using 1
    · simp
    · rw [uIcc_of_le hS]
      intro t ht
      have ht' := Icc_subset_Icc_left hh ht
      have hc := (hasDerivAt_const t S).fun_sub (hasDerivAt_id' t)
      simpa only [zero_sub, neg_smul, one_smul, neg_add_cancel_right] using
        ((hc.fun_smul (hv t ht')).fun_add (hq t ht'))
  rw [left, right, sub_smul]
  abel

private theorem integral_reciprocal_left {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ t in a..b, (1 + t)⁻¹) = Real.log ((1 + b) / (1 + a)) := by
  rw [integral_comp_add_left (fun t : ℝ ↦ t⁻¹) 1]
  exact integral_inv_of_pos (by linarith) (by linarith)

private theorem integral_square_bound {h S : ℝ} (hh : 0 ≤ h) (hS : h ≤ S) :
    (∫ t in h..S, (1 + t)⁻¹ ^ 2) ≤ (1 + h)⁻¹ := by
  have eq : (∫ t in h..S, (1 + t)⁻¹ ^ 2) = (1 + h)⁻¹ - (1 + S)⁻¹ := by
    have hs := integral_comp_add_left (a := 0) (b := S - h)
      (fun t : ℝ ↦ (1 + t)⁻¹ ^ 2) h
    rw [add_zero, show h + (S - h) = S by ring] at hs
    rw [← hs]
    simp_rw [← add_assoc 1 h]
    rw [inverse_square_integral (by linarith : 0 < 1 + h) (sub_nonneg.mpr hS)]
    congr 2
    ring
  rw [eq]
  have : 0 ≤ (1 + S)⁻¹ := inv_nonneg.mpr (by linarith)
  linarith

/-- A midpoint sample controls the extrapolation error by the integrated inverse-square
forces from the two ends of a flight. -/
theorem extrapolation_bound {q v a : ℝ → E} {h S B : ℝ}
    (hh : 0 ≤ h) (hS : h ≤ S) (hB : 0 ≤ B)
    (hq : ∀ t ∈ Icc 0 S, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ Icc 0 S, HasDerivAt v (a t) t) (ha : ContinuousOn a (Icc 0 S))
    (hEarly : ∀ t ∈ Icc 0 h, ‖a t‖ ≤ B * (1 + t)⁻¹ ^ 2)
    (hLate : ∀ t ∈ Icc h S, ‖a t‖ ≤ B * ((1 + t)⁻¹ ^ 2 + (1 + S - t)⁻¹ ^ 2)) :
    ‖q S - q 0 - S • v h‖ ≤
      B * (Real.log (1 + h) + S / (1 + h) + Real.log (1 + S - h)) := by
  have hleft {l r : ℝ} (hl : 0 ≤ l) :
      ContinuousOn (fun t : ℝ ↦ (1 + t)⁻¹) (Icc l r) :=
    (continuous_const.add continuous_id).continuousOn.inv₀ (fun t ht ↦ by
      change 1 + t ≠ 0
      linarith [ht.1])
  have hright : ContinuousOn (fun t : ℝ ↦ (1 + S - t)⁻¹) (Icc h S) :=
    (continuous_const.sub continuous_id).continuousOn.inv₀ (fun t ht ↦ by
      change 1 + S - t ≠ 0
      linarith [ht.2])
  have hm (u : ℝ) (hu : 0 ≤ u) : u * (1 + u)⁻¹ ^ 2 ≤ (1 + u)⁻¹ := by
    have hpos : 0 < 1 + u := by linarith
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hpos)]
    rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    linarith
  have hE : ‖∫ t in 0..h, t • a t‖ ≤ B * Real.log (1 + h) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hh).trans ?_
    have hb : (∫ t in 0..h, B * (1 + t)⁻¹) = B * Real.log (1 + h) := by
      rw [intervalIntegral.integral_const_mul, integral_reciprocal_left le_rfl hh, add_zero, div_one]
    rw [← hb]
    apply intervalIntegral.integral_mono_on hh
    · exact (continuous_id.continuousOn.smul (ha.mono (Icc_subset_Icc_right hS))).norm
        |>.intervalIntegrable_of_Icc hh
    · exact ((hleft (r := h) le_rfl).const_mul B).intervalIntegrable_of_Icc hh
    · intro t ht
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      calc
        _ ≤ t * (B * (1 + t)⁻¹ ^ 2) := mul_le_mul_of_nonneg_left (hEarly t ht) ht.1
        _ = B * (t * (1 + t)⁻¹ ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hm t ht.1) hB
  have hL : ‖∫ t in h..S, (S - t) • a t‖ ≤
      B * (S / (1 + h) + Real.log (1 + S - h)) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hS).trans ?_
    have hind : ContinuousOn (fun t : ℝ ↦ S * (1 + t)⁻¹ ^ 2) (Icc h S) :=
      (hleft hh |>.pow 2).const_mul S
    have hmain : (∫ t in h..S, B * (S * (1 + t)⁻¹ ^ 2 + (1 + S - t)⁻¹)) ≤
        B * (S / (1 + h) + Real.log (1 + S - h)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hind.intervalIntegrable_of_Icc hS)
        (hright.intervalIntegrable_of_Icc hS), intervalIntegral.integral_const_mul,
        integral_comp_sub_left (fun t : ℝ ↦ t⁻¹) (1 + S),
        show 1 + S - S = 1 by ring,
        integral_inv_of_pos (by norm_num) (by linarith), div_one, div_eq_mul_inv]
      gcongr
      · exact hh.trans hS
      · exact integral_square_bound hh hS
    refine le_trans (intervalIntegral.integral_mono_on hS ?_ ?_ ?_) hmain
    · exact ((continuous_const.sub continuous_id).continuousOn.smul
        (ha.mono (Icc_subset_Icc_left hh))).norm.intervalIntegrable_of_Icc hS
    · exact ((hind.add hright).const_mul B).intervalIntegrable_of_Icc hS
    · intro t ht
      have hSt : 0 ≤ S - t := sub_nonneg.mpr ht.2
      rw [norm_smul, Real.norm_of_nonneg hSt]
      calc
        _ ≤ (S - t) * (B * ((1 + t)⁻¹ ^ 2 + (1 + S - t)⁻¹ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hLate t ht) hSt
        _ = B * ((S - t) * (1 + t)⁻¹ ^ 2 + (S - t) * (1 + (S - t))⁻¹ ^ 2) := by
          rw [show 1 + S - t = 1 + (S - t) by ring]
          ring
        _ ≤ _ := by
          rw [show 1 + S - t = 1 + (S - t) by ring]
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ (hm (S - t) hSt)) hB
          exact mul_le_mul_of_nonneg_right (by linarith [hh.trans ht.1])
            (sq_nonneg ((1 + t)⁻¹))
  rw [extrapolation_identity hh hS hq hv ha]
  refine (norm_sub_le _ _).trans ((add_le_add hL hE).trans_eq ?_)
  ring

omit [CompleteSpace E] in
/-- Convert endpoint proximity and a midflight velocity comparison into a signed ray
constraint. The elapsed time \(S\) can be positive or negative. -/
theorem normalized_ray_of_contact {x₀ x₁ w p b : E} {S L d₀ d₁ d₂ : ℝ}
    (hL : 0 < L) (hx : ‖x₁‖ ≤ d₀) (hline : ‖x₁ - x₀ - S • w‖ ≤ d₁)
    (hw : ‖w - (p + b)‖ ≤ d₂) :
    ‖L⁻¹ • x₀ + (S / L) • (p + b)‖ ≤ (d₀ + d₁ + |S| * d₂) / L := by
  have h₀ : ‖x₀ + S • w‖ ≤ d₀ + d₁ := by
    rw [show x₀ + S • w = x₁ - (x₁ - x₀ - S • w) by abel]
    exact (norm_sub_le _ _).trans (add_le_add hx hline)
  have h₁ : ‖S • (p + b - w)‖ ≤ |S| * d₂ := by
    rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg S)
  have hvec : L⁻¹ • x₀ + (S / L) • (p + b) =
      L⁻¹ • ((x₀ + S • w) + S • (p + b - w)) := by
    rw [div_eq_mul_inv]
    module
  rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₀ h₁))
    (inv_nonneg.mpr hL.le)

omit [CompleteSpace E] in
/-- The initial position and midflight velocity may be compared with common coordinates
on a fiber. The sign is the orientation of the elapsed time. -/
theorem signed_ray_of_sample {x x₀ x₁ w p b : E} {σ S L d₀ d₁ d₂ d₃ : ℝ}
    (hS : 0 ≤ S) (hL : 0 < L) (h₀ : ‖x₁‖ ≤ d₀)
    (h₁ : ‖x₁ - x₀ - S • w‖ ≤ d₁) (h₂ : ‖w - σ • (p + b)‖ ≤ d₂)
    (h₃ : ‖x - x₀‖ ≤ d₃) :
    ‖L⁻¹ • x + (σ * (S / L)) • (p + b)‖ ≤ (d₀ + d₁ + S * d₂ + d₃) / L := by
  have hr := normalized_ray_of_contact (p := σ • (p + b)) (b := 0) hL h₀ h₁
    (by simpa only [add_zero] using h₂)
  simp only [add_zero] at hr
  rw [abs_of_nonneg hS, smul_smul, mul_comm (S / L) σ] at hr
  have he : L⁻¹ • x + (σ * (S / L)) • (p + b) =
      (L⁻¹ • x₀ + (σ * (S / L)) • (p + b)) + L⁻¹ • (x - x₀) := by
    rw [smul_sub]
    abel
  have hE : ‖L⁻¹ • (x - x₀)‖ ≤ d₃ / L := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h₃ (inv_nonneg.mpr hL.le)
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hr hE).trans_eq (add_div _ _ _).symm)

omit [CompleteSpace E] in
/-- Apply the forward and backward tests with their respective outward velocities.
The two edges may coincide or differ. -/
theorem two_signed_rays_of_samples
    {xForward xBackward x₀Forward x₀Backward x₁Forward x₁Backward wForward wBackward pForward pBackward bForward bBackward : E}
    {SForward SBackward L d₀ d₁ d₂ d₃ : ℝ} (hL : 0 < L) (hSForward : 0 ≤ SForward) (hSBackward : 0 ≤ SBackward)
    (h₀Forward : ‖x₁Forward‖ ≤ d₀) (h₀Backward : ‖x₁Backward‖ ≤ d₀)
    (h₁Forward : ‖x₁Forward - x₀Forward - SForward • wForward‖ ≤ d₁) (h₁Backward : ‖x₁Backward - x₀Backward - SBackward • wBackward‖ ≤ d₁)
    (h₂Forward : ‖wForward - (pForward + bForward)‖ ≤ d₂) (h₂Backward : ‖wBackward + (pBackward + bBackward)‖ ≤ d₂)
    (h₃Forward : ‖xForward - x₀Forward‖ ≤ d₃) (h₃Backward : ‖xBackward - x₀Backward‖ ≤ d₃) :
    ‖L⁻¹ • xForward + (SForward / L) • (pForward + bForward)‖ ≤ (d₀ + d₁ + SForward * d₂ + d₃) / L ∧
    ‖L⁻¹ • xBackward - (SBackward / L) • (pBackward + bBackward)‖ ≤ (d₀ + d₁ + SBackward * d₂ + d₃) / L := by
  constructor
  · simpa using signed_ray_of_sample (σ := 1) hSForward hL h₀Forward h₁Forward
      (by simpa using h₂Forward) h₃Forward
  · simpa only [neg_one_mul, neg_smul, ← sub_eq_add_neg] using
      signed_ray_of_sample (σ := -1) (p := pBackward) (b := bBackward)
        hSBackward hL h₀Backward h₁Backward
        (by simpa only [neg_one_smul, sub_neg_eq_add] using h₂Backward) h₃Backward

end SixBody
