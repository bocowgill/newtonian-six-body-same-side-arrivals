module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Tactic.Linarith

/-!
# A common time coordinate for two outgoing binaries
-/

@[expose] public noncomputable section

namespace SixBody

open MeasureTheory Set Filter

/-- A uniformly positive continuous rate gives a differentiable inverse clock on the real
line. Clamping the rate on a finite physical flight retains its endpoint derivatives. -/
theorem exists_phaseClock {f : ℝ → ℝ} {a b rateMin rateMax : ℝ} (hab : a ≤ b) (hrateMin : 0 < rateMin)
    (hf : ContinuousOn f (Icc a b)) (hbound : ∀ s ∈ Icc a b, f s ∈ Icc rateMin rateMax) :
    ∃ clock : ℝ ≃o ℝ,
      clock a = 0 ∧
      (∀ s ∈ Icc a b, HasDerivAt clock (f s) s) ∧
      (∀ θ, clock.symm θ ∈ Icc a b →
        HasDerivAt clock.symm (f (clock.symm θ))⁻¹ θ) ∧
      (∀ s t : ℝ, s ≤ t → clock t - clock s ∈ Icc (rateMin * (t - s)) (rateMax * (t - s))) := by
  let g : ℝ → ℝ := fun s ↦ f (projIcc a b hab s)
  have hg : Continuous g := (continuousOn_iff_continuous_domRestrict.mp hf).comp continuous_projIcc
  have hb (s : ℝ) : g s ∈ Icc rateMin rateMax := hbound _ (projIcc a b hab s).property
  let h : ℝ → ℝ := fun t ↦ ∫ s in a..t, g s
  have hd (t : ℝ) : HasDerivAt h (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  have hzero : h a = 0 := intervalIntegral.integral_same
  have hdiff {s t : ℝ} (hst : s ≤ t) : h t - h s ∈ Icc (rateMin * (t - s)) (rateMax * (t - s)) := by
    have he : h t - h s = ∫ u in s..t, g u := by
      unfold h
      rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable a s)
        (hg.intervalIntegrable s t), add_sub_cancel_left]
    rw [he]
    constructor
    · simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
        intervalIntegral.integral_mono_on (μ := volume) hst (intervalIntegrable_const (c := rateMin))
          (hg.intervalIntegrable s t) (fun x _ ↦ (hb x).1)
    · simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
        intervalIntegral.integral_mono_on (μ := volume) hst (hg.intervalIntegrable s t)
          (intervalIntegrable_const (c := rateMax)) (fun x _ ↦ (hb x).2)
  have hmono : StrictMono h := by
    intro s t hst
    have hpos := (mul_pos hrateMin (sub_pos.mpr hst)).trans_le (hdiff hst.le).1
    linarith
  have hsurj : Function.Surjective h := by
    intro θ
    let R := (|θ| + 1) / rateMin
    have hR : 0 ≤ R := by positivity
    have he : rateMin * R = |θ| + 1 := by dsimp [R]; field_simp
    have hlo := (hdiff (sub_le_self a hR)).1
    have hhi := (hdiff (le_add_of_nonneg_right hR : a ≤ a + R)).1
    have hθ : θ ∈ Icc (h (a - R)) (h (a + R)) := by
      simp only [hzero, zero_sub, sub_sub_cancel, add_sub_cancel_left] at hlo hhi
      exact ⟨by linarith [neg_abs_le θ], by linarith [le_abs_self θ]⟩
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (show a - R ≤ a + R by linarith)
      hc.continuousOn hθ
    exact ⟨t, ht⟩
  let clock := hmono.orderIsoOfSurjective h hsurj
  have hva (s : ℝ) : clock s = h s := rfl
  have hg_eq {s : ℝ} (hs : s ∈ Icc a b) : g s = f s := by
    unfold g
    rw [projIcc_of_mem _ hs]
  refine ⟨clock, hzero, fun s hs ↦ (hd s).congr_deriv (hg_eq hs), ?_, ?_⟩
  · intro θ hθ
    apply HasDerivAt.of_local_left_inverse clock.symm.continuous.continuousAt
      ((hd (clock.symm θ)).congr_deriv (hg_eq hθ)) (hrateMin.trans_le (hbound _ hθ).1).ne'
    exact Eventually.of_forall fun t ↦ clock.apply_symm_apply t
  · intro s t hst
    simpa only [hva] using hdiff hst

/-- A common phase before both terminal phases selects valid physical times. The elapsed
physical time is bounded above and below by constant multiples of phase. -/
theorem clock_inverse_bounds {clock : ℝ ≃o ℝ} {a b rateMin rateMax θ : ℝ}
    (h₀ : clock a = 0)
    (hclock : ∀ s t : ℝ, s ≤ t → clock t - clock s ∈ Icc (rateMin * (t - s)) (rateMax * (t - s)))
    (hθ : θ ∈ Icc 0 (clock b)) :
    clock.symm θ ∈ Icc a b ∧ θ ∈ Icc (rateMin * (clock.symm θ - a)) (rateMax * (clock.symm θ - a)) := by
  have ha : a ≤ clock.symm θ := by
    apply clock.le_iff_le.mp
    simpa only [h₀, OrderIso.apply_symm_apply] using hθ.1
  have hb : clock.symm θ ≤ b := by
    apply clock.le_iff_le.mp
    simpa only [OrderIso.apply_symm_apply] using hθ.2
  refine ⟨⟨ha, hb⟩, ?_⟩
  simpa only [OrderIso.apply_symm_apply, h₀, sub_zero] using hclock a (clock.symm θ) ha

end SixBody

