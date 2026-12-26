module

public import TwoArrivals.RawFlight
public import SixBody.ObservedEvent

/-! # Continuous phase observations on bounded arcs -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set MeasureTheory SixBody SixBody.Kepler

def cutRate (m δ : ℝ) (i j : Label) (z : Phase) : ℝ :=
  let r := max δ ‖z.1 j - z.1 i‖
  Real.sqrt (-2 * (‖z.2 j - z.2 i‖ ^ 2 / 2 - m / r)) / r

theorem continuous_cutRate (m : ℝ) {δ : ℝ} (hδ : 0 < δ) (i j : Label) :
    Continuous (cutRate m δ i j) := by
  have hR : Continuous (fun z : Phase ↦ max δ ‖z.1 j - z.1 i‖) := by fun_prop
  have hv : Continuous (fun z : Phase ↦ ‖z.2 j - z.2 i‖ ^ 2 / 2) := by fun_prop
  have h0 (z : Phase) : max δ ‖z.1 j - z.1 i‖ ≠ 0 := (hδ.trans_le (le_max_left _ _)).ne'
  exact ((hv.sub (continuous_const.div hR h0)).const_mul (-2) |>.sqrt).div hR h0

theorem cutRate_eq (m δ : ℝ) (i j : Label) (z : Phase)
    (h : δ ≤ ‖z.1 j - z.1 i‖) :
    cutRate m δ i j z = phaseRate m (z.1 j - z.1 i) (z.2 j - z.2 i) := by
  unfold cutRate phaseRate energy FiveBodyGlobalMotion.newton
  rw [max_eq_right h]
  rw [show m * -(1 / ‖z.1 j - z.1 i‖) = -(m / ‖z.1 j - z.1 i‖) by ring]
  simp only [sub_eq_add_neg]

/-- Cut times are stored in normalized time. The physical duration multiplies
the integral over that normalized interval. -/
def arcPhase (m δ : ℝ) (i j : Label) (p : TimedArc) (a b : ℝ) : ℝ :=
  p.1 * (b - a) * ∫ t in (0 : ℝ)..1, cutRate m δ i j (evalArc p.2 (a + (b - a) * t))

theorem continuous_arcPhase (m : ℝ) {δ : ℝ} (hδ : 0 < δ) (i j : Label) :
    Continuous (fun p : TimedArc × ℝ × ℝ ↦ arcPhase m δ i j p.1 p.2.1 p.2.2) := by
  have hIntegrand : Continuous (fun (x : (TimedArc × ℝ × ℝ) × ℝ) ↦
      cutRate m δ i j (evalArc x.1.1.2 (x.1.2.1 + (x.1.2.2 - x.1.2.1) * x.2))) :=
    (continuous_cutRate m hδ i j).comp (continuous_evalArc.comp
      (show Continuous (fun x : (TimedArc × ℝ × ℝ) × ℝ ↦
        (x.1.1.2, x.1.2.1 + (x.1.2.2 - x.1.2.1) * x.2)) by fun_prop))
  unfold arcPhase
  exact (by fun_prop : Continuous (fun p : TimedArc × ℝ × ℝ ↦ p.1.1 * (p.2.2 - p.2.1))).mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hIntegrand 0 1)

theorem arcPhase_eq (m : ℝ) {δ : ℝ} (i j : Label) (p : TimedArc)
    {a b : ℝ} (hab : a ≤ b)
    (hsep : ∀ t ∈ Icc a b, δ ≤ ‖(evalArc p.2 t).1 j - (evalArc p.2 t).1 i‖) :
    arcPhase m δ i j p a b =
      p.1 * ∫ s in a..b, phaseRate m ((evalArc p.2 s).1 j - (evalArc p.2 s).1 i)
        ((evalArc p.2 s).2 j - (evalArc p.2 s).2 i) := by
  unfold arcPhase
  let f := fun s ↦ cutRate m δ i j (evalArc p.2 s)
  rw [mul_assoc]
  change p.1 * ((b - a) • ∫ t in (0 : ℝ)..1, f (a + (b - a) * t)) = _
  rw [intervalIntegral.smul_integral_comp_add_mul]
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ cutRate_eq m δ i j _ ?_
  exact hsep s (by rwa [uIcc_of_le hab] at hs)

end TwoArrivals
