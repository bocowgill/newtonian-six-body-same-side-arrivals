module

public import SixBody.PhaseClock
public import SixBody.KeplerChart

/-!
# Perturbed binary motion at a common eccentric phase
-/

@[expose] public noncomputable section

namespace SixBody.Kepler

open FiveBodyGlobalMotion (Space spin grav)
open Set
open scoped RealInnerProductSpace

/-- Angular frequency used to set the phase clock. -/
def phaseRate (m : ℝ) (x u : Space) : ℝ :=
  Real.sqrt (-2 * energy m x u) / ‖x‖

/-- Right-hand side of the rotating chart in physical time. The input \(f\) is the
relative acceleration due to the particles outside the binary. -/
def physicalForcing (a b e : ℝ) (B x u f : Space) : SlowBinary :=
  let de := ⟪u, f⟫
  let dB := spin f (spin x u) + spin u (spin x f)
  let ν := Real.sqrt (-2 * e)
  let dX := -((2 * e)⁻¹ • dB - (2 * de / (2 * e) ^ 2) • B)
  let dY := (‖x‖ / ν) • f + (de / ν ^ 3) • (‖x‖ • u)
  (de, dB, a • dX - b • dY, b • dX + a • dY)

theorem slowBinary_hasDerivAt {m t : ℝ} {x u : ℝ → Space} {f : Space} {clock : ℝ → ℝ}
    (hx₀ : x t ≠ 0) (he : energy m (x t) (u t) < 0)
    (hx : HasDerivAt x (u t) t) (hu : HasDerivAt u ((-m) • grav (x t) + f) t)
    (hclock : HasDerivAt clock (phaseRate m (x t) (u t)) t) :
    HasDerivAt (fun s ↦ slowBinary m (clock s) (x s) (u s))
      (physicalForcing (Real.cos (clock t)) (Real.sin (clock t))
        (energy m (x t) (u t)) (eccentricityVector m (x t) (u t)) (x t) (u t) f) t := by
  have he' := energy_hasDerivAt hx₀ hx hu
  have hB := eccentricityVector_hasDerivAt hx₀ hx hu
  obtain ⟨hX, hY⟩ := chart_hasDerivAt hx₀ he hx hu
  rw [sub_eq_add_neg] at hX
  rw [add_assoc] at hY
  let X := fun s ↦ chartX m (x s) (u s)
  let Y := fun s ↦ chartY m (x s) (u s)
  have hFirst := rotate_first_hasDerivAt (x := X) (y := Y) hclock hX hY
  have hSecond := rotate_second_hasDerivAt (x := X) (y := Y) hclock hX hY
  exact he'.prodMk (hB.prodMk (hFirst.prodMk hSecond))

/-- The core binary variables at one value of the common phase. The corresponding
physical sample time may differ between the two trajectories. -/
theorem slowBinary_hasDerivAt_phase {m θ : ℝ} {x u : ℝ → Space} {f : Space}
    {clock : ℝ ≃o ℝ}
    (hx₀ : x (clock.symm θ) ≠ 0)
    (he : energy m (x (clock.symm θ)) (u (clock.symm θ)) < 0)
    (hx : HasDerivAt x (u (clock.symm θ)) (clock.symm θ))
    (hu : HasDerivAt u ((-m) • grav (x (clock.symm θ)) + f) (clock.symm θ))
    (hclock : HasDerivAt clock (phaseRate m (x (clock.symm θ)) (u (clock.symm θ))) (clock.symm θ)) :
    let t := clock.symm θ
    let e := energy m (x t) (u t)
    let B := eccentricityVector m (x t) (u t)
    HasDerivAt (fun α ↦ slowBinary m α (x (clock.symm α)) (u (clock.symm α)))
      ((‖x t‖ / Real.sqrt (-2 * e)) •
        physicalForcing (Real.cos θ) (Real.sin θ) e B (x t) (u t) f) θ := by
  dsimp only
  have hν : 0 < Real.sqrt (-2 * energy m (x (clock.symm θ)) (u (clock.symm θ))) :=
    Real.sqrt_pos_of_pos (by linarith)
  have hrate : 0 < phaseRate m (x (clock.symm θ)) (u (clock.symm θ)) :=
    div_pos hν (norm_pos_iff.mpr hx₀)
  have hinv := HasDerivAt.of_local_left_inverse clock.symm.continuous.continuousAt hclock hrate.ne'
    (Filter.Eventually.of_forall fun t ↦ clock.apply_symm_apply t)
  have hs := (slowBinary_hasDerivAt hx₀ he hx hu hclock).scomp θ hinv
  have hfun : (fun s ↦ slowBinary m (clock s) (x s) (u s)) ∘ (clock.symm : ℝ → ℝ) =
      fun α ↦ slowBinary m α (x (clock.symm α)) (u (clock.symm α)) := by
    funext α
    simp only [Function.comp_apply, OrderIso.apply_symm_apply]
  rw [hfun] at hs
  simpa only [OrderIso.apply_symm_apply, phaseRate, inv_div] using hs

/-- The elliptic bounds give universal lower and upper rates for the phase clock. -/
theorem phaseRate_mem {m c C : ℝ} {x u : Space}
    (hm : 0 < m) (hc : 0 < c) (hr : ‖x‖ ∈ Icc c C) (he : energy m x u ≤ -c) :
    phaseRate m x u ∈ Icc (Real.sqrt (2 * c) / C) (Real.sqrt (2 * (m / c)) / c) := by
  have hx : 0 < ‖x‖ := hc.trans_le hr.1
  have hC := hx.trans_le hr.2
  have hP : m / ‖x‖ ≤ m / c := by gcongr; exact hr.1
  have hE : -(m / c) ≤ energy m x u := by
    unfold energy FiveBodyGlobalMotion.newton
    rw [mul_neg, mul_one_div]
    linarith [sq_nonneg ‖u‖]
  unfold phaseRate
  constructor
  · exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hx hr.2 |>.trans
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hx.le)
  · exact (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hx.le).trans
      (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hc hr.1)

end SixBody.Kepler

