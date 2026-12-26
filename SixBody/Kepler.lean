module

public import FiveBodyGlobalMotion.Motion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Perturbed elliptic binary variables

The relative energy and Runge–Lenz vector change only by the external force. In the
eccentric anomaly clock the unforced part of the remaining equations is a rotation.
-/

@[expose] public noncomputable section

namespace SixBody.Kepler

open FiveBodyGlobalMotion (Space spin grav newton)
open scoped RealInnerProductSpace Matrix

/-- Specific energy of the relative two-body state. -/
def energy (m : ℝ) (x u : Space) : ℝ := ‖u‖ ^ 2 / 2 + m * newton x

/-- The Runge–Lenz vector of the relative two-body state. -/
def eccentricityVector (m : ℝ) (x u : Space) : Space :=
  spin u (spin x u) + (m * newton x) • x

/-- Vector triple product in Euclidean coordinates. -/
theorem spin_spin (x y z : Space) :
    spin x (spin y z) = ⟪x, z⟫ • y - ⟪x, y⟫ • z := by
  apply WithLp.ofLp_injective
  simp only [spin, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    WithLp.ofLp_toLp, WithLp.ofLp_sub, WithLp.ofLp_smul]
  rw [dotProduct_comm z.ofLp x.ofLp]
  exact cross_cross_eq_smul_sub_smul' x.ofLp y.ofLp z.ofLp

/-- Specific Kepler energy gains work only from the perturbing acceleration. -/
theorem energy_hasDerivAt {m t : ℝ} {x u : ℝ → Space} {f : Space}
    (hx₀ : x t ≠ 0) (hx : HasDerivAt x (u t) t)
    (hu : HasDerivAt u ((-m) • grav (x t) + f) t) :
    HasDerivAt (fun s ↦ energy m (x s) (u s)) ⟪u t, f⟫ t := by
  have hkin := hu.norm_sq.div_const 2
  have hpot := (FiveBodyGlobalMotion.newton_deriv hx hx₀).const_mul m
  unfold energy
  convert hkin.fun_add hpot using 1
  rw [inner_add_right, real_inner_smul_right, real_inner_comm (grav (x t)) (u t)]
  ring

/-- The Runge–Lenz vector is constant for the unforced relative motion. The formula gives
its derivative under an arbitrary perturbing acceleration. -/
theorem eccentricityVector_hasDerivAt {m t : ℝ} {x u : ℝ → Space} {f : Space}
    (hx₀ : x t ≠ 0) (hx : HasDerivAt x (u t) t)
    (hu : HasDerivAt u ((-m) • grav (x t) + f) t) :
    HasDerivAt (fun s ↦ eccentricityVector m (x s) (u s))
      (spin f (spin (x t) (u t)) + spin (u t) (spin (x t) f)) t := by
  open FiveBodyGlobalMotion in
  have hL : HasDerivAt (fun s ↦ spin (x s) (u s)) (spin (x t) f) t := by
    simpa only [grav, spin_add_right, spin_smul_right, spin_self, smul_zero, zero_add, add_zero]
      using spin_deriv hx hu
  have hMain := FiveBodyGlobalMotion.spin_deriv hu hL
  have hExtra := ((FiveBodyGlobalMotion.newton_deriv hx hx₀).const_mul m).fun_smul hx
  unfold eccentricityVector
  convert hMain.fun_add hExtra using 1
  have hz : ‖x t‖ ≠ 0 := norm_ne_zero_iff.mpr hx₀
  have hscale : -m * (1 / ‖x t‖ ^ 3 * ‖x t‖ ^ 2) = -(m * (1 / ‖x t‖)) := by
    field_simp
  rw [FiveBodyGlobalMotion.spin_add_left, FiveBodyGlobalMotion.spin_smul_left,
    grav, FiveBodyGlobalMotion.spin_smul_left, spin_spin (x t) (x t) (u t),
    real_inner_self_eq_norm_sq, newton, real_inner_smul_left]
  simp only [smul_sub, smul_smul, hscale, mul_neg]
  module

/-- Momentum multiplied by the separation obeys the forced Kepler oscillator equation
after multiplication of the physical-time derivative by the separation. -/
theorem scaledMomentum_hasDerivAt {m t : ℝ} {x u : ℝ → Space} {f : Space}
    (hx₀ : x t ≠ 0) (hx : HasDerivAt x (u t) t)
    (hu : HasDerivAt u ((-m) • grav (x t) + f) t) :
    HasDerivAt (fun s ↦ ‖x s‖ • u s)
      (‖x t‖⁻¹ • ((2 * energy m (x t) (u t)) • x t -
        eccentricityVector m (x t) (u t)) + ‖x t‖ • f) t := by
  have hr := FiveBodyGlobalMotion.norm_deriv hx hx₀
  convert hr.fun_smul hu using 1
  unfold energy eccentricityVector grav newton
  rw [spin_spin, real_inner_self_eq_norm_sq, real_inner_comm (x t) (u t)]
  simp only [smul_add, smul_sub, smul_smul]
  have hz : ‖x t‖ ≠ 0 := norm_ne_zero_iff.mpr hx₀
  have hs : ‖x t‖ * (-m * (1 / ‖x t‖ ^ 3)) = -(‖x t‖⁻¹ * (m * (1 / ‖x t‖))) := by
    field_simp
  rw [hs]
  module

/-- Relative position after subtracting the center of the Kepler ellipse. -/
def chartX (m : ℝ) (x u : Space) : Space :=
  x - (2 * energy m x u)⁻¹ • eccentricityVector m x u

/-- Scaled relative momentum in the eccentric anomaly clock. -/
def chartY (m : ℝ) (x u : Space) : Space :=
  (Real.sqrt (-2 * energy m x u))⁻¹ • (‖x‖ • u)

/-- The elliptic Kepler chart satisfies a forced oscillator in physical time. Its frequency
is the derivative of eccentric anomaly with respect to physical time. -/
theorem chart_hasDerivAt {m t : ℝ} {x u : ℝ → Space} {f : Space}
    (hx₀ : x t ≠ 0) (he : energy m (x t) (u t) < 0)
    (hx : HasDerivAt x (u t) t) (hu : HasDerivAt u ((-m) • grav (x t) + f) t) :
    let e := energy m (x t) (u t)
    let de := ⟪u t, f⟫
    let ν := Real.sqrt (-2 * e)
    let B := eccentricityVector m (x t) (u t)
    let dB := spin f (spin (x t) (u t)) + spin (u t) (spin (x t) f)
    let w := ν / ‖x t‖
    HasDerivAt (fun s ↦ chartX m (x s) (u s))
      (w • chartY m (x t) (u t) -
        ((2 * e)⁻¹ • dB - (2 * de / (2 * e) ^ 2) • B)) t ∧
    HasDerivAt (fun s ↦ chartY m (x s) (u s))
      ((-w) • chartX m (x t) (u t) + (‖x t‖ / ν) • f +
        (de / ν ^ 3) • (‖x t‖ • u t)) t := by
  dsimp only
  let e := energy m (x t) (u t)
  let ν := Real.sqrt (-2 * e)
  have hν : 0 < ν := Real.sqrt_pos_of_pos (by linarith)
  have hνsq : ν ^ 2 = -2 * e := Real.sq_sqrt (by linarith)
  have hr : ‖x t‖ ≠ 0 := norm_ne_zero_iff.mpr hx₀
  have hd := energy_hasDerivAt hx₀ hx hu
  have hB := eccentricityVector_hasDerivAt hx₀ hx hu
  have hp := scaledMomentum_hasDerivAt hx₀ hx hu
  constructor
  · unfold chartX chartY
    have hinv := (hd.const_mul 2).inv (show 2 * e ≠ 0 by dsimp [e]; linarith)
    convert hx.fun_sub (hinv.fun_smul hB) using 1
    have hcancel : (ν / ‖x t‖) * (ν⁻¹ * ‖x t‖) = 1 := by field_simp
    change (ν / ‖x t‖) • (ν⁻¹ • (‖x t‖ • u t)) - _ = _
    simp only [smul_smul, hcancel, one_smul, neg_div, neg_smul, sub_eq_add_neg]
    rfl
  · unfold chartY chartX
    have hν' := (hd.const_mul (-2)).sqrt (show -2 * e ≠ 0 by dsimp [e]; linarith)
    have hy := hν'.inv hν.ne'
    convert hy.fun_smul hp using 1
    let r := ‖x t‖
    let dE := ⟪u t, f⟫
    let B := eccentricityVector m (x t) (u t)
    change (-(ν / r)) • (x t - (2 * e)⁻¹ • B) + (r / ν) • f +
      (dE / ν ^ 3) • (r • u t) =
      ν⁻¹ • (r⁻¹ • ((2 * e) • x t - B) + r • f) +
        (-(-2 * dE / (2 * ν)) / ν ^ 2) • (r • u t)
    have he' : 2 * e = -(ν ^ 2) := by linarith
    have hxcoeff : ν⁻¹ * (r⁻¹ * (2 * e)) = -(ν / r) := by
      rw [he']
      field_simp [hν.ne', hr]
    have hBcoeff : -(ν / r) * (2 * e)⁻¹ = ν⁻¹ * r⁻¹ := by
      rw [he']
      field_simp [hν.ne', hr]
    have hfcoeff : ν⁻¹ * r = r / ν := by ring
    have hucoeff : -(-2 * dE / (2 * ν)) / ν ^ 2 = dE / ν ^ 3 := by
      field_simp [hν.ne']
    simp only [smul_sub, smul_add, smul_smul, hxcoeff, hBcoeff, hfcoeff, hucoeff]

section RotatingCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Removing the rotation from the first oscillator coordinate leaves only the forcing. -/
theorem rotate_first_hasDerivAt {θ : ℝ → ℝ} {x y : ℝ → E} {t ω : ℝ} {f g : E}
    (hθ : HasDerivAt θ ω t)
    (hx : HasDerivAt x (ω • y t + f) t)
    (hy : HasDerivAt y ((-ω) • x t + g) t) :
    HasDerivAt (fun s ↦ Real.cos (θ s) • x s - Real.sin (θ s) • y s)
      (Real.cos (θ t) • f - Real.sin (θ t) • g) t := by
  convert (hθ.cos.fun_smul hx).fun_sub (hθ.sin.fun_smul hy) using 1
  module

/-- Removing the rotation from the second oscillator coordinate leaves only the forcing. -/
theorem rotate_second_hasDerivAt {θ : ℝ → ℝ} {x y : ℝ → E} {t ω : ℝ} {f g : E}
    (hθ : HasDerivAt θ ω t)
    (hx : HasDerivAt x (ω • y t + f) t)
    (hy : HasDerivAt y ((-ω) • x t + g) t) :
    HasDerivAt (fun s ↦ Real.sin (θ s) • x s + Real.cos (θ s) • y s)
      (Real.sin (θ t) • f + Real.cos (θ t) • g) t := by
  convert (hθ.sin.fun_smul hx).fun_add (hθ.cos.fun_smul hy) using 1
  module

/-- Fixed-angle rotation is invertible without a choice of a polar frame. -/
theorem rotate_inverse (a : ℝ) (x y : E) :
    let X := Real.cos a • x - Real.sin a • y
    let Y := Real.sin a • x + Real.cos a • y
    Real.cos a • X + Real.sin a • Y = x ∧ Real.cos a • Y - Real.sin a • X = y := by
  dsimp only
  have h : Real.cos a * Real.cos a + Real.sin a * Real.sin a = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq a]
  constructor
  · calc
      _ = (Real.cos a * Real.cos a + Real.sin a * Real.sin a) • x := by module
      _ = _ := by rw [h, one_smul]
  · calc
      _ = (Real.cos a * Real.cos a + Real.sin a * Real.sin a) • y := by module
      _ = _ := by rw [h, one_smul]

end RotatingCoordinates

/-- The physical relative coordinates can be recovered from the Kepler chart and its
specific energy and Runge–Lenz vector. -/
theorem reconstruct (m : ℝ) (x u : Space) (hx : x ≠ 0) (he : energy m x u < 0) :
    chartX m x u + (2 * energy m x u)⁻¹ • eccentricityVector m x u = x ∧
    (Real.sqrt (-2 * energy m x u) / ‖x‖) • chartY m x u = u := by
  constructor
  · exact sub_add_cancel _ _
  · have hr := norm_ne_zero_iff.mpr hx
    have hν : Real.sqrt (-2 * energy m x u) ≠ 0 := by
      exact (Real.sqrt_pos_of_pos (by linarith)).ne'
    unfold chartY
    simp only [smul_smul]
    let ν := Real.sqrt (-2 * energy m x u)
    have hscalar : ν / ‖x‖ * (ν⁻¹ * ‖x‖) = 1 := by
      have hn : ν ≠ 0 := hν
      calc
        _ = (ν * ν⁻¹) * (‖x‖ * ‖x‖⁻¹) := by rw [div_eq_mul_inv]; ring
        _ = _ := by simp [hn, hr]
    change (ν / ‖x‖ * (ν⁻¹ * ‖x‖)) • u = u
    rw [hscalar, one_smul]

end SixBody.Kepler
