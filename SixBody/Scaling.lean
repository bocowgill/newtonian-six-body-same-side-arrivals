module

public import SixBody.Occupation
public import Mathlib.Tactic

/-!
# Newtonian scaling and the two outward time directions
-/

@[expose] public section

namespace SixBody

open Set

/-- Scaling the configuration by a positive scalar scales its force by the inverse square. -/
theorem acceleration_smul (m : Label → ℝ) (q : Config) {α : ℝ} (hα : 0 < α) :
    acceleration m (α • q) = (α⁻¹) ^ 2 • acceleration m q := by
  ext i : 1
  simp only [acceleration, Pi.smul_apply, Finset.smul_sum, ← smul_sub]
  apply Finset.sum_congr rfl
  intro j _
  rw [norm_smul, Real.norm_of_nonneg hα.le, smul_smul, smul_smul]
  congr 1
  by_cases hz : ‖q j - q i‖ = 0
  · simp [hz]
  · field_simp [hα.ne', hz]

/-- Newtonian scaling in both time directions. The sign controls the orientation of time. -/
theorem regular_rescale {m : Label → ℝ} {q v : ℝ → Config} {J : Set ℝ}
    (hq : IsRegularOn m q v J) (t₀ V sign : ℝ) (hV : 0 < V) (hsign : sign ^ 2 = 1) :
    let time := fun s ↦ t₀ + (sign / V ^ 3) * s
    IsRegularOn m (fun s ↦ V ^ 2 • q (time s))
      (fun s ↦ (sign / V) • v (time s)) (time ⁻¹' J) := by
  dsimp only
  intro s hs
  let τ := t₀ + (sign / V ^ 3) * s
  have hr := hq τ hs
  have htime : HasDerivAt (fun r ↦ t₀ + (sign / V ^ 3) * r) (sign / V ^ 3) s := by
    simpa using ((hasDerivAt_id' s).const_mul (sign / V ^ 3)).const_add t₀
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    apply hr.1
    change V ^ 2 • q τ i = V ^ 2 • q τ j at h
    exact (smul_right_injective _ (pow_ne_zero 2 hV.ne')) h
  · convert ((hr.2.1.scomp s htime).const_smul (V ^ 2)) using 1
    · rfl
    rw [smul_smul]
    have hsc : V ^ 2 * (sign / V ^ 3) = sign / V := by field_simp
    rw [hsc]
  · convert ((hr.2.2.scomp s htime).const_smul (sign / V)) using 1
    · rfl
    rw [acceleration_smul m (q τ) (by positivity), smul_smul]
    have hsc : (sign / V) * (sign / V ^ 3) = ((V ^ 2)⁻¹) ^ 2 := by
      rw [div_mul_div_comm, ← sq, hsign, one_div, inv_pow]
      congr 1
      ring
    rw [hsc]

end SixBody
