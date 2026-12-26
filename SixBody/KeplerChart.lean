module

public import SixBody.Kepler
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Uniform comparisons in the rotating Kepler chart
-/

@[expose] public noncomputable section

namespace SixBody.Kepler

open FiveBodyGlobalMotion (Space)
open Set Metric
open scoped NNReal

/-- Energy, Runge–Lenz vector, and the two rotated oscillator coordinates. -/
abbrev SlowBinary := ℝ × Space × Space × Space

/-- Cosine and sine of the common phase, paired with the slow coordinates. -/
abbrev ChartInput := (ℝ × ℝ) × SlowBinary

/-- Record the four slow variables in the frame at eccentric phase \(\theta\). -/
def slowBinary (m θ : ℝ) (x u : Space) : SlowBinary :=
  (energy m x u, eccentricityVector m x u,
    Real.cos θ • chartX m x u - Real.sin θ • chartY m x u,
    Real.sin θ • chartX m x u + Real.cos θ • chartY m x u)

/-- Recover relative position in physical coordinates. -/
def restorePosition (z : ChartInput) : Space :=
  z.1.1 • z.2.2.2.1 + z.1.2 • z.2.2.2.2 + (2 * z.2.1)⁻¹ • z.2.2.1

/-- Recover relative velocity and the physical time derivative in the phase coordinate. -/
def restore (z : ChartInput) : Space × Space × ℝ :=
  let x := restorePosition z
  let y := z.1.1 • z.2.2.2.2 - z.1.2 • z.2.2.2.1
  let ν := Real.sqrt (-2 * z.2.1)
  (x, (ν / ‖x‖) • y, ‖x‖ / ν)

theorem restore_slowBinary (m θ : ℝ) (x u : Space) (hx : x ≠ 0) (he : energy m x u < 0) :
    restore ((Real.cos θ, Real.sin θ), slowBinary m θ x u) =
      (x, u, ‖x‖ / Real.sqrt (-2 * energy m x u)) := by
  have hrot := rotate_inverse θ (chartX m x u) (chartY m x u)
  have hrec := reconstruct m x u hx he
  simp only [restore, restorePosition, slowBinary]
  rw [hrot.1, hrot.2, hrec.1, hrec.2]

private theorem continuousOn_restorePosition {S : Set ChartInput} (he : ∀ z ∈ S, z.2.1 ≠ 0) :
    ContinuousOn restorePosition S := by
  unfold restorePosition
  apply ContinuousOn.add (by fun_prop)
  apply ContinuousOn.fun_smul _ (by fun_prop)
  refine ContinuousOn.inv₀ (by fun_prop) fun z hz ↦ ?_
  exact mul_ne_zero (by norm_num) (he z hz)

private theorem contDiffAt_restore {z : ChartInput} (hx : restorePosition z ≠ 0)
    (he : z.2.1 < 0) : ContDiffAt ℝ 1 restore z := by
  have hpos : ContDiffAt ℝ 1 restorePosition z := by
    unfold restorePosition
    apply ContDiffAt.add (by fun_prop)
    apply ContDiffAt.fun_smul _ (by fun_prop)
    exact (by fun_prop : ContDiffAt ℝ 1 (fun p : ChartInput ↦ 2 * p.2.1) z).inv
      (mul_ne_zero (by norm_num) he.ne)
  have hr := hpos.norm ℝ hx
  have hv : ContDiffAt ℝ 1 (fun p : ChartInput ↦ Real.sqrt (-2 * p.2.1)) z :=
    (by fun_prop : ContDiffAt ℝ 1 (fun p : ChartInput ↦ -2 * p.2.1) z).sqrt
      (by linarith)
  unfold restore
  exact hpos.prodMk (((hv.div hr (norm_ne_zero_iff.mpr hx)).fun_smul (by fun_prop)).prodMk
    (hr.div hv (Real.sqrt_pos_of_pos (by linarith)).ne'))

/-- A single Lipschitz constant works for all common phases and all slow binary states
in a bounded set with the specified radius and negative-energy margins. -/
theorem exists_restore_lipschitz {c M : ℝ} (hc : 0 < c) :
    ∃ K : ℝ≥0, ∀ θ (a b : SlowBinary),
      ‖a‖ ≤ M → ‖b‖ ≤ M → a.1 ≤ -c → b.1 ≤ -c →
      c ≤ ‖restorePosition ((Real.cos θ, Real.sin θ), a)‖ →
      c ≤ ‖restorePosition ((Real.cos θ, Real.sin θ), b)‖ →
      ‖restore ((Real.cos θ, Real.sin θ), a) - restore ((Real.cos θ, Real.sin θ), b)‖ ≤
        (K : ℝ) * ‖a - b‖ := by
  let S : Set ChartInput := closedBall 0 (max M 1) ∩ {z | z.2.1 ≤ -c}
  have hS : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_le (by fun_prop) continuous_const)
  have he (z : ChartInput) (hz : z ∈ S) : z.2.1 < 0 := hz.2.trans_lt (neg_lt_zero.mpr hc)
  have hcP := continuousOn_restorePosition (S := S) fun z hz ↦ (he z hz).ne
  let D := S ∩ {z | c ≤ ‖restorePosition z‖}
  have hD : IsCompact D := hS.of_isClosed_subset
    (hcP.norm.preimage_isClosed_of_isClosed hS.isClosed (isClosed_Ici (a := c))) inter_subset_left
  have hlocal : LocallyLipschitzOn D restore := by
    intro z hz
    obtain ⟨K, t, ht, hft⟩ := (contDiffAt_restore
      (norm_ne_zero_iff.mp (hc.trans_le hz.2).ne') (he z hz.1)).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hft⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hD
  refine ⟨K, fun θ a b ha hb hea heb hra hrb ↦ ?_⟩
  have hm (w : SlowBinary) (hw : ‖w‖ ≤ M) (hew : w.1 ≤ -c)
      (hrw : c ≤ ‖restorePosition ((Real.cos θ, Real.sin θ), w)‖) :
      ((Real.cos θ, Real.sin θ), w) ∈ D := by
    refine ⟨⟨?_, hew⟩, hrw⟩
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
    exact max_le (max_le ((Real.abs_cos_le_one θ).trans (le_max_right _ _))
      ((Real.abs_sin_le_one θ).trans (le_max_right _ _))) (hw.trans (le_max_left _ _))
  have h := hK.dist_le_mul _ (hm a ha hea hra) _ (hm b hb heb hrb)
  rw [dist_eq_norm, dist_eq_norm] at h
  have hs : (((Real.cos θ, Real.sin θ), a) : ChartInput) - ((Real.cos θ, Real.sin θ), b) =
      (0, a - b) := by simp
  have hn : ‖((0, a - b) : ChartInput)‖ = ‖a - b‖ := by
    change max ‖(0 : ℝ × ℝ)‖ ‖a - b‖ = _
    rw [norm_zero, max_eq_right (norm_nonneg _)]
  rwa [hs, hn] at h

end SixBody.Kepler

