module

public import SixBody.Rays
public import SixBody.AngularVolume

/-!
# Phase volume in relative coordinates

The first two position-velocity pairs carry the contact conditions. The last pair is
available for the angular momentum test. Coordinate selection in the Newtonian motion
uses a forest on its four collapsed centers.
-/

@[expose] public noncomputable section

namespace SixBody

open Set MeasureTheory Metric
open scoped ENNReal

abbrev RayPair := E3 × E3

/-- Both components remain in the ball of radius \(B\). -/
def pairBox (B : ℝ) : Set RayPair :=
  Metric.closedBall 0 B ×ˢ Metric.closedBall 0 B

/-- A velocity-indexed position test of radius \(d\), in velocity-position order. -/
def raySet (B C d : ℝ) (u : E3) : Set RayPair :=
  {px | px.1 ∈ Metric.closedBall 0 B ∧ px.2 ∈ tube 0 ((-C) • (px.1 + u)) d}

theorem isClosed_raySet (B C d : ℝ) (u : E3) : IsClosed (raySet B C d u) := by
  let I := Icc (0 : ℝ) 1
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : RayPair × I → E3 := fun p ↦ p.1.2 - (p.2 : ℝ) • ((-C) • (p.1.1 + u))
  have hf : Continuous f := by unfold f; fun_prop
  have hpos : IsClosed (f ⁻¹' Metric.closedBall 0 d) := isClosed_closedBall.preimage hf
  have hvel : IsClosed ({p : RayPair × I | p.1.1 ∈ Metric.closedBall (0 : E3) B}) :=
    isClosed_closedBall.preimage (continuous_fst.comp continuous_fst)
  convert isClosedMap_fst_of_compactSpace _ (hvel.inter hpos) using 1
  ext px
  constructor
  · rintro ⟨hp, t, ht, hx⟩
    exact ⟨(px, ⟨t, ht⟩), ⟨hp, by simpa [f, Metric.mem_closedBall, dist_eq_norm] using hx⟩,
      rfl⟩
  · rintro ⟨⟨px, t⟩, ⟨hp, hx⟩, rfl⟩
    exact ⟨hp, t, t.property, by simpa [f, Metric.mem_closedBall, dist_eq_norm] using hx⟩

theorem raySet_volume {B C d : ℝ} {u : E3}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : 0 < d) (hd₁ : d ≤ 1) :
    volume (raySet B C d u) ≤ ENNReal.ofReal
      ((8 * B ^ 3) * (4 * Real.pi * (1 + C * (B + ‖u‖)) ^ 3 * d ^ 2)) := by
  have hbox : volume (Metric.closedBall (0 : E3) B) ≤ ENNReal.ofReal (8 * B ^ 3) :=
    FiveBodyGlobalMotion.volume_bounded hB _ fun p hp ↦ by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hp
  apply FiveBodyGlobalMotion.slice_bound (isClosed_raySet B C d u).measurableSet
    measurableSet_closedBall (by positivity) (by positivity) hbox
  · exact fun _ _ h ↦ h.1
  · intro p hp
    refine (measure_mono (s := Prod.mk p ⁻¹' raySet B C d u)
      (t := tube 0 ((-C) • (p + u)) d) fun _ h ↦ h.2).trans
      (volume_tube_le_quadratic hd hd₁ ?_)
    have hp' : ‖p‖ ≤ B := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hC]
    gcongr
    exact (norm_add_le _ _).trans (add_le_add_left hp' _)

set_option synthInstance.maxSize 512 in
/-- Combine independent ray coordinates and a last angular window whose center is allowed
to vary with all the previous coordinates. -/
theorem joint_angular_volume {A₁ A₂ : Set RayPair} {S : Set ((RayPair × RayPair) × RayPair)}
    (hS : MeasurableSet S) (h₁ : MeasurableSet A₁) (h₂ : MeasurableSet A₂)
    {F₁ F₂ R V J : ℝ} (hF₁ : 0 ≤ F₁) (hF₂ : 0 ≤ F₂) (hR : 0 < R) (hV : 0 ≤ V)
    (hJ : 0 ≤ J) (hvol₁ : volume A₁ ≤ ENNReal.ofReal F₁)
    (hvol₂ : volume A₂ ≤ ENNReal.ofReal F₂)
    (hproj : ∀ y xp, (y, xp) ∈ S → y ∈ A₁ ×ˢ A₂)
    (hwin : ∀ y, ∃ z : E3, ∀ x p, (y, (x, p)) ∈ S →
      ‖x‖ ≤ R ∧ ‖p‖ ≤ V ∧ ‖FiveBodyGlobalMotion.spin x p - z‖ ≤ J) :
    volume S ≤ ENNReal.ofReal (F₁ * F₂ * (512 * R * V * J ^ 2)) := by
  have hprod : volume (A₁ ×ˢ A₂) ≤ ENNReal.ofReal (F₁ * F₂) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.ofReal_mul hF₁]
    exact mul_le_mul' hvol₁ hvol₂
  apply FiveBodyGlobalMotion.slice_bound hS (h₁.prod h₂) (mul_nonneg hF₁ hF₂)
    (by positivity) hprod hproj
  intro y _
  obtain ⟨z, hz⟩ := hwin y
  exact angular_window_volume _ (measurable_prodMk_left hS) z hR hV hJ hz

end SixBody
