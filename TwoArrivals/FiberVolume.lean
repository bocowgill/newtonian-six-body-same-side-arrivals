module

public import TwoArrivals.Model
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Phase-volume replacement with an inverse Lipschitz bound on each fiber -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set MeasureTheory
open scoped ENNReal NNReal MeasureTheory

abbrev Space := SixBody.Space

theorem volume_le_image_of_inverse_lipschitz {S : Set Space} {f : Space → Space} {C : ℝ≥0}
    (h : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ C * dist (f x) (f y)) :
    volume S ≤ (C : ℝ≥0∞) ^ (3 : ℕ) * volume (f '' S) := by
  classical
  have hf : InjOn f S := by
    intro x hx y hy he
    have hh := h x hx y hy
    rw [he, dist_self, mul_zero] at hh
    exact dist_eq_zero.mp (le_antisymm hh dist_nonneg)
  let g := Function.invFunOn f S
  have hg : ∀ x ∈ S, g (f x) = x := hf.leftInvOn_invFunOn
  have hl : LipschitzOnWith C g (f '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hg x hx, hg y hy]
    exact h x hx y hy
  have hImage : g '' (f '' S) = S := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rwa [hg y hy]
    · intro hx
      exact ⟨f x, mem_image_of_mem f hx, hg x hx⟩
  have hh := hl.hausdorffMeasure_image_le (by norm_num : 0 ≤ (3 : ℝ))
  rw [hImage] at hh
  have he : (C : ℝ≥0∞) ^ (3 : ℝ) = (C : ℝ≥0∞) ^ (3 : ℕ) := by norm_cast
  rw [he] at hh
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  simp only [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def]
  have hc := mul_le_mul_right hh (↑(Measure.addHaarScalarFactor
    (volume : Measure Space) μH[(3 : ℕ)]) : ℝ≥0∞)
  change (↑(Measure.addHaarScalarFactor (volume : Measure Space) μH[(3 : ℕ)]) : ℝ≥0∞) *
    μH[(3 : ℕ)] S ≤ (C : ℝ≥0∞) ^ (3 : ℕ) *
    ((↑(Measure.addHaarScalarFactor (volume : Measure Space) μH[(3 : ℕ)]) : ℝ≥0∞) *
      μH[(3 : ℕ)] (f '' S))
  exact hc.trans_eq (by ac_rfl)

/-- Integration after a fiberwise change of coordinates. A different inverse may
be used for every fiber. -/
theorem volume_le_of_fiber_image {A : Type*} [MeasureSpace A]
    [SigmaFinite (volume : Measure A)] {S T : Set (A × Space)} (hS : MeasurableSet S)
    (hT : MeasurableSet T) {C : ℝ≥0}
    (h : ∀ p : A, ∃ f : Space → Space,
      f '' (Prod.mk p ⁻¹' S) ⊆ Prod.mk p ⁻¹' T ∧
      ∀ x, (p, x) ∈ S → ∀ y, (p, y) ∈ S → dist x y ≤ C * dist (f x) (f y)) :
    volume S ≤ (C : ℝ≥0∞) ^ (3 : ℕ) * volume T := by
  rw [Measure.volume_eq_prod, Measure.prod_apply hS, Measure.prod_apply hT]
  have hMeas : Measurable (fun p : A ↦ volume (Prod.mk p ⁻¹' T)) :=
    measurable_measure_prodMk_left hT
  rw [← lintegral_const_mul'' _ hMeas.aemeasurable]
  apply lintegral_mono
  intro p
  obtain ⟨f, hsub, hLip⟩ := h p
  exact (volume_le_image_of_inverse_lipschitz (f := f) (S := Prod.mk p ⁻¹' S) hLip).trans
    (mul_le_mul_right (measure_mono hsub) _)

end TwoArrivals

