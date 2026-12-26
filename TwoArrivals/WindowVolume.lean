module

public import TwoArrivals.SpinFiber
public import TwoArrivals.EventVolume

/-! # Volume of the replay image after applying the angular restriction -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set MeasureTheory SixBody
open FiveBodyGlobalMotion (spin norm_spin_le)
open scoped ENNReal NNReal

def spinShift (m : Label → ℝ) (I : Itinerary) (p : ReplayCoordinates) : Space :=
  m I.second • spin p.1.1.2.1.1 (p.1.1.2.2 0) +
    m I.departure • spin p.1.1.2.1.2 (p.1.1.2.2 1) +
    m I.target₁ • spin p.2.1 (p.1.1.2.2 2) +
    m I.target₂ • spin p.2.2 (p.1.1.2.2 3)

theorem spinShift_difference (m : Label → ℝ) (hm : ∀ i, 0 < m i) (I : Itinerary)
    {p q : ReplayCoordinates} {U D : ℝ} (he : p.1.1 = q.1.1)
    (h₁ : dist (positionOne p) (positionOne q) ≤ D)
    (h₂ : dist (positionTwo p) (positionTwo q) ≤ D)
    (hD : 0 ≤ D) (hv₁ : ‖p.1.1.2.2 2‖ ≤ U) (hv₂ : ‖p.1.1.2.2 3‖ ≤ U) :
    ‖spinShift m I p - spinShift m I q‖ ≤ (m I.target₁ + m I.target₂) * D * U := by
  have hEq : spinShift m I p - spinShift m I q =
      m I.target₁ • spin (p.2.1 - q.2.1) (p.1.1.2.2 2) +
      m I.target₂ • spin (p.2.2 - q.2.2) (p.1.1.2.2 3) := by
    unfold spinShift
    rw [← he]
    simp only [spin_sub_left, smul_sub]
    abel
  rw [hEq]
  have hh {a b v : Space} {mass : ℝ} (hm₀ : 0 ≤ mass) (hab : dist a b ≤ D) (hv : ‖v‖ ≤ U) :
      ‖mass • spin (a - b) v‖ ≤ mass * (D * U) := by
    rw [norm_smul, Real.norm_of_nonneg hm₀]
    refine mul_le_mul_of_nonneg_left ((norm_spin_le _ _).trans (mul_le_mul ?_ hv (norm_nonneg _) hD)) hm₀
    simpa only [dist_eq_norm] using hab
  exact (norm_add_le _ _).trans ((add_le_add (hh (hm _).le h₁ hv₁) (hh (hm _).le h₂ hv₂)).trans_eq
    (by ring))

def reorderSite : ReplayCoordinates ≃ᵐ ((Fixed × Space × Space) × Site) :=
  (MeasurableEquiv.prodAssoc :
    ((Fixed × Site) × (Space × Space)) ≃ᵐ (Fixed × Site × (Space × Space))).trans
    (((MeasurableEquiv.refl Fixed).prodCongr MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc.symm)

set_option synthInstance.maxSize 512 in
theorem measurePreserving_reorderSite : MeasurePreserving reorderSite := by
  have hswap : MeasurePreserving
      (MeasurableEquiv.prodComm : (Site × (Space × Space)) ≃ᵐ ((Space × Space) × Site)) :=
    Measure.measurePreserving_swap (μ := (volume : Measure Site))
      (ν := (volume : Measure (Space × Space)))
  have h := (MeasurePreserving.id (volume : Measure Fixed)).prod hswap
  exact volume_preserving_prodAssoc.trans
    (h.trans (MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
theorem volume_window_image {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : Itinerary)
    {S : Set ReplayCoordinates} (hS : IsCompact S) {f g : ReplayCoordinates → Space}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    {A : Set (Fixed × Space × Space)} (hA : MeasurableSet A) {P R U J D : ℝ}
    (hP : 0 ≤ P) (hR : 0 < R) (hU : 0 ≤ U) (hJ : 0 ≤ J) (hD : 0 ≤ D)
    (hAV : volume A ≤ ENNReal.ofReal P)
    (hPrefix : ∀ p ∈ S, (p.1.1, f p, g p) ∈ A)
    (hSize : ∀ p ∈ S, ‖p.1.2.1‖ ≤ R ∧ ‖p.1.2.2‖ ≤ U ∧
      ‖p.1.1.2.2 2‖ ≤ R ∧ ‖p.1.1.2.2 3‖ ≤ R)
    (hSpin : ∀ p ∈ S, ‖spinShift m I p + m I.last • spin p.1.2.2 p.1.2.1‖ ≤ J)
    (hDiameter : ∀ p ∈ S, ∀ q ∈ S, p.1.1 = q.1.1 → p.1.2.1 = q.1.2.1 →
      f p = f q → g p = g q →
      dist (positionOne p) (positionOne q) ≤ D ∧ dist (positionTwo p) (positionTwo q) ≤ D) :
    let J' := (J + (m I.target₁ + m I.target₂) * D * R) / m I.last
    volume (replaceBoth f g '' S) ≤ ENNReal.ofReal (P * (512 * R * U * J' ^ 2)) := by
  classical
  let Y := replaceBoth f g '' S
  let X := reorderSite '' Y
  have hY : IsCompact Y := hS.image_of_continuousOn
    (continuous_fst.continuousOn.prodMk (hf.prodMk hg))
  have hX : MeasurableSet X := reorderSite.measurableSet_image.mpr hY.measurableSet
  have hVol : volume X = volume Y := by
    have hh := measurePreserving_reorderSite.measure_preimage_equiv X
    change volume (reorderSite ⁻¹' (reorderSite '' Y)) = volume X at hh
    rw [preimage_image_eq _ reorderSite.injective] at hh
    exact hh.symm
  change volume Y ≤ _
  rw [← hVol]
  apply FiveBodyGlobalMotion.slice_bound hX hA hP (by positivity) hAV
  · rintro a x ⟨_, ⟨p, hp, rfl⟩, he⟩
    have hh : (p.1.1, f p, g p) = a := congrArg Prod.fst he
    rw [← hh]
    exact hPrefix p hp
  · intro a ha
    let F := Prod.mk a ⁻¹' X
    have hF : MeasurableSet F := (measurable_const.prodMk measurable_id) hX
    have hex (x : Site) (hx : x ∈ F) :
        ∃ p ∈ S, (p.1.1, f p, g p) = a ∧ p.1.2 = x := by
      obtain ⟨_, ⟨p, hp, rfl⟩, he⟩ := hx
      exact ⟨p, hp, congrArg Prod.fst he, congrArg Prod.snd he⟩
    let q (x : Site) : ReplayCoordinates :=
      if hx : x ∈ F then (hex x hx).choose else (0, 0, 0)
    have hq (x : Site) (hx : x ∈ F) : q x ∈ S ∧ (q x |>.1.1, f (q x), g (q x)) = a ∧ (q x).1.2 = x := by
      simpa only [q, dite_eq_left hx] using (hex x hx).choose_spec
    refine volume_of_spin_with_uncertain_shift hF hR hU hJ
      (show 0 ≤ (m I.target₁ + m I.target₂) * D * R by
        positivity [(hm I.target₁).le, (hm I.target₂).le, hR.le]) (hm I.last) ?_
      (fun x ↦ spinShift m I (q x)) ?_ ?_
    · intro v z hz
      obtain ⟨hp, _, hr⟩ := hq (v, z) hz
      have h := hSize _ hp
      rw [hr] at h
      exact ⟨h.1, h.2.1⟩
    · intro v z hz
      obtain ⟨hp, _, hr⟩ := hq (v, z) hz
      have h := hSpin _ hp
      rwa [hr] at h
    · intro v z x hz hx
      obtain ⟨hp, hpa, hpz⟩ := hq (v, z) hz
      obtain ⟨hq', hqa, hqx⟩ := hq (v, x) hx
      have he := hpa.trans hqa.symm
      have he₁ := congrArg Prod.fst he
      have he₂ : (q (v, z)).1.2.1 = (q (v, x)).1.2.1 := by rw [hpz, hqx]
      obtain ⟨h₁, h₂⟩ := hDiameter _ hp _ hq' he₁ he₂
        (congrArg (fun y : Fixed × Space × Space ↦ y.2.1) he)
        (congrArg (fun y : Fixed × Space × Space ↦ y.2.2) he)
      exact spinShift_difference m hm I he₁ h₁ h₂ hD (hSize _ hp).2.2.1 (hSize _ hp).2.2.2

end TwoArrivals
