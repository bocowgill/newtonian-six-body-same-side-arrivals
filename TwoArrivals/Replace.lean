module

public import TwoArrivals.FiberVolume

/-! # Two conditional changes of variables on compact phase sets -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set MeasureTheory
open scoped ENNReal NNReal

variable {A : Type*} [MeasureSpace A] [SigmaFinite (volume : Measure A)]

private theorem volume_image_reorder {P Q : Type*} [MeasureSpace P] [MeasureSpace Q]
    (e : P ≃ᵐ Q) (he : MeasurePreserving e) (S : Set P) : volume (e '' S) = volume S := by
  have h := he.measure_preimage_equiv (e '' S)
  rw [preimage_image_eq _ e.injective] at h
  exact h.symm

def moveFirst (A : Type*) [MeasurableSpace A] : (A × Space × Space) ≃ᵐ ((A × Space) × Space) :=
  ((MeasurableEquiv.refl A).prodCongr MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc.symm

theorem moveFirst_volume : MeasurePreserving (moveFirst A) := by
  have h₁ : MeasurePreserving
      ((MeasurableEquiv.refl A).prodCongr (MeasurableEquiv.prodComm : (Space × Space) ≃ᵐ (Space × Space))) :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_swap (μ := (volume : Measure Space))
      (ν := (volume : Measure Space)))
  exact h₁.trans (MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc)

def moveSecond (A : Type*) [MeasurableSpace A] : (A × Space × Space) ≃ᵐ ((A × Space) × Space) :=
  MeasurableEquiv.prodAssoc.symm

omit [SigmaFinite (volume : Measure A)] in
theorem moveSecond_volume : MeasurePreserving (moveSecond A) :=
  MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc

def replaceFirst (f : A × Space × Space → Space) (p : A × Space × Space) : A × Space × Space :=
  (p.1, f p, p.2.2)

def replaceBoth (f g : A × Space × Space → Space) (p : A × Space × Space) : A × Space × Space :=
  (p.1, f p, g p)

section Compact

variable [TopologicalSpace A] [T2Space A] [BorelSpace A]

set_option maxHeartbeats 800000 in
/-- First fix the second starting position. For the second replacement fix the
first arrival record. The inverse comparison is needed only on those fibers. -/
theorem volume_le_replaceBoth {S : Set (A × Space × Space)} (hS : IsCompact S)
    {f g : A × Space × Space → Space} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    {C : ℝ≥0}
    (h₁ : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p.2.2 = q.2.2 →
      dist p.2.1 q.2.1 ≤ C * dist (f p) (f q))
    (h₂ : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → f p = f q →
      dist p.2.2 q.2.2 ≤ C * dist (g p) (g q)) :
    volume S ≤ (C : ℝ≥0∞) ^ (6 : ℕ) * volume (replaceBoth f g '' S) := by
  classical
  rcases isEmpty_or_nonempty A with hA | hA
  · have hEmpty : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun p _ ↦ hA.false p.1)
    rw [hEmpty, measure_empty]
    exact bot_le
  let T := replaceFirst f '' S
  let U := replaceBoth f g '' S
  have hT : IsCompact T := hS.image_of_continuousOn
    (continuous_fst.continuousOn.prodMk (hf.prodMk (continuous_snd.snd.continuousOn)))
  have hU : IsCompact U := hS.image_of_continuousOn (continuous_fst.continuousOn.prodMk (hf.prodMk hg))
  have hInj : InjOn (replaceFirst f) S := by
    intro p hp q hq he
    have hA := congrArg Prod.fst he
    have hC := congrArg (fun p : A × Space × Space ↦ p.2.2) he
    have hR := congrArg (fun p : A × Space × Space ↦ p.2.1) he
    change p.1 = q.1 at hA
    change p.2.2 = q.2.2 at hC
    change f p = f q at hR
    have hh := h₁ _ hp _ hq hA hC
    rw [hR, dist_self, mul_zero] at hh
    exact Prod.ext hA (Prod.ext (dist_eq_zero.mp (le_antisymm hh dist_nonneg)) hC)
  have hFirst : volume S ≤ (C : ℝ≥0∞) ^ (3 : ℕ) * volume T := by
    let e := moveFirst A
    rw [← volume_image_reorder e moveFirst_volume S, ← volume_image_reorder e moveFirst_volume T]
    apply volume_le_of_fiber_image (C := C) (e.measurableSet_image.mpr hS.measurableSet)
      (e.measurableSet_image.mpr hT.measurableSet)
    rintro ⟨a, z₂⟩
    refine ⟨fun z₁ ↦ f (a, z₁, z₂), ?_, ?_⟩
    · rintro _ ⟨z₁, hz, rfl⟩
      have hs : (a, z₁, z₂) ∈ S := by
        change ((a, z₂), z₁) ∈ e '' S at hz
        obtain ⟨p, hp, he⟩ := hz
        exact (e.injective he : p = (a, z₁, z₂)) ▸ hp
      exact ⟨replaceFirst f (a, z₁, z₂), ⟨(a, z₁, z₂), hs, rfl⟩, rfl⟩
    · intro x hx y hy
      have hx' : (a, x, z₂) ∈ S := by
        obtain ⟨p, hp, he⟩ := hx
        exact (e.injective he : p = (a, x, z₂)) ▸ hp
      have hy' : (a, y, z₂) ∈ S := by
        obtain ⟨p, hp, he⟩ := hy
        exact (e.injective he : p = (a, y, z₂)) ▸ hp
      change dist x y ≤ (C : ℝ) * dist (f (a, x, z₂)) (f (a, y, z₂))
      exact h₁ (a, x, z₂) hx' (a, y, z₂) hy' rfl rfl
  have hSecond : volume T ≤ (C : ℝ≥0∞) ^ (3 : ℕ) * volume U := by
    let e := moveSecond A
    let inv := Function.invFunOn (replaceFirst f) S
    have hi (p : A × Space × Space) (hp : p ∈ S) : inv (replaceFirst f p) = p :=
      hInj.leftInvOn_invFunOn hp
    rw [← volume_image_reorder e moveSecond_volume T, ← volume_image_reorder e moveSecond_volume U]
    apply volume_le_of_fiber_image (C := C) (e.measurableSet_image.mpr hT.measurableSet)
      (e.measurableSet_image.mpr hU.measurableSet)
    rintro ⟨a, y₁⟩
    refine ⟨fun z₂ ↦ g (inv (a, y₁, z₂)), ?_, ?_⟩
    · rintro _ ⟨z₂, hz, rfl⟩
      change ((a, y₁), z₂) ∈ e '' T at hz
      obtain ⟨_, ⟨p, hp, rfl⟩, hep⟩ := hz
      have he : replaceFirst f p = (a, y₁, z₂) := e.injective hep
      change ((a, y₁), g (inv (a, y₁, z₂))) ∈ e '' U
      have hp' : inv (a, y₁, z₂) = p := by rw [← he, hi p hp]
      rw [hp']
      have ha := congrArg Prod.fst he
      have hf' := congrArg (fun p : A × Space × Space ↦ p.2.1) he
      change ((a, y₁), g p) ∈ e '' U
      have ha' : p.1 = a := ha
      have hf'' : f p = y₁ := hf'
      have hpre : replaceBoth f g p ∈ U := mem_image_of_mem (replaceBoth f g) hp
      have hEq : e (replaceBoth f g p) = ((a, y₁), g p) :=
        Prod.ext (Prod.ext ha' hf'') rfl
      exact ⟨replaceBoth f g p, hpre, hEq⟩
    · intro x hx y hy
      obtain ⟨_, ⟨p, hp, rfl⟩, he₁⟩ := hx
      obtain ⟨_, ⟨q, hq, rfl⟩, he₂⟩ := hy
      have hea : replaceFirst f p = (a, y₁, x) := e.injective he₁
      have heb : replaceFirst f q = (a, y₁, y) := e.injective he₂
      change dist x y ≤ (C : ℝ) * dist (g (inv (a, y₁, x))) (g (inv (a, y₁, y)))
      have hp' : inv (a, y₁, x) = p := by rw [← hea, hi p hp]
      have hq' : inv (a, y₁, y) = q := by rw [← heb, hi q hq]
      rw [hp', hq']
      have hA := (congrArg Prod.fst hea).trans (congrArg Prod.fst heb).symm
      have hF := (congrArg (fun p : A × Space × Space ↦ p.2.1) hea).trans
        (congrArg (fun p : A × Space × Space ↦ p.2.1) heb).symm
      have hX := congrArg (fun p : A × Space × Space ↦ p.2.2) hea
      have hY := congrArg (fun p : A × Space × Space ↦ p.2.2) heb
      have hX' : p.2.2 = x := hX
      have hY' : q.2.2 = y := hY
      simpa only [hX', hY'] using h₂ p hp q hq hA hF
  refine hFirst.trans ((mul_le_mul_right hSecond _).trans_eq ?_)
  rw [← mul_assoc, ← pow_add]

end Compact

end TwoArrivals

