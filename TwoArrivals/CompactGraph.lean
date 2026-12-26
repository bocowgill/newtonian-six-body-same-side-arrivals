module

public import TwoArrivals.Replace
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # Recovering continuous arrival records from a compact graph -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set

variable {P : Type*} [TopologicalSpace P] [T2Space P]

theorem continuous_records_of_compact_graph {G : Set (P × Space × Space)}
    (hG : IsCompact G) (hUnique : InjOn Prod.fst G) :
    ∃ f g : P → Space,
      ContinuousOn f (Prod.fst '' G) ∧ ContinuousOn g (Prod.fst '' G) ∧
      ∀ p ∈ G, (f p.1, g p.1) = p.2 := by
  classical
  let S := Prod.fst '' G
  let φ : G → S := fun p ↦ ⟨p.val.1, mem_image_of_mem _ p.prop⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro x y he
      exact Subtype.ext (hUnique x.prop y.prop (congrArg Subtype.val he))
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  let e : G ≃ S := Equiv.ofBijective φ hφ
  have hE : Continuous e := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  let _ : CompactSpace G := isCompact_iff_compactSpace.mp hG
  have hInv : Continuous e.symm := hE.continuous_symm_of_equiv_compact_to_t2
  let v : P → Space × Space := fun p ↦ if hp : p ∈ S then (e.symm ⟨p, hp⟩).val.2 else 0
  have hv : ContinuousOn v S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : S.domRestrict v = fun p : S ↦ (e.symm p).val.2 := by
      funext p
      exact dite_eq_left p.prop
    rw [heq]
    exact continuous_snd.comp (continuous_subtype_val.comp hInv)
  refine ⟨fun p ↦ (v p).1, fun p ↦ (v p).2, hv.fst, hv.snd, ?_⟩
  intro p hp
  have hmem : p.1 ∈ S := mem_image_of_mem _ hp
  change v p.1 = p.2
  simp only [v, dite_eq_left hmem]
  have he : (⟨p.1, hmem⟩ : S) = e ⟨p, hp⟩ := rfl
  rw [he, e.symm_apply_apply]

end TwoArrivals
