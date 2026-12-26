module

public import SixBody.OuterVolume
public import SixBody.TwoSidedRays
public import SixBody.FourEdges

/-!
# The four centers after collapsing the central triple
-/

@[expose] public noncomputable section

namespace SixBody

open Finset Set
open FiveBodyGlobalMotion (Space)

abbrev Vertex (D : Finset Label) := Option (↥(Dᶜ))

def vertexGroup (D : Finset Label) : Vertex D → Finset Label
  | none => D
  | some i => {i.val}

def vertexMass (D : Finset Label) (m : Label → ℝ) (i : Vertex D) :=
  ∑ j ∈ vertexGroup D i, m j

def vertexState (D : Finset Label) (m : Label → ℝ) (z : Phase) (i : Vertex D) : Site :=
  (center m (vertexGroup D i) z.1, center m (vertexGroup D i) z.2)

theorem card_vertex {D : Finset Label} (hD : D.card = 3) :
    Fintype.card (Vertex D) = 4 := by
  simp [hD]

theorem vertexGroup_nonempty {D : Finset Label} (hD : D.Nonempty) (i : Vertex D) :
    (vertexGroup D i).Nonempty := by cases i <;> simp [vertexGroup, hD]

theorem vertexMass_pos {D : Finset Label} (hD : D.Nonempty) (m : Label → ℝ)
    (hm : ∀ i, 0 < m i) (i : Vertex D) : 0 < vertexMass D m i :=
  sum_pos (fun j _ ↦ hm j) (vertexGroup_nonempty hD i)

theorem vertexState_some {D : Finset Label} (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (z : Phase) (i : ↥(Dᶜ : Finset Label)) : vertexState D m z (some i) = (z.1 i, z.2 i) := by
  simp only [vertexState, vertexGroup, center_singleton m _ (hm i).ne']

theorem exists_vertex_of_center {F : Flight} {D E : Finset Label}
    (hB : F.binary ⊆ D) (hE : IsCenter F.binary E) :
    ∃ i : Vertex D, vertexGroup D i = collapsed D E := by
  by_cases he : E ⊆ D
  · exact ⟨none, (ite_eq_left he).symm⟩
  · rcases hE with rfl | ⟨i, _, rfl⟩
    · exact (he hB).elim
    · have hi : i ∈ Dᶜ := mem_compl.mpr (mt Finset.singleton_subset_iff.mpr he)
      exact ⟨some ⟨i, hi⟩, (ite_eq_right he).symm⟩

theorem collapsed_ne_of_exterior {D E G : Finset Label} (hEG : E ≠ G)
    (hExt : ∃ i ∈ E ∪ G, i ∉ D) : collapsed D E ≠ collapsed D G := by
  obtain ⟨i, hi, hi'⟩ := hExt
  unfold collapsed
  by_cases hE : E ⊆ D <;> by_cases hG : G ⊆ D
  · rcases Finset.mem_union.mp hi with hk | hk
    · exact (hi' (hE hk)).elim
    · exact (hi' (hG hk)).elim
  · simpa only [ite_eq_left hE, ite_eq_right hG] using (fun h : D = G ↦ hG (h ▸ subset_rfl))
  · simpa only [ite_eq_right hE, ite_eq_left hG] using (fun h : E = D ↦ hE (h ▸ subset_rfl))
  · simpa only [ite_eq_right hE, ite_eq_right hG] using hEG

theorem exists_contact_vertices (f : Flight) {D : Finset Label} (h : f.LabelsValid D) :
    ∃ i j : Vertex D, i ≠ j ∧ vertexGroup D i = collapsed D f.contact₁ ∧
      vertexGroup D j = collapsed D f.contact₂ := by
  obtain ⟨_, hB, hE, hG, hEG, hExt⟩ := h
  obtain ⟨i, hi⟩ := exists_vertex_of_center hB hE
  obtain ⟨j, hj⟩ := exists_vertex_of_center hB hG
  exact ⟨i, j, fun hij ↦ collapsed_ne_of_exterior hEG hExt
    (hi.symm.trans ((congrArg (vertexGroup D) hij).trans hj)), hi, hj⟩

theorem vertexState_position_gap {D : Finset Label} (hD : D.Nonempty)
    (m : Label → ℝ) (hm : ∀ i, 0 < m i) {q u : Config} {R : ℝ} (hR : 0 ≤ R)
    (he : ∀ i j : Label, i ≠ j → i ∉ D ∨ j ∉ D → ‖q i - q j‖ ≤ R) (e f : Vertex D) :
    ‖(vertexState D m (q, u) e).1 - (vertexState D m (q, u) f).1‖ ≤ R := by
  have hn (i : ↥(Dᶜ : Finset Label)) : i.val ∉ D := mem_compl.mp i.property
  have hM : 0 < ∑ i ∈ D, m i := sum_pos (fun i _ ↦ hm i) hD
  have hb (j : ↥(Dᶜ : Finset Label)) : ‖center m D q - q j‖ ≤ R := by
    rw [← center_const m D hM.ne' (q j), ← center_sub]
    exact center_norm_le m hm _ hD fun i hi ↦ he i j (fun h ↦ hn j (h ▸ hi)) (Or.inr (hn j))
  cases e with
  | none =>
    cases f with
    | none => simpa using hR
    | some j => rw [vertexState_some m hm]; exact hb j
  | some i =>
    rw [vertexState_some m hm]
    cases f with
    | none => rw [norm_sub_rev]; exact hb i
    | some j =>
      rw [vertexState_some m hm]
      by_cases hij : i.val = j.val
      · simpa [hij] using hR
      · exact he i j hij (Or.inl (hn i))

theorem vertexState_velocity_bound {D : Finset Label} (hD : D.Nonempty)
    (m : Label → ℝ) (hm : ∀ i, 0 < m i) {z : Phase} {B : ℝ}
    (h : ∀ i, ‖z.2 i‖ ≤ B) (e : Vertex D) :
    ‖(vertexState D m z e).2‖ ≤ B :=
  center_norm_le m hm _ (vertexGroup_nonempty hD e) (fun i _ ↦ h i)

end SixBody

