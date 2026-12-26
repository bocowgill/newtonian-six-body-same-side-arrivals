module

public import TwoArrivals.Coordinates
public import TwoArrivals.CompactGraph

/-! # Ordering the coordinates for both conditional changes of variables -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set MeasureTheory SixBody

abbrev Fixed := SixBody.Site × (Space × Space) × (Fin 4 → Space)

abbrev ReplayCoordinates := (Fixed × SixBody.Site) × Space × Space

def orderReplay : ((Space × FiveVectors) × (Space × FiveVectors)) ≃ₗ[ℝ] ReplayCoordinates where
  toFun x := ((((x.1.1, x.2.1), (x.1.2 0, x.1.2 1), fun i : Fin 4 ↦ x.2.2 i.castSucc),
      (x.2.2 4, x.1.2 4)), x.1.2 2, x.1.2 3)
  invFun x := ((x.1.1.1.1, ![x.1.1.2.1.1, x.1.1.2.1.2, x.2.1, x.2.2, x.1.2.2]),
    (x.1.1.1.2, ![x.1.1.2.2 0, x.1.1.2.2 1, x.1.1.2.2 2, x.1.1.2.2 3, x.1.2.1]))
  left_inv x := by
    apply Prod.ext <;> apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> rfl
    · rfl
    · funext i
      fin_cases i <;> rfl
  right_inv x := by
    refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl) ?_
    · funext i
      fin_cases i <;> rfl
    · rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def replayChart (m : Label → ℝ) (hm : ∀ i, 0 < m i) (I : Itinerary) :
    Phase ≃ₗ[ℝ] ReplayCoordinates :=
  ((positionCoordinates m hm I.order).prodCongr (velocityCoordinates m hm I.order)).trans orderReplay

def anchor (I : Itinerary) (q : Config) : Config := translate (-q I.first) q

theorem anchor_apply (I : Itinerary) (q : Config) (i : Label) : anchor I q i = q i - q I.first := by
  simp only [anchor, translate, Pi.add_apply, sub_eq_add_neg]

theorem replayChart_at_arrivals (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (I : Itinerary) (e : Phase) :
    (replayChart m hm I e).2.1 = anchor I e.1 I.target₁ ∧
    (replayChart m hm I e).2.2 = anchor I e.1 I.target₂ ∧
    (replayChart m hm I e).1.2.2 = anchor I e.1 I.last := by
  simp only [anchor_apply]
  exact ⟨rfl, rfl, rfl⟩

theorem velocity_eq_of_replayChart_fst {m : Label → ℝ} {hm : ∀ i, 0 < m i} {I : Itinerary}
    {z w : Phase} (h : (replayChart m hm I z).1 = (replayChart m hm I w).1) : z.2 = w.2 := by
  apply (velocityCoordinates m hm I.order).injective
  refine Prod.ext (congrArg (fun x : Fixed × Site ↦ x.1.1.2) h) ?_
  funext i
  fin_cases i
  · exact congrArg (fun x : Fixed × Site ↦ x.1.2.2 0) h
  · exact congrArg (fun x : Fixed × Site ↦ x.1.2.2 1) h
  · exact congrArg (fun x : Fixed × Site ↦ x.1.2.2 2) h
  · exact congrArg (fun x : Fixed × Site ↦ x.1.2.2 3) h
  · exact congrArg (fun x : Fixed × Site ↦ x.2.1) h

theorem anchor_eq_on_triple_of_replayChart_fixed
    {m : Label → ℝ} {hm : ∀ i, 0 < m i} {I : Itinerary} {z w : Phase}
    (h : (replayChart m hm I z).1.1 = (replayChart m hm I w).1.1) :
    ∀ i ∈ I.firstLeg.labels, anchor I z.1 i = anchor I w.1 i := by
  intro i hi
  rw [I.firstLeg_labels] at hi
  simp only [Itinerary.firstTriple, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · simp only [anchor_apply, sub_self]
  · have h' := congrArg (fun x : Fixed ↦ x.2.1.1) h
    rw [anchor_apply, anchor_apply]
    exact h'
  · have h' := congrArg (fun x : Fixed ↦ x.2.1.2) h
    rw [anchor_apply, anchor_apply]
    exact h'

theorem anchor_error_norm {m : Label → ℝ} {hm : ∀ i, 0 < m i} {I : Itinerary} {z w : Phase}
    (h : (replayChart m hm I z).1.1 = (replayChart m hm I w).1.1) :
    let s := replayChart m hm I z
    let t := replayChart m hm I w
    ‖anchor I z.1 - anchor I w.1‖ =
      max (dist s.1.2.2 t.1.2.2) (max (dist s.2.1 t.2.1) (dist s.2.2 t.2.2)) := by
  dsimp only
  let e := anchor I z.1 - anchor I w.1
  let x := dist (replayChart m hm I z).1.2.2 (replayChart m hm I w).1.2.2
  let y := dist (replayChart m hm I z).2.1 (replayChart m hm I w).2.1
  let t := dist (replayChart m hm I z).2.2 (replayChart m hm I w).2.2
  have hx : x = ‖e I.last‖ := by simp only [x, dist_eq_norm, e, Pi.sub_apply, (replayChart_at_arrivals m hm I _).2.2]
  have hy : y = ‖e I.target₁‖ := by simp only [y, dist_eq_norm, e, Pi.sub_apply, (replayChart_at_arrivals m hm I _).1]
  have ht : t = ‖e I.target₂‖ := by simp only [t, dist_eq_norm, e, Pi.sub_apply, (replayChart_at_arrivals m hm I _).2.1]
  change ‖e‖ = max x (max y t)
  rw [hx, hy, ht]
  apply le_antisymm _ (max_le (norm_le_pi_norm e I.last)
    (max_le (norm_le_pi_norm e I.target₁) (norm_le_pi_norm e I.target₂)))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  obtain ⟨j, rfl⟩ := I.order.surjective i
  have he₀ (k : Label) (hk : k ∈ I.firstLeg.labels) : e k = 0 := by
    simp only [e, Pi.sub_apply, anchor_eq_on_triple_of_replayChart_fixed h k hk, sub_self]
  have h₀ : e (I.order 0) = 0 := he₀ I.first (by simp [Itinerary.firstLeg, TripleLabels.labels])
  have h₁ : e (I.order 1) = 0 := he₀ I.second (by simp [Itinerary.firstLeg, TripleLabels.labels])
  have h₂ : e (I.order 2) = 0 := he₀ I.departure (by simp [Itinerary.firstLeg, TripleLabels.labels])
  fin_cases j <;> dsimp only
  · change ‖e (I.order 0)‖ ≤ _
    rw [h₀, norm_zero]
    positivity
  · change ‖e (I.order 1)‖ ≤ _
    rw [h₁, norm_zero]
    positivity
  · change ‖e (I.order 2)‖ ≤ _
    rw [h₂, norm_zero]
    positivity
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact le_max_left _ _

end TwoArrivals
