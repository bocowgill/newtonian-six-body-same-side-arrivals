module

public import SixBody.CollapsedVertices

/-!
# Exact inner coordinates and their conserved quantities
-/

@[expose] public noncomputable section

namespace SixBody

open Finset Set
open FiveBodyGlobalMotion (Space PairMass totalSpin spin)

def TripleLabels.exteriorOrder (I : TripleLabels) : Fin 3 ≃ ↥(I.labelsᶜ : Finset Label) :=
  Fintype.equivOfCardEq (by
    have hD : I.labels.card = 3 := by
      simp [TripleLabels.labels, card_insert_of_notMem, I.first_ne_second, I.first_ne_third, I.second_ne_third]
    simp [hD])

def TripleLabels.labelOrder (I : TripleLabels) : Fin 6 ≃ Label := by
  let e := I.exteriorOrder
  let p : Fin 6 → Label := ![I.first, I.second, I.third, (e 0).val, (e 1).val, (e 2).val]
  have hext (i : Fin 3) : (e i).val ∉ I.labels := mem_compl.mp (e i).property
  have hne1 (i : Fin 3) : I.first ≠ (e i).val := fun he ↦ hext i (he ▸ (by simp [TripleLabels.labels]))
  have hne2 (i : Fin 3) : I.second ≠ (e i).val := fun he ↦ hext i (he ▸ (by simp [TripleLabels.labels]))
  have hne3 (i : Fin 3) : I.third ≠ (e i).val := fun he ↦ hext i (he ▸ (by simp [TripleLabels.labels]))
  have hne4 {i j : Fin 3} (hij : i ≠ j) : (e i).val ≠ (e j).val :=
    fun he ↦ hij (e.injective (Subtype.ext he))
  have he01 : (e 0).val ≠ (e 1).val := hne4 (by decide)
  have he02 : (e 0).val ≠ (e 2).val := hne4 (by decide)
  have he12 : (e 1).val ≠ (e 2).val := hne4 (by decide)
  have hi : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p] at hij
    all_goals first | rfl | exfalso; solve_by_elim [Eq.symm, I.first_ne_second,
      I.first_ne_third, I.second_ne_third, hne1, hne2, hne3, he01, he02, he12]
  exact Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hi, rfl⟩)

/-- Reindex the four collapsed vertices with the central triple first. -/
def TripleLabels.vertexOrder (I : TripleLabels) :
    (Site × Site × Site × Site) ≃ₗ[ℝ] (Vertex I.labels → Site) where
  toFun z
    | none => z.1
    | some i => ![z.2.1, z.2.2.1, z.2.2.2] (I.exteriorOrder.symm i)
  invFun z := (z none, z (some (I.exteriorOrder 0)), z (some (I.exteriorOrder 1)), z (some (I.exteriorOrder 2)))
  left_inv z := by simp
  right_inv z := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      obtain ⟨j, rfl⟩ := I.exteriorOrder.surjective i
      simp only [Equiv.symm_apply_apply]
      fin_cases j <;> rfl
  map_add' x y := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      simp only [Pi.add_apply]
      change ![(x + y).2.1, (x + y).2.2.1, (x + y).2.2.2] (I.exteriorOrder.symm i) =
        ![x.2.1, x.2.2.1, x.2.2.2] (I.exteriorOrder.symm i) +
        ![y.2.1, y.2.2.1, y.2.2.2] (I.exteriorOrder.symm i)
      generalize I.exteriorOrder.symm i = j
      fin_cases j <;> rfl
  map_smul' c x := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      change ![(c • x).2.1, (c • x).2.2.1, (c • x).2.2.2] (I.exteriorOrder.symm i) =
        c • ![x.2.1, x.2.2.1, x.2.2.2] (I.exteriorOrder.symm i)
      generalize I.exteriorOrder.symm i = j
      fin_cases j <;> rfl

def TripleLabels.innerCoordinates (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i) :
    Phase ≃ₗ[ℝ] ((Vertex I.labels → Site) × Site × Site) :=
  ((packSites I.labelOrder).trans tupleSites).trans
    ((splitTriple (I.pair m hm) (triplePair (I.pair m hm) (hm I.third))).trans
      (I.vertexOrder.prodCongr (LinearEquiv.refl ℝ (Site × Site))))

theorem TripleLabels.innerCoordinates_apply (I : TripleLabels) (m : Label → ℝ)
    (hm : ∀ i, 0 < m i) (z : Phase) :
    let p := I.pair m hm
    let a := (z.1 I.first, z.2 I.first)
    let b := (z.1 I.second, z.2 I.second)
    let c := (z.1 I.third, z.2 I.third)
    I.innerCoordinates m hm z = (vertexState I.labels m z, c - PairMass.joinCenter p a b, b - a) := by
  dsimp only
  refine Prod.ext ?_ ?_
  swap
  · rfl
  funext i
  cases i with
  | none =>
    change PairMass.joinCenter (triplePair (I.pair m hm) (hm I.third))
      (PairMass.joinCenter (I.pair m hm) (z.1 I.first, z.2 I.first) (z.1 I.second, z.2 I.second))
      (z.1 I.third, z.2 I.third) = _
    exact Prod.ext (I.center_triple m hm z.1).symm (I.center_triple m hm z.2).symm
  | some i =>
    obtain ⟨j, rfl⟩ := I.exteriorOrder.surjective i
    change _ = vertexState I.labels m z (some (I.exteriorOrder j))
    rw [vertexState_some m hm]
    change (![_, _, _] (I.exteriorOrder.symm (I.exteriorOrder j)) : Site) = _
    rw [Equiv.symm_apply_apply]
    fin_cases j <;> rfl

theorem TripleLabels.innerCoordinates_fiber (I : TripleLabels) (m : Label → ℝ)
    (hm : ∀ i, 0 < m i) {z w : Phase}
    (h : (I.innerCoordinates m hm z).2 = (I.innerCoordinates m hm w).2) :
    internalPhase I.labels I.first z = internalPhase I.labels I.first w := by
  simp only [I.innerCoordinates_apply m hm] at h
  let p := I.pair m hm
  have h₂q : z.1 I.second - z.1 I.first = w.1 I.second - w.1 I.first :=
    congrArg (fun x : Site × Site ↦ x.2.1) h
  have h₂u : z.2 I.second - z.2 I.first = w.2 I.second - w.2 I.first :=
    congrArg (fun x : Site × Site ↦ x.2.2) h
  have h₃q : z.1 I.third - p.center (z.1 I.first) (z.1 I.second) =
      w.1 I.third - p.center (w.1 I.first) (w.1 I.second) :=
    congrArg (fun x : Site × Site ↦ x.1.1) h
  have h₃u : z.2 I.third - p.center (z.2 I.first) (z.2 I.second) =
      w.2 I.third - p.center (w.2 I.first) (w.2 I.second) :=
    congrArg (fun x : Site × Site ↦ x.1.2) h
  have hcore {u v : Config}
      (h₂ : u I.second - u I.first = v I.second - v I.first)
      (h₃ : u I.third - p.center (u I.first) (u I.second) =
        v I.third - p.center (v I.first) (v I.second)) :
      internalConfig I.labels I.first u = internalConfig I.labels I.first v := by
    funext i
    obtain ⟨i, hi⟩ := i
    change u i - u I.first = v i - v I.first
    simp only [TripleLabels.labels, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · simp
    · exact h₂
    · simp only [PairMass.center, sub_add_eq_sub_sub, h₂] at h₃
      exact (sub_left_inj).mp h₃
  exact Prod.ext (hcore h₂q h₃q) (hcore h₂u h₃u)

theorem TripleLabels.vertexMass_none (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i) :
    vertexMass I.labels m none = (triplePair (I.pair m hm) (hm I.third)).total := by
  simp [vertexMass, vertexGroup, TripleLabels.labels, sum_insert, I.first_ne_second,
    I.first_ne_third, I.second_ne_third, triplePair, TripleLabels.pair, PairMass.total]
  ring

theorem vertexMass_some {D : Finset Label} (m : Label → ℝ) (i : ↥(Dᶜ : Finset Label)) :
    vertexMass D m (some i) = m i := by simp [vertexMass, vertexGroup]

theorem TripleLabels.innerSpin_split (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (z : Phase) :
    let p := I.pair m hm
    let q := triplePair p (hm I.third)
    let w := I.innerCoordinates m hm z
    totalSpin m z.1 z.2 = (∑ i, massSpin (vertexMass I.labels m i) (w.1 i)) +
      massSpin q.μ w.2.1 + massSpin p.μ w.2.2 := by
  simp only [innerCoordinates_apply]
  let p := I.pair m hm
  let q := triplePair p (hm I.third)
  let a : Site := (z.1 I.first, z.2 I.first)
  let b : Site := (z.1 I.second, z.2 I.second)
  let c : Site := (z.1 I.third, z.2 I.third)
  have h0 : vertexState I.labels m z none = PairMass.joinCenter q (PairMass.joinCenter p a b) c :=
    Prod.ext (I.center_triple m hm z.1) (I.center_triple m hm z.2)
  rw [Fintype.sum_option, I.vertexMass_none m hm, h0]
  have hExt : (∑ i : ↥(I.labelsᶜ : Finset Label),
      massSpin (vertexMass I.labels m (some i)) (vertexState I.labels m z (some i))) =
      ∑ i ∈ I.labelsᶜ, m i • spin (z.1 i) (z.2 i) := by
    simp only [vertexMass_some, vertexState_some m hm, massSpin]
    exact Finset.sum_coe_sort (I.labelsᶜ : Finset Label) (fun i ↦ m i • spin (z.1 i) (z.2 i))
  rw [hExt]
  unfold totalSpin
  rw [← I.labels.sum_add_sum_compl]
  have hsum : (∑ i ∈ I.labels, m i • spin (z.1 i) (z.2 i)) =
      massSpin p.a a + massSpin p.b b + massSpin (m I.third) c := by
    simp [TripleLabels.labels, sum_insert, I.first_ne_second, I.first_ne_third, I.second_ne_third,
      massSpin, a, b, c, p, TripleLabels.pair]
    abel
  rw [hsum, splitTriple_spin p (hm I.third)]
  change massSpin q.total (PairMass.joinCenter q (PairMass.joinCenter p a b) c) +
    massSpin q.μ (c - PairMass.joinCenter p a b) + massSpin p.μ (b - a) + _ = _
  abel

theorem vertexMass_sum (D : Finset Label) (m : Label → ℝ) :
    ∑ i : Vertex D, vertexMass D m i = ∑ i, m i := by
  rw [Fintype.sum_option, ← D.sum_add_sum_compl]
  have he : (∑ i : ↥(Dᶜ : Finset Label), vertexMass D m (some i)) = ∑ i ∈ Dᶜ, m i := by
    simp only [vertexMass_some]
    exact Finset.sum_coe_sort (Dᶜ : Finset Label) _
  rw [he]
  rfl

theorem vertexMoment (D : Finset Label) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (hD : D.Nonempty) (q : Config) :
    (∑ i : Vertex D, vertexMass D m i • center m (vertexGroup D i) q) = ∑ i, m i • q i := by
  rw [Fintype.sum_option, ← D.sum_add_sum_compl]
  have he : (∑ i : ↥(Dᶜ : Finset Label),
      vertexMass D m (some i) • center m (vertexGroup D (some i)) q) =
      ∑ i ∈ Dᶜ, m i • q i := by
    simp only [vertexMass_some, vertexGroup]
    simp only [center_singleton m _ (hm _).ne']
    exact Finset.sum_coe_sort (Dᶜ : Finset Label) (fun i ↦ m i • q i)
  rw [he]
  simp only [vertexMass, vertexGroup, center, smul_smul,
    mul_inv_cancel₀ (sum_pos (fun i _ ↦ hm i) hD).ne', one_smul]

end SixBody

