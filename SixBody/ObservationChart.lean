module

public import SixBody.OuterCoordinates

/-!
# The observation chart on the full six-body phase space
-/

@[expose] public noncomputable section

namespace SixBody

open Set Finset
open FiveBodyGlobalMotion (Space PairMass totalSpin)

abbrev Prefix := Site × Site × Site
abbrev Tail := (RayPair × RayPair) × Site

def orderOuter {D : Finset Label} (p : Fin 4 ≃ Vertex D) :
    (Vertex D → Site) ≃ₗ[ℝ] FourSites where
  toFun z := (z (p 0), z (p 1), z (p 2), z (p 3))
  invFun z i := ![z.1, z.2.1, z.2.2.1, z.2.2.2] (p.symm i)
  left_inv z := by
    funext i
    obtain ⟨j, rfl⟩ := p.surjective i
    simp only [Equiv.symm_apply_apply]
    fin_cases j <;> rfl
  right_inv z := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def orderedMass {D : Finset Label} (p : Fin 4 ≃ Vertex D)
    (hD : D.Nonempty) (m : Label → ℝ) (hm : ∀ i, 0 < m i) : OuterMasses :=
  ⟨vertexMass D m (p 0), vertexMass D m (p 1), vertexMass D m (p 2), vertexMass D m (p 3),
    vertexMass_pos hD m hm _, vertexMass_pos hD m hm _, vertexMass_pos hD m hm _, vertexMass_pos hD m hm _⟩

def chartOrderAdj : (FourSites × Site × Site) ≃ₗ[ℝ] (Prefix × Tail) where
  toFun z := ((z.1.1, z.2.1, z.2.2),
    (((z.1.2.2.2.2, z.1.2.2.2.1), (-z.1.2.2.1.2, z.1.2.2.1.1)), z.1.2.1))
  invFun z := ((z.1.1, z.2.2, (z.2.1.2.2, -z.2.1.2.1), (z.2.1.1.2, z.2.1.1.1)),
    z.1.2.1, z.1.2.2)
  left_inv z := by simp
  right_inv z := by simp
  map_add' x y := by simp [Prod.add_def, add_comm]
  map_smul' c x := by
    simp [Prod.smul_fst, Prod.smul_snd, smul_neg]
    rfl

def chartOrderDisj : (FourSites × Site × Site) ≃ₗ[ℝ] (Prefix × Tail) where
  toFun z := ((z.1.1, z.2.1, z.2.2),
    (((z.1.2.2.1.2, z.1.2.2.1.1), (-z.1.2.2.2.2, z.1.2.2.2.1)), z.1.2.1))
  invFun z := ((z.1.1, z.2.2, (z.2.1.1.2, z.2.1.1.1), (z.2.1.2.2, -z.2.1.2.1)),
    z.1.2.1, z.1.2.2)
  left_inv z := by simp
  right_inv z := by simp
  map_add' x y := by simp [Prod.add_def, add_comm]
  map_smul' c x := by
    simp [Prod.smul_fst, Prod.smul_snd, smul_neg]
    rfl

def observationChart (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (p : Fin 4 ≃ Vertex I.labels) (disjoint : Bool) : Phase ≃ₗ[ℝ] (Prefix × Tail) :=
  let M := orderedMass p ⟨I.first, by simp [TripleLabels.labels]⟩ m hm
  (I.innerCoordinates m hm).trans
    ((((orderOuter p).trans (M.splitEdges disjoint)).prodCongr (LinearEquiv.refl ℝ (Site × Site))).trans
      (if disjoint then chartOrderDisj else chartOrderAdj))

theorem observationChart_apply (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (p : Fin 4 ≃ Vertex I.labels) (disjoint : Bool) (z : Phase) :
    let M := orderedMass p ⟨I.first, by simp [TripleLabels.labels]⟩ m hm
    let u := I.innerCoordinates m hm z
    let z' := M.splitEdges disjoint (orderOuter p u.1)
    let a := OuterMasses.firstEdge disjoint z'
    let b := OuterMasses.secondEdge disjoint z'
    observationChart I m hm p disjoint z =
      ((z'.1, u.2), ((a.2, a.1), (-b.2, b.1)), z'.2.1) := by cases disjoint <;> rfl

theorem observationChart_fiber {I : TripleLabels} {m : Label → ℝ} {hm : ∀ i, 0 < m i}
    {p : Fin 4 ≃ Vertex I.labels} {disjoint : Bool} {z w : Phase}
    (h : (observationChart I m hm p disjoint z).1 = (observationChart I m hm p disjoint w).1) :
    internalPhase I.labels I.first z = internalPhase I.labels I.first w := by
  apply I.innerCoordinates_fiber m hm
  rw [observationChart_apply, observationChart_apply] at h
  have hh := congrArg Prod.snd h
  exact hh

theorem orderedMass_total {D : Finset Label} (p : Fin 4 ≃ Vertex D)
    (hD : D.Nonempty) (m : Label → ℝ) (hm : ∀ i, 0 < m i) (disjoint : Bool) :
    ((orderedMass p hD m hm).r disjoint).total = ∑ i, m i := by
  rw [OuterMasses.splitEdges_total, ← vertexMass_sum D m, ← Equiv.sum_comp p]
  simp only [orderedMass, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change _ = vertexMass D m (p 0) + (vertexMass D m (p 1) + (vertexMass D m (p 2) + vertexMass D m (p 3)))
  abel

theorem orderedState_center {D : Finset Label} (p : Fin 4 ≃ Vertex D)
    (hD : D.Nonempty) (m : Label → ℝ) (hm : ∀ i, 0 < m i) (disjoint : Bool) (z : Phase) :
    let w := (orderedMass p hD m hm).splitEdges disjoint
      (orderOuter p (vertexState D m z))
    w.1 = (center m Finset.univ z.1, center m Finset.univ z.2) := by
  dsimp only
  let M := orderedMass p hD m hm
  let e := vertexState D m z
  have h := M.splitEdges_weight disjoint (e (p 0)) (e (p 1)) (e (p 2)) (e (p 3))
  have hq :
      ∑ i, vertexMass D m i • (e i).1 = ∑ i, m i • z.1 i :=
    vertexMoment D m hm hD z.1
  have hu :
      ∑ i, vertexMass D m i • (e i).2 = ∑ i, m i • z.2 i :=
    vertexMoment D m hm hD z.2
  have hT : 0 < ∑ i, m i := sum_pos (fun i _ ↦ hm i) univ_nonempty
  apply smul_right_injective Site hT.ne'
  have hT' := orderedMass_total p hD m hm disjoint
  change (∑ i, m i) • (M.splitEdges disjoint (e (p 0), e (p 1), e (p 2), e (p 3))).1 = _
  rw [← hT', h]
  apply Prod.ext
  · change vertexMass D m (p 0) • (e (p 0)).1 + vertexMass D m (p 1) • (e (p 1)).1 +
      vertexMass D m (p 2) • (e (p 2)).1 + vertexMass D m (p 3) • (e (p 3)).1 =
      (M.r disjoint).total • center m Finset.univ z.1
    rw [hT', center, smul_smul, mul_inv_cancel₀ hT.ne', one_smul, ← hq, ← Equiv.sum_comp p]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    abel
  · change vertexMass D m (p 0) • (e (p 0)).2 + vertexMass D m (p 1) • (e (p 1)).2 +
      vertexMass D m (p 2) • (e (p 2)).2 + vertexMass D m (p 3) • (e (p 3)).2 =
      (M.r disjoint).total • center m Finset.univ z.2
    rw [hT', center, smul_smul, mul_inv_cancel₀ hT.ne', one_smul, ← hu, ← Equiv.sum_comp p]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    abel

/-- The angular shift after fixing the center, the internal variables and the two tested
edge coordinates. The second tested velocity is stored with the outward sign. -/
def chartSpinShift (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (p : Fin 4 ≃ Vertex I.labels) (disjoint : Bool) (a : Prefix) (b : RayPair × RayPair) : Space :=
  let M := orderedMass p ⟨I.first, by simp [TripleLabels.labels]⟩ m hm
  let i := I.pair m hm
  let j := triplePair i (hm I.third)
  M.earlySpin disjoint a.1 (b.1.2, b.1.1) (b.2.2, -b.2.1) +
    massSpin j.μ a.2.1 + massSpin i.μ a.2.2

theorem observationChart_spin (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (p : Fin 4 ≃ Vertex I.labels) (disjoint : Bool) (z : Phase) :
    let M := orderedMass p ⟨I.first, by simp [TripleLabels.labels]⟩ m hm
    let r := observationChart I m hm p disjoint z
    totalSpin m z.1 z.2 = chartSpinShift I m hm p disjoint r.1 r.2.1 +
      massSpin (M.r disjoint).μ r.2.2 := by
  dsimp only
  let M := orderedMass p ⟨I.first, by simp [TripleLabels.labels]⟩ m hm
  let e := (I.innerCoordinates m hm z).1
  have hh := M.splitEdges_spin disjoint (e (p 0)) (e (p 1)) (e (p 2)) (e (p 3))
  dsimp only at hh
  rw [I.innerSpin_split m hm z, ← Equiv.sum_comp p]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  let z' := M.splitEdges disjoint (e (p 0), e (p 1), e (p 2), e (p 3))
  let a := OuterMasses.firstEdge disjoint z'
  let b := OuterMasses.secondEdge disjoint z'
  have hh' : massSpin M.m₀ (e (p 0)) + (massSpin M.m₁ (e (p 1)) +
      (massSpin M.m₂ (e (p 2)) + massSpin M.m₃ (e (p 3)))) =
      M.earlySpin disjoint z'.1 a b + massSpin (M.r disjoint).μ z'.2.1 := by
    rw [← add_assoc, ← add_assoc]
    exact hh
  change (massSpin M.m₀ (e (p 0)) + (massSpin M.m₁ (e (p 1)) +
      (massSpin M.m₂ (e (p 2)) + massSpin M.m₃ (e (p 3))))) + _ + _ = _
  rw [hh', observationChart_apply]
  change _ = M.earlySpin disjoint z'.1 (a.1, a.2) (b.1, -(-b.2)) + _ + _ + _
  simp only [Prod.eta, neg_neg]
  have he : ((orderedMass p ⟨I.first, by simp [TripleLabels.labels]⟩ m hm).splitEdges disjoint
      (orderOuter p (I.innerCoordinates m hm z).1)).2.1 = z'.2.1 := rfl
  rw [he]
  abel

private theorem join_pos_distance (p : PairMass) (a b c : Site) {R : ℝ}
    (ha : ‖a.1 - c.1‖ ≤ R) (hb : ‖b.1 - c.1‖ ≤ R) :
    ‖(PairMass.joinCenter p a b).1 - c.1‖ ≤ R := by
  change ‖p.center a.1 b.1 - c.1‖ ≤ R
  have hself : p.center c.1 c.1 = c.1 := by simp [PairMass.center]
  rw [← hself, p.center_sub]
  exact p.center_norm ha hb

private theorem join_velocity_bound (p : PairMass) (a b : Site) {B : ℝ}
    (ha : ‖a.2‖ ≤ B) (hb : ‖b.2‖ ≤ B) :
    ‖(PairMass.joinCenter p a b).2‖ ≤ B := p.center_norm ha hb

theorem OuterMasses.last_box (M : OuterMasses) (disjoint : Bool) (a b c d : Site)
    {R B : ℝ} (ha : ‖a.2‖ ≤ B) (hb : ‖b.2‖ ≤ B) (hc : ‖c.2‖ ≤ B) (hd : ‖d.2‖ ≤ B)
    (hac : ‖a.1 - c.1‖ ≤ R) (hbc : ‖b.1 - c.1‖ ≤ R)
    (had : ‖a.1 - d.1‖ ≤ R) (hbd : ‖b.1 - d.1‖ ≤ R) (hcd : ‖c.1 - d.1‖ ≤ R) :
    ((M.splitEdges disjoint) (a, b, c, d)).2.1 ∈ siteBox R (2 * B) := by
  cases disjoint
  · rw [M.splitEdges_adjacent]
    dsimp only
    let f := PairMass.joinCenter M.a a b
    let g := PairMass.joinCenter (M.b false) f c
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      change ‖d.1 - g.1‖ ≤ R
      rw [norm_sub_rev]
      exact join_pos_distance (M.b false) f c d (join_pos_distance M.a a b d had hbd) hcd
    · rw [Metric.mem_closedBall, dist_zero_right]
      change ‖d.2 - g.2‖ ≤ 2 * B
      exact (norm_sub_le _ _).trans
        ((add_le_add hd (join_velocity_bound (M.b false) f c (join_velocity_bound M.a a b ha hb) hc))
          |>.trans_eq (by ring))
  · rw [M.splitEdges_disjoint]
    dsimp only
    let f := PairMass.joinCenter M.a a b
    let g := PairMass.joinCenter (M.b true) c d
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      change ‖g.1 - f.1‖ ≤ R
      exact join_pos_distance (M.b true) c d f
        (by rw [norm_sub_rev]; exact join_pos_distance M.a a b c hac hbc)
        (by rw [norm_sub_rev]; exact join_pos_distance M.a a b d had hbd)
    · rw [Metric.mem_closedBall, dist_zero_right]
      change ‖g.2 - f.2‖ ≤ 2 * B
      exact (norm_sub_le _ _).trans
        ((add_le_add (join_velocity_bound (M.b true) c d hc hd)
          (join_velocity_bound M.a a b ha hb)).trans_eq (by ring))

theorem observationChart_last_box (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (p : Fin 4 ≃ Vertex I.labels) (disjoint : Bool) {z : Phase} {C L : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hz : SnapshotGeometry I.labels C L z) :
    (observationChart I m hm p disjoint z).2.2 ∈ siteBox (C * L) (2 * C) := by
  let hD : I.labels.Nonempty := ⟨I.first, by simp [TripleLabels.labels]⟩
  let M := orderedMass p hD m hm
  let e := vertexState I.labels m z
  have hv (i : Fin 4) := vertexState_velocity_bound hD m hm hz.speed (p i)
  have hq (i j : Fin 4) := vertexState_position_gap hD m hm (u := z.2) (mul_nonneg hC hL) hz.outside (p i) (p j)
  rw [observationChart_apply, I.innerCoordinates_apply m hm]
  exact M.last_box disjoint (e (p 0)) (e (p 1)) (e (p 2)) (e (p 3))
    (hv 0) (hv 1) (hv 2) (hv 3) (hq 0 2) (hq 1 2) (hq 0 3) (hq 1 3) (hq 2 3)

theorem observationChart_prefix_box (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (p : Fin 4 ≃ Vertex I.labels) (disjoint : Bool) {z : Phase} {C L W A : ℝ}
    (hW : 0 < W) (hz : SnapshotGeometry I.labels C L (normalizePhase W z)) (hcons : z ∈ conservedRegion m A) :
    (observationChart I m hm p disjoint (normalizePhase W z)).1 ∈
      siteBox (A * W ^ 2) (A / W) ×ˢ (siteBox C (2 * C) ×ˢ siteBox C (2 * C)) := by
  have h := normalizePhase_conserved_bounds hW hcons
  have hp := I.innerCoordinates_box m hm hz
  rw [observationChart_apply]
  refine ⟨?_, hp⟩
  have he := orderedState_center p ⟨I.first, by simp [TripleLabels.labels]⟩ m hm disjoint
    (normalizePhase W z)
  simp only [I.innerCoordinates_apply m hm, he, siteBox, mem_prod, Metric.mem_closedBall, dist_zero_right]
  exact ⟨h.1, h.2.1⟩

theorem observationChart_spin_window (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (p : Fin 4 ≃ Vertex I.labels) (disjoint : Bool) {z : Phase} {W A : ℝ}
    (hW : 0 < W) (hcons : z ∈ conservedRegion m A) :
    let M := orderedMass p ⟨I.first, by simp [TripleLabels.labels]⟩ m hm
    let μ := (M.r disjoint).μ
    let x := observationChart I m hm p disjoint (normalizePhase W z)
    ‖FiveBodyGlobalMotion.spin x.2.2.1 x.2.2.2 -
      (-μ⁻¹) • chartSpinShift I m hm p disjoint x.1 x.2.1‖ ≤ (A / μ) * W := by
  dsimp only
  let M := orderedMass p ⟨I.first, by simp [TripleLabels.labels]⟩ m hm
  let μ := (M.r disjoint).μ
  let x := observationChart I m hm p disjoint (normalizePhase W z)
  let s := chartSpinShift I m hm p disjoint x.1 x.2.1
  let a := FiveBodyGlobalMotion.spin x.2.2.1 x.2.2.2
  have hμ : 0 < μ := (M.r disjoint).μ_pos
  have hspin := observationChart_spin I m hm p disjoint (normalizePhase W z)
  change totalSpin m (normalizePhase W z).1 (normalizePhase W z).2 = s + μ • a at hspin
  have h := (normalizePhase_conserved_bounds hW hcons).2.2
  rw [hspin] at h
  change ‖a - (-μ⁻¹) • s‖ ≤ (A / μ) * W
  rw [show a - (-μ⁻¹) • s = μ⁻¹ • (s + μ • a) by
    rw [smul_add, inv_smul_smul₀ hμ.ne', neg_smul, sub_neg_eq_add, add_comm]]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hμ.le)).trans_eq (by ring)

theorem observationChart_center (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (p : Fin 4 ≃ Vertex I.labels) (disjoint : Bool) (z : Phase) :
    (observationChart I m hm p disjoint z).1.1 =
      (center m Finset.univ z.1, center m Finset.univ z.2) := by
  rw [observationChart_apply, I.innerCoordinates_apply m hm]
  exact orderedState_center p ⟨I.first, by simp [TripleLabels.labels]⟩ m hm disjoint z

theorem observationChart_inner (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (p : Fin 4 ≃ Vertex I.labels) (disjoint : Bool) (z : Phase) :
    (observationChart I m hm p disjoint z).1.2 = (I.innerCoordinates m hm z).2 := by
  rw [observationChart_apply]

theorem observationChart_edges (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (p : Fin 4 ≃ Vertex I.labels) (disjoint : Bool) (z : Phase) :
    let e := vertexState I.labels m z
    let a := e (p 1) - e (p 0)
    let b := if disjoint then e (p 3) - e (p 2) else e (p 2) - e (p 0)
    (observationChart I m hm p disjoint z).2.1 = ((a.2, a.1), (-b.2, b.1)) := by
  rw [observationChart_apply, I.innerCoordinates_apply m hm]
  change ((_, _), (_, _)) = _
  rw [show orderOuter p (vertexState I.labels m z) =
    (vertexState I.labels m z (p 0), vertexState I.labels m z (p 1),
      vertexState I.labels m z (p 2), vertexState I.labels m z (p 3)) from rfl,
    OuterMasses.firstEdge_splitEdges, OuterMasses.secondEdge_splitEdges]

theorem observationChart_edges_speed (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (p : Fin 4 ≃ Vertex I.labels) (disjoint : Bool) {z : Phase} {C L : ℝ}
    (hz : SnapshotGeometry I.labels C L z) :
    let y := (observationChart I m hm p disjoint z).2.1
    ‖y.1.1‖ ≤ 2 * C ∧ ‖y.2.1‖ ≤ 2 * C := by
  dsimp only
  rw [observationChart_edges]
  let hD : I.labels.Nonempty := ⟨I.first, by simp [TripleLabels.labels]⟩
  let e := vertexState I.labels m z
  have hh (i j : Fin 4) : ‖(e (p i) - e (p j)).2‖ ≤ 2 * C :=
    (norm_sub_le _ _).trans ((add_le_add (vertexState_velocity_bound hD m hm hz.speed _)
      (vertexState_velocity_bound hD m hm hz.speed _)).trans_eq (by ring))
  cases disjoint <;> simp only [Bool.false_eq_true, ite_false, ite_true, norm_neg] <;>
    exact ⟨hh 1 0, by first | exact hh 2 0 | exact hh 3 2⟩

end SixBody

