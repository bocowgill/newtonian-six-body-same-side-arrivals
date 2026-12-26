module

public import SixBody.SnapshotBounds

/-!
# Outer coordinate charts for repeated, adjacent and disjoint contact edges
-/

@[expose] public noncomputable section

namespace SixBody

open Finset Set
open FiveBodyGlobalMotion (Space PairMass)

abbrev FourSites := Site × Site × Site × Site

structure OuterMasses where
  m₀ : ℝ
  m₁ : ℝ
  m₂ : ℝ
  m₃ : ℝ
  h₀ : 0 < m₀
  h₁ : 0 < m₁
  h₂ : 0 < m₂
  h₃ : 0 < m₃

namespace OuterMasses

def a (M : OuterMasses) : PairMass := ⟨M.m₀, M.m₁, M.h₀, M.h₁⟩

def b (M : OuterMasses) (disjoint : Bool) : PairMass :=
  if disjoint then ⟨M.m₂, M.m₃, M.h₂, M.h₃⟩ else triplePair M.a M.h₂

def r (M : OuterMasses) (disjoint : Bool) : PairMass :=
  if disjoint then ⟨M.a.total, (M.b true).total, M.a.total_pos, (M.b true).total_pos⟩
    else triplePair (M.b false) M.h₃

def splitRaw (M : OuterMasses) (disjoint : Bool) : FourSites ≃ₗ[ℝ] FourSites :=
  if disjoint then disjointOuter M.a (M.b true) (M.r true)
    else adjacentOuter M.a (M.b false) (M.r false)

/-- Shear the second raw separation so that it measures the actual second edge. -/
def shearPair (k : ℝ) : (Site × Site) ≃ₗ[ℝ] (Site × Site) where
  toFun z := (z.1 + k • z.2, z.2)
  invFun z := (z.1 - k • z.2, z.2)
  left_inv z := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv z := Prod.ext (sub_add_cancel _ _) rfl
  map_add' x y := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, smul_add]; abel) rfl
  map_smul' c z := Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add]; module) rfl

def shearCoeff (M : OuterMasses) (disjoint : Bool) : ℝ :=
  if disjoint then 0 else M.a.l

def splitEdges (M : OuterMasses) (disjoint : Bool) : FourSites ≃ₗ[ℝ] FourSites :=
  (M.splitRaw disjoint).trans ((LinearEquiv.refl ℝ Site).prodCongr
    ((LinearEquiv.refl ℝ Site).prodCongr (shearPair (M.shearCoeff disjoint))))

theorem splitEdges_adjacent (M : OuterMasses) (a b c d : Site) :
    M.splitEdges false (a, b, c, d) =
      let f := PairMass.joinCenter M.a a b
      let g := PairMass.joinCenter (M.b false) f c
      (PairMass.joinCenter (M.r false) g d, d - g, c - a, b - a) := by
  have h : (c - PairMass.joinCenter M.a a b) + M.a.l • (b - a) = c - a := by
    apply Prod.ext
    · change c.1 - M.a.center a.1 b.1 + M.a.l • (b.1 - a.1) = c.1 - a.1
      rw [PairMass.center]
      abel
    · change c.2 - M.a.center a.2 b.2 + M.a.l • (b.2 - a.2) = c.2 - a.2
      rw [PairMass.center]
      abel
  let g := PairMass.joinCenter (M.b false) (PairMass.joinCenter M.a a b) c
  change (PairMass.joinCenter (M.r false) g d, d - g,
    (c - PairMass.joinCenter M.a a b) + M.a.l • (b - a), b - a) = _
  rw [h]

theorem splitEdges_disjoint (M : OuterMasses) (a b c d : Site) :
    M.splitEdges true (a, b, c, d) =
      let e := PairMass.joinCenter M.a a b
      let f := PairMass.joinCenter (M.b true) c d
      (PairMass.joinCenter (M.r true) e f, f - e, b - a, d - c) := by
  let e := PairMass.joinCenter M.a a b
  let f := PairMass.joinCenter (M.b true) c d
  change (PairMass.joinCenter (M.r true) e f, f - e, b - a + (0 : ℝ) • (d - c), d - c) = _
  rw [zero_smul, add_zero]

/-- For the disjoint chart the two edge coordinates are interchanged so that the
first relative output always corresponds to the first tested edge. -/
def firstEdge (disjoint : Bool) (z : FourSites) : Site :=
  if disjoint then z.2.2.1 else z.2.2.2

def secondEdge (disjoint : Bool) (z : FourSites) : Site :=
  if disjoint then z.2.2.2 else z.2.2.1

theorem firstEdge_splitEdges (M : OuterMasses) (disjoint : Bool) (a b c d : Site) :
    firstEdge disjoint (M.splitEdges disjoint (a, b, c, d)) = b - a := by
  cases disjoint
  · rw [splitEdges_adjacent]; rfl
  · rw [splitEdges_disjoint]; rfl

theorem secondEdge_splitEdges (M : OuterMasses) (disjoint : Bool) (a b c d : Site) :
    secondEdge disjoint (M.splitEdges disjoint (a, b, c, d)) = if disjoint then d - c else c - a := by
  cases disjoint
  · rw [splitEdges_adjacent]; rfl
  · rw [splitEdges_disjoint]; rfl

theorem joinCenter_mass (p : PairMass) (a b : Site) :
    p.total • PairMass.joinCenter p a b = p.a • a + p.b • b :=
  Prod.ext (p.momentum a.1 b.1) (p.momentum a.2 b.2)

theorem splitEdges_weight (M : OuterMasses) (disjoint : Bool) (a b c d : Site) :
    let z := M.splitEdges disjoint (a, b, c, d)
    let total := (M.r disjoint).total
    total • z.1 = M.m₀ • a + M.m₁ • b + M.m₂ • c + M.m₃ • d := by
  cases disjoint
  · rw [splitEdges_adjacent]
    dsimp only
    rw [joinCenter_mass]
    change (M.b false).total • PairMass.joinCenter (M.b false) (PairMass.joinCenter M.a a b) c +
      M.m₃ • d = _
    rw [joinCenter_mass]
    change M.a.total • PairMass.joinCenter M.a a b + M.m₂ • c + M.m₃ • d = _
    rw [joinCenter_mass]
    rfl
  · rw [splitEdges_disjoint]
    dsimp only
    rw [joinCenter_mass]
    change M.a.total • PairMass.joinCenter M.a a b +
      (M.b true).total • PairMass.joinCenter (M.b true) c d = _
    rw [joinCenter_mass, joinCenter_mass]
    change (M.m₀ • a + M.m₁ • b) + (M.m₂ • c + M.m₃ • d) = _
    abel

theorem splitEdges_total (M : OuterMasses) (disjoint : Bool) :
    (M.r disjoint).total = M.m₀ + M.m₁ + M.m₂ + M.m₃ := by
  cases disjoint <;> simp [OuterMasses.r, OuterMasses.b, OuterMasses.a, triplePair, PairMass.total]; ring

/-- Angular momentum of the last join is the only term involving its position
and velocity. The other terms depend on the total center and the tested edges. -/
def earlySpin (M : OuterMasses) (disjoint : Bool) (ctr e₁ e₂ : Site) : Space :=
  let r₁ := e₁
  let r₂ := if disjoint then e₂ else e₂ - M.a.l • e₁
  massSpin (M.r disjoint).total ctr + massSpin M.a.μ r₁ + massSpin (M.b disjoint).μ r₂

theorem splitEdges_spin (M : OuterMasses) (disjoint : Bool) (a b c d : Site) :
    let z := M.splitEdges disjoint (a, b, c, d)
    massSpin M.m₀ a + massSpin M.m₁ b + massSpin M.m₂ c + massSpin M.m₃ d =
      M.earlySpin disjoint z.1 (firstEdge disjoint z) (secondEdge disjoint z) +
        massSpin (M.r disjoint).μ z.2.1 := by
  cases disjoint
  · dsimp only
    have h := adjacentOuter_spin M.a M.h₂ M.h₃ a b c d
    simp only [adjacentOuter_apply] at h
    rw [firstEdge_splitEdges, secondEdge_splitEdges, splitEdges_adjacent]
    have hrel : (c - a) - M.a.l • (b - a) = c - PairMass.joinCenter M.a a b := by
      apply Prod.ext
      · change c.1 - a.1 - M.a.l • (b.1 - a.1) = c.1 - M.a.center a.1 b.1
        rw [PairMass.center]
        abel
      · change c.2 - a.2 - M.a.l • (b.2 - a.2) = c.2 - M.a.center a.2 b.2
        rw [PairMass.center]
        abel
    simp only [earlySpin, Bool.false_eq_true, ite_false, hrel]
    rw [add_right_comm (massSpin _ _) (massSpin M.a.μ _) (massSpin (M.b false).μ _)]
    exact h
  · dsimp only
    have h := disjointOuter_spin M.a (M.b true) a b c d
    simp only [disjointOuter_apply] at h
    rw [firstEdge_splitEdges, secondEdge_splitEdges, splitEdges_disjoint]
    simp only [earlySpin, ite_true]
    rw [add_assoc (massSpin M.m₀ a + massSpin M.m₁ b)]
    exact h

end OuterMasses

end SixBody

