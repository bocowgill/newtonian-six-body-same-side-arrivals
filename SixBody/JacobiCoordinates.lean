module

public import SixBody.ContactCenters
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-!
# Linear coordinates for the phase-volume calculation

Each join records the barycenter and a raw relative position and velocity.
The angular momentum uses the reduced mass on the raw relative pair.
-/

@[expose] public noncomputable section

namespace SixBody

open Set MeasureTheory Finset
open FiveBodyGlobalMotion (Space PairMass spin)
open scoped ENNReal

abbrev Site := Space × Space

def PairMass.joinCenter (p : PairMass) (a b : Site) : Site :=
  (p.center a.1 b.1, p.center a.2 b.2)

def PairMass.rawSplit (p : PairMass) : (Site × Site) ≃ₗ[ℝ] (Site × Site) where
  toFun z := (PairMass.joinCenter p z.1 z.2, z.2 - z.1)
  invFun z := (z.1 - p.l • z.2, z.1 - p.r • z.2)
  left_inv z := by
    rcases z with ⟨⟨q, u⟩, ⟨r, v⟩⟩
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · change p.center q r - p.l • (r - q) = q
      rw [PairMass.center, add_sub_cancel_right]
    · change p.center u v - p.l • (v - u) = u
      rw [PairMass.center, add_sub_cancel_right]
    · change p.center q r - p.r • (r - q) = r
      rw [p.right_center, add_sub_cancel_right]
    · change p.center u v - p.r • (v - u) = v
      rw [p.right_center, add_sub_cancel_right]
  right_inv z := by
    have hDiff {E : Type} [AddCommGroup E] [Module ℝ E] (c x : E) :
       c - p.r • x - (c - p.l • x) = x := by
      rw [show c - p.r • x - (c - p.l • x) = (p.l - p.r) • x by module, p.diff, one_smul]
    refine Prod.ext (Prod.ext ?_ ?_) (hDiff z.1 z.2)
    · change p.center (z.1.1 - p.l • z.2.1) (z.1.1 - p.r • z.2.1) = z.1.1
      rw [PairMass.center, hDiff, sub_add_cancel]
    · change p.center (z.1.2 - p.l • z.2.2) (z.1.2 - p.r • z.2.2) = z.1.2
      rw [PairMass.center, hDiff, sub_add_cancel]
  map_add' a b := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
      simp only [PairMass.joinCenter, PairMass.center, Prod.fst_add, Prod.snd_add] <;> module
  map_smul' c a := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
      simp only [PairMass.joinCenter, PairMass.center, Prod.smul_fst, Prod.smul_snd,
       RingHom.id_apply] <;> module

def massSpin (mass : ℝ) (a : Site) : Space := mass • spin a.1 a.2

theorem PairMass.split_spin (p : PairMass) (a b : Site) :
    massSpin p.a a + massSpin p.b b =
      massSpin p.total ((PairMass.rawSplit p) (a, b)).1 +
      massSpin p.μ ((PairMass.rawSplit p) (a, b)).2 := by
  simpa only [massSpin, PairMass.rawSplit, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, PairMass.joinCenter, Prod.fst_sub, Prod.snd_sub, ← FiveBodyGlobalMotion.spin_smul_right]
    using p.jacobi_spin a.1 b.1 a.2 b.2

/-- Pack one position-velocity pair per particle, in a specified labeling. -/
def packSites (p : Fin 6 ≃ Label) : Phase ≃ₗ[ℝ] (Fin 6 → Site) where
  toFun z i := (z.1 (p i), z.2 (p i))
  invFun a := (fun i ↦ (a (p.symm i)).1, fun i ↦ (a (p.symm i)).2)
  left_inv z := by simp
  right_inv z := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev SixSites := Site × Site × Site × Site × Site × Site

def tupleSites : (Fin 6 → Site) ≃ₗ[ℝ] SixSites where
  toFun z := (z 0, z 1, z 2, z 3, z 4, z 5)
  invFun z := ![z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2]
  left_inv z := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Adjoin the second output of a two-site split at the end of a triple. -/
def splitFirstTwo (p : PairMass) (E : Type*) [AddCommGroup E] [Module ℝ E] :
    (Site × Site × E) ≃ₗ[ℝ] ((Site × E) × Site) :=
  ((LinearEquiv.prodAssoc ℝ Site Site E).symm.trans ((PairMass.rawSplit p).prodCongr
    (LinearEquiv.refl ℝ E))).trans
    (((LinearEquiv.prodAssoc ℝ Site Site E).trans
      ((LinearEquiv.refl ℝ Site).prodCongr (LinearEquiv.prodComm ℝ Site E))).trans
       (LinearEquiv.prodAssoc ℝ Site E Site).symm)

theorem splitFirstTwo_apply (p : PairMass) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : Site) (e : E) : splitFirstTwo p E (a, b, e) = ((PairMass.joinCenter p a b, e), b - a) := rfl

def gatherLast (E : Type*) [AddCommGroup E] [Module ℝ E] :
    ((Site × E) × Site) ≃ₗ[ℝ] (Site × E × Site) := LinearEquiv.prodAssoc ℝ _ _ _

/-- The two inner Jacobi variables and the four collapsed centers. -/
def splitTriple (p q : PairMass) : SixSites ≃ₗ[ℝ] ((Site × Site × Site × Site) × Site × Site) :=
  (splitFirstTwo p (Site × Site × Site × Site)).trans
    (((splitFirstTwo q (Site × Site × Site)).prodCongr (LinearEquiv.refl ℝ Site)).trans
      (LinearEquiv.prodAssoc ℝ _ _ _))

theorem splitTriple_apply (p q : PairMass) (a b c d e f : Site) :
    splitTriple p q (a, b, c, d, e, f) =
      ((PairMass.joinCenter q (PairMass.joinCenter p a b) c, d, e, f),
       c - PairMass.joinCenter p a b, b - a) := rfl

/-- The first two raw outer differences test edges meeting at the first center.
The last join is from the first three centers to the fourth. -/
def adjacentOuter (p q r : PairMass) : (Site × Site × Site × Site) ≃ₗ[ℝ] (Site × Site × Site × Site) :=
  (splitFirstTwo p (Site × Site)).trans
    (((splitFirstTwo q Site).prodCongr (LinearEquiv.refl ℝ Site)).trans
      ((((PairMass.rawSplit r).prodCongr (LinearEquiv.refl ℝ Site)).prodCongr
       (LinearEquiv.refl ℝ Site)).trans
         ((LinearEquiv.prodAssoc ℝ _ _ _).trans (LinearEquiv.prodAssoc ℝ _ _ _))))

theorem adjacentOuter_apply (p q r : PairMass) (a b c d : Site) :
    adjacentOuter p q r (a, b, c, d) =
      let f := PairMass.joinCenter p a b
      let g := PairMass.joinCenter q f c
      (PairMass.joinCenter r g d, d - g, c - f, b - a) := rfl

/-- The first two raw outer differences test disjoint edges. The last join is
between the barycenters of the two tested pairs. -/
def disjointOuter (p q r : PairMass) :
    (Site × Site × Site × Site) ≃ₗ[ℝ] (Site × Site × Site × Site) :=
  let swap : ((Site × Site) × (Site × Site)) ≃ₗ[ℝ] ((Site × Site) × Site × Site) :=
    { toFun := fun z ↦ ((z.1.1, z.2.1), z.1.2, z.2.2)
      invFun := fun z ↦ ((z.1.1, z.2.1), z.1.2, z.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  ((LinearEquiv.prodAssoc ℝ Site Site (Site × Site)).symm.trans
    ((PairMass.rawSplit p).prodCongr (PairMass.rawSplit q))).trans
    (swap.trans (((PairMass.rawSplit r).prodCongr (LinearEquiv.refl ℝ (Site × Site))).trans
      (LinearEquiv.prodAssoc ℝ Site Site (Site × Site))))

theorem disjointOuter_apply (p q r : PairMass) (a b c d : Site) :
    disjointOuter p q r (a, b, c, d) =
      let e := PairMass.joinCenter p a b
      let f := PairMass.joinCenter q c d
      (PairMass.joinCenter r e f, f - e, b - a, d - c) := rfl

theorem packedSpin (m : Label → ℝ) (p : Fin 6 ≃ Label) (z : Phase) :
    FiveBodyGlobalMotion.totalSpin m z.1 z.2 =
      ∑ i, massSpin (m (p i)) (packSites p z i) :=
  (Equiv.sum_comp p _).symm

/-- Three positive masses grouped in order. -/
def triplePair (p : PairMass) {c : ℝ} (hc : 0 < c) : PairMass :=
  ⟨p.total, c, p.total_pos, hc⟩

theorem splitTriple_spin (p : PairMass) {c : ℝ} (hc : 0 < c) (a b d : Site) :
    let q := triplePair p hc
    let e := PairMass.joinCenter p a b
    massSpin p.a a + massSpin p.b b + massSpin c d =
      massSpin q.total (PairMass.joinCenter q e d) +
      massSpin q.μ (d - e) + massSpin p.μ (b - a) := by
  dsimp only
  rw [PairMass.split_spin p]
  have h := PairMass.split_spin (triplePair p hc) (PairMass.joinCenter p a b) d
  change massSpin p.total (PairMass.joinCenter p a b) + massSpin c d =
    massSpin (triplePair p hc).total (PairMass.joinCenter (triplePair p hc) (PairMass.joinCenter p a b) d) +
    massSpin (triplePair p hc).μ (d - PairMass.joinCenter p a b) at h
  change (massSpin p.total (PairMass.joinCenter p a b) + massSpin p.μ (b - a)) + _ = _
  rw [add_right_comm, h]

theorem adjacentOuter_spin (p : PairMass) {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (a b x y : Site) :
    let q := triplePair p hc
    let r := triplePair q hd
    let j := adjacentOuter p q r (a, b, x, y)
    massSpin p.a a + massSpin p.b b + massSpin c x + massSpin d y =
      (massSpin r.total j.1 + massSpin q.μ j.2.2.1 + massSpin p.μ j.2.2.2) +
      massSpin r.μ j.2.1 := by
  dsimp only
  rw [splitTriple_spin p hc]
  let q := triplePair p hc
  let r := triplePair q hd
  let z := PairMass.joinCenter q (PairMass.joinCenter p a b) x
  have h := PairMass.split_spin r z y
  change massSpin q.total z + massSpin d y =
    massSpin r.total (PairMass.joinCenter r z y) + massSpin r.μ (y - z) at h
  rw [show massSpin q.total z + massSpin q.μ (x - PairMass.joinCenter p a b) +
        massSpin p.μ (b - a) + massSpin d y =
      (massSpin q.total z + massSpin d y) + massSpin q.μ (x - PairMass.joinCenter p a b) +
        massSpin p.μ (b - a) by abel, h, adjacentOuter_apply]
  dsimp only
  abel

theorem disjointOuter_spin (p q : PairMass) (a b x y : Site) :
    let r : PairMass := ⟨p.total, q.total, p.total_pos, q.total_pos⟩
    let j := disjointOuter p q r (a, b, x, y)
    massSpin p.a a + massSpin p.b b + (massSpin q.a x + massSpin q.b y) =
      (massSpin r.total j.1 + massSpin p.μ j.2.2.1 + massSpin q.μ j.2.2.2) +
      massSpin r.μ j.2.1 := by
  dsimp only
  rw [PairMass.split_spin p, PairMass.split_spin q, disjointOuter_apply]
  let r : PairMass := ⟨p.total, q.total, p.total_pos, q.total_pos⟩
  let e := PairMass.joinCenter p a b
  let f := PairMass.joinCenter q x y
  have h := PairMass.split_spin r e f
  change massSpin p.total e + massSpin q.total f =
    massSpin r.total (PairMass.joinCenter r e f) + massSpin r.μ (f - e) at h
  change (massSpin p.total e + massSpin p.μ (b - a)) + (massSpin q.total f + massSpin q.μ (y - x)) = _
  rw [show (massSpin p.total e + massSpin p.μ (b - a)) + (massSpin q.total f + massSpin q.μ (y - x)) =
    (massSpin p.total e + massSpin q.total f) + massSpin p.μ (b - a) + massSpin q.μ (y - x) by abel, h]
  abel

end SixBody

