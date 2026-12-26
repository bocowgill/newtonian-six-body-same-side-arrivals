module

public import TwoArrivals.ReplayChart
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Inverse Lipschitz estimates in the phase-volume chart -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set MeasureTheory SixBody
open scoped ENNReal NNReal MeasureTheory

def lastPosition (p : ReplayCoordinates) : Space := p.1.2.2

def positionOne (p : ReplayCoordinates) : Space := p.2.1

def positionTwo (p : ReplayCoordinates) : Space := p.2.2

def positionDiscrepancy (p q : ReplayCoordinates) : ℝ :=
  max (dist (lastPosition p) (lastPosition q))
    (max (dist (positionOne p) (positionOne q)) (dist (positionTwo p) (positionTwo q)))

theorem fiber_bounds_of_pair_estimates {S : Set ReplayCoordinates} {f g : ReplayCoordinates → Space}
    {B L : ℝ} (hB : 0 ≤ B) (hL : 0 < L) (hwide : 2 * B ≤ L)
    (hPair : ∀ p ∈ S, ∀ q ∈ S, p.1.1 = q.1.1 → p.1.2.1 = q.1.2.1 →
      let D := positionDiscrepancy p q
      dist (positionOne p) (positionOne q) ≤ B * (D / L + dist (f p) (f q)) ∧
      (f p = f q → dist (positionTwo p) (positionTwo q) ≤ B * (D / L + dist (g p) (g q)))) :
    (∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p.2.2 = q.2.2 →
      dist p.2.1 q.2.1 ≤ (2 * B) * dist (f p) (f q)) ∧
    (∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → f p = f q →
      dist p.2.2 q.2.2 ≤ (2 * B) * dist (g p) (g q)) := by
  have hconditional (p : ReplayCoordinates) (hp : p ∈ S)
      (q : ReplayCoordinates) (hq : q ∈ S) (h : p.1 = q.1) :=
    hPair p hp q hq (congrArg Prod.fst h) (congrArg (fun x : Fixed × Site ↦ x.2.1) h)
  have hbase (p q : ReplayCoordinates) (h : p.1 = q.1) :
      positionDiscrepancy p q = max (dist (positionOne p) (positionOne q))
        (dist (positionTwo p) (positionTwo q)) := by
    unfold positionDiscrepancy lastPosition
    rw [h, dist_self, max_eq_right (le_trans dist_nonneg (le_max_left _ _))]
  have hh (p : ReplayCoordinates) (hp : p ∈ S) (q : ReplayCoordinates) (hq : q ∈ S)
      (h : p.1 = q.1) := conditional_inverse (le_trans dist_nonneg (le_max_left _ _)) hB hL hwide
    (hbase p q h) (hconditional p hp q hq h).1
    (fun he ↦ (hconditional p hp q hq h).2 (dist_eq_zero.mp he))
  constructor
  · intro p hp q hq he hz
    exact (hh p hp q hq he).1 (dist_eq_zero.mpr hz) dist_nonneg
  · intro p hp q hq he hf
    exact (le_max_right _ _).trans ((hbase p q he).symm.le.trans
      ((hh p hp q hq he).2 (dist_eq_zero.mpr hf) dist_nonneg))

set_option synthInstance.maxSize 512 in
theorem volume_le_arrival_records_of_pair_estimates {S : Set ReplayCoordinates} (hS : IsCompact S)
    {f g : ReplayCoordinates → Space} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    {B : ℝ≥0} {L : ℝ} (hL : 0 < L) (hwide : 2 * (B : ℝ) ≤ L)
    (hPair : ∀ p ∈ S, ∀ q ∈ S, p.1.1 = q.1.1 → p.1.2.1 = q.1.2.1 →
      let D := positionDiscrepancy p q
      dist (positionOne p) (positionOne q) ≤ B * (D / L + dist (f p) (f q)) ∧
      (f p = f q → dist (positionTwo p) (positionTwo q) ≤ B * (D / L + dist (g p) (g q)))) :
    volume S ≤ ((2 * B : ℝ≥0) : ℝ≥0∞) ^ (6 : ℕ) * volume (replaceBoth f g '' S) := by
  obtain ⟨h₁, h₂⟩ := fiber_bounds_of_pair_estimates B.coe_nonneg hL hwide hPair
  exact volume_le_replaceBoth hS hf hg (C := 2 * B) (by exact_mod_cast h₁) (by exact_mod_cast h₂)

theorem record_fiber_diameter {S : Set ReplayCoordinates} {f g : ReplayCoordinates → Space}
    {B L M : ℝ} (hB : 0 ≤ B) (hL : 0 < L)
    (hPair : ∀ p ∈ S, ∀ q ∈ S, p.1.1 = q.1.1 → p.1.2.1 = q.1.2.1 →
      let D := positionDiscrepancy p q
      dist (positionOne p) (positionOne q) ≤ B * (D / L + dist (f p) (f q)) ∧
      (f p = f q → dist (positionTwo p) (positionTwo q) ≤ B * (D / L + dist (g p) (g q))))
    {p q : ReplayCoordinates} (hp : p ∈ S) (hq : q ∈ S) (h : p.1.1 = q.1.1) (hv : p.1.2.1 = q.1.2.1)
    (hf : f p = f q) (hg : g p = g q) (hD : positionDiscrepancy p q ≤ M * L) :
    dist (positionOne p) (positionOne q) ≤ B * M ∧
    dist (positionTwo p) (positionTwo q) ≤ B * M := by
  obtain ⟨h₁, h₂⟩ := hPair p hp q hq h hv
  have he := h₂ hf
  rw [hg, dist_self, add_zero] at he
  rw [hf, dist_self, add_zero] at h₁
  have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hL).mpr hD) hB
  exact ⟨h₁.trans hh, he.trans hh⟩

end TwoArrivals
