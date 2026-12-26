module

public import TwoArrivals.ReplayFibers
public import TwoArrivals.Angular

/-! # Angular momentum in the barycentric replay coordinates -/

@[expose] public noncomputable section

namespace TwoArrivals

open Finset SixBody
open FiveBodyGlobalMotion (spin spinMap spin_add_left spin_add_right spin_smul_left spin_smul_right
  spin_swap spin_sub norm_spin_le totalSpin)

theorem spin_sub_left (x y z : Space) : spin (x - y) z = spin x z - spin y z := by
  rw [spin_swap (x - y), spin_sub, spin_swap x, spin_swap y]
  abel

theorem spin_sum_left {ι : Type*} (A : Finset ι) (u : ι → Space) (v : Space) :
    spin (∑ i ∈ A, u i) v = ∑ i ∈ A, spin (u i) v := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    change (spinMap 0) v = 0
    simp
  | insert a s ha ih => simp [sum_insert ha, spin_add_left, ih]

theorem spin_sum_right {ι : Type*} (A : Finset ι) (v : Space) (u : ι → Space) :
    spin v (∑ i ∈ A, u i) = ∑ i ∈ A, spin v (u i) := by
  change (spinMap v) (∑ i ∈ A, u i) = _
  rw [map_sum]
  rfl

theorem totalSpin_about_anchor {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : Itinerary) (z : Phase) :
    (∑ i : Label, m i • spin (anchor I z.1 i) (z.2 i - center m univ z.2)) =
      totalSpin m z.1 z.2 -
        (∑ i, m i) • spin (center m univ z.1) (center m univ z.2) := by
  simp only [anchor_apply, spin_sub_left, spin_sub, smul_sub, sum_sub_distrib, totalSpin]
  rw [show (∑ i : Label, m i • spin (z.1 i) (center m univ z.2)) =
      (∑ i, m i) • spin (center m univ z.1) (center m univ z.2) by
    simp_rw [← spin_smul_left]
    rw [← spin_sum_left]
    change spin (massMoment m z.1) (center m univ z.2) = _
    rw [← smul_center_univ hm, spin_smul_left]]
  have hShift : (∑ j : Label, m j • spin (z.1 I.first) (z.2 j)) =
      ∑ j : Label, m j • spin (z.1 I.first) (center m univ z.2) := by
    simp_rw [← spin_smul_right]
    rw [← spin_sum_right, ← spin_sum_right, ← sum_smul]
    change spin (z.1 I.first) (massMoment m z.2) = _
    rw [← smul_center_univ hm]
  rw [hShift]
  abel

theorem relativeSpin_eq_chart {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : Itinerary) (z : Phase) :
    let p := replayChart m hm I z
    (∑ i : Label, m i • spin (anchor I z.1 i) (z.2 i - center m univ z.2)) =
      m I.second • spin p.1.1.2.1.1 (p.1.1.2.2 0) +
      m I.departure • spin p.1.1.2.1.2 (p.1.1.2.2 1) +
      m I.target₁ • spin p.2.1 (p.1.1.2.2 2) +
      m I.target₂ • spin p.2.2 (p.1.1.2.2 3) +
      m I.last • spin p.1.2.2 p.1.2.1 := by
  dsimp only
  rw [← Equiv.sum_comp I.order]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  have hz : spin 0 (z.2 I.first - center m univ z.2) = 0 := by
    change (spinMap 0) _ = 0
    simp
  change m I.first • spin (anchor I z.1 I.first) (z.2 I.first - center m univ z.2) + _ = _
  rw [anchor_apply, sub_self, hz, smul_zero, zero_add]
  simp only [anchor_apply]
  change
    m I.second • spin (z.1 I.second - z.1 I.first) (z.2 I.second - center m univ z.2) +
      (m I.departure • spin (z.1 I.departure - z.1 I.first) (z.2 I.departure - center m univ z.2) +
      (m I.target₁ • spin (z.1 I.target₁ - z.1 I.first) (z.2 I.target₁ - center m univ z.2) +
      (m I.target₂ • spin (z.1 I.target₂ - z.1 I.first) (z.2 I.target₂ - center m univ z.2) +
       m I.last • spin (z.1 I.last - z.1 I.first) (z.2 I.last - center m univ z.2)))) = _
  rw [replayChart, LinearEquiv.trans_apply]
  simp only [orderReplay, LinearEquiv.prodCongr_apply, positionCoordinates, velocityCoordinates]
  abel

end TwoArrivals
