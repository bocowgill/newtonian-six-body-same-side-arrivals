module

public import SixBody.AdmissibleDynamics

/-!
# Collapsing the central triple in the signed contact estimates
-/

@[expose] public noncomputable section

namespace SixBody

open Set Finset
open FiveBodyGlobalMotion (Space PairMass change_le_const)

def TripleLabels.binary (I : TripleLabels) : Finset Label := {I.first, I.second}

def collapsed (D P : Finset Label) : Finset Label :=
  if P ⊆ D then D else P

theorem TripleLabels.binary_subset (I : TripleLabels) : I.binary ⊆ I.labels := by
  intro i hi
  simp only [TripleLabels.binary, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> simp [TripleLabels.labels]

theorem TripleLabels.third_notMem_binary (I : TripleLabels) : I.third ∉ I.binary := by
  simp [TripleLabels.binary, I.first_ne_third.symm, I.second_ne_third.symm]

theorem TripleLabels.center_binary (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (v : Config) :
    center m I.binary v = (I.pair m hm).center (v I.first) (v I.second) := by
  let p := I.pair m hm
  have hM : ∑ i ∈ I.binary, m i = p.total := by
    simp [TripleLabels.binary, I.first_ne_second, p, TripleLabels.pair, PairMass.total]
  apply smul_right_injective Space p.total_pos.ne'
  change p.total • center m I.binary v = p.total • p.center (v I.first) (v I.second)
  rw [p.momentum, center, hM, smul_smul, mul_inv_cancel₀ p.total_pos.ne', one_smul]
  simp [TripleLabels.binary, Finset.sum_pair I.first_ne_second, p, TripleLabels.pair]

theorem TripleLabels.center_triple (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (v : Config) :
    let p := I.pair m hm
    let B := p.center (v I.first) (v I.second)
    let ρ := m I.third / (p.total + m I.third)
    center m I.labels v = B + ρ • (v I.third - B) := by
  dsimp only
  let p := I.pair m hm
  let M := p.total + m I.third
  have hM : 0 < M := add_pos p.total_pos (hm _)
  have hB : ∑ i ∈ I.labels, m i = M := by
    simp [TripleLabels.labels, I.first_ne_second, I.first_ne_third, I.second_ne_third,
      sum_insert, p, M, TripleLabels.pair, PairMass.total]
    ring
  apply smul_right_injective Space hM.ne'
  change M • center m I.labels v = M • (p.center (v I.first) (v I.second) +
    (m I.third / M) • (v I.third - p.center (v I.first) (v I.second)))
  rw [center, hB, smul_smul, mul_inv_cancel₀ hM.ne', one_smul]
  rw [smul_add, smul_smul, show M * (m I.third / M) = m I.third by field_simp]
  rw [show M • p.center (v I.first) (v I.second) =
      p.total • p.center (v I.first) (v I.second) +
        m I.third • p.center (v I.first) (v I.second) by rw [← add_smul], p.momentum]
  simp [TripleLabels.labels, I.first_ne_second, I.first_ne_third, I.second_ne_third, sum_insert]
  change _ = (m I.first • v I.first + m I.second • v I.second + _) + _
  rw [smul_sub]
  abel

/-- Coefficient of the third body's relative velocity in a contact-center velocity. -/
def TripleLabels.contactCoeff (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (P : Finset Label) : ℝ :=
  let ρ := m I.third / ((I.pair m hm).total + m I.third)
  if P = I.binary then -ρ else if P = {I.third} then 1 - ρ else 0

theorem TripleLabels.contactCoeff_norm (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (P : Finset Label) : ‖I.contactCoeff m hm P‖ ≤ 1 := by
  unfold TripleLabels.contactCoeff
  let ρ := m I.third / ((I.pair m hm).total + m I.third)
  have h₀ : 0 ≤ ρ := div_nonneg (hm _).le (add_pos (I.pair m hm).total_pos (hm _)).le
  have h₁ : ρ ≤ 1 := (div_le_one (add_pos (I.pair m hm).total_pos (hm _))).mpr
    (le_add_of_nonneg_left (I.pair m hm).total_pos.le)
  change ‖if P = I.binary then -ρ else if P = {I.third} then 1 - ρ else 0‖ ≤ 1
  split
  · rwa [norm_neg, Real.norm_of_nonneg h₀]
  · split
    · rw [Real.norm_of_nonneg (sub_nonneg.mpr h₁)]
      linarith
    · simp

theorem TripleLabels.center_difference (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (q : Config) {P : Finset Label} (hP : IsCenter I.binary P) :
    center m P q - center m (collapsed I.labels P) q =
      I.contactCoeff m hm P • (q I.third - (I.pair m hm).center (q I.first) (q I.second)) := by
  rcases hP with rfl | ⟨j, hj, rfl⟩
  · rw [collapsed, ite_eq_left I.binary_subset, I.center_binary m hm, I.center_triple m hm]
    simp [TripleLabels.contactCoeff]
  · have hne : ({j} : Finset Label) ≠ I.binary :=
      fun he ↦ hj (he ▸ mem_singleton_self j)
    by_cases hj' : j = I.third
    · subst j
      have hb : {I.third} ⊆ I.labels := Finset.singleton_subset_iff.mpr (by simp [TripleLabels.labels])
      rw [collapsed, ite_eq_left hb,
        center_singleton m q (hm _).ne', I.center_triple m hm]
      simp [TripleLabels.contactCoeff, hne]
      module
    · have hD : j ∉ I.labels := by
        simp only [TripleLabels.labels, Finset.mem_insert, Finset.mem_singleton]
        have hJ : j ≠ I.first ∧ j ≠ I.second := by
          simpa [TripleLabels.binary] using hj
        simp [hJ.1, hJ.2, hj']
      rw [collapsed, ite_eq_right (mt Finset.singleton_subset_iff.mp hD), sub_self]
      simp [TripleLabels.contactCoeff, hne, hj']

/-- The velocity of a collapsed group changes by only \(O(L^{-1})\) during an
early sample window. A collapsed group is the central triple or an exterior singleton. -/
theorem Outbound.collapsed_velocity_drift {m : Label → ℝ} {D : Finset Label}
    {c C s₀ L : ℝ} {F : Flight} {Q U : ℝ → Config} (b : Outbound m D c C s₀ L F Q U)
    (hm : ∀ i, 0 < m i) (hc : 0 < c) (hC : 0 ≤ C) (hL : 0 < L)
    (hD : D.Nonempty) (hbin : F.binary ⊆ D)
    {e : Finset Label} (he : IsCenter F.binary e)
    {β : ℝ} (hB : β * L ≤ F.endpoint) (hsmall : 4 * C * (β * L) ≤ c * L)
    {t : ℝ} (ht : t ∈ Icc 0 (β * L)) :
    ‖center m (collapsed D e) (U t) - center m (collapsed D e) (U 0)‖ ≤
      (β * (4 * (∑ j, m j) / c ^ 2)) / L := by
  let P := collapsed D e
  have hcase : P = D ∨ ∃ j ∉ D, P = {j} := by
    by_cases hp : e ⊆ D
    · exact Or.inl (ite_eq_left hp)
    · rcases he with rfl | ⟨j, hj, rfl⟩
      · exact (hp hbin).elim
      · exact Or.inr ⟨j, mt Finset.singleton_subset_iff.mpr hp, ite_eq_right hp⟩
  have hP : P.Nonempty := by
    rcases hcase with h | ⟨j, _, h⟩
    · exact h ▸ hD
    · rw [h]; exact singleton_nonempty j
  have hcL : 0 < c * L / 2 := by positivity
  have hsep {i j : Label} (hi : i ∈ P) (hj : j ∉ P) : i ∉ D ∨ j ∉ D := by
    rcases hcase with hp | ⟨k, hk, hp⟩
    · exact Or.inr (hp ▸ hj)
    · have hki : i = k := Finset.mem_singleton.mp (hp ▸ hi)
      exact Or.inl (hki ▸ hk)
  have ht' : 0 ≤ t := ht.1
  have hz := change_le_const ht' (f := fun s ↦ center m P (U s))
    (C := (∑ j, m j) / (c * L / 2) ^ 2) (fun s hs ↦ by
      have hs' := Icc_subset_Icc_right ht.2 hs
      have hh := b.regular s (Icc_subset_Icc_right hB hs')
      refine ⟨_, center_hasDerivAt m P hh.2.2, norm_center_acceleration_le m hm _ hP hcL ?_⟩
      intro i hi j hj
      exact b.external_gap hC hB hsmall hs' (fun he ↦ hj (he ▸ hi)) (hsep hi hj))
  refine hz.trans ?_
  rw [sub_zero]
  have hM : 0 ≤ ∑ j, m j := sum_nonneg fun j _ ↦ (hm j).le
  refine (mul_le_mul_of_nonneg_right ht.2 (by positivity)).trans_eq ?_
  field_simp
  ring

end SixBody

