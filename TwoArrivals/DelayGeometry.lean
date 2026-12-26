module

public import TwoArrivals.RawCut

/-! # Far-particle separation on the bounded launch intervals -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody

theorem first_gap_of_phase_gap {I : TripleLabels} {arr : Label} {σ A K : ℝ}
    (hσ : 0 ≤ σ) (hA : 0 ≤ A) {q : Config}
    (h : FlightGap I.binary I.third arr σ (outKernel A 0) (inKernel A K 0) K⁻¹ q) :
    ∀ i j, i ≠ j → (i ∉ I.labels ∨ j ∉ I.labels) → σ * K ≤ ‖q j - q i‖ := by
  intro i j hn he
  have hB : I.binary ⊆ I.labels := by
    intro k hk
    simp only [TripleLabels.binary, TripleLabels.labels, Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    tauto
  have hD : I.third ∈ I.labels := by simp [TripleLabels.labels]
  have hN : ¬ (i ∈ I.binary ∧ j ∈ I.binary) := fun h ↦ he.elim
    (fun h₁ ↦ h₁ (hB h.1)) (fun h₂ ↦ h₂ (hB h.2))
  have hOut : ¬ edgeAt I.binary I.third i j := by
    rintro (⟨hi, rfl⟩ | ⟨hj, rfl⟩)
    · exact he.elim (fun hn ↦ hn (hB hi)) (fun hn ↦ hn hD)
    · exact he.elim (fun hn ↦ hn hD) (fun hn ↦ hn (hB hj))
  specialize h i j hn hN
  rw [onEdge, ite_eq_right hOut] at h
  by_cases hIn : edgeAt I.binary arr i j
  · rw [ite_eq_left hIn, inKernel, div_inv_eq_mul, sub_zero] at h
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) hσ).trans h
  · rwa [ite_eq_right hIn, div_inv_eq_mul] at h

theorem last_gap_of_phase_gap {I : TripleLabels} {arr : Label} {σ A K : ℝ}
    (hσ : 0 ≤ σ) (hA : 0 ≤ A) {q : Config}
    (h : FlightGap I.binary I.third arr σ (outKernel A K) (inKernel A K K) K⁻¹ q) :
    ∀ i j, i ≠ j → (i ∉ insert arr I.binary ∨ j ∉ insert arr I.binary) →
      σ * K ≤ ‖q j - q i‖ := by
  intro i j hn he
  have hB : I.binary ⊆ insert arr I.binary := Finset.subset_insert _ _
  have hA' : arr ∈ insert arr I.binary := Finset.mem_insert_self _ _
  have hN : ¬ (i ∈ I.binary ∧ j ∈ I.binary) := fun h ↦ he.elim
    (fun h₁ ↦ h₁ (hB h.1)) (fun h₂ ↦ h₂ (hB h.2))
  have hIn : ¬ edgeAt I.binary arr i j := by
    rintro (⟨hi, rfl⟩ | ⟨hj, rfl⟩)
    · exact he.elim (fun hn ↦ hn (hB hi)) (fun hn ↦ hn hA')
    · exact he.elim (fun hn ↦ hn hA') (fun hn ↦ hn (hB hj))
  specialize h i j hn hN
  rw [onEdge] at h
  by_cases hOut : edgeAt I.binary I.third i j
  · rw [ite_eq_left hOut, outKernel, div_inv_eq_mul] at h
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) hσ).trans h
  · rwa [ite_eq_right hOut, ite_eq_right hIn, div_inv_eq_mul] at h

theorem position_displacement {m : Label → ℝ} {q v : ℝ → Config} {a b C : ℝ}
    (hab : a ≤ b) (h : IsRegularOn m q v (Icc a b)) (hv : ∀ t ∈ Icc a b, ‖v t‖ ≤ C) :
    ‖q b - q a‖ ≤ C * (b - a) := by
  have hh := displacement_le_integral hab (fun t ht ↦ (h t ht).2.1)
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ C) (Icc a b)) hv
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hh

theorem gap_at_all_times {m : Label → ℝ} {q v : ℝ → Config} {a b C g : ℝ}
    (h : IsRegularOn m q v (Icc a b)) (hv : ∀ t ∈ Icc a b, ‖v t‖ ≤ C)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    {i j : Label} (hGap : g ≤ ‖q t₀ j - q t₀ i‖) :
    g - 2 * C * (b - a) ≤ ‖q t j - q t i‖ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hv _ ht₀)
  have htDiff : ‖q t₀ - q t‖ ≤ C * (b - a) := by
    rcases le_total t t₀ with hh | hh
    · refine (position_displacement hh (fun s hs ↦ h s (Icc_subset_Icc ht.1 ht₀.2 hs))
        (fun s hs ↦ hv s (Icc_subset_Icc ht.1 ht₀.2 hs))).trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith [ht₀.2, ht.1]) hC
    · rw [norm_sub_rev]
      refine (position_displacement hh (fun s hs ↦ h s (Icc_subset_Icc ht₀.1 ht.2 hs))
        (fun s hs ↦ hv s (Icc_subset_Icc ht₀.1 ht.2 hs))).trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith [ht.2, ht₀.1]) hC
  have hI (k : Label) : ‖q t₀ k - q t k‖ ≤ C * (b - a) :=
    (norm_le_pi_norm (q t₀ - q t) k).trans htDiff
  have hExpr : q t₀ j - q t₀ i =
      (q t j - q t i) + ((q t₀ j - q t j) - (q t₀ i - q t i)) := by abel
  rw [hExpr] at hGap
  have hh := (norm_add_le (q t j - q t i) _).trans
    (add_le_add le_rfl ((norm_sub_le _ _).trans (add_le_add (hI j) (hI i))))
  linarith only [hGap.trans hh]

end TwoArrivals
