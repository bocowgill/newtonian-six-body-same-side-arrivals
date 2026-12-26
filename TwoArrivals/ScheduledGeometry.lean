module

public import TwoArrivals.ScheduledCuts

/-! # Bounds on the two short intervals and the two recorded arrival vectors -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody

theorem ChosenCut.gap_at_start {m : Label → ℝ} {hm : ∀ i, 0 < m i} {I : TripleLabels}
    {arr : Label} {q v : ℝ → Config} {c C σ A L ρ a d : ℝ}
    (F : ChosenCut hm I arr q v c C σ A L ρ a d) (hσ : 0 ≤ σ) (hA : 0 ≤ A) :
    ∀ i j, i ≠ j → (i ∉ I.labels ∨ j ∉ I.labels) → σ * (F.tick : ℝ) ≤ ‖q a j - q a i‖ := by
  have h := F.gap a ⟨le_rfl, F.time_mem.1⟩
  dsimp only at h
  unfold TripleMotion.phaseAt at h
  rw [intervalIntegral.integral_same] at h
  exact first_gap_of_phase_gap hσ hA h

theorem ChosenCut.gap_at_end {m : Label → ℝ} {hm : ∀ i, 0 < m i} {I : TripleLabels}
    {arr : Label} {q v : ℝ → Config} {c C σ A L ρ a d : ℝ}
    (F : ChosenCut hm I arr q v c C σ A L ρ a d) (hσ : 0 ≤ σ) (hA : 0 ≤ A) :
    ∀ i j, i ≠ j → (i ∉ insert arr I.binary ∨ j ∉ insert arr I.binary) →
      σ * (F.tick : ℝ) ≤ ‖q F.time j - q F.time i‖ := by
  have h := F.gap F.time ⟨F.time_mem.1, le_rfl⟩
  dsimp only at h
  rw [F.phase] at h
  exact last_gap_of_phase_gap hσ hA h

theorem launch_gap_from_endpoint {m : Label → ℝ} {q v : ℝ → Config} {D : Finset Label}
    {a b C σ f L K t₀ : ℝ} (h : IsRegularOn m q v (Icc a b))
    (hv : ∀ t ∈ Icc a b, ‖v t‖ ≤ C) (ht₀ : t₀ ∈ Icc a b)
    (hBase : ∀ i j, i ≠ j → (i ∉ D ∨ j ∉ D) → σ * K ≤ ‖q t₀ j - q t₀ i‖)
    (hWide : f * L + 2 * C * (b - a) ≤ σ * K) :
    ∀ t ∈ Icc a b, ∀ i j, i ≠ j → (i ∉ D ∨ j ∉ D) → f * L ≤ ‖q t j - q t i‖ := by
  intro t ht i j hn he
  exact (by linarith only [hWide] : f * L ≤ σ * K - 2 * C * (b - a)).trans
    (gap_at_all_times h hv ht₀ ht (hBase i j hn he))

theorem arrival_record_bound {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    {B : Finset Label} (hB : B.Nonempty) {arr : Label}
    {q v : ℝ → Config} {a b C R : ℝ} (hab : a ≤ b) (h : IsRegularOn m q v (Icc a b))
    (hv : ∀ t ∈ Icc a b, ‖v t‖ ≤ C) (hD : b - a ≤ R)
    (hContact : smallTriple (insert arr B) (q b) C) :
    ‖record m B arr (q a)‖ ≤ C + 2 * C * R := by
  have hSpeed := position_displacement hab h hv
  have hC : 0 ≤ C := (norm_nonneg _).trans (hv a ⟨le_rfl, hab⟩)
  have hContact' : ‖record m B arr (q b)‖ ≤ C := by
    apply norm_sub_center_le hm hB
    intro i hi
    exact hContact arr (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
  have hChange : ‖record m B arr (q a) - record m B arr (q b)‖ ≤ 2 * (C * R) := by
    rw [record_sub]
    exact (record_norm_le hm hB arr _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_rev (q a) (q b)).le.trans (hSpeed.trans (mul_le_mul_of_nonneg_left hD hC)))
      (by norm_num))
  have hh := norm_add_le (record m B arr (q a) - record m B arr (q b)) (record m B arr (q b))
  rw [sub_add_cancel] at hh
  linarith only [hh, hContact', hChange]

end TwoArrivals
