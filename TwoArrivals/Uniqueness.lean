module

public import TwoArrivals.CompactClock
public import TwoArrivals.Delay

/-! # Uniqueness of regular paths and bounded-delay tick observations -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody

theorem regular_eqOn_of_initial {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    {q p v w : ℝ → Config} {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ)
    (hQ : IsRegularOn m q v (Icc 0 T)) (hP : IsRegularOn m p w (Icc 0 T))
    (hSep : ∀ t ∈ Icc 0 T, ∀ i j, i ≠ j →
      δ ≤ ‖q t j - q t i‖ ∧ δ ≤ ‖p t j - p t i‖)
    (h₀ : (q 0, v 0) = (p 0, w 0)) :
    EqOn (fun t ↦ (q t, v t)) (fun t ↦ (p t, w t)) (Icc 0 T) := by
  obtain ⟨J, _, h⟩ := delay_comparison hm (i₀ := (0 : Label)) (D := Finset.univ)
    hδ (by norm_num : (0 : ℝ) < 1) hT
  intro t ht
  have hs := Icc_subset_Icc_right ht.2 (b := 0)
  obtain ⟨_, hvel, hpos⟩ := h (L := 1) le_rfl ht (fun s hs' ↦ hQ s (hs hs'))
    (fun s hs' ↦ hP s (hs hs'))
    (fun s hs' i _ j _ hn ↦ hSep s (hs hs') i j hn) (fun _ _ _ _ _ he ↦ by simp at he)
  rw [h₀, sub_self, norm_zero, mul_zero] at hvel hpos
  have hv' : v t - w t = 0 := norm_eq_zero.mp (le_antisymm hvel (norm_nonneg _))
  have hp₀ : q 0 = p 0 := congrArg Prod.fst h₀
  rw [hp₀, sub_self, sub_zero] at hpos
  have hp' : q t - p t = 0 := norm_eq_zero.mp (le_antisymm hpos (norm_nonneg _))
  exact Prod.ext (sub_eq_zero.mp hp') (sub_eq_zero.mp hv')

theorem tick_eq_of_eqOn {f g : ℝ → ℝ} {a b₁ b₂ k : ℝ}
    (h₁ : a ≤ b₁) (h₂ : a ≤ b₂)
    (hf : InjOn f (Icc a b₁)) (hg : InjOn g (Icc a b₂))
    (hfg : EqOn f g (Icc a (min b₁ b₂))) (hk₁ : f b₁ = k) (hk₂ : g b₂ = k) :
    b₁ = b₂ := by
  rcases le_total b₁ b₂ with h | h
  · have hEq : f b₁ = g b₁ := hfg ⟨h₁, le_min le_rfl h⟩
    exact hg ⟨h₁, h⟩ ⟨h₂, le_rfl⟩ (hEq.symm.trans (hk₁.trans hk₂.symm))
  · have hEq : f b₂ = g b₂ := hfg ⟨h₂, le_min h le_rfl⟩
    exact hf ⟨h₁, le_rfl⟩ ⟨h₂, h⟩ (hk₁.trans (hk₂.symm.trans hEq.symm))

end TwoArrivals
