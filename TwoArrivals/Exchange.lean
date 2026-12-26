module

public import TwoArrivals.Delay

/-! # Relative errors at a contact and through a change of binary -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set Finset SixBody

def RelativeError (D : Finset Label) (e : Config) (δ : ℝ) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, ‖e i - e j‖ ≤ δ

theorem RelativeError.mono {D F : Finset Label} {e : Config} {δ : ℝ}
    (h : RelativeError D e δ) (hFD : F ⊆ D) : RelativeError F e δ :=
  fun i hi j hj ↦ h i (hFD hi) j (hFD hj)

theorem relativeError_of_internal {D : Finset Label} {i₀ : Label} {q p : Config} {δ : ℝ}
    (h : ‖internalConfig D i₀ q - internalConfig D i₀ p‖ ≤ δ) :
    RelativeError D (q - p) (2 * δ) := by
  intro i hi j hj
  rw [show (q - p) i - (q - p) j =
    (internalConfig D i₀ q - internalConfig D i₀ p) ⟨i, hi⟩ -
    (internalConfig D i₀ q - internalConfig D i₀ p) ⟨j, hj⟩ by
    simp only [Pi.sub_apply, internalConfig]; abel]
  exact (norm_sub_le _ _).trans ((add_le_add
    ((norm_le_pi_norm _ _).trans h) ((norm_le_pi_norm _ _).trans h)).trans_eq (by ring))

theorem internal_le_of_relativeError {D : Finset Label} {i₀ : Label} (hi₀ : i₀ ∈ D)
    {q p : Config} {δ : ℝ} (hδ : 0 ≤ δ) (h : RelativeError D (q - p) δ) :
    ‖internalConfig D i₀ q - internalConfig D i₀ p‖ ≤ δ := by
  rw [pi_norm_le_iff_of_nonneg hδ]
  intro i
  rw [show (internalConfig D i₀ q - internalConfig D i₀ p) i =
    (q - p) i - (q - p) i₀ by simp only [Pi.sub_apply, internalConfig]; abel]
  exact h i i.prop i₀ hi₀

theorem norm_sub_center_le {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    {B : Finset Label} (hB : B.Nonempty) {e : Config} {u : Space} {δ : ℝ}
    (h : ∀ i ∈ B, ‖u - e i‖ ≤ δ) : ‖u - center m B e‖ ≤ δ := by
  have hmass : 0 < ∑ i ∈ B, m i := sum_pos (fun i _ ↦ hm i) hB
  rw [← center_const m B hmass.ne' u, ← center_sub]
  exact center_norm_le m hm _ hB (fun i hi ↦ h i hi)

theorem norm_center_le_config {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    {B : Finset Label} (hB : B.Nonempty) (e : Config) :
    ‖center m B e‖ ≤ ‖e‖ :=
  center_norm_le m hm _ hB fun i _ ↦ norm_le_pi_norm e i

/-- With equal arrival records the arriving particle has precisely the position
error of the old binary center. The new triple's relative error is controlled
even if that center has a larger absolute position error. -/
theorem relativeError_at_arrival {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    {B : Finset Label} (hB : B.Nonempty) {d : Label} {e : Config} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : RelativeError B e δ) (hrecord : e d = center m B e) :
    RelativeError (insert d B) e δ := by
  intro i hi j hj
  rcases Finset.mem_insert.mp hi with hie | hiB
  · subst i
    rcases Finset.mem_insert.mp hj with hje | hjB
    · subst j; simpa only [sub_self, norm_zero] using hδ
    · rw [hrecord, norm_sub_rev]
      exact norm_sub_center_le hm hB (h j hjB)
  · rcases Finset.mem_insert.mp hj with hje | hjB
    · subst j
      rw [hrecord]
      exact norm_sub_center_le hm hB (h i hiB)
    · exact h i hiB j hjB

/-- Any newly selected pair and the departing singleton inherit the relative
position error of the encounter triple. -/
theorem error_of_new_binary {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    {D : Finset Label} {i j d : Label} (hi : i ∈ D) (hj : j ∈ D) (hd : d ∈ D)
    {e : Config} {δ : ℝ} (h : RelativeError D e δ) :
    ‖e j - e i‖ ≤ δ ∧ ‖e d - center m {i, j} e‖ ≤ δ := by
  refine ⟨h j hj i hi, norm_sub_center_le hm ⟨i, by simp⟩ (fun k hk ↦ ?_)⟩
  rcases Finset.mem_insert.mp hk with he | he
  · subst k; exact h d hd i hi
  · have he' := Finset.mem_singleton.mp he
    subst k; exact h d hd j hj

def record (m : Label → ℝ) (B : Finset Label) (d : Label) (q : Config) : Space :=
  q d - center m B q

theorem record_sub (m : Label → ℝ) (B : Finset Label) (d : Label) (q p : Config) :
    record m B d q - record m B d p = record m B d (q - p) := by
  simp only [record, center_sub, Pi.sub_apply]
  abel

theorem record_norm_le {m : Label → ℝ} (hm : ∀ i, 0 < m i) {B : Finset Label} (hB : B.Nonempty)
    (d : Label) (q : Config) : ‖record m B d q‖ ≤ 2 * ‖q‖ :=
  (norm_sub_le _ _).trans ((add_le_add (norm_le_pi_norm _ _) (norm_center_le_config hm hB _)).trans_eq
    (by ring))

theorem center_zero_of_zero {m : Label → ℝ} (B : Finset Label) {q : Config}
    (h : ∀ i ∈ B, q i = 0) : center m B q = 0 := by
  unfold SixBody.center
  rw [show (∑ i ∈ B, m i • q i) = 0 from sum_eq_zero (by simp_all)]
  exact smul_zero _

/-- The arrival record determines the initial exterior position up to the
absolute drift up to launch, relative drift during flight, and the launch
binary's absolute translation error. -/
theorem exterior_position_from_record {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    {B : Finset Label} (hB : B.Nonempty) {d : Label} {e₀ e₁ e₂ : Config}
    {P Q R y : ℝ} (hlaunch : ‖e₁ - e₀‖ ≤ P) (hflight : ‖e₂ - e₁‖ ≤ Q)
    (hcenter : ‖center m B e₁‖ ≤ R) (hrecord : ‖record m B d e₂‖ ≤ y) :
    ‖e₀ d‖ ≤ P + 2 * Q + R + y := by
  have hdiff : ‖record m B d e₂ - record m B d e₁‖ ≤ 2 * Q := by
    rw [record_sub]
    exact (record_norm_le hm hB d (e₂ - e₁)).trans
      (mul_le_mul_of_nonneg_left hflight (by norm_num))
  have h₁ := norm_sub_le (record m B d e₂) (record m B d e₂ - record m B d e₁)
  rw [sub_sub_cancel] at h₁
  have h₂ := norm_add_le (record m B d e₁) (center m B e₁)
  rw [show record m B d e₁ + center m B e₁ = e₁ d by unfold record; abel] at h₂
  have h₃ : ‖e₁ d - e₀ d‖ ≤ P := (norm_le_pi_norm (e₁ - e₀) d).trans hlaunch
  have h₄ := norm_sub_le (e₁ d) (e₁ d - e₀ d)
  rw [sub_sub_cancel] at h₄
  linarith only [hdiff, h₁, h₂, h₃, h₄, hcenter, hrecord]

/-- Absorb the small displacement errors when replacing the first exterior
position or, conditional on equal first records, the second exterior position. -/
theorem conditional_inverse {D L B r₁ r₂ z₁ z₂ : ℝ}
    (hD₀ : 0 ≤ D) (hB : 0 ≤ B) (hL : 0 < L) (hwide : 2 * B ≤ L)
    (hD : D = max z₁ z₂)
    (h₁ : z₁ ≤ B * (D / L + r₁))
    (h₂ : r₁ = 0 → z₂ ≤ B * (D / L + r₂)) :
    (z₂ = 0 → 0 ≤ z₁ → z₁ ≤ 2 * B * r₁) ∧
    (r₁ = 0 → 0 ≤ r₂ → D ≤ 2 * B * r₂) := by
  have hhalf : B / L ≤ 1 / 2 := (div_le_iff₀ hL).mpr (by linarith)
  have he : B * (D / L) = B / L * D := by ring
  constructor
  · intro hz h₀
    have hd : D = z₁ := by rw [hD, hz, max_eq_left h₀]
    have hh := mul_le_mul_of_nonneg_right hhalf h₀
    rw [mul_add, he, hd] at h₁
    linarith only [hh, h₁]
  · intro hr h₀
    have hv := h₂ hr
    have hc : z₁ ≤ B * (D / L + r₂) :=
      h₁.trans (mul_le_mul_of_nonneg_left (add_le_add_right (show r₁ ≤ r₂ by rwa [hr]) _) hB)
    have hmax := max_le hc hv
    rw [← hD, mul_add, he] at hmax
    linarith only [hmax, mul_le_mul_of_nonneg_right hhalf hD₀]

end TwoArrivals

