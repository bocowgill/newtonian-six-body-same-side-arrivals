module

public import SixBody.GroupDynamics
public import SixBody.Extrapolation
public import SixBody.ObservedEvent

/-!
# Constraints from the endpoint of an admitted flight
-/

@[expose] public noncomputable section

namespace SixBody

open Set Finset
open FiveBodyGlobalMotion (change_le_const)

theorem isCenter_nonempty (F : Flight) {E : Finset Label} (hE : IsCenter F.binary E) :
    E.Nonempty := by
  rcases hE with rfl | ⟨i, _, rfl⟩
  · exact ⟨F.first, by simp [Flight.binary]⟩
  · exact ⟨i, by simp⟩

private theorem exists_center_other (F : Flight) {E : Finset Label}
    {j : Label} (hj : j ∉ E) :
    ∃ G, IsCenter F.binary G ∧ E ≠ G ∧ j ∈ G := by
  by_cases h : j ∈ F.binary
  · exact ⟨F.binary, Or.inl rfl, fun he ↦ hj (he ▸ h), h⟩
  · exact ⟨{j}, Or.inr ⟨j, h, rfl⟩, fun he ↦ hj (he ▸ mem_singleton_self j),
      mem_singleton_self j⟩

theorem center_separation (F : Flight) {m : Label → ℝ} {D : Finset Label}
    {c C s₀ L : ℝ} {Q U : ℝ → Config} (hf : F.IsAdmissible m D c C s₀ L Q U)
    {E : Finset Label} (hE : IsCenter F.binary E) {i j : Label}
    (hi : i ∈ E) (hj : j ∉ E) {s : ℝ} (hs : s ∈ Icc s₀ F.endpoint) :
    c * min s (1 + F.endpoint - s) ≤ ‖Q s j - Q s i‖ := by
  obtain ⟨G, hG, hEG, hjG⟩ := exists_center_other F hj
  obtain ⟨_, _, _, _, _, _, _, _, _, htail⟩ := hf
  rw [norm_sub_rev]
  exact ((htail s hs).2.2.2 E G hE hG hEG).2 i hi j hjG

theorem exterior_separation_early {m : Label → ℝ} {Q U : ℝ → Config}
    {D : Finset Label} {c C L h S : ℝ} (hC : 0 ≤ C) (hh : h ≤ S)
    (hsmall : 4 * C * h ≤ c * L)
    (hreg : IsRegularOn m Q U (Icc 0 S))
    (hvel : ∀ s ∈ Icc 0 S, ∀ i, ‖U s i‖ ≤ C)
    (hinit : ∀ i j : Label, i ≠ j → (i ∉ D ∨ j ∉ D) → c * L ≤ ‖Q 0 j - Q 0 i‖)
    {s : ℝ} (hs : s ∈ Icc 0 h) {i j : Label} (hne : i ≠ j) (hext : i ∉ D ∨ j ∉ D) :
    c * L / 2 ≤ ‖Q s j - Q s i‖ := by
  have hd (k : Label) : ‖Q s k - Q 0 k‖ ≤ s * C := by
    simpa only [sub_zero] using (change_le_const (C := C) hs.1
      (f := fun t ↦ Q t k) (fun t ht ↦
      let ht' : t ∈ Icc 0 S := ⟨ht.1, ht.2.trans (hs.2.trans hh)⟩
      ⟨U t k, (hasDerivAt_pi.mp (hreg t ht').2.1) k, hvel t ht' k⟩))
  have he : Q 0 j - Q 0 i = ((Q s j - Q s i) + (Q s i - Q 0 i)) - (Q s j - Q 0 j) := by abel
  have hb := (hinit i j hne hext).trans (le_of_eq (congrArg norm he))
  have ht := (norm_sub_le ((Q s j - Q s i) + (Q s i - Q 0 i)) (Q s j - Q 0 j)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  have hsh := mul_le_mul_of_nonneg_right hs.2 hC
  linarith [hb.trans ht, hd i, hd j]

/-- Extrapolation from an early sample at a fixed fraction of the long flight. -/
theorem Flight.contact_extrapolation (F : Flight) {m : Label → ℝ}
    (hm : ∀ i, 0 < m i) {D : Finset Label} {c C s₀ L h : ℝ} {Q U : ℝ → Config}
    (hc : 0 < c) (hC : 0 ≤ C) (hs₀ : 2 ≤ s₀) (hL : 2 ≤ L)
    (hmid : s₀ ≤ h) (hhalf : 2 * h ≤ F.endpoint) (hsmall : 4 * C * h ≤ c * L)
    (hreg : IsRegularOn m Q U (Icc 0 F.endpoint))
    (hvel : ∀ s ∈ Icc 0 F.endpoint, ∀ i, ‖U s i‖ ≤ C)
    (hcore : ∀ s ∈ Icc 0 s₀, ∀ i ∈ D, ∀ j ∈ D, i ≠ j → c ≤ ‖Q s j - Q s i‖)
    (hinit : ∀ i j : Label, i ≠ j → (i ∉ D ∨ j ∉ D) → c * L ≤ ‖Q 0 j - Q 0 i‖)
    (hf : F.IsAdmissible m D c C s₀ L Q U) :
    let X := fun s ↦ center m F.contact₁ (Q s) - center m F.contact₂ (Q s)
    let W := fun s ↦ center m F.contact₁ (U s) - center m F.contact₂ (U s)
    let B := 2 * (∑ i, m i) / (c / (1 + s₀)) ^ 2
    ‖X F.endpoint - X 0 - F.endpoint • W h‖ ≤
      B * (Real.log (1 + h) + F.endpoint / (1 + h) + Real.log (1 + F.endpoint - h)) := by
  dsimp only
  let E := F.contact₁
  let G := F.contact₂
  let S := F.endpoint
  let d := c / (1 + s₀)
  let J := Icc 0 S
  let A := fun s ↦ center m E (acceleration m (Q s)) - center m G (acceleration m (Q s))
  have h₀ : 0 ≤ h := by linarith
  have hS : h ≤ S := by dsimp [S]; linarith
  have h₀' : 0 < 1 + s₀ := by linarith
  have hd : 0 < d := div_pos hc h₀'
  have hmass : 0 ≤ ∑ i, m i := sum_nonneg fun i _ ↦ (hm i).le
  have hr : ∀ s ∈ J, ContinuousWithinAt Q J s :=
    fun s hs ↦ (hreg s hs).2.1.continuousAt.continuousWithinAt
  have hac : ContinuousOn A J := by
    have ha : ContinuousOn (fun s ↦ acceleration m (Q s)) J := by
      apply continuousOn_pi.mpr
      intro i
      unfold acceleration
      apply continuousOn_finsetSum _ fun j hj ↦ ?_
      have hx : ContinuousOn (fun s ↦ Q s j - Q s i) J :=
        ((continuous_apply j).comp_continuousOn hr).sub ((continuous_apply i).comp_continuousOn hr)
      apply ContinuousOn.fun_smul _ hx
      refine continuousOn_const.div (hx.norm.pow 3) fun s hs ↦ pow_ne_zero _ ?_
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun he ↦
        Finset.ne_of_mem_erase hj ((hreg s hs).1 he))
    exact ((continuous_center m E).comp_continuousOn ha).sub
      ((continuous_center m G).comp_continuousOn ha)
  have hforce {r s : ℝ} (hr₀ : 0 < r)
      (hsep : ∀ P, IsCenter F.binary P → ∀ i ∈ P, ∀ j ∉ P, d * r ≤ ‖Q s j - Q s i‖) :
      ‖A s‖ ≤ (2 * (∑ i, m i) / d ^ 2) * r⁻¹ ^ 2 := by
    have hE := hf.2.2.2.2.1
    have hG := hf.2.2.2.2.2.1
    have hb P (hP : IsCenter F.binary P) :=
      norm_center_acceleration_le m hm (Q s) (isCenter_nonempty F hP) (mul_pos hd hr₀) (hsep P hP)
    refine (norm_sub_le _ _).trans ((add_le_add (hb E hE) (hb G hG)).trans_eq ?_)
    rw [inv_pow]
    field_simp
    ring
  apply extrapolation_bound (q := fun s ↦ center m E (Q s) - center m G (Q s))
    (v := fun s ↦ center m E (U s) - center m G (U s)) (a := A)
    h₀ hS (by positivity : 0 ≤ 2 * (∑ i, m i) / d ^ 2)
  · intro s hs
    exact (center_hasDerivAt m E (hreg s hs).2.1).fun_sub
      (center_hasDerivAt m G (hreg s hs).2.1)
  · intro s hs
    exact (center_hasDerivAt m E (hreg s hs).2.2).fun_sub
      (center_hasDerivAt m G (hreg s hs).2.2)
  · exact hac
  · intro s hs
    apply hforce (by linarith [hs.1])
    intro P hP i hi j hj
    have hij : i ≠ j := fun hij ↦ hj (hij ▸ hi)
    by_cases hs' : s ≤ s₀
    · have hdc : d * (1 + s) ≤ c := by
        dsimp [d]
        rw [div_mul_eq_mul_div, div_le_iff₀ h₀']
        gcongr
      by_cases he : i ∈ D ∧ j ∈ D
      · exact hdc.trans (hcore s ⟨hs.1, hs'⟩ i he.1 j he.2 hij)
      · have hx : i ∉ D ∨ j ∉ D := not_and_or.mp he
        have hcL : c ≤ c * L / 2 := by nlinarith
        exact hdc.trans (hcL.trans (exterior_separation_early hC hS hsmall hreg hvel hinit hs hij hx))
    · have hmin : min s (1 + S - s) = s := min_eq_left (by dsimp [S] at *; linarith [hs.2])
      have hds : d * (1 + s) ≤ c * s := by
        dsimp [d]
        rw [div_mul_eq_mul_div, div_le_iff₀ h₀']
        have hb : 1 + s ≤ s * (1 + s₀) := by
          nlinarith [mul_nonneg (show 0 ≤ s by linarith) (show 0 ≤ s₀ - 2 by linarith)]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb hc.le
      have hb := center_separation F hf hP hi hj ⟨le_of_not_ge hs', hs.2.trans hS⟩
      rw [hmin] at hb
      exact hds.trans hb
  · intro s hs
    let r := min (1 + s) (1 + S - s)
    have hs₀' := hmid.trans hs.1
    have hr₀ : 0 < r := lt_min (by linarith) (by linarith [hs.2])
    have h₁ : d * (1 + s) ≤ c * s := by
      dsimp [d]
      rw [div_mul_eq_mul_div, div_le_iff₀ h₀']
      have hb : 1 + s ≤ s * (1 + s₀) := by
        nlinarith [mul_nonneg (show 0 ≤ s by linarith) (show 0 ≤ s₀ - 2 by linarith)]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb hc.le
    have h₂ : d * (1 + S - s) ≤ c * (1 + S - s) := by
      have hdc : d ≤ c := div_le_self hc.le (by linarith)
      exact mul_le_mul_of_nonneg_right hdc (by linarith [hs.2])
    refine (hforce hr₀ (fun P hP i hi j hj ↦ ?_)).trans ?_
    · refine le_trans ?_ (center_separation F hf hP hi hj ⟨hs₀', hs.2⟩)
      change d * r ≤ c * min s (1 + S - s)
      rw [mul_min_of_nonneg _ _ hc.le]
      exact le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) hd.le).trans h₁)
        ((mul_le_mul_of_nonneg_left (min_le_right _ _) hd.le).trans h₂)
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total (1 + s) (1 + S - s) with h | h
      · rw [show r = 1 + s from min_eq_left h]
        exact le_add_of_nonneg_right (sq_nonneg _)
      · rw [show r = 1 + S - s from min_eq_right h]
        exact le_add_of_nonneg_left (sq_nonneg _)

end SixBody

