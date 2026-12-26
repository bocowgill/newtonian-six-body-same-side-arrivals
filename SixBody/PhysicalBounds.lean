module

public import SixBody.VolumeCoordinates
public import SixBody.ObservationInterval

/-!
# Bounds on the conserved quantities in a compact family of initial data
-/

@[expose] public noncomputable section

namespace SixBody

open Set Finset
open FiveBodyGlobalMotion (Space totalSpin moment change_le_const)

theorem center_velocity_eq_initial {m : Label → ℝ} {q v : ℝ → Config} {T t : ℝ}
    (hr : IsRegularOn m q v (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    center m Finset.univ (v t) = center m Finset.univ (v 0) := by
  have h := momentum_eq_initial hr ht
  unfold moment at h
  unfold center
  rw [h]

theorem center_position_drift {m : Label → ℝ} {q v : ℝ → Config} {T t : ℝ}
    (hr : IsRegularOn m q v (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    ‖center m Finset.univ (q t) - center m Finset.univ (q 0)‖ ≤
      t * ‖center m Finset.univ (v 0)‖ := by
  simpa only [sub_zero] using change_le_const ht.1 (f := fun s ↦ center m Finset.univ (q s))
    (C := ‖center m Finset.univ (v 0)‖) (fun s hs ↦
      let h := Icc_subset_Icc_right ht.2 hs
      ⟨_, center_hasDerivAt m Finset.univ (hr s h).2.1,
        le_of_eq (congrArg norm (center_velocity_eq_initial hr h))⟩)

theorem continuous_totalSpin (m : Label → ℝ) :
    Continuous (fun z : Phase ↦ totalSpin m z.1 z.2) := by
  unfold totalSpin
  refine continuous_finsetSum _ fun i _ ↦ continuous_const.fun_smul ?_
  exact FiveBodyGlobalMotion.continuous_spin.comp
    (show Continuous (fun z : Phase ↦ (z.1 i, z.2 i)) by fun_prop)

def conservedRegion (m : Label → ℝ) (A : ℝ) : Set Phase :=
  {z | ‖center m Finset.univ z.1‖ ≤ A ∧ ‖center m Finset.univ z.2‖ ≤ A ∧ ‖totalSpin m z.1 z.2‖ ≤ A}

theorem isClosed_conservedRegion (m : Label → ℝ) (A : ℝ) : IsClosed (conservedRegion m A) :=
  (isClosed_le ((continuous_center m Finset.univ).comp continuous_fst).norm continuous_const).inter
    ((isClosed_le ((continuous_center m Finset.univ).comp continuous_snd).norm continuous_const).inter
      (isClosed_le (continuous_totalSpin m).norm continuous_const))

theorem exists_conservedRegion {m : Label → ℝ} {K : Set Phase} (hK : IsCompact K)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ A > (0 : ℝ), ∀ (q v : ℝ → Config) (τ : ℝ), τ ≤ T → (q 0, v 0) ∈ K →
      IsRegularOn m q v (Icc 0 τ) → ∀ t ∈ Icc 0 τ, (q t, v t) ∈ conservedRegion m A := by
  obtain ⟨X, hX⟩ := hK.exists_bound_of_continuousOn
    (((continuous_center m Finset.univ).comp continuous_fst).continuousOn (s := K))
  obtain ⟨V, hV⟩ := hK.exists_bound_of_continuousOn
    (((continuous_center m Finset.univ).comp continuous_snd).continuousOn (s := K))
  obtain ⟨J, hJ⟩ := hK.exists_bound_of_continuousOn (continuous_totalSpin m).continuousOn
  let A := max 1 (max (X + T * max V 0) (max V J))
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨A, hA, fun q v τ hτ hinit hreg t ht ↦ ?_⟩
  have hT' : t ≤ T := ht.2.trans hτ
  have hz := (center_position_drift hreg ht).trans
    (mul_le_mul hT' ((hV (q 0, v 0) hinit).trans (le_max_left V 0)) (norm_nonneg _) hT)
  have hX₀ : ‖center m Finset.univ (q 0)‖ ≤ X := hX (q 0, v 0) hinit
  have hc₁ := norm_sub_norm_le (center m Finset.univ (q t)) (center m Finset.univ (q 0))
  have hc₂ : X + T * max V 0 ≤ A := (le_max_left _ _).trans (le_max_right 1 _)
  have h1 : ‖center m Finset.univ (q t)‖ ≤ A := by linarith
  have hV₀ : ‖center m Finset.univ (v 0)‖ ≤ V := hV (q 0, v 0) hinit
  have hJ₀ : ‖totalSpin m (q 0) (v 0)‖ ≤ J := hJ (q 0, v 0) hinit
  have hVJ : max V J ≤ A := (le_max_right (X + T * max V 0) _).trans (le_max_right 1 _)
  have h2 : ‖center m Finset.univ (v t)‖ ≤ A := by
    have he := center_velocity_eq_initial hreg ht
    exact (congrArg norm he).le.trans (hV₀.trans ((le_max_left V J).trans hVJ))
  have h3 : ‖totalSpin m (q t) (v t)‖ ≤ A := by
    have he := angular_eq_initial hreg ht
    exact (congrArg norm he).le.trans (hJ₀.trans ((le_max_right V J).trans hVJ))
  change ‖center m Finset.univ (q t)‖ ≤ A ∧ ‖center m Finset.univ (v t)‖ ≤ A ∧
    ‖totalSpin m (q t) (v t)‖ ≤ A
  exact ⟨h1, h2, h3⟩

end SixBody

