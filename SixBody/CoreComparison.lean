module

public import SixBody.TripleForces
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Comparison through the central encounter on a fixed time interval
-/

@[expose] public noncomputable section

namespace SixBody

open Set Finset
open FiveBodyGlobalMotion (grav)

def internalConfig (D : Finset Label) (i₀ : Label) (Q : Config) : (i : D) → Space :=
  fun i ↦ Q i - Q i₀

def internalPhase (D : Finset Label) (i₀ : Label) (z : Phase) :
    (D → Space) × (D → Space) :=
  (internalConfig D i₀ z.1, internalConfig D i₀ z.2)

private theorem internalConfig_deriv (D : Finset Label) (i₀ : Label) {Q : ℝ → Config}
    {U : Config} {t : ℝ} (h : HasDerivAt Q U t) :
    HasDerivAt (fun s ↦ internalConfig D i₀ (Q s)) (internalConfig D i₀ U) t := by
  apply hasDerivAt_pi.mpr
  exact fun i ↦ ((hasDerivAt_pi.mp h) i).fun_sub ((hasDerivAt_pi.mp h) i₀)

private theorem interior_field_variation (D : Finset Label) {i₀ : Label}
    (m : Label → ℝ) (hm : ∀ i, 0 ≤ m i) {Q P : Config} {d : ℝ} (hd : 0 < d)
    (hQ : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → d ≤ ‖Q j - Q i‖)
    (hP : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → d ≤ ‖P j - P i‖)
    {i : Label} (hi : i ∈ D) :
    ‖externalField D m Q (Q i) - externalField D m P (P i)‖ ≤
      (∑ j ∈ D, m j) * (44 / d ^ 3) * ‖internalConfig D i₀ Q - internalConfig D i₀ P‖ := by
  let X := internalConfig D i₀ Q - internalConfig D i₀ P
  unfold externalField
  rw [← sum_sub_distrib, mul_assoc, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj ↦ ?_)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hm j)]
  apply mul_le_mul_of_nonneg_left _ (hm j)
  by_cases hij : i = j
  · subst j
    simp only [sub_self, norm_zero]
    positivity
  · refine (grav_lipschitz_away hd (hP i hi j hj hij) (hQ i hi j hj hij)).trans ?_
    have he : Q j - Q i - (P j - P i) = X ⟨j, hj⟩ - X ⟨i, hi⟩ := by
      simp only [X, Pi.sub_apply, internalConfig]
      abel
    have hX : ‖Q j - Q i - (P j - P i)‖ ≤ 2 * ‖X‖ := by
      rw [he, two_mul]
      exact (norm_sub_le _ _).trans
        (add_le_add (norm_le_pi_norm X ⟨j, hj⟩) (norm_le_pi_norm X ⟨i, hi⟩))
    calc
      _ ≤ (22 / d ^ 3) * (2 * ‖X‖) := mul_le_mul_of_nonneg_left hX (by positivity)
      _ = _ := by change _ = (44 / d ^ 3) * ‖X‖; ring

private theorem interior_acceleration_variation (D : Finset Label) {i₀ : Label} (hi₀ : i₀ ∈ D)
    (m : Label → ℝ) (hm : ∀ i, 0 ≤ m i) {Q P : Config} {d ε : ℝ} (hd : 0 < d) (hε : 0 ≤ ε)
    (hQ : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → d ≤ ‖Q j - Q i‖)
    (hP : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → d ≤ ‖P j - P i‖)
    (heQ : ∀ i ∈ D, ‖externalField Dᶜ m Q (Q i)‖ ≤ ε)
    (heP : ∀ i ∈ D, ‖externalField Dᶜ m P (P i)‖ ≤ ε) :
    ‖internalConfig D i₀ (acceleration m Q) - internalConfig D i₀ (acceleration m P)‖ ≤
      (∑ j ∈ D, m j) * (88 / d ^ 3) * ‖internalConfig D i₀ Q - internalConfig D i₀ P‖ + 4 * ε := by
  have hmD : 0 ≤ ∑ j ∈ D, m j := sum_nonneg fun j _ ↦ hm j
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤
    (∑ j ∈ D, m j) * (88 / d ^ 3) * ‖internalConfig D i₀ Q - internalConfig D i₀ P‖ +
      4 * ε)).mpr
  intro i
  let R := (∑ j ∈ D, m j) * (44 / d ^ 3) * ‖internalConfig D i₀ Q - internalConfig D i₀ P‖
  have hdiff (j : Label) (hj : j ∈ D) : ‖acceleration m Q j - acceleration m P j‖ ≤ R + 2 * ε := by
    rw [acceleration_partition m Q D, acceleration_partition m P D]
    rw [show (externalField D m Q (Q j) + externalField Dᶜ m Q (Q j)) -
        (externalField D m P (P j) + externalField Dᶜ m P (P j)) =
        (externalField D m Q (Q j) - externalField D m P (P j)) +
        (externalField Dᶜ m Q (Q j) - externalField Dᶜ m P (P j)) by abel]
    refine (norm_add_le _ _).trans (add_le_add (interior_field_variation D m hm hd hQ hP hj) ?_)
    exact (norm_sub_le _ _).trans (by linarith [heQ j hj, heP j hj])
  simp only [Pi.sub_apply, internalConfig]
  rw [show acceleration m Q i - acceleration m Q i₀ -
      (acceleration m P i - acceleration m P i₀) =
      (acceleration m Q i - acceleration m P i) -
      (acceleration m Q i₀ - acceleration m P i₀) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add (hdiff i i.property) (hdiff i₀ hi₀)).trans_eq
    (by unfold R; ring))

/-- During a fixed initial interval, matching relative triple phase data give a difference
bounded linearly by the maximum external acceleration. -/
theorem central_comparison {m : Label → ℝ} (hm : ∀ i, 0 ≤ m i)
    {D : Finset Label} {i₀ : Label} (hi₀ : i₀ ∈ D) {Q U P W : ℝ → Config}
    {d T ε : ℝ} (hd : 0 < d) (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hQ : IsRegularOn m Q U (Icc 0 T)) (hP : IsRegularOn m P W (Icc 0 T))
    (hinit : internalPhase D i₀ (Q 0, U 0) = internalPhase D i₀ (P 0, W 0))
    (hsepQ : ∀ t ∈ Icc 0 T, ∀ i ∈ D, ∀ j ∈ D, i ≠ j → d ≤ ‖Q t j - Q t i‖)
    (hsepP : ∀ t ∈ Icc 0 T, ∀ i ∈ D, ∀ j ∈ D, i ≠ j → d ≤ ‖P t j - P t i‖)
    (heQ : ∀ t ∈ Icc 0 T, ∀ i ∈ D, ‖externalField Dᶜ m (Q t) (Q t i)‖ ≤ ε)
    (heP : ∀ t ∈ Icc 0 T, ∀ i ∈ D, ‖externalField Dᶜ m (P t) (P t i)‖ ≤ ε) :
    let K := max 1 ((∑ j ∈ D, m j) * (88 / d ^ 3))
    ‖internalPhase D i₀ (Q T, U T) - internalPhase D i₀ (P T, W T)‖ ≤
      (4 / K * (Real.exp (K * T) - 1)) * ε := by
  dsimp only
  let K := max 1 ((∑ j ∈ D, m j) * (88 / d ^ 3))
  let Df := fun t ↦ internalPhase D i₀ (Q t, U t) - internalPhase D i₀ (P t, W t)
  let Dg := fun t ↦ internalPhase D i₀ (U t, acceleration m (Q t)) -
    internalPhase D i₀ (W t, acceleration m (P t))
  have hK : 1 ≤ K := le_max_left _ _
  have hdif t (ht : t ∈ Icc 0 T) : HasDerivAt Df (Dg t) t :=
    ((internalConfig_deriv D i₀ (hQ t ht).2.1).prodMk (internalConfig_deriv D i₀ (hQ t ht).2.2)).fun_sub
      ((internalConfig_deriv D i₀ (hP t ht).2.1).prodMk (internalConfig_deriv D i₀ (hP t ht).2.2))
  have hbound t (ht : t ∈ Icc 0 T) : ‖Dg t‖ ≤ K * ‖Df t‖ + 4 * ε := by
    rw [Prod.norm_def, max_le_iff]
    constructor
    · have hb := norm_snd_le (Df t)
      have he : (Dg t).1 = (Df t).2 := rfl
      rw [he]
      exact hb.trans (by nlinarith [norm_nonneg (Df t)])
    · have hb := interior_acceleration_variation D hi₀ m hm hd hε
        (hsepQ t ht) (hsepP t ht) (heQ t ht) (heP t ht)
      exact hb.trans (by
        gcongr
        · exact le_max_right _ _
        · exact norm_fst_le (Df t))
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht ↦ (hdif t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hdif t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (δ := 0) (K := K) (ε := 4 * ε)
    (by simp [Df, hinit]) (fun t ht ↦ hbound t (Ico_subset_Icc_self ht))
    T (right_mem_Icc.mpr hT)
  rw [sub_zero, gronwallBound_of_K_ne_0 (by linarith : K ≠ 0)] at hG
  simp only [zero_mul, zero_add] at hG
  exact hG.trans_eq (by change 4 * ε / K * _ = (4 / K * _) * ε; ring)

end SixBody

