module

public import SixBody.GroupDynamics
public import FiveBodyGlobalMotion.ForceBounds

/-!
# Relative forces in a binary with one departing member of a triple
-/

@[expose] public noncomputable section

namespace SixBody

open Finset
open FiveBodyGlobalMotion (Space grav grav_neg PairMass)

theorem externalField_norm_le {ι : Type*} (P : Finset ι) (m : ι → ℝ) (q : ι → Space)
    (hm : ∀ i ∈ P, 0 ≤ m i) {x : Space} {d : ℝ} (hd : 0 < d)
    (h : ∀ j ∈ P, d ≤ ‖q j - x‖) :
    ‖externalField P m q x‖ ≤ (∑ i ∈ P, m i) / d ^ 2 := by
  unfold externalField
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun j hj ↦
    FiveBodyGlobalMotion.source_bound (hm j hj) hd (h j hj))).trans_eq (sum_div ..).symm)

theorem acceleration_partition (m : Label → ℝ) (q : Config) (D : Finset Label) (i : Label) :
    acceleration m q i = externalField D m q (q i) + externalField Dᶜ m q (q i) := by
  rw [acceleration_eq_force]
  exact (D.sum_add_sum_compl (fun j ↦ m j • grav (q j - q i))).symm

/-- The two relative accelerations contributed by the third member of the triple. -/
def tripleCoupling (p : PairMass) (m₃ : ℝ) (x y : Space) : Space × Space :=
  let f₁ := grav (y + p.l • x)
  let f₂ := grav (y + p.r • x)
  (m₃ • (f₂ - f₁),
    (-p.a) • f₁ + (-p.b) • f₂ - m₃ • p.center f₁ f₂)

theorem tripleCoupling_norm_le (p : PairMass) {m₃ d : ℝ} (hm : 0 ≤ m₃) (hd : 0 < d)
    {x y : Space} (h₁ : d ≤ ‖y + p.l • x‖) (h₂ : d ≤ ‖y + p.r • x‖) :
    ‖tripleCoupling p m₃ x y‖ ≤ (p.total + 2 * m₃) / d ^ 2 := by
  have hF₁ := FiveBodyGlobalMotion.grav_le hd h₁
  have hF₂ := FiveBodyGlobalMotion.grav_le hd h₂
  have hC := p.center_norm hF₁ hF₂
  rw [tripleCoupling, Prod.norm_def]
  apply max_le
  · rw [norm_smul, Real.norm_of_nonneg hm]
    calc
      _ ≤ m₃ * (1 / d ^ 2 + 1 / d ^ 2) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hF₂ hF₁)) hm
      _ = 2 * m₃ / d ^ 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_left p.total_pos.le) (by positivity)
  · calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ (p.a * (1 / d ^ 2) + p.b * (1 / d ^ 2)) + m₃ * (1 / d ^ 2) := by
        apply add_le_add
        · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rwa [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos p.ha,
              mul_le_mul_iff_right₀ p.ha]
          · rwa [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos p.hb,
              mul_le_mul_iff_right₀ p.hb]
        · rw [norm_smul, Real.norm_of_nonneg hm]
          exact mul_le_mul_of_nonneg_left hC hm
      _ ≤ _ := by
        rw [← add_mul, ← add_mul, ← div_eq_mul_one_div, ← PairMass.total]
        gcongr
        linarith

/-- Differences of the internal forces use only the relative position differences.
The individual force arguments must each stay a distance \(d\) from zero. -/
theorem tripleCoupling_variation (p : PairMass) {m₃ d : ℝ} (hm : 0 ≤ m₃) (hd : 0 < d)
    {x y x' y' : Space}
    (hx₁ : d ≤ ‖y + p.l • x‖) (hx₂ : d ≤ ‖y + p.r • x‖)
    (hy₁ : d ≤ ‖y' + p.l • x'‖) (hy₂ : d ≤ ‖y' + p.r • x'‖) :
    ‖tripleCoupling p m₃ x y - tripleCoupling p m₃ x' y'‖ ≤
      (p.total + 2 * m₃) * ((22 / d ^ 3) * (‖x - x'‖ + ‖y - y'‖)) := by
  let G := fun w : ℝ ↦ grav (y + w • x) - grav (y' + w • x')
  let D := (22 / d ^ 3) * (‖x - x'‖ + ‖y - y'‖)
  have hg (w : ℝ) (hw : ‖w‖ ≤ 1) (h₁ : d ≤ ‖y + w • x‖) (h₂ : d ≤ ‖y' + w • x'‖) :
      ‖G w‖ ≤ D := by
    refine (grav_lipschitz_away hd h₂ h₁).trans ?_
    rw [show y + w • x - (y' + w • x') = (y - y') + w • (x - x') by module]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, add_comm ‖x - x'‖]
    exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg (x - x')) hw) _
  have hl : ‖p.l‖ ≤ 1 := by
    rw [PairMass.l, Real.norm_eq_abs, abs_of_nonneg (div_nonneg p.hb.le p.total_pos.le)]
    exact (div_le_one p.total_pos).mpr (by unfold PairMass.total; linarith [p.ha])
  have hr : ‖p.r‖ ≤ 1 := by
    rw [PairMass.r, norm_neg, Real.norm_eq_abs, abs_of_nonneg (div_nonneg p.ha.le p.total_pos.le)]
    exact (div_le_one p.total_pos).mpr (by unfold PairMass.total; linarith [p.hb])
  have hF₁ := hg p.l hl hx₁ hy₁
  have hF₂ := hg p.r hr hx₂ hy₂
  have hZ : 0 ≤ D := by dsimp [D]; positivity
  have hcenter (a b a' b' : Space) : p.center a b - p.center a' b' = p.center (a - a') (b - b') := by
    unfold PairMass.center
    module
  have he : tripleCoupling p m₃ x y - tripleCoupling p m₃ x' y' =
      (m₃ • (G p.r - G p.l), (-p.a) • G p.l + (-p.b) • G p.r -
        m₃ • p.center (G p.l) (G p.r)) := by
    simp only [tripleCoupling, Prod.sub_def, G, ← hcenter]
    congr 1 <;> module
  rw [he, Prod.norm_def]
  change max ‖m₃ • (G p.r - G p.l)‖
    ‖(-p.a) • G p.l + (-p.b) • G p.r - m₃ • p.center (G p.l) (G p.r)‖ ≤
      (p.total + 2 * m₃) * D
  apply max_le
  · rw [norm_smul, Real.norm_of_nonneg hm]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hF₂ hF₁)) hm).trans ?_
    calc
      _ = (2 * m₃) * D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left p.total_pos.le) hZ
  · refine (norm_sub_le _ _).trans ?_
    calc
      _ ≤ (p.a * D + p.b * D) + m₃ * D := by
        apply add_le_add
        · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rwa [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos p.ha,
              mul_le_mul_iff_right₀ p.ha]
          · rwa [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos p.hb,
              mul_le_mul_iff_right₀ p.hb]
        · rw [norm_smul, Real.norm_of_nonneg hm]
          exact mul_le_mul_of_nonneg_left (p.center_norm hF₁ hF₂) hm
      _ ≤ _ := by
        rw [← add_mul, ← add_mul, ← PairMass.total]
        gcongr
        linarith

/-- Three distinct particle labels with the first two designated as the binary. -/
structure TripleLabels where
  first : Label
  second : Label
  third : Label
  first_ne_second : first ≠ second
  first_ne_third : first ≠ third
  second_ne_third : second ≠ third

def TripleLabels.labels (I : TripleLabels) : Finset Label := {I.first, I.second, I.third}

def TripleLabels.pair (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i) : PairMass :=
  ⟨m I.first, m I.second, hm _, hm _⟩

/-- Differential equations for the two relative variables of the triple. All contributions
from its exterior enter through the accelerations of its three individual labels. -/
theorem TripleLabels.relative_dynamics (I : TripleLabels) (m : Label → ℝ)
    (hm : ∀ i, 0 < m i) {Q U : ℝ → Config} {J : Set ℝ} {t : ℝ}
    (ht : t ∈ J) (hr : IsRegularOn m Q U J) :
    let p := I.pair m hm
    let x := fun s ↦ Q s I.second - Q s I.first
    let y := fun s ↦ Q s I.third - p.center (Q s I.first) (Q s I.second)
    let u := fun s ↦ U s I.second - U s I.first
    let v := fun s ↦ U s I.third - p.center (U s I.first) (U s I.second)
    let a := fun i ↦ externalField I.labelsᶜ m (Q t) (Q t i)
    let f := tripleCoupling p (m I.third) (x t) (y t)
    HasDerivAt x (u t) t ∧ HasDerivAt y (v t) t ∧
      HasDerivAt u ((-p.total) • grav (x t) + f.1 + (a I.second - a I.first)) t ∧
      HasDerivAt v (f.2 + (a I.third - p.center (a I.first) (a I.second))) t := by
  dsimp only
  let p := I.pair m hm
  let q₁ := Q t I.first
  let q₂ := Q t I.second
  let q₃ := Q t I.third
  let a := fun i ↦ externalField I.labelsᶜ m (Q t) (Q t i)
  have hq := hasDerivAt_pi.mp (hr t ht).2.1
  have hu := hasDerivAt_pi.mp (hr t ht).2.2
  have h₁ : acceleration m (Q t) I.first =
      p.b • grav (q₂ - q₁) + m I.third • grav (q₃ - q₁) + a I.first := by
    rw [acceleration_partition m (Q t) I.labels]
    simp [externalField, TripleLabels.labels, I.first_ne_second, I.first_ne_third,
      I.second_ne_third, q₁, q₂, q₃, p, TripleLabels.pair, a, FiveBodyGlobalMotion.grav_zero]
  have h₂ : acceleration m (Q t) I.second =
      p.a • grav (q₁ - q₂) + m I.third • grav (q₃ - q₂) + a I.second := by
    rw [acceleration_partition m (Q t) I.labels]
    simp [externalField, TripleLabels.labels, I.first_ne_second, I.first_ne_third,
      I.second_ne_third, q₁, q₂, q₃, p, TripleLabels.pair, a, FiveBodyGlobalMotion.grav_zero]
  have h₃ : acceleration m (Q t) I.third =
      p.a • grav (q₁ - q₃) + p.b • grav (q₂ - q₃) + a I.third := by
    rw [acceleration_partition m (Q t) I.labels]
    simp [externalField, TripleLabels.labels, I.first_ne_second, I.first_ne_third,
      I.second_ne_third, q₁, q₂, q₃, p, TripleLabels.pair, a, FiveBodyGlobalMotion.grav_zero]
  have hneg₁ : grav (q₁ - q₂) = -grav (q₂ - q₁) := by rw [← neg_sub q₂ q₁, grav_neg]
  have hneg₂ : grav (q₁ - q₃) = -grav (q₃ - q₁) := by rw [← neg_sub q₃ q₁, grav_neg]
  have hneg₃ : grav (q₂ - q₃) = -grav (q₃ - q₂) := by rw [← neg_sub q₃ q₂, grav_neg]
  refine ⟨(hq I.second).fun_sub (hq I.first),
    (hq I.third).fun_sub (p.center_deriv (hq I.first) (hq I.second)), ?_, ?_⟩
  · have h := (hu I.second).fun_sub (hu I.first)
    apply h.congr_deriv
    change acceleration m (Q t) I.second - acceleration m (Q t) I.first =
      (-p.total) • grav (q₂ - q₁) + (tripleCoupling p (m I.third) (q₂ - q₁)
        (q₃ - p.center q₁ q₂)).1 + (a I.second - a I.first)
    rw [h₂, h₁, hneg₁]
    simp only [tripleCoupling, p.particle_one, p.particle_two, PairMass.total]
    module
  · have h := (hu I.third).fun_sub (p.center_deriv (hu I.first) (hu I.second))
    apply h.congr_deriv
    change acceleration m (Q t) I.third -
      p.center (acceleration m (Q t) I.first) (acceleration m (Q t) I.second) =
      (tripleCoupling p (m I.third) (q₂ - q₁) (q₃ - p.center q₁ q₂)).2 +
        (a I.third - p.center (a I.first) (a I.second))
    rw [h₁, h₂, h₃, hneg₂, hneg₃]
    simp only [tripleCoupling, p.particle_one, p.particle_two]
    have hl : p.l * p.total = p.b := by unfold PairMass.l; field_simp [p.total_pos.ne']
    have hcancel : p.center (p.b • grav (q₂ - q₁)) (p.a • grav (q₁ - q₂)) = 0 := by
      rw [hneg₁]
      change p.b • grav (q₂ - q₁) + p.l • (p.a • -grav (q₂ - q₁) - p.b • grav (q₂ - q₁)) = 0
      rw [show (p.a • -grav (q₂ - q₁) - p.b • grav (q₂ - q₁)) =
        (-p.total) • grav (q₂ - q₁) by unfold PairMass.total; module]
      rw [smul_smul, mul_neg, hl, neg_smul, add_neg_cancel]
    have hlin (a b c d : Space) : p.center (a + b) (c + d) = p.center a c + p.center b d := by
      unfold PairMass.center
      module
    have hsmul (r : ℝ) (a b : Space) : p.center (r • a) (r • b) = r • p.center a b := by
      unfold PairMass.center
      module
    simp only [hlin, hsmul, hcancel, zero_add, smul_neg, neg_smul]
    abel

end SixBody

