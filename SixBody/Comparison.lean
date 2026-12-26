module

public import SixBody.ForcingBounds
public import SixBody.TripleForces
public import SixBody.Stability

/-!
# Stability of two triple motions at equal binary phase
-/

@[expose] public noncomputable section

namespace SixBody

open Set
open FiveBodyGlobalMotion (Space PairMass)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem op_diff_bound (P Q : E →L[ℝ] F) (f g a b : E) {A K D H J ε : ℝ}
    (hA : 0 ≤ A) (hP : ‖P‖ ≤ A) (hQ : ‖Q‖ ≤ A) (hPQ : ‖P - Q‖ ≤ K * D)
    (hg : ‖g‖ ≤ H) (hfg : ‖f - g‖ ≤ J)
    (ha : ‖a‖ ≤ ε) (hb : ‖b‖ ≤ ε) :
    ‖P (f + a) - Q (g + b)‖ ≤ A * J + K * D * H + 2 * A * ε := by
  have he : P (f + a) - Q (g + b) = (P (f - g) + (P - Q) g) + (P a - Q b) := by
    simp only [map_add, map_sub, sub_apply]
    abel
  have h₁ : ‖P (f - g)‖ ≤ A * J := (P.le_opNorm _).trans
    (mul_le_mul hP hfg (norm_nonneg _) hA)
  have h₂ : ‖(P - Q) g‖ ≤ K * D * H := ((P - Q).le_opNorm _).trans
    (mul_le_mul hPQ hg (norm_nonneg _) ((norm_nonneg _).trans hPQ))
  have h₃ : ‖P a - Q b‖ ≤ A * ε + A * ε := (norm_sub_le _ _).trans
    (add_le_add ((P.le_opNorm _).trans (mul_le_mul hP ha (norm_nonneg _) hA))
      ((Q.le_opNorm _).trans (mul_le_mul hQ hb (norm_nonneg _) hA)))
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
    |>.trans_eq (by ring))

private theorem smul_diff_bound (r s : ℝ) (v w : F) {R U D K : ℝ}
    (hR : 0 ≤ R) (hr : ‖r‖ ≤ R) (hw : ‖w‖ ≤ U)
    (hrs : ‖r - s‖ ≤ K * D) (hvw : ‖v - w‖ ≤ D) :
    ‖r • v - s • w‖ ≤ (R + K * U) * D := by
  rw [show r • v - s • w = r • (v - w) + (r - s) • w by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  refine (add_le_add (mul_le_mul hr hvw (norm_nonneg _) hR)
    (mul_le_mul hrs hw (norm_nonneg _) ((norm_nonneg _).trans hrs))).trans_eq ?_
  ring

open Kepler

/-- Slow chart plus the physical relative velocity of the third member of the triple. -/
abbrev SlowTriple := SlowBinary × Space

/-- Forcing of the slow triple state in eccentric phase, as an operator on the two
relative accelerations. -/
def phaseTripleOperator (z : ForcingInput) (clockRate : ℝ) : Space × Space →L[ℝ] SlowTriple :=
  ((phaseOperator z).comp (ContinuousLinearMap.fst ℝ Space Space)).prod
    (clockRate • ContinuousLinearMap.snd ℝ Space Space)

private theorem phaseTripleOperator_norm {z : ForcingInput} {r B : ℝ}
    (hB : 0 ≤ B) (hz : ‖phaseOperator z‖ ≤ B) (hr : ‖r‖ ≤ B) :
    ‖phaseTripleOperator z r‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro a
  rw [phaseTripleOperator, ContinuousLinearMap.prod_apply, Prod.norm_def]
  apply max_le
  · exact ((phaseOperator z).le_opNorm a.1).trans
      (mul_le_mul hz (norm_fst_le a) (norm_nonneg _) hB)
  · change ‖r • a.2‖ ≤ B * ‖a‖
    rw [norm_smul]
    exact mul_le_mul hr (norm_snd_le a) (norm_nonneg _) hB

private theorem phaseTripleOperator_variation {z w : ForcingInput} {r s B : ℝ}
    (hB : 0 ≤ B) (hzw : ‖phaseOperator z - phaseOperator w‖ ≤ B) (hrs : ‖r - s‖ ≤ B) :
    ‖phaseTripleOperator z r - phaseTripleOperator w s‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro a
  change max ‖(phaseOperator z) a.1 - (phaseOperator w) a.1‖
    ‖r • a.2 - s • a.2‖ ≤ B * ‖a‖
  apply max_le
  · have h := (phaseOperator z - phaseOperator w).le_opNorm a.1
    exact h.trans (mul_le_mul hzw (norm_fst_le a) (norm_nonneg _) hB)
  · rw [← sub_smul, norm_smul]
    exact mul_le_mul hrs (norm_snd_le a) (norm_nonneg _) hB

/-- If the motion is in the chart and the initial data are close at the start of the
phase comparison, a uniform inverse-distance force bound gives long-flight stability.
The exterior contributions are separate errors of size at most \(\varepsilon\). -/
theorem equal_phase_stability (p : PairMass) {m₃ A S R M H K C Sep ε : ℝ}
    (hm₃ : 0 ≤ m₃) (hA : 0 < A) (hS : 0 ≤ S) (hR : 0 ≤ R)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hC : 0 ≤ C) (hSep : 0 < Sep) (hε : 0 ≤ ε)
    {q₁ q₂ : ℝ → SlowTriple} {y₁ y₂ x₁ x₂ : ℝ → Space}
    {z₁ z₂ : ℝ → ForcingInput} {r₁ r₂ : ℝ → ℝ} {a₁ a₂ : ℝ → Space × Space}
    (h : ∀ t ∈ Icc 0 S,
      let d := Sep * (A + t)
      let D := ‖q₁ t - q₂ t‖
      d ≤ ‖y₁ t + p.l • x₁ t‖ ∧ d ≤ ‖y₁ t + p.r • x₁ t‖ ∧
      d ≤ ‖y₂ t + p.l • x₂ t‖ ∧ d ≤ ‖y₂ t + p.r • x₂ t‖ ∧
      ‖r₁ t‖ ≤ R ∧ ‖r₂ t‖ ≤ R ∧ ‖r₁ t - r₂ t‖ ≤ K * D ∧
      ‖(q₂ t).2‖ ≤ C ∧ ‖x₁ t - x₂ t‖ ≤ H * D ∧
      ‖phaseOperator (z₁ t)‖ ≤ M ∧ ‖phaseOperator (z₂ t)‖ ≤ M ∧
      ‖phaseOperator (z₁ t) - phaseOperator (z₂ t)‖ ≤ K * D ∧
      ‖a₁ t‖ ≤ ε ∧ ‖a₂ t‖ ≤ ε)
    (hq₁ : ∀ t ∈ Icc 0 S, HasDerivAt q₁
      (phaseTripleOperator (z₁ t) (r₁ t) (tripleCoupling p m₃ (x₁ t) (y₁ t) + a₁ t)) t)
    (hq₂ : ∀ t ∈ Icc 0 S, HasDerivAt q₂
      (phaseTripleOperator (z₂ t) (r₂ t) (tripleCoupling p m₃ (x₂ t) (y₂ t) + a₂ t)) t)
    (hy₁ : ∀ t ∈ Icc 0 S, HasDerivAt y₁ (r₁ t • (q₁ t).2) t)
    (hy₂ : ∀ t ∈ Icc 0 S, HasDerivAt y₂ (r₂ t • (q₂ t).2) t) :
    let B := max R M
    let k₃ := B * (p.total + 2 * m₃) * (22 / Sep ^ 3)
    let k₂ := K * ((p.total + 2 * m₃) / Sep ^ 2) + H * k₃
    let k := max k₂ k₃
    let g := R + K * C
    1 ≤ A → 2 * k * (1 + g) ≤ A →
    ∀ t ∈ Icc 0 S, ‖q₁ t - q₂ t‖ ≤
      2 * (‖q₁ 0 - q₂ 0‖ + k * ‖y₁ 0 - y₂ 0‖ / A ^ 2 + (2 * B * ε) * S) := by
  dsimp only
  let B := max R M
  let P := p.total + 2 * m₃
  let k₃ := B * P * (22 / Sep ^ 3)
  let k₂ := K * (P / Sep ^ 2) + H * k₃
  let k := max k₂ k₃
  let g := R + K * C
  have hB : 0 ≤ B := hR.trans (le_max_left _ _)
  have hP : 0 ≤ P := add_nonneg p.total_pos.le (by positivity)
  have hk₃ : 0 ≤ k₃ := by dsimp [k₃]; positivity
  have hk : 0 ≤ k := hk₃.trans (le_max_right _ _)
  have hg : 0 ≤ g := by dsimp [g]; positivity
  intro hA₁ hsmall
  apply coupled_stability (D := fun t ↦ q₁ t - q₂ t) (Y := fun t ↦ y₁ t - y₂ t)
    (k := k) (g := g) (ε := 2 * B * ε) hA hS hk hg (by positivity) hsmall
  · exact fun t ht ↦ (hq₁ t ht).fun_sub (hq₂ t ht)
  · exact fun t ht ↦ (hy₁ t ht).fun_sub (hy₂ t ht)
  · intro t ht
    obtain ⟨_, _, _, _, hr₁, _, hr, hv, _, _, _, _, _, _⟩ := h t ht
    refine smul_diff_bound (r₁ t) (r₂ t) (q₁ t).2 (q₂ t).2 hR hr₁ hv hr ?_
    exact norm_snd_le (q₁ t - q₂ t)
  · intro t ht
    obtain ⟨h₁, h₂, h₃, h₄, hr₁, hr₂, hr, _, hx, hz₁, hz₂, hz, ha, hb⟩ := h t ht
    let q := ‖q₁ t - q₂ t‖
    let y := ‖y₁ t - y₂ t‖
    let l := A + t
    have hl : 0 < l := add_pos_of_pos_of_nonneg hA ht.1
    have hl₁ : 1 ≤ l := hA₁.trans (le_add_of_nonneg_right ht.1)
    have hd := mul_pos hSep hl
    have hP₁ := phaseTripleOperator_norm hB (hz₁.trans (le_max_right _ _))
      (hr₁.trans (le_max_left _ _))
    have hP₂ := phaseTripleOperator_norm hB (hz₂.trans (le_max_right _ _))
      (hr₂.trans (le_max_left _ _))
    have hPc := phaseTripleOperator_variation (mul_nonneg hK (norm_nonneg _)) hz hr
    have hbound := tripleCoupling_norm_le p hm₃ hd h₃ h₄
    have hvar := (tripleCoupling_variation p hm₃ hd h₁ h₂ h₃ h₄).trans
      (mul_le_mul_of_nonneg_left (add_le_add hx le_rfl) (by positivity : 0 ≤ P * (22 / (Sep * l) ^ 3))
        |> fun h ↦ by simpa only [mul_assoc] using h)
    refine (op_diff_bound _ _ _ _ _ _ hB hP₁ hP₂ hPc hbound hvar ha hb).trans ?_
    change B * (P * ((22 / (Sep * l) ^ 3) * (H * q + y))) +
      K * q * (P / (Sep * l) ^ 2) + 2 * B * ε ≤ _
    have hlpow : l⁻¹ ^ 3 ≤ l⁻¹ ^ 2 := by
      rw [pow_succ (l⁻¹) 2]
      exact mul_le_of_le_one_right (sq_nonneg _) (inv_le_one_of_one_le₀ hl₁)
    have he :
        B * (P * ((22 / (Sep * l) ^ 3) * (H * q + y))) + K * q * (P / (Sep * l) ^ 2) =
          k₃ * l⁻¹ ^ 3 * (H * q) + (K * (P / Sep ^ 2)) * l⁻¹ ^ 2 * q +
          k₃ * l⁻¹ ^ 3 * y := by
      unfold k₃
      simp only [mul_pow, div_eq_mul_inv, mul_inv, inv_pow]
      ring
    rw [he]
    have hhi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlpow hk₃)
      (mul_nonneg hH (norm_nonneg (q₁ t - q₂ t)))
    have hsum : k₃ * l⁻¹ ^ 2 * (H * q) + K * (P / Sep ^ 2) * l⁻¹ ^ 2 * q =
        k₂ * l⁻¹ ^ 2 * q := by unfold k₂; ring
    refine (add_le_add_left (add_le_add_left (add_le_add_left hhi _) _) _).trans ?_
    rw [hsum]
    exact add_le_add_left (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
        (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (pow_nonneg (inv_nonneg.mpr hl.le) _)) (norm_nonneg _))) _

end SixBody

