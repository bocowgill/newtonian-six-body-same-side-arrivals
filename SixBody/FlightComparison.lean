module

public import SixBody.ChartBounds
public import SixBody.CoreComparison
public import SixBody.FlightContact

/-!
# Comparing two outgoing motions at macroscopic sample times
-/

@[expose] public noncomputable section

namespace SixBody

open Set Kepler
open FiveBodyGlobalMotion (Space PairMass)

/-- A long relative trajectory can be sampled at equal phase to compare two
physical relative velocities with an error inversely proportional to scale. -/
theorem exists_flight_comparison (p : PairMass) {m₃ c C β A₀ E : ℝ}
    (hm₃ : 0 < m₃) (hc : 0 < c) (hC : 0 < C) (hβ : 0 < β) (hE : 0 ≤ E) :
    ∃ A α : ℝ, A₀ ≤ A ∧ 1 ≤ A ∧ 0 < α ∧
    ∀ E₀ ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ L ≥ (1 : ℝ), A ≤ β * L →
    ∀ X Y : TripleMotion,
      X.Solves p m₃ (Icc A (β * L)) → Y.Solves p m₃ (Icc A (β * L)) →
      X.Elliptic p c C (Icc A (β * L)) → Y.Elliptic p c C (Icc A (β * L)) →
      (∀ W ∈ ({X, Y} : Set TripleMotion), ∀ t ∈ Icc A (β * L),
        c * t ≤ ‖W.y t + p.l • W.x t‖ ∧ c * t ≤ ‖W.y t + p.r • W.x t‖ ∧
        ‖W.exterior t‖ ≤ E / L ^ 2) →
      ‖(X.x A, X.u A) - (Y.x A, Y.u A)‖ ≤ E₀ / L ^ 2 →
      ‖X.y A - Y.y A‖ ≤ E₀ / L ^ 2 → ‖X.v A - Y.v A‖ ≤ E₀ / L ^ 2 →
      ∃ t s : ℝ, t ∈ Icc A (β * L) ∧ s ∈ Icc A (β * L) ∧
        α * L ≤ t ∧ α * L ≤ s ∧
        X.phaseAt p A t = (Real.sqrt (2 * c) / C) * (β * L - A) ∧
        Y.phaseAt p A s = (Real.sqrt (2 * c) / C) * (β * L - A) ∧
        ‖(X.u t, X.v t) - (Y.u s, Y.v s)‖ ≤ B / L := by
  obtain ⟨R, M, H, K, K₀, hR, _, hH, hK, hK₀, hChart, hInit⟩ := exists_chartBounds p hc hC
  let rmin := Real.sqrt (2 * c) / C
  let rmax := Real.sqrt (2 * (p.total / c)) / c
  let Sep := c * min 1 rmax⁻¹
  let W := max R M
  let k₃ := W * (p.total + 2 * m₃) * (22 / Sep ^ 3)
  let k₂ := K * ((p.total + 2 * m₃) / Sep ^ 2) + H * k₃
  let k := max k₂ k₃
  let g := R + K * (2 * C)
  let A := max (max 1 A₀) (2 * k * (1 + g))
  let α := min 1 (rmin / rmax) * β
  have hmin : 0 < rmin := div_pos (Real.sqrt_pos_of_pos (by positivity)) hC
  have hmax : 0 < rmax := div_pos (Real.sqrt_pos_of_pos (by positivity [p.total_pos])) hc
  have hSep : 0 < Sep := mul_pos hc (lt_min zero_lt_one (inv_pos.mpr hmax))
  have hW : 0 ≤ W := hR.trans (le_max_left _ _)
  have hk₃ : 0 ≤ k₃ := by dsimp [k₃]; positivity [p.total_pos]
  have hk : 0 ≤ k := hk₃.trans (le_max_right _ _)
  have hA₁ : 1 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hA : 0 < A := zero_lt_one.trans_le hA₁
  have hsmall : 2 * k * (1 + g) ≤ A := le_max_right _ _
  have hα : 0 < α := mul_pos (lt_min zero_lt_one (div_pos hmin hmax)) hβ
  refine ⟨A, α, (le_max_right _ _).trans (le_max_left _ _), hA₁, hα, ?_⟩
  intro E₀ hE₀
  let D₀ := max K₀ 1 * E₀
  let B := max H 1 * (2 * (D₀ + k * E₀ / A ^ 2 + 2 * W * E * (rmin * β)))
  have hD₀ : 0 ≤ D₀ := mul_nonneg (hK₀.trans (le_max_left _ _)) hE₀
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro L hL hAL X Y hSX hSY hEX hEY hAcc hInitXY hInitY hInitV
  let T := β * L
  let θ := rmin * (T - A)
  obtain ⟨cx, hx₀, hxD, hxB, hxPhase⟩ := X.exists_clock p hc hC hAL hSX hEX
  obtain ⟨cy, hy₀, hyD, hyB, hyPhase⟩ := Y.exists_clock p hc hC hAL hSY hEY
  have hθ : 0 ≤ θ := mul_nonneg hmin.le (sub_nonneg.mpr hAL)
  have hTx : θ ≤ cx T := by simpa only [hx₀, sub_zero] using (hxB A T hAL).1
  have hTy : θ ≤ cy T := by simpa only [hy₀, sub_zero] using (hyB A T hAL).1
  have hcx η (hη : η ∈ Icc 0 θ) := clock_inverse_bounds hx₀ hxB ⟨hη.1, hη.2.trans hTx⟩
  have hcy η (hη : η ∈ Icc 0 θ) := clock_inverse_bounds hy₀ hyB ⟨hη.1, hη.2.trans hTy⟩
  have hA' (clock : ℝ ≃o ℝ) (h : clock A = 0) : clock.symm 0 = A := by
    rw [← h, OrderIso.symm_apply_apply]
  have hSepTime {η t : ℝ} (hη : 0 ≤ η) (ht : η ≤ rmax * (t - A)) :
      Sep * (A + η) ≤ c * t := by
    have hx : η * rmax⁻¹ ≤ t - A := by
      rw [← div_eq_mul_inv, div_le_iff₀ hmax, mul_comm]
      exact ht
    have ha₁ := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) rmax⁻¹) hA.le
    have ha₂ := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) rmax⁻¹) hη
    have h := add_le_add ha₁ (ha₂.trans hx)
    unfold Sep
    rw [mul_assoc, mul_add, mul_comm (min _ _) η]
    exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) hc.le
  have hSample {t : ℝ} (ht : θ ≤ rmax * (t - A)) : α * L ≤ t := by
    let r := rmin / rmax
    have he : r * (T - A) ≤ t - A := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hmax, mul_comm (t - A)]
      exact ht
    have hr₁ := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) r) hA.le
    have hr₂ := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) r) (sub_nonneg.mpr hAL)
    have h := add_le_add hr₁ (hr₂.trans he)
    have hst : min 1 r * T ≤ t := by linarith only [h, mul_add (min 1 r) A (T - A)]
    exact (mul_assoc (min 1 r) β L).le.trans hst
  let q₁ := X.slow p cx
  let q₂ := Y.slow p cy
  have hDiff := equal_phase_stability p (m₃ := m₃) (A := A) (S := θ)
    (R := R) (M := M) (H := H) (K := K) (C := 2 * C) (Sep := Sep) (ε := E / L ^ 2)
    (q₁ := q₁) (q₂ := q₂)
    (x₁ := fun η ↦ X.x (cx.symm η)) (x₂ := fun η ↦ Y.x (cy.symm η))
    (y₁ := fun η ↦ X.y (cx.symm η)) (y₂ := fun η ↦ Y.y (cy.symm η))
    (a₁ := fun η ↦ X.exterior (cx.symm η)) (a₂ := fun η ↦ Y.exterior (cy.symm η))
    (z₁ := X.parameters p cx) (z₂ := Y.parameters p cy)
    (r₁ := X.inverseRate p cx) (r₂ := Y.inverseRate p cy)
    hm₃.le hA hθ hR hH hK (by positivity) hSep (by positivity)
  have hD₁ η (hη : η ∈ Icc 0 θ) :=
    X.phase_dynamics p hc hSX hEX (hcx η hη).1 (hxD _ (hcx η hη).1)
  have hD₂ η (hη : η ∈ Icc 0 θ) :=
    Y.phase_dynamics p hc hSY hEY (hcy η hη).1 (hyD _ (hcy η hη).1)
  have hEstimate := hDiff (fun η hη ↦ by
    obtain ⟨h1, h2, h3, hx, _, h4, h5, h6⟩ := hChart X Y cx cy _ _ η hEX hEY
      (hcx η hη).1 (hcy η hη).1
    obtain ⟨hx1, hx2, hx3⟩ := hAcc X (by simp) _ (hcx η hη).1
    obtain ⟨hy1, hy2, hy3⟩ := hAcc Y (by simp) _ (hcy η hη).1
    have hx' := hSepTime hη.1 (hcx η hη).2.2
    have hy := hSepTime hη.1 (hcy η hη).2.2
    exact ⟨hx'.trans hx1, hx'.trans hx2, hy.trans hy1, hy.trans hy2, h1, h2, h3,
      (hEY _ (hcy η hη).1).2.2.2, hx, h4, h5, h6, hx3, hy3⟩)
    (fun η hη ↦ (hD₁ η hη).1) (fun η hη ↦ (hD₂ η hη).1)
    (fun η hη ↦ (hD₁ η hη).2) (fun η hη ↦ (hD₂ η hη).2)
    hA₁ hsmall θ (right_mem_Icc.mpr hθ)
  let t := cx.symm θ
  let s := cy.symm θ
  have ht := (hcx θ ⟨hθ, le_rfl⟩).1
  have hs := (hcy θ ⟨hθ, le_rfl⟩).1
  refine ⟨t, s, ht, hs, hSample (hcx θ ⟨hθ, le_rfl⟩).2.2,
    hSample (hcy θ ⟨hθ, le_rfl⟩).2.2, ?_, ?_, ?_⟩
  · exact (hxPhase t ht).trans (cx.apply_symm_apply θ)
  · exact (hyPhase s hs).trans (cy.apply_symm_apply θ)
  · have hXA := hEX A (left_mem_Icc.mpr hAL)
    have hYA := hEY A (left_mem_Icc.mpr hAL)
    have hNorm {x u : Space} (hx : ‖x‖ ≤ C) (hu : ‖u‖ ≤ 2 * C) : ‖(x, u)‖ ≤ 2 * C := by
      rw [Prod.norm_def]
      exact max_le (hx.trans (by linarith)) hu
    have hInitial : ‖q₁ 0 - q₂ 0‖ ≤ D₀ / L ^ 2 := by
      unfold q₁ q₂ TripleMotion.slow
      rw [hA' cx hx₀, hA' cy hy₀]
      change max ‖slowBinary p.total 0 (X.x A) (X.u A) - slowBinary p.total 0 (Y.x A) (Y.u A)‖
        ‖X.v A - Y.v A‖ ≤ D₀ / L ^ 2
      have hden : 0 ≤ E₀ / L ^ 2 := by positivity
      have hmaxK : 1 ≤ max K₀ 1 := le_max_right _ _
      apply max_le
      · refine (hInit _ _ (hNorm hXA.1.2 hXA.2.2.1) (hNorm hYA.1.2 hYA.2.2.1)
          hXA.1.1 hYA.1.1 hXA.2.1 hYA.2.1).trans ?_
        exact (mul_le_mul (le_max_left _ _) hInitXY (norm_nonneg _) (hK₀.trans (le_max_left _ _)))
          |>.trans_eq (by unfold D₀; rw [mul_div_assoc])
      · refine hInitV.trans ?_
        simpa only [D₀, mul_div_assoc, one_mul] using mul_le_mul_of_nonneg_right hmaxK hden
    have hInitialY : ‖X.y (cx.symm 0) - Y.y (cy.symm 0)‖ ≤ E₀ / L ^ 2 := by
      rwa [hA' cx hx₀, hA' cy hy₀]
    have hLarge : 0 < L := zero_lt_one.trans_le hL
    have hSQ : L ≤ L ^ 2 := by nlinarith
    have hθL : θ ≤ (rmin * β) * L := by
      dsimp [θ, T]
      calc
        _ ≤ rmin * (β * L) := mul_le_mul_of_nonneg_left (sub_le_self _ hA.le) hmin.le
        _ = _ := by ring
    have hVbound : ‖q₁ θ - q₂ θ‖ ≤ 2 * (D₀ + k * E₀ / A ^ 2 + 2 * W * E * (rmin * β)) / L := by
      refine hEstimate.trans ?_
      change 2 * (‖q₁ 0 - q₂ 0‖ + k * ‖X.y (cx.symm 0) - Y.y (cy.symm 0)‖ / A ^ 2 +
        (2 * W * (E / L ^ 2)) * θ) ≤ _
      have hD₁ := hInitial.trans (div_le_div_of_nonneg_left hD₀ hLarge hSQ)
      have hD₂ := hInitialY.trans (div_le_div_of_nonneg_left hE₀ hLarge hSQ)
      calc
        _ ≤ 2 * (D₀ / L + k * (E₀ / L) / A ^ 2 + (2 * W * (E / L ^ 2)) * ((rmin * β) * L)) := by
          gcongr
        _ = _ := by field_simp
    have hU := (hChart X Y cx cy _ _ θ hEX hEY ht hs).2.2.2.2.1
    rw [Prod.norm_def, max_le_iff]
    have hCoeff : 0 ≤ max H 1 := le_trans zero_le_one (le_max_right H 1)
    have hMain : max H 1 * ‖q₁ θ - q₂ θ‖ ≤ B / L :=
      (mul_le_mul_of_nonneg_left hVbound hCoeff).trans_eq (by unfold B; ring)
    constructor
    · exact hU.trans ((mul_le_mul_of_nonneg_right (le_max_left H 1) (norm_nonneg _)).trans hMain)
    · have hV : ‖X.v t - Y.v s‖ ≤ ‖q₁ θ - q₂ θ‖ := norm_snd_le (q₁ θ - q₂ θ)
      exact hV.trans ((le_mul_of_one_le_left (norm_nonneg _) (le_max_right H 1)).trans hMain)

end SixBody

