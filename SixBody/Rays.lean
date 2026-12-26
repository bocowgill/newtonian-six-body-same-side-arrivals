module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import FiveBodyGlobalMotion.Slicing

/-!
# Two signed ray constraints
-/

@[expose] public section

namespace SixBody

open MeasureTheory Set
open scoped ENNReal

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed radius-\(d\) tube around the segment from \(b\) to \(b+w\). -/
def tube (b w : E) (d : ℝ) : Set E :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, ‖x - (b + t • w)‖ ≤ d}

/-- Opposite signed position tests on the same edge constrain its velocity to a segment tube. -/
theorem mem_velocity_tube_of_two_tests {x p u v : E} {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (hPlus : ‖x + a • (p + u)‖ ≤ d) (hMinus : ‖x - b • (p + v)‖ ≤ d) :
    p ∈ tube (-v) (v - u) (2 * d / (a + b)) := by
  refine ⟨a / (a + b), ⟨div_nonneg ha hab.le, (div_le_one hab).mpr (by linarith)⟩, ?_⟩
  have hvec :
      (a + b) • (p - (-v + (a / (a + b)) • (v - u))) =
        (x + a • (p + u)) - (x - b • (p + v)) := by
    have hs : (a + b) * (a / (a + b)) = a := by field_simp
    simp only [smul_sub, smul_add, smul_smul, hs]
    module
  apply (le_div_iff₀ hab).mpr
  calc
    ‖p - (-v + (a / (a + b)) • (v - u))‖ * (a + b) =
        ‖(a + b) • (p - (-v + (a / (a + b)) • (v - u)))‖ := by
      rw [norm_smul, Real.norm_of_nonneg hab.le, mul_comm]
    _ ≤ 2 * d := by
      rw [hvec]
      exact (norm_sub_le _ _).trans (by linarith)

/-- A segment tube is covered by equally spaced balls. 
The cover works for tubes described using arbitrary real parameters. -/
theorem tube_subset_grid {b w : E} {d : ℝ} {N : ℕ} (hN : 0 < N) :
    tube b w d ⊆
      ⋃ k ∈ Finset.range (N + 1),
        Metric.closedBall (b + ((k : ℝ) / N) • w) (d + ‖w‖ / N) := by
  rintro x ⟨t, ht, hx⟩
  let k : ℕ := ⌊(N : ℝ) * t⌋₊
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hfl : (k : ℝ) ≤ (N : ℝ) * t := Nat.floor_le (mul_nonneg hNr.le ht.1)
  have hfr : (N : ℝ) * t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk : k ≤ N := by
    have h : (k : ℝ) ≤ (N : ℝ) := hfl.trans (mul_le_of_le_one_right hNr.le ht.2)
    exact_mod_cast h
  refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), ?_⟩
  have hpar₀ : (k : ℝ) / N ≤ t := (div_le_iff₀ hNr).mpr (by linarith only [hfl])
  have hpar₁ : t - (k : ℝ) / N ≤ 1 / N := by
    apply (le_div_iff₀ hNr).mpr
    rw [sub_mul, div_mul_cancel₀ _ hNr.ne']
    linarith only [hfr, mul_comm (N : ℝ) t]
  rw [Metric.mem_closedBall, dist_eq_norm]
  calc
    ‖x - (b + ((k : ℝ) / N) • w)‖ ≤
        ‖x - (b + t • w)‖ + ‖(t - (k : ℝ) / N) • w‖ := by
      convert norm_add_le (x - (b + t • w)) ((t - (k : ℝ) / N) • w) using 2
      module
    _ ≤ d + ‖w‖ / N := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hpar₀), div_eq_mul_inv ‖w‖]
      exact add_le_add hx (by simpa [one_div, mul_comm] using
        mul_le_mul_of_nonneg_right hpar₁ (norm_nonneg w))

end NormedSpace

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Three-dimensional volume of a ray tube is bounded by that of its grid cover. -/
theorem volume_tube_le {b w : E3} {d : ℝ} {N : ℕ} (hN : 0 < N) :
    volume (tube b w d) ≤ (N + 1 : ℕ) *
      ((ENNReal.ofReal (d + ‖w‖ / N)) ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
  refine (measure_mono (tube_subset_grid hN)).trans ?_
  refine (measure_biUnion_finset_le _ _).trans ?_
  simp [EuclideanSpace.volume_closedBall_fin_three, nsmul_eq_mul]

/-- A bounded segment in three dimensions has tube volume quadratic in the radius. -/
theorem volume_tube_le_quadratic {b w : E3} {d M : ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hM : ‖w‖ ≤ M) :
    volume (tube b w d) ≤ ENNReal.ofReal (4 * Real.pi * (1 + M) ^ 3 * d ^ 2) := by
  let N := ⌈(1 / d : ℝ)⌉₊
  have hM₀ : 0 ≤ M := (norm_nonneg w).trans hM
  have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hInv : 1 / (N : ℝ) ≤ d := by
    have h := Nat.le_ceil (1 / d)
    apply (div_le_iff₀ hNr).mpr
    linarith only [(div_le_iff₀ hd).mp h, mul_comm (N : ℝ) d]
  have hr : d + ‖w‖ / N ≤ (1 + M) * d := by
    rw [div_eq_mul_one_div, add_mul, one_mul]
    exact add_le_add_right (mul_le_mul hM hInv (by positivity) hM₀) _
  refine (volume_tube_le hN).trans ?_
  have hCount : (N : ℝ) + 1 ≤ 3 / d := by
    have hLt : (N : ℝ) < 1 / d + 1 := Nat.ceil_lt_add_one (by positivity)
    have hOne : 1 ≤ 1 / d := (le_div_iff₀ hd).mpr (by simpa using hd₁)
    rw [div_eq_mul_one_div (3 : ℝ)]
    linarith
  calc
    _ ≤ ENNReal.ofReal (3 / d) *
        (ENNReal.ofReal ((1 + M) * d) ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
      refine mul_le_mul' ?_ (mul_le_mul' (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hr) _) le_rfl)
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hCount)
    _ = _ := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp

/-- A single signed contact confines position to a segment tube at fixed velocity. -/
theorem mem_position_tube_of_test {x p u : E3} {a C d : ℝ}
    (hC : 0 < C) (ha : a ∈ Icc (0 : ℝ) C) (h : ‖x + a • (p + u)‖ ≤ d) :
    x ∈ tube 0 ((-C) • (p + u)) d := by
  refine ⟨a / C, ⟨div_nonneg ha.1 hC.le, (div_le_one hC).mpr ha.2⟩, ?_⟩
  rw [zero_add, smul_smul, mul_neg, div_mul_cancel₀ _ hC.ne', neg_smul, sub_neg_eq_add]
  exact h

/-- A tube around a closed segment in three dimensions is compact. -/
theorem isCompact_tube (b w : E3) (d : ℝ) : IsCompact (tube b w d) := by
  let f : ℝ × E3 → E3 := fun p ↦ b + p.1 • w + p.2
  have hf : Continuous f := by unfold f; fun_prop
  have hrepr : tube b w d = f '' (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : E3) d) := by
    ext x
    constructor
    · rintro ⟨t, ht, hx⟩
      refine ⟨(t, x - (b + t • w)), ⟨ht, ?_⟩, ?_⟩
      · simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      · simp [f]
    · rintro ⟨⟨t, w'⟩, ⟨ht, hw'⟩, rfl⟩
      exact ⟨t, ht, by simpa [f, Metric.mem_closedBall, dist_eq_norm] using hw'⟩
  rw [hrepr]
  exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image hf

/-- Two contacts involving the same edge give a fourth-power volume saving in three dimensions.
The first coordinate of \(S\) is velocity and the second is position. -/
theorem same_edge_volume {S : Set (E3 × E3)} (hS : MeasurableSet S)
    {u v : E3} {c C d M : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hd : 0 < d) (hd₁ : d ≤ 1) (hdc : d / c ≤ 1) (hM : 0 ≤ M)
    (h : ∀ p x, (p, x) ∈ S → ‖p + u‖ ≤ M ∧
      ∃ a ∈ Icc c C, ∃ b ∈ Icc c C,
      ‖x + a • (p + u)‖ ≤ d ∧ ‖x - b • (p + v)‖ ≤ d) :
    volume S ≤ ENNReal.ofReal
      ((4 * Real.pi * (1 + ‖v - u‖) ^ 3 * (d / c) ^ 2) *
        (4 * Real.pi * (1 + C * M) ^ 3 * d ^ 2)) := by
  let A := tube (-v) (v - u) (d / c)
  have hA : MeasurableSet A := (isCompact_tube _ _ _).measurableSet
  apply FiveBodyGlobalMotion.slice_bound hS hA (by positivity) (by positivity)
    (volume_tube_le_quadratic (div_pos hd hc) hdc le_rfl)
  · intro p x hp
    obtain ⟨_, a, ha, b, hb, hf, hr⟩ := h p x hp
    rcases mem_velocity_tube_of_two_tests (hc.le.trans ha.1) (hc.le.trans hb.1)
      (by linarith [ha.1, hb.1]) hf hr with ⟨t, ht, hdist⟩
    refine ⟨t, ht, hdist.trans ?_⟩
    apply (div_le_div_iff₀ (by linarith [ha.1, hb.1]) hc).mpr
    nlinarith [ha.1, hb.1]
  · intro p _
    by_cases hs : (Prod.mk p ⁻¹' S).Nonempty
    · obtain ⟨x, hx⟩ := hs
      have hbound := (h p x hx).1
      refine (measure_mono (t := tube 0 ((-C) • (p + u)) d) ?_).trans
        (volume_tube_le_quadratic hd hd₁ ?_)
      · intro y hy
        obtain ⟨_, a, ha, _, _, hf, _⟩ := h p y hy
        exact mem_position_tube_of_test hC ⟨hc.le.trans ha.1, ha.2⟩ hf
      · rw [norm_smul, norm_neg, Real.norm_of_nonneg hC.le]
        exact mul_le_mul_of_nonneg_left hbound hC.le
    · rw [Set.not_nonempty_iff_eq_empty.mp hs, measure_empty]
      exact zero_le

end SixBody
