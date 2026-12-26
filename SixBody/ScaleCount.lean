module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Tactic

/-!
# Scale summation for the two-sided estimate
-/

@[expose] public section

namespace SixBody

open Filter MeasureTheory Set
open scoped ENNReal

/-- Algebraic scaling in the large exterior-action regime. The symbol \(D\) can carry the
logarithmic loss due to extrapolation. -/
theorem large_exterior_budget {V L D H : ℝ} (hV : 0 < V) (hL : 0 < L)
    (hLT : L ≤ H * V ^ 3) :
    V ^ 3 * ((V⁻¹) ^ 6 * (L / V) ^ 7 * (D / L) ^ 4) ≤ H ^ 3 * D ^ 4 / V := by
  calc
    _ = L ^ 3 * D ^ 4 / V ^ 10 := by field_simp
    _ ≤ (H * V ^ 3) ^ 3 * D ^ 4 / V ^ 10 := by gcongr
    _ = _ := by field_simp

/-- Algebraic scaling when the exterior action is at most one. -/
theorem small_exterior_budget {V L : ℝ} (hV : 0 < V) (hL : 0 ≤ L) (hLV : L ≤ V) :
    V ^ 3 * ((V⁻¹) ^ 6 * (L / V) ^ 9) ≤ (V⁻¹) ^ 3 := by
  have hpow : (L / V) ^ 9 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hV).mpr hLV)
  calc
    _ ≤ V ^ 3 * ((V⁻¹) ^ 6 * 1) := by gcongr
    _ = _ := by field_simp

/-- The dyadic occupation bounds are summable, including the extra factor counting allowed
distance scales. The statement applies to outer measure. -/
theorem null_of_dyadic_estimates {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {S : ℕ → Set X} {C : ℝ}
    (h : ∀ n, μ (S n) ≤ ENNReal.ofReal (C * ((n : ℝ) + 1) ^ 5 * (1 / 2 : ℝ) ^ n)) :
    μ {z | ∃ᶠ n in atTop, z ∈ S n} = 0 := by
  have hbase : Summable (fun n : ℕ ↦ (n : ℝ) ^ 5 * (1 / 2 : ℝ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 5 (by norm_num)
  have htail := (summable_nat_add_iff 1).mpr hbase
  have hsum : Summable (fun n : ℕ ↦ C * ((n : ℝ) + 1) ^ 5 * (1 / 2 : ℝ) ^ n) := by
    convert htail.mul_left (2 * C) using 1
    ext n
    push_cast
    rw [pow_succ]
    ring
  exact measure_setOfPred_frequently_eq_zero <|
    ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (tsum_le_tsum h)

/-- Summing over at most \(K(n+1)\) distance scales preserves summability of the speed
scale bound. -/
theorem null_of_two_dyadic_scales {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {S : ℕ → ℕ → Set X} {C : ℝ} {K : ℕ}
    (h : ∀ n k, k < K * (n + 1) →
      μ (S n k) ≤ ENNReal.ofReal (C * ((n : ℝ) + 1) ^ 4 * (1 / 2 : ℝ) ^ n)) :
    μ {z | ∃ᶠ n in atTop, ∃ k < K * (n + 1), z ∈ S n k} = 0 := by
  let T (n : ℕ) := ⋃ k ∈ Finset.range (K * (n + 1)), S n k
  have hset : {z | ∃ᶠ n in atTop, ∃ k < K * (n + 1), z ∈ S n k} =
      {z | ∃ᶠ n in atTop, z ∈ T n} := by
    ext z
    simp only [T, mem_ofPred_eq, mem_iUnion, Finset.mem_range, exists_prop]
  rw [hset]
  refine null_of_dyadic_estimates μ (C := (K : ℝ) * C) fun n ↦ ?_
  calc
    μ (T n) ≤ ∑ k ∈ Finset.range (K * (n + 1)), μ (S n k) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ Finset.range (K * (n + 1)),
        ENNReal.ofReal (C * ((n : ℝ) + 1) ^ 4 * (1 / 2 : ℝ) ^ n) :=
      Finset.sum_le_sum fun k hk ↦ h n k (Finset.mem_range.mp hk)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      push_cast
      congr 1
      ring

end SixBody
