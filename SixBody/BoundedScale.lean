module

public import SixBody.PhysicalBounds
public import SixBody.ScaleCount

/-!
# Direct phase-volume estimate for encounters with bounded normalized length
-/

@[expose] public noncomputable section

namespace SixBody

open Set MeasureTheory Metric Filter
open scoped ENNReal

def boundedScalePhase (A r B : ℝ) : Set Phase :=
  {z | ‖z.1 0‖ ≤ A ∧ (∀ i : Fin 5, ‖z.1 i.succ - z.1 0‖ ≤ r) ∧
    ∀ i : Label, ‖z.2 i‖ ≤ B}

theorem isClosed_boundedScalePhase (A r B : ℝ) : IsClosed (boundedScalePhase A r B) := by
  have hq : IsClosed {z : Phase | ∀ i : Fin 5, ‖z.1 i.succ - z.1 0‖ ≤ r} := by
    convert isClosed_iInter (fun i : Fin 5 ↦
      isClosed_le (by fun_prop : Continuous (fun z : Phase ↦ ‖z.1 i.succ - z.1 0‖)) (continuous_const (y := r))) using 1
    ext z
    simp
  have hu : IsClosed {z : Phase | ∀ i : Label, ‖z.2 i‖ ≤ B} := by
    convert isClosed_iInter (fun i : Label ↦
      isClosed_le (by fun_prop : Continuous (fun z : Phase ↦ ‖z.2 i‖)) (continuous_const (y := B))) using 1
    ext z
    simp
  exact (isClosed_le (by fun_prop : Continuous (fun z : Phase ↦ ‖z.1 0‖)) continuous_const).inter
    (hq.inter hu)

private theorem normBall_volume {r : ℝ} (hr : 0 ≤ r) (x : Space) :
    volume (closedBall x r) ≤ ENNReal.ofReal (8 * r ^ 3) := by
  rw [EuclideanSpace.volume_closedBall_fin_three, ← EuclideanSpace.volume_closedBall_fin_three (0 : Space)]
  exact FiveBodyGlobalMotion.volume_bounded hr _ fun p hp ↦ by
    simpa only [mem_closedBall, dist_zero_right] using hp

private theorem positionsBox_volume {A r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) :
    volume {q : Config | ‖q 0‖ ≤ A ∧ ∀ i : Fin 5, ‖q i.succ - q 0‖ ≤ r} ≤
      ENNReal.ofReal ((8 * A ^ 3) * (8 * r ^ 3) ^ 5) := by
  let S : Set (Space × (Fin 5 → Space)) :=
    {z | ‖z.1‖ ≤ A ∧ ∀ i : Fin 5, ‖z.2 i - z.1‖ ≤ r}
  have hS : MeasurableSet S := by
    have h₁ : IsClosed {z : Space × (Fin 5 → Space) | ‖z.1‖ ≤ A} :=
      isClosed_le continuous_fst.norm continuous_const
    have h₂ : IsClosed {z : Space × (Fin 5 → Space) | ∀ i : Fin 5, ‖z.2 i - z.1‖ ≤ r} := by
      convert isClosed_iInter (fun i : Fin 5 ↦
        isClosed_le (by fun_prop : Continuous (fun z : Space × (Fin 5 → Space) ↦ ‖z.2 i - z.1‖))
          (continuous_const (y := r))) using 1
      ext z
      simp
    exact (h₁.inter h₂).measurableSet
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Label ↦ Space) 0
  have he := volume_preserving_piFinSuccAbove (fun _ : Label ↦ Space) 0
  have hpre : {q : Config | ‖q 0‖ ≤ A ∧ ∀ i : Fin 5, ‖q i.succ - q 0‖ ≤ r} = e ⁻¹' S := by
    ext x
    simp [S, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Fin.tail]
  rw [hpre, he.measure_preimage hS.nullMeasurableSet]
  refine FiveBodyGlobalMotion.slice_bound hS measurableSet_closedBall (by positivity)
    (by positivity) (normBall_volume hA 0) ?_ ?_
  · exact fun x _ hx ↦ by simpa only [mem_closedBall, dist_zero_right] using hx.1
  · intro x hx
    have hsub : Prod.mk x ⁻¹' S ⊆ Set.pi univ (fun _ : Fin 5 ↦ closedBall x r) := by
      intro y hy
      exact fun i _ ↦ by simpa only [mem_closedBall, dist_eq_norm] using hy.2 i
    refine (measure_mono hsub).trans ?_
    rw [volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left' (normBall_volume hr x) _

theorem boundedScalePhase_volume {A r B : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) (hB : 0 ≤ B) :
    volume (boundedScalePhase A r B) ≤
      ENNReal.ofReal ((8 * A ^ 3) * (8 * r ^ 3) ^ 5 * (8 * B ^ 3) ^ 6) := by
  let X : Set Config := {q | ‖q 0‖ ≤ A ∧ ∀ i : Fin 5, ‖q i.succ - q 0‖ ≤ r}
  let Y : Set Config := Set.pi univ (fun _ ↦ closedBall 0 B)
  have he : boundedScalePhase A r B = X ×ˢ Y := by
    ext z
    simp [boundedScalePhase, X, Y, and_assoc]
  have hY : volume Y ≤ ENNReal.ofReal ((8 * B ^ 3) ^ 6) := by
    dsimp [Y]
    rw [volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left' (normBall_volume hB 0) _
  rw [he, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (positionsBox_volume hA hr) hY

theorem boundedScalePhase_dyadic_volume {A R B : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (n : ℕ) :
    let W := (2 : ℝ) ^ n
    volume (boundedScalePhase A (R / W ^ 2) (B * W)) ≤
      ENNReal.ofReal ((8 * A ^ 3) * (8 * R ^ 3) ^ 5 * (8 * B ^ 3) ^ 6 * W⁻¹ ^ 12) := by
  dsimp only
  let W := (2 : ℝ) ^ n
  change volume (boundedScalePhase A (R / W ^ 2) (B * W)) ≤ _
  have hW : 0 < W := by dsimp [W]; positivity
  refine (boundedScalePhase_volume hA (by positivity) (by positivity)).trans_eq ?_
  congr 1
  change _ = (8 * A ^ 3) * (8 * R ^ 3) ^ 5 * (8 * B ^ 3) ^ 6 * W⁻¹ ^ 12
  field_simp

/-- A bounded length encounter spends a dyadic time interval in the direct box. -/
theorem boundedScale_interval {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    {T c C s₀ V R Λ A : ℝ} {z : Phase} {n : ℕ}
    (hC : 1 ≤ C) (h₀ : 2 ≤ s₀) (hΛ : 1 ≤ Λ) (hScale : V ^ 2 * R ≤ Λ)
    (hW : (2 : ℝ) ^ n ≤ V) (hVW : V < 2 * (2 : ℝ) ^ n)
    (h : HasEncounter m T c C s₀ V R z)
    (hCons : ∀ (q v : ℝ → Config) (τ : ℝ), τ ≤ T → (q 0, v 0) = z →
      IsRegularOn m q v (Icc 0 τ) → ∀ t ∈ Icc 0 τ, (q t, v t) ∈ conservedRegion m A) :
    let W := (2 : ℝ) ^ n
    let R₀ := C * (Λ + 2)
    ∃ (q v : ℝ → Config) (t τ : ℝ),
      τ ∈ Icc 0 T ∧ Icc t (t + W⁻¹ ^ 3 / 8) ⊆ Icc 0 τ ∧
      IsRegularOn m q v (Icc 0 τ) ∧ (q 0, v 0) = z ∧
      ∀ s ∈ Icc t (t + W⁻¹ ^ 3 / 8), (q s, v s) ∈ boundedScalePhase (A + R₀) (R₀ / W ^ 2) (2 * C * W) := by
  obtain ⟨q, v, t₀, D, f, b, hV, hL, _, hleft, hright, hinit, hreg, _, hf, hb⟩ :=
    encounter_normalized_data h₀ h
  let τ := t₀ + f.endpoint / V ^ 3
  let W := (2 : ℝ) ^ n
  let Δ := W⁻¹ ^ 3 / 8
  let R₀ := C * (Λ + 2)
  let Q := fun s ↦ V ^ 2 • q (t₀ + s / V ^ 3)
  let U := fun s ↦ V⁻¹ • v (t₀ + s / V ^ 3)
  have hW' : 0 < W := by positivity
  have hWp : 1 ≤ W := one_le_pow₀ (by norm_num)
  have hV' : 0 < V := by linarith
  have hVp : 0 < V ^ 3 := by positivity
  have hF := hf.admissible.2.2.1
  have hB := hb.admissible.2.2.1
  have ht₀ : 0 ≤ t₀ := by linarith [div_nonneg (show 0 ≤ b.endpoint by linarith) hVp.le]
  have hp : V ^ 3 ≤ (2 * W) ^ 3 := pow_le_pow_left₀ hV'.le hVW.le 3
  have hΔ : Δ ≤ 1 / V ^ 3 := calc
    _ = 1 / (2 * W) ^ 3 := by dsimp [Δ]; field_simp; norm_num
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hVp hp
  have hf1 : 1 ≤ f.endpoint := by linarith
  have htτ : t₀ + Δ ≤ τ := by
    exact add_le_add_right (hΔ.trans (div_le_div_of_nonneg_right hf1 hVp.le)) _
  have hτ₀ : 0 ≤ τ := (add_nonneg ht₀ (by positivity : 0 ≤ Δ)).trans htτ
  refine ⟨q, v, t₀, τ, ⟨hτ₀, hright⟩, Icc_subset_Icc ht₀ htτ, hreg, hinit, ?_⟩
  intro t ht
  let ζ := V ^ 3 * (t - t₀)
  have hζ₀ : 0 ≤ ζ := mul_nonneg hVp.le (sub_nonneg.mpr ht.1)
  have hζ₁ : ζ ≤ 1 := by
    have hh : t - t₀ ≤ 1 / V ^ 3 := by
      have ht' : t ≤ t₀ + Δ := ht.2
      linarith
    exact (mul_le_mul_of_nonneg_left hh hVp.le).trans_eq (by field_simp)
  have hζ : ζ ∈ Icc 0 f.endpoint := ⟨hζ₀, hζ₁.trans hf1⟩
  have ht' : t ∈ Icc 0 τ := Icc_subset_Icc ht₀ htτ ht
  have htEq : t₀ + ζ / V ^ 3 = t := by dsimp [ζ]; field_simp; ring
  have hC' : 0 ≤ C := by linarith
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity
  have hWsq : W ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ hW'.le hW 2
  have hR₀' : R₀ / W ^ 2 ≤ R₀ := div_le_self hR₀ (one_le_pow₀ hWp)
  have hrad (i j : Label) (hij : i ≠ j) : ‖q t j - q t i‖ ≤ R₀ / W ^ 2 := by
    have hbase : ‖Q 0 j - Q 0 i‖ ≤ C * Λ := by
      by_cases hh : i ∈ D ∧ j ∈ D
      · exact (hf.core 0 ⟨le_rfl, by linarith⟩ i hh.1 j hh.2 hij).2.trans
          (le_mul_of_one_le_right hC' hΛ)
      · exact (hf.exterior i j hij (not_and_or.mp hh)).2.trans
          (mul_le_mul_of_nonneg_left hScale hC')
    have hEq : Q ζ j - Q ζ i = ((Q 0 j - Q 0 i) + (Q ζ j - Q 0 j)) - (Q ζ i - Q 0 i) := by abel
    have hq := (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le (Q 0 j - Q 0 i) (Q ζ j - Q 0 j)).trans
        (add_le_add hbase (hf.position_change_bound hζ j)))
      (hf.position_change_bound hζ i))
    have hn : ‖Q ζ j - Q ζ i‖ ≤ R₀ := by
      rw [hEq]
      exact hq.trans (by dsimp [R₀]; nlinarith [mul_le_mul_of_nonneg_right hζ₁ hC'])
    dsimp [Q] at hn
    simp only [← smul_sub, norm_smul, Real.norm_of_nonneg (sq_nonneg V), htEq] at hn
    refine le_trans ?_ (div_le_div_of_nonneg_left hR₀ (by positivity) hWsq)
    exact (le_div_iff₀ (by positivity : 0 < V ^ 2)).mpr (by rwa [mul_comm])
  have hcp : ‖center m Finset.univ (q t)‖ ≤ A := (hCons q v τ hright hinit hreg t ht').1
  have hc0 : ‖q t 0 - center m Finset.univ (q t)‖ ≤ R₀ := by
    rw [← center_singleton m (q t) (hm 0).ne']
    exact (center_difference_bound m hm (q t) (Finset.subset_univ {0})
      (Finset.singleton_nonempty _) (div_nonneg hR₀ (sq_nonneg W))
      (fun i _ j _ hij ↦ hrad j i hij.symm)).trans hR₀'
  have h0q : ‖q t 0‖ ≤ A + R₀ := by
    have h := norm_sub_norm_le (q t 0) (center m Finset.univ (q t))
    linarith [h.trans hc0]
  refine ⟨h0q, fun i ↦ hrad 0 i.succ i.succ_ne_zero.symm, ?_⟩
  intro i
  have hspeed := hf.speeds ζ hζ i
  change ‖(V⁻¹ • v (t₀ + ζ / V ^ 3)) i‖ ≤ C at hspeed
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hV'.le), htEq,
    ← div_eq_inv_mul, div_le_iff₀ hV'] at hspeed
  exact hspeed.trans (by nlinarith [mul_le_mul_of_nonneg_left hVW.le hC'])

/-- Initial states with arbitrarily large speed but bounded normalized length. -/
def BoundedLengthExceptional (m : Label → ℝ) (K : Set Phase) (T c C s₀ Λ : ℝ) : Set Phase :=
  {z | z ∈ K ∧ ∀ M : ℝ, ∃ V ≥ M, ∃ R, V ^ 2 * R ≤ Λ ∧ HasEncounter m T c C s₀ V R z}

/-- The bounded-normalized-length branch is null by a direct phase box and dyadic
occupation estimates. -/
theorem boundedLength_null (m : Label → ℝ) (hm : ∀ i, 0 < m i) {K : Set Phase}
    (hK : IsCompact K) {T c C s₀ Λ : ℝ} (hT : 0 ≤ T) (hC : 1 ≤ C) (hs₀ : 2 ≤ s₀) (hΛ : 1 ≤ Λ) :
    volume (BoundedLengthExceptional m K T c C s₀ Λ) = 0 := by
  obtain ⟨A, hA, hCons⟩ := exists_conservedRegion (m := m) hK hT
  let R₀ := C * (Λ + 2)
  let C₀ := 8 * (A + R₀) ^ 3 * (8 * R₀ ^ 3) ^ 5 * (8 * (2 * C) ^ 3) ^ 6
  have hC' : 0 ≤ C := by linarith
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  let S := fun n : ℕ ↦ {z | z ∈ K ∧ ∃ V R, (2 : ℝ) ^ n ≤ V ∧ V < 2 * (2 : ℝ) ^ n ∧
    V ^ 2 * R ≤ Λ ∧ HasEncounter m T c C s₀ V R z}
  have hsum (n : ℕ) : volume (S n) ≤ ENNReal.ofReal
      ((8 * C₀ * T) * ((n : ℝ) + 1) ^ 5 * (1 / 2 : ℝ) ^ n) := by
    let W := (2 : ℝ) ^ n
    let δ := W⁻¹ ^ 3 / 8
    let region := boundedScalePhase (A + R₀) (R₀ / W ^ 2) (2 * C * W)
    have hW : 0 < W := by positivity
    have hW₁ : 1 ≤ W := one_le_pow₀ (by norm_num)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hocc := interval_occupation hm (S := S n) (A := region) (T := T) (δ := δ)
      (isClosed_boundedScalePhase _ _ _).measurableSet (fun z hz ↦ by
        obtain ⟨hz, V, R, hW, hVW, hS, hh⟩ := hz
        obtain ⟨q, v, t, τ, hτ, hsub, hr, hi, hreg⟩ :=
          boundedScale_interval hm hC hs₀ hΛ hS hW hVW hh
            (fun q v τ hτ hz' hr s hs ↦ hCons q v τ hτ (hz'.symm ▸ hz) hr s hs)
        exact ⟨τ, t, q, v, hτ, hi, hr, hsub, hreg⟩)
    have hv := boundedScalePhase_dyadic_volume (A := A + R₀) (R := R₀) (B := 2 * C)
      (by positivity) hR₀ (by positivity) n
    have hvol : volume region ≤ ENNReal.ofReal (C₀ * W⁻¹ ^ 12) := hv
    have hmul := hocc.trans (mul_le_mul_left hvol (ENNReal.ofReal T))
    have hinv : ENNReal.ofReal δ⁻¹ * ENNReal.ofReal δ = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le), inv_mul_cancel₀ hδ.ne', ENNReal.ofReal_one]
    have hbase : volume (S n) ≤ ENNReal.ofReal (8 * C₀ * T * W⁻¹ ^ 9) := by
      calc
        _ = ENNReal.ofReal δ⁻¹ * (ENNReal.ofReal δ * volume (S n)) := by
          rw [← mul_assoc, hinv, one_mul]
        _ ≤ ENNReal.ofReal δ⁻¹ * (ENNReal.ofReal (C₀ * W⁻¹ ^ 12) * ENNReal.ofReal T) :=
          mul_le_mul_right hmul _
        _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le)]
          congr 1
          dsimp [δ]
          field_simp
    refine hbase.trans (ENNReal.ofReal_le_ofReal ?_)
    have hI : W⁻¹ ^ 9 ≤ W⁻¹ := by
      calc
        _ = W⁻¹ ^ 8 * W⁻¹ := by rw [← pow_succ]
        _ ≤ _ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hW₁))
    have hP : 1 ≤ ((n : ℝ) + 1) ^ 5 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
    have he : (1 / 2 : ℝ) ^ n = W⁻¹ := by rw [one_div, inv_pow]
    rw [he, mul_assoc (8 * C₀ * T)]
    exact mul_le_mul_of_nonneg_left (hI.trans (le_mul_of_one_le_left (by positivity) hP)) (by positivity)
  refine measure_mono_null ?_ (null_of_dyadic_estimates volume hsum)
  intro z hz
  apply frequently_atTop.mpr
  intro N
  obtain ⟨V, hV, R, hLR, hEnc⟩ := hz.2 ((2 : ℝ) ^ N)
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (by
    have h : 1 ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    exact h.trans hV) (by norm_num : (1 : ℝ) < 2)
  have hN : N ≤ n := by
    by_contra hnN
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show n + 1 ≤ N by omega)
    exact (hn'.trans_le (hpow.trans hV)).false
  exact ⟨n, hN, hz.1, V, R, hn, by simpa only [pow_succ, mul_comm] using hn', hLR, hEnc⟩

end SixBody

