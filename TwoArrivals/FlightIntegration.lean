module

public import TwoArrivals.PhaseEstimates

/-! # Integrated estimates at a fixed phase tick -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set MeasureTheory intervalIntegral SixBody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem displacement_le_integral {q q' : ℝ → E} {g : ℝ → ℝ} {s t : ℝ}
    (hst : s ≤ t) (hD : ∀ u ∈ Icc s t, HasDerivAt q (q' u) u)
    (hg : ContinuousOn g (Icc s t)) (hdom : ∀ u ∈ Icc s t, ‖q' u‖ ≤ g u) :
    ‖q t - q s‖ ≤ ∫ u in s..t, g u := by
  refine norm_sub_le_integral_of_norm_deriv_le_of_le hst
    (fun u hu ↦ (hD u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hD u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt)
    (Filter.Eventually.of_forall fun u hu ↦ ?_) (hg.intervalIntegrable_of_Icc hst)
  rw [(hD u (Ioo_subset_Icc_self hu)).deriv]
  exact hdom u (Ioo_subset_Icc_self hu)

namespace PhaseFlight

variable {m : Label → ℝ} {hm : ∀ i, 0 < m i} {I : TripleLabels} {arr : Label} {c C σ A K : ℝ}

def fullPositionError (F G : PhaseFlight m hm I arr c C σ A K) (t : ℝ) : Config :=
  F.position t - G.position t

def outgoingError (F G : PhaseFlight m hm I arr c C σ A K) : ℝ :=
  ‖F.centerError G 0 I.third - F.centerError G 0 I.first‖

def incomingError (F G : PhaseFlight m hm I arr c C σ A K) : ℝ :=
  ‖F.centerError G K arr - F.centerError G K I.first‖

def initialError (F G : PhaseFlight m hm I arr c C σ A K) : ℝ :=
  F.error G 0 + F.outgoingError G + (2 * ‖F.centerError G 0‖) * K⁻¹ ^ 2

theorem error_continuousOn (hc : 0 < c) (F G : PhaseFlight m hm I arr c C σ A K) :
    ContinuousOn (F.error G) (Icc 0 K) :=
  fun _t ht ↦ ((F.slowState_deriv hc ht).fun_sub (G.slowState_deriv hc ht)).continuousAt.continuousWithinAt.norm

theorem centerError_invariant (F G : PhaseFlight m hm I arr c C σ A K) (t : ℝ)
    {i j : Label} (hi : i ∈ I.binary) (hj : j ∈ I.binary) :
    F.centerError G t i = F.centerError G t j := by
  simp only [centerError, Pi.sub_apply, centerPosition, collapseBinary, ite_eq_left hi, ite_eq_left hj]

end PhaseFlight

set_option maxHeartbeats 900000 in
theorem exists_flight_integrated {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : TripleLabels) {c C σ : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hσ : 0 < σ) :
    ∃ A J : ℝ, 1 ≤ A ∧ 1 ≤ J ∧
      ∀ {K arr}, A ≤ K →
      ∀ (F G : PhaseFlight m hm I arr c C σ A K),
        ‖F.fullPositionError G K - F.fullPositionError G 0‖ ≤
          J * (K * F.initialError G + F.incomingError G) ∧
        ‖F.velocity K - G.velocity K‖ ≤ J * (F.initialError G + F.incomingError G) ∧
        ‖F.binaryError G K‖ ≤ J * (F.initialError G + F.incomingError G) := by
  obtain ⟨H, hH, hEst⟩ := exists_phase_estimates hm I hc hC hσ
  let D := 2 * H
  let κ := H * D
  let A := max 1 (14 * κ)
  let M := 2 * (1 + κ)
  let J := H * (2 * M + 1)
  have hH₀ := zero_le_one.trans hH
  have hD : 1 ≤ D := by unfold D; linarith
  have hκ : 0 ≤ κ := by unfold κ D; positivity
  have hA : 1 ≤ A := le_max_left _ _
  have hM : 1 ≤ M := by unfold M; linarith
  have hJ : 1 ≤ J := by
    exact one_le_mul_of_one_le_of_one_le hH (by linarith)
  refine ⟨A, J, hA, hJ, ?_⟩
  intro K arr hAK F G
  let E := F.error G
  let X := F.centerError G
  let y := F.incomingError G
  let b := F.outgoingError G
  let d := 2 * ‖X 0‖
  let S := F.initialError G
  have hk₁ := hA.trans hAK
  have hAp := zero_lt_one.trans_le hA
  have hk := zero_lt_one.trans_le hk₁
  have hEb := F.error_continuousOn hc G
  have hE₀ (t : ℝ) : 0 ≤ E t := F.error_nonneg G t
  have hb : 0 ≤ b := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hd : 0 ≤ d := by unfold d; positivity
  have hS : 0 ≤ S := by unfold S PhaseFlight.initialError; positivity [hE₀ 0]
  have hMove {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ K) (hst : s ≤ t) :
      ‖X t - X s‖ ≤ H * ∫ u in s..t, E u := by
    have hsub := Icc_subset_Icc hs ht
    rw [← intervalIntegral.integral_const_mul]
    exact displacement_le_integral hst (fun u hu ↦ PhaseFlight.centerError_deriv hc F G (hsub hu))
      ((hEb.mono hsub).const_mul H) (fun u hu ↦ (hEst hA hAK F G u (hsub hu)).2.2.1)
  have hTwo {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ K) (hst : s ≤ t) (i j : Label) :
    ‖(X t j - X t i) - (X s j - X s i)‖ ≤ D * ∫ u in s..t, E u := by
    have he : (X t j - X t i) - (X s j - X s i) =
        (X t - X s) j - (X t - X s) i := by simp only [Pi.sub_apply]; abel
    rw [he]
    have h₁ := (norm_le_pi_norm (X t - X s) j).trans (hMove hs ht hst)
    have h₂ := (norm_le_pi_norm (X t - X s) i).trans (hMove hs ht hst)
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by unfold D; ring))
  have hi₁ : I.first ∈ I.binary := by simp [TripleLabels.binary]
  have hdep (t : ℝ) (ht : t ∈ Icc 0 K) :
      ‖X t I.third - X t I.first‖ ≤ b + D * ∫ u in 0..t, E u := by
    have hh := (norm_sub_le ((X t I.third - X t I.first) - (X 0 I.third - X 0 I.first))
      (-(X 0 I.third - X 0 I.first))).trans
      (add_le_add (hTwo le_rfl ht.2 ht.1 I.first I.third) (le_of_eq (norm_neg _)))
    rw [sub_neg_eq_add, sub_add_cancel, add_comm] at hh
    exact hh
  have harr (t : ℝ) (ht : t ∈ Icc 0 K) :
      ‖X t arr - X t I.first‖ ≤ y + D * ∫ u in t..K, E u := by
    have hh := (norm_sub_le (X K arr - X K I.first)
      ((X K arr - X K I.first) - (X t arr - X t I.first))).trans
      (add_le_add le_rfl (hTwo ht.1 le_rfl ht.2 I.first arr))
    rwa [sub_sub_cancel] at hh
  have hfar (t : ℝ) (ht : t ∈ Icc 0 K) (i j : Label) :
      ‖X t j - X t i‖ ≤ d + D * ∫ u in 0..t, E u := by
    have hh := (norm_sub_le ((X t j - X t i) - (X 0 j - X 0 i)) (-(X 0 j - X 0 i)))
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at hh
    have hl : ‖X 0 j - X 0 i‖ ≤ d := (norm_sub_le _ _).trans
      ((add_le_add (norm_le_pi_norm (X 0) j) (norm_le_pi_norm (X 0) i)).trans_eq
        (by unfold d; ring))
    exact hh.trans ((add_le_add (hTwo le_rfl ht.2 ht.1 i j) hl).trans_eq (add_comm _ _))
  have hmemo (t : ℝ) (ht : t ∈ Icc 0 K) :
      E t ≤ E 0 + κ * ∫ u in 0..t, flightMemory A K b y d E u := by
    have hsub : Icc 0 t ⊆ Icc 0 K := Icc_subset_Icc_right ht.2
    have hcInt := (memory_continuousOn (b := b) (y := y) (d := d) hAp hk.le hEb).mono hsub |>.const_mul κ
    have hdiff (u : ℝ) (hu : u ∈ Icc 0 t) :
      ‖F.stateDeriv u - G.stateDeriv u‖ ≤ κ * flightMemory A K b y d E u := by
      have huK := hsub hu
      let p := ∫ v in 0..u, E v
      let q := ∫ v in u..K, E v
      have hp : 0 ≤ p := integral_nonneg hu.1 fun v _ ↦ hE₀ v
      have hq : 0 ≤ q := integral_nonneg huK.2 fun v _ ↦ hE₀ v
      have he (i j : Label) :
          ‖X u j - X u i‖ ≤ onEdge I.binary I.third arr (b + D * p) (y + D * q) (d + D * p) i j := by
        by_cases hout : edgeAt I.binary I.third i j
        · rw [onEdge, ite_eq_left hout]
          rcases hout with ⟨hi, hje⟩ | ⟨hj, hie⟩
          · rw [hje, (show X u i = X u I.first from PhaseFlight.centerError_invariant F G u hi hi₁)]
            exact hdep u huK
          · rw [hie, (show X u j = X u I.first from PhaseFlight.centerError_invariant F G u hj hi₁), norm_sub_rev]
            exact hdep u huK
        by_cases hin : edgeAt I.binary arr i j
        · rw [onEdge, ite_eq_right hout, ite_eq_left hin]
          rcases hin with ⟨hi, hje⟩ | ⟨hj, hie⟩
          · rw [hje, (show X u i = X u I.first from PhaseFlight.centerError_invariant F G u hi hi₁)]
            exact harr u huK
          · rw [hie, (show X u j = X u I.first from PhaseFlight.centerError_invariant F G u hj hi₁), norm_sub_rev]
            exact harr u huK
        · rw [onEdge, ite_eq_right hout, ite_eq_right hin]
          exact hfar u huK i j
      have hh := (hEst hA hAK F G u huK).2.2.2
        (show 0 ≤ b + D * p by positivity) (show 0 ≤ y + D * q by positivity)
        (show 0 ≤ d + D * p by positivity) he
      refine hh.trans ?_
      let r := outKernel A u
      let h := inKernel A K u
      have hr := outKernel_nonneg hAp hu.1
      have hh₀ := inKernel_nonneg hAp huK.2
      have hf := mul_le_mul_of_nonneg_right hD (show 0 ≤ flightRate r h K⁻¹ * E u by
        unfold flightRate; positivity [hE₀ u])
      have h₁ := mul_le_mul_of_nonneg_right hD (show 0 ≤ r ^ 3 * b by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hD (show 0 ≤ h ^ 3 * y by positivity)
      have h₃ := mul_le_mul_of_nonneg_right hD (show 0 ≤ K⁻¹ ^ 3 * d by positivity)
      change H * _ ≤ (H * D) * flightMemory A K b y d E u
      rw [mul_assoc H D]
      apply mul_le_mul_of_nonneg_left _ hH₀
      change flightVariation r h K⁻¹ (E u) (b + D * p) (y + D * q) (d + D * p) ≤ _
      unfold flightVariation flightMemory
      change _ ≤ D * (flightRate r h K⁻¹ * E u + r ^ 3 * (b + p) +
        h ^ 3 * (y + q) + K⁻¹ ^ 3 * (d + p))
      nlinarith only [hf, h₁, h₂, h₃]
    let Xs := fun u ↦ F.slowState u - G.slowState u
    have hh := displacement_le_integral ht.1
      (q := Xs) (fun u hu ↦ (F.slowState_deriv hc (hsub hu)).fun_sub (G.slowState_deriv hc (hsub hu)))
      hcInt hdiff
    rw [intervalIntegral.integral_const_mul] at hh
    have h' := (norm_sub_norm_le (Xs t) (Xs 0)).trans hh
    change E t - E 0 ≤ _ at h'
    linarith only [h']
  have hκA : 14 * κ ≤ A := le_max_right _ _
  obtain ⟨he, hp⟩ := flight_memory_bound hA hAK hκ hκA hb hy hd hEb (fun u _ ↦ hE₀ u) hmemo
  have hfin := he K ⟨hk.le, le_rfl⟩
  have hi₁b : A⁻¹ ≤ 1 := (inv_le_one₀ hAp).mpr hA
  have hi₂b : inKernel A K K ^ 2 ≤ 1 := by
    exact (pow_le_pow_left₀ (inKernel_nonneg hAp le_rfl) ((inKernel_le hAp le_rfl).trans hi₁b) 2).trans_eq
      (one_pow _)
  have hInt : (∫ u in 0..K, E u) ≤ M * (K * S + y) := by
    exact hp.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_of_le_one_right hy hi₁b)) (zero_le_one.trans hM))
  have hEK : E K ≤ M * (S + y) := by
    refine hfin.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (zero_le_one.trans hM))
    exact mul_le_of_le_one_right hy hi₂b
  have hE₁ : E 0 ≤ S := by
    unfold S PhaseFlight.initialError
    linarith only [hb, mul_nonneg hd (sq_nonneg K⁻¹)]
  have hJK : H * M + H * M + H ≤ J := by unfold J; nlinarith only
  have hJ0 : H * (M + M) ≤ J := by nlinarith only [hJK, hH₀]
  have hKS : S + y ≤ K * S + y := add_le_add
    (le_mul_of_one_le_left hS hk₁) le_rfl
  have hRaw (t : ℝ) (ht : t ∈ Icc 0 K) :
      ‖binaryOffset m I.binary (F.position t) - binaryOffset m I.binary (G.position t)‖ ≤ H * E t := by
    rw [← offset_sub]
    exact (offset_norm hm I _).trans (by
      have h := (hEst hA hAK F G t ht).1
      convert h using 1
      unfold PhaseFlight.binaryError
      congr 1
      simp only [Pi.sub_apply]
      abel)
  have hRK := (hRaw K ⟨hk.le, le_rfl⟩).trans (mul_le_mul_of_nonneg_left (hEK.trans
    (mul_le_mul_of_nonneg_left hKS (zero_le_one.trans hM))) hH₀)
  have hR₀ := (hRaw 0 ⟨le_rfl, hk.le⟩).trans (mul_le_mul_of_nonneg_left
    (hE₁.trans ((le_add_of_nonneg_right hy).trans hKS)) hH₀)
  have hMove' := (hMove le_rfl le_rfl hk.le).trans (mul_le_mul_of_nonneg_left hInt hH₀)
  refine ⟨?_, ?_, ?_⟩
  · rw [show F.fullPositionError G K - F.fullPositionError G 0 = (X K - X 0) +
      ((binaryOffset m I.binary (F.position K) - binaryOffset m I.binary (G.position K)) -
        (binaryOffset m I.binary (F.position 0) - binaryOffset m I.binary (G.position 0))) by
      simp only [X, PhaseFlight.centerError, PhaseFlight.centerPosition, PhaseFlight.fullPositionError,
        binaryOffset]
      abel]
    exact (norm_add_le _ _).trans ((add_le_add hMove' ((norm_sub_le _ _).trans (add_le_add hRK hR₀))).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right hJK (show 0 ≤ K * S + y by positivity)]))
  · have hvel := F.centerVelocity_error G K
    have hOff := offset_norm hm I (F.velocity K - G.velocity K)
    have hRel := (hEst hA hAK F G K ⟨hk.le, le_rfl⟩).2.1
    have hAux : ‖binaryOffset m I.binary (F.velocity K - G.velocity K)‖ ≤ H * E K := by
      refine hOff.trans ?_
      convert hRel using 1
      unfold PhaseFlight.relativeVelocityError
      congr 1
      simp only [Pi.sub_apply]
      abel
    have hh : ‖F.velocity K - G.velocity K‖ ≤ E K + H * E K := by
      rw [show F.velocity K - G.velocity K =
        (F.centerVelocity K - G.centerVelocity K) + binaryOffset m I.binary (F.velocity K - G.velocity K) by
        unfold PhaseFlight.centerVelocity binaryOffset
        rw [collapse_sub]
        abel]
      exact (norm_add_le _ _).trans (add_le_add hvel hAux)
    refine hh.trans ?_
    have hi := mul_le_mul_of_nonneg_left hEK hH₀
    have hj := mul_le_mul_of_nonneg_right hJ0 (show 0 ≤ S + y by positivity)
    have hMH := le_mul_of_one_le_left (by positivity : 0 ≤ M * (S + y)) hH
    nlinarith only [hEK, hi, hj, hMH]
  · have hrel := (hEst hA hAK F G K ⟨hk.le, le_rfl⟩).1
    exact hrel.trans ((mul_le_mul_of_nonneg_left hEK hH₀).trans (by
      have hJ1 : H * M ≤ J := by
        exact (le_add_of_nonneg_right (mul_nonneg hH₀ (zero_le_one.trans hM))).trans
          ((by ring : H * M + H * M = H * (M + M)).le.trans hJ0)
      nlinarith only [mul_le_mul_of_nonneg_right hJ1 (show 0 ≤ S + y by positivity)]))

end TwoArrivals

