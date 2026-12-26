module

public import TwoArrivals.CutSchedule

/-! # Selecting the first and second integer ticks with fixed launch delays -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody

structure ChosenCut {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : TripleLabels)
    (arr : Label) (q v : ℝ → Config) (c C σ A L ρ a d : ℝ) where
  tick : ℕ
  time : ℝ
  time_mem : time ∈ Icc a d
  tail : d - time ≤ (rateLower c C)⁻¹
  above_cutoff : A ≤ tick
  lower_length : L ≤ ρ * tick
  upper_length : (tick : ℝ) ≤ ρ * L
  phase : (I.motion m hm q v).phaseAt (I.pair m hm) a time = tick
  gap : ∀ t ∈ Icc a time,
    let θ := (I.motion m hm q v).phaseAt (I.pair m hm) a t
    FlightGap I.binary I.third arr σ (outKernel A θ) (inKernel A tick θ) (tick : ℝ)⁻¹ (q t)

set_option maxHeartbeats 600000 in
theorem choose_scheduled_cut {m : Label → ℝ} {hm : ∀ i, 0 < m i} {I : Itinerary}
    {c C H σ A₁ A₂ L : ℝ} (J : CutSchedule m hm I c C H σ A₁ A₂)
    (hc : 0 < c) (hC : 0 < C) (hσ : 0 < σ) (hL : J.threshold ≤ L)
    {I' : TripleLabels} {arr : Label} (harr : arr ∉ I'.binary) {A : ℝ}
    (hA : 1 ≤ A) (hAmax : A ≤ max A₁ A₂)
    (hRate : rateUpper hm I' c * C ≤ J.ratio)
    (hSig : 2 * σ * rateUpper hm I' c ≤ c)
    (hFarSig : 2 * σ * (rateUpper hm I' c * C) ≤ c)
    (hPad : A / rateUpper hm I' c ≤ J.buffer)
    {q v : ℝ → Config} {a b u : ℝ}
    (hD : b - a ∈ Icc (c * L) (C * L))
    (hU : u ∈ Icc (a + J.buffer) (a + J.buffer + J.radius + 1))
    (hRaw : regularFlight m q v I'.first I'.second I'.third arr c C H L a b)
    (hReg : IsRegularOn m q v (Icc u (b - J.buffer)))
    (hSpeed : ∀ t ∈ Icc u (b - J.buffer), ‖v t‖ ≤ C) :
    Nonempty (ChosenCut hm I' arr q v c C σ A L J.ratio u (b - J.buffer)) := by
  obtain ⟨hAB, _, hUpper, hPhase, hLower⟩ := J.cut_bounds hc hC hL hD hU
  have hRate₀ : 0 ≤ rateUpper hm I' c := by
    unfold rateUpper
    positivity [(I'.pair m hm).total_pos]
  have hL₀ := zero_le_one.trans (J.scaleLower.trans hL)
  have hFar : σ * (rateUpper hm I' c * (b - J.buffer - u)) + 2 * C ≤ c * L := by
    have h₁ := mul_le_mul_of_nonneg_left hUpper (mul_nonneg hσ.le hRate₀)
    have h₂ := mul_le_mul_of_nonneg_right hFarSig hL₀
    have h₃ := J.thresholdFar.trans (mul_le_mul_of_nonneg_left hL hc.le)
    nlinarith only [h₁, h₂, h₃]
  obtain ⟨k, t, ht, hTail, hkA, hkl, hku, hp, hg⟩ := exists_rawCut hm I' harr hc hC hσ hA
    (by linarith [J.insideFlight, hU.1]) hAB (sub_le_sub_left J.insideFlight b) hRaw hReg hSpeed
    ((add_le_add hAmax le_rfl).trans hPhase) hSig (hPad.trans (by linarith [hU.1]))
    (hPad.trans (by linarith)) (J.bufferSize.trans (mul_le_mul_of_nonneg_left (by linarith [hU.1]) hc.le))
    (J.bufferSize.trans (mul_le_mul_of_nonneg_left (by linarith) hc.le)) hFar
  exact ⟨⟨k, t, ht, hTail, hkA,
    hLower.trans (mul_le_mul_of_nonneg_left hkl (zero_le_one.trans J.ratio_one)),
    hku.trans ((mul_le_mul_of_nonneg_left hUpper hRate₀).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hRate hL₀)), hp, hg⟩⟩

set_option maxHeartbeats 850000 in
theorem choose_both_scheduled_cuts {m : Label → ℝ} {hm : ∀ i, 0 < m i} {I : Itinerary}
    {c C H σ A₁ A₂ L : ℝ} (J : CutSchedule m hm I c C H σ A₁ A₂)
    (hc : 0 < c) (hC : 0 < C) (hσ : 0 < σ) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂)
    (hL : J.threshold ≤ L) {q v : ℝ → Config} {s₁ s₂ ζ : ℝ}
    (hζ : ζ ∈ Icc (0 : ℝ) 1) (hs₁ : s₁ ∈ Icc (c * L) (C * L))
    (hs₂ : s₂ - s₁ ∈ Icc (c * L) (C * L))
    (hRaw₁ : regularFlight m q v I.first I.second I.departure I.target₁ c C H L 0 s₁)
    (hRaw₂ : regularFlight m q v I.nextFirst I.nextSecond I.nextDeparture I.target₂ c C H L s₁ s₂)
    (hReg : IsRegularOn m q v (Icc 0 s₂)) (hSpeed : ∀ t ∈ Icc 0 s₂, ‖v t‖ ≤ C) :
    ∃ F : ChosenCut hm I.firstLeg I.target₁ q v c C σ A₁ L J.ratio
        (ζ + J.buffer) (s₁ - J.buffer),
      Nonempty (ChosenCut hm I.secondLeg I.target₂ q v c C σ A₂ L J.ratio
        (F.time + (2 * J.buffer + J.radius)) (s₂ - J.buffer)) := by
  have hB₀ : 0 ≤ J.buffer := zero_le_one.trans J.nearBuffer
  have hr : 0 < rateLower c C := by unfold rateLower; positivity
  have hRad : 0 ≤ J.radius := (inv_nonneg.mpr hr.le).trans J.firstRate
  have hs₀ : 0 ≤ s₁ := (mul_nonneg hc.le (zero_le_one.trans (J.scaleLower.trans hL))).trans hs₁.1
  have hs₁₂ : s₁ ≤ s₂ := by
    linarith only [hs₂.1, mul_nonneg hc.le (zero_le_one.trans (J.scaleLower.trans hL))]
  have hSub₁ : Icc (ζ + J.buffer) (s₁ - J.buffer) ⊆ Icc 0 s₂ :=
    Icc_subset_Icc (add_nonneg hζ.1 hB₀) (by linarith)
  obtain ⟨F⟩ := choose_scheduled_cut J hc hC hσ hL I.target₁_notMem_firstBinary hA₁ (le_max_left _ _)
    J.ratioUpper₁ J.firstSigma J.firstFarSigma J.firstPad
    (a := 0) (by simpa only [sub_zero] using hs₁)
    (show ζ + J.buffer ∈ Icc (0 + J.buffer) (0 + J.buffer + J.radius + 1) from
      ⟨by linarith [hζ.1], by linarith [hζ.2]⟩)
    hRaw₁ (fun s hs ↦ hReg s (hSub₁ hs)) (fun s hs ↦ hSpeed s (hSub₁ hs))
  refine ⟨F, ?_⟩
  have hDelay : F.time + (2 * J.buffer + J.radius) ∈
      Icc (s₁ + J.buffer) (s₁ + J.buffer + J.radius + 1) := by
    exact ⟨by linarith [F.tail.trans J.firstRate], by linarith [F.time_mem.2]⟩
  have hSub₂ : Icc (F.time + (2 * J.buffer + J.radius)) (s₂ - J.buffer) ⊆ Icc 0 s₂ :=
    Icc_subset_Icc ((add_nonneg hs₀ hB₀).trans hDelay.1) (sub_le_self _ hB₀)
  exact choose_scheduled_cut J hc hC hσ hL I.target₂_notMem_secondBinary hA₂ (le_max_right _ _)
    J.ratioUpper₂ J.secondSigma J.secondFarSigma J.secondPad hs₂ hDelay hRaw₂
    (fun s hs ↦ hReg s (hSub₂ hs)) (fun s hs ↦ hSpeed s (hSub₂ hs))

end TwoArrivals
