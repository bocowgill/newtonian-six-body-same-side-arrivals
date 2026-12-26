module

public import TwoArrivals.RealizeReplay
public import TwoArrivals.Uniqueness

/-! # A discrete itinerary gives a single pair of records per initial state -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody

theorem phaseAt_eq_of_paths {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : TripleLabels)
    {q p v w : ℝ → Config} {a T : ℝ} (ha : 0 ≤ a)
    (h : EqOn (fun t ↦ (q t, v t)) (fun t ↦ (p t, w t)) (Icc 0 T)) :
    EqOn ((I.motion m hm q v).phaseAt (I.pair m hm) a)
      ((I.motion m hm p w).phaseAt (I.pair m hm) a) (Icc a T) := by
  intro t ht
  unfold TripleMotion.phaseAt
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  have he := h ⟨ha.trans hs.1, hs.2.trans ht.2⟩
  have hq : q s = p s := congrArg Prod.fst he
  have hv : v s = w s := congrArg Prod.snd he
  simp only [TripleLabels.motion, hq, hv]

theorem common_tick {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : TripleLabels)
    {q p v w : ℝ → Config} {a b₁ b₂ T₁ T₂ k : ℝ}
    (ha : 0 ≤ a) (h₁ : b₁ ∈ Icc a T₁) (h₂ : b₂ ∈ Icc a T₂)
    (h : EqOn (fun t ↦ (q t, v t)) (fun t ↦ (p t, w t)) (Icc 0 (min T₁ T₂)))
    (hQ : InjOn ((I.motion m hm q v).phaseAt (I.pair m hm) a) (Icc a b₁))
    (hP : InjOn ((I.motion m hm p w).phaseAt (I.pair m hm) a) (Icc a b₂))
    (hk₁ : (I.motion m hm q v).phaseAt (I.pair m hm) a b₁ = k)
    (hk₂ : (I.motion m hm p w).phaseAt (I.pair m hm) a b₂ = k) :
    b₁ = b₂ :=
  tick_eq_of_eqOn h₁.1 h₂.1 hQ hP ((phaseAt_eq_of_paths hm I ha h).mono
    (Icc_subset_Icc_right (min_le_min h₁.2 h₂.2))) hk₁ hk₂

set_option maxHeartbeats 800000 in
theorem EventSlice.observations_injOn (Q : EventSlice) {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    (I : Itinerary) (hc : 0 < Q.c) (hC : 0 < Q.C) (hmin : 0 < Q.lowerDuration) :
    InjOn Prod.fst (Q.observations m I) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ he
  change p.state 0 = q.state 0 at he
  have hpArc : p.1 ∈ Q.arcSet m := hp.1.1
  have hqArc : q.1 ∈ Q.arcSet m := hq.1.1
  have hpT : 0 < p.duration := hmin.trans_le hpArc.1.1.1.1
  have hqT : 0 < q.duration := hmin.trans_le hqArc.1.1.1.1
  obtain ⟨P⟩ := exists_realizedArc hc hpT hpArc.1.2 hpArc.2
  obtain ⟨R⟩ := exists_realizedArc hc hqT hqArc.1.2 hqArc.2
  have hpReg : p.1.1 = p.duration := rfl
  have hqReg : q.1.1 = q.duration := rfl
  have hP₀ : (P.q 0, P.v 0) = p.state 0 := by
    simpa only [mul_zero] using P.state_mul_duration hpT (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  have hR₀ : (R.q 0, R.v 0) = q.state 0 := by
    simpa only [mul_zero] using R.state_mul_duration hqT (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  have hEq : EqOn (fun s ↦ (P.q s, P.v s)) (fun s ↦ (R.q s, R.v s))
      (Icc 0 (min p.duration q.duration)) := regular_eqOn_of_initial hm
    (le_min hpT.le hqT.le) hc
    (fun t ht ↦ P.regular t (Icc_subset_Icc_right (min_le_left _ _) ht))
    (fun t ht ↦ R.regular t (Icc_subset_Icc_right (min_le_right _ _) ht))
    (fun t ht i j hn ↦ ⟨P.sep t (Icc_subset_Icc_right (min_le_left _ _) ht) i j hn,
      R.sep t (Icc_subset_Icc_right (min_le_right _ _) ht) i j hn⟩)
    (hP₀.trans (he.trans hR₀.symm))
  obtain ⟨⟨hp₁₂, hp₂₃, hp₁, hp₃⟩, _, _, hpK₁, hpK₂⟩ := hp.2
  obtain ⟨⟨hq₁₂, hq₂₃, hq₁, hq₃⟩, _, _, hqK₁, hqK₂⟩ := hq.2
  have hpA : p.start₁ ∈ Icc (0 : ℝ) 1 := p.2.1.prop
  have hpB : p.end₁ ∈ Icc (0 : ℝ) 1 := p.2.2.1.prop
  have hpC : p.start₂ ∈ Icc (0 : ℝ) 1 := p.2.2.2.prop
  have hqA : q.start₁ ∈ Icc (0 : ℝ) 1 := q.2.1.prop
  have hqB : q.end₁ ∈ Icc (0 : ℝ) 1 := q.2.2.1.prop
  have hqC : q.start₂ ∈ Icc (0 : ℝ) 1 := q.2.2.2.prop
  obtain ⟨_, _, _, hpClock₁, hpInj₁⟩ := flight_of_closedTickCondition hm I.firstLeg P hc hC hpT
    hpA.1 hp₁₂ hpB.2 hpK₁
  obtain ⟨_, _, _, hqClock₁, hqInj₁⟩ := flight_of_closedTickCondition hm I.firstLeg R hc hC hqT
    hqA.1 hq₁₂ hqB.2 hqK₁
  rw [hp₁] at hpClock₁ hpInj₁
  rw [hq₁] at hqClock₁ hqInj₁
  have hu₁ : 0 ≤ Q.u₁ := hp₁ ▸ mul_nonneg hpT.le hpA.1
  have hpEnd : p.duration * p.end₁ ∈ Icc Q.u₁ p.duration := ⟨
    hp₁ ▸ mul_le_mul_of_nonneg_left hp₁₂ hpT.le,
    mul_le_of_le_one_right hpT.le hpB.2⟩
  have hqEnd : q.duration * q.end₁ ∈ Icc Q.u₁ q.duration := ⟨
    hq₁ ▸ mul_le_mul_of_nonneg_left hq₁₂ hqT.le,
    mul_le_of_le_one_right hqT.le hqB.2⟩
  have hEnd := common_tick hm I.firstLeg hu₁ hpEnd hqEnd hEq hpInj₁ hqInj₁ hpClock₁ hqClock₁
  obtain ⟨_, _, _, hpClock₂, hpInj₂⟩ := flight_of_closedTickCondition hm I.secondLeg P hc hC hpT
    hpC.1 hpC.2 le_rfl hpK₂
  obtain ⟨_, _, _, hqClock₂, hqInj₂⟩ := flight_of_closedTickCondition hm I.secondLeg R hc hC hqT
    hqC.1 hqC.2 le_rfl hqK₂
  have hStart : p.duration * p.start₂ = q.duration * q.start₂ := by
    rw [mul_sub] at hp₃ hq₃
    linarith only [hp₃, hq₃, hEnd]
  rw [mul_one] at hpClock₂ hqClock₂ hpInj₂ hqInj₂
  rw [← hStart] at hqClock₂ hqInj₂
  have hPend : p.duration ∈ Icc (p.duration * p.start₂) p.duration :=
    ⟨mul_le_of_le_one_right hpT.le hpC.2, le_rfl⟩
  have hRend : q.duration ∈ Icc (p.duration * p.start₂) q.duration :=
    ⟨hStart ▸ mul_le_of_le_one_right hqT.le hqC.2, le_rfl⟩
  have hT := common_tick hm I.secondLeg (mul_nonneg hpT.le hpC.1) hPend hRend hEq
    hpInj₂ hqInj₂ hpClock₂ hqClock₂
  have hRecord₁ : p.state p.end₁ = q.state q.end₁ := by
    rw [← P.state_mul_duration hpT hpB, ← R.state_mul_duration hqT hqB, ← hEnd]
    exact hEq ⟨hu₁.trans hpEnd.1, le_min hpEnd.2 (hEnd.symm ▸ hqEnd.2)⟩
  have hone : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hRecord₂ : p.state 1 = q.state 1 := by
    rw [← P.state_mul_duration hpT hone, ← R.state_mul_duration hqT hone, mul_one, mul_one, ← hT]
    exact hEq ⟨hpT.le, le_min le_rfl hT.le⟩
  exact Prod.ext he (Prod.ext
    (congrArg (fun x : Phase ↦ record m I.firstLeg.binary I.target₁ x.1) hRecord₁)
    (congrArg (fun x : Phase ↦ record m I.secondLeg.binary I.target₂ x.1) hRecord₂))

end TwoArrivals
