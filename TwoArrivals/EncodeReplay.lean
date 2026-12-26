module

public import TwoArrivals.EncodeTick
public import TwoArrivals.ScheduledGeometry

/-! # The compact observation graph contains the recorded data of a regular replay -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody

def physicalTickCondition (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (I : TripleLabels) (arr : Label) (q v : ℝ → Config)
    (c C σ A K a b : ℝ) : Prop :=
  (I.motion m hm q v).phaseAt (I.pair m hm) a b = K ∧
  ∀ t ∈ Icc a b, ‖q t I.first - q t I.second‖ ≤ C ∧
    pairEnergy m I.first I.second (q t) (v t) ≤ -c ∧
    FlightGap I.binary I.third arr σ
      (outKernel A ((I.motion m hm q v).phaseAt (I.pair m hm) a t))
      (inKernel A K ((I.motion m hm q v).phaseAt (I.pair m hm) a t)) K⁻¹ (q t)

set_option maxHeartbeats 850000 in
theorem EventSlice.encode_replay (E : EventSlice) {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    (I : Itinerary) {q v : ℝ → Config} {τ b : ℝ}
    (hc : 0 < E.c) (hτ : 0 < τ) (hDur : τ ∈ Icc E.lowerDuration E.upperDuration)
    (h₀ : 0 ≤ E.u₁) (hb₁ : E.u₁ ≤ b) (hu₂ : 0 ≤ E.u₂) (hb₂ : b + E.u₂ ≤ τ)
    (hreg : IsRegularOn m q v (Icc 0 τ))
    (hspeed : ∀ t ∈ Icc 0 τ, ‖v t‖ ≤ E.C)
    (hsep : ∀ t ∈ Icc 0 τ, ∀ i j, i ≠ j → E.c ≤ ‖q t j - q t i‖)
    (hrange : ∀ t ∈ Icc 0 τ, ‖(q t, v t)‖ ≤ E.rangeBound)
    (hLip : ∀ t ∈ Icc 0 τ, ‖τ • ((v t, acceleration m (q t)) : Phase)‖ ≤
      (E.lipschitzBound : ℝ))
    (hLaunch₁ : ∀ t ∈ Icc 0 E.u₁, ∀ i j, i ≠ j →
      (i ∉ I.firstLeg.labels ∨ j ∉ I.firstLeg.labels) → E.f * E.L ≤ ‖q t j - q t i‖)
    (hLaunch₂ : ∀ t ∈ Icc b (b + E.u₂), ∀ i j, i ≠ j →
      (i ∉ I.secondLeg.labels ∨ j ∉ I.secondLeg.labels) → E.f * E.L ≤ ‖q t j - q t i‖)
    (hTick₁ : physicalTickCondition m hm I.firstLeg I.target₁ q v E.c E.C E.σ E.A₁ E.K₁ E.u₁ b)
    (hTick₂ : physicalTickCondition m hm I.secondLeg I.target₂ q v E.c E.C E.σ E.A₂ E.K₂ (b + E.u₂) τ) :
    ((q 0, v 0), record m I.firstLeg.binary I.target₁ (q b),
      record m I.secondLeg.binary I.target₂ (q τ)) ∈ E.observations m I := by
  obtain ⟨⟨τ', γ⟩, hγ, htemp, heval⟩ := E.encode_arc hc hτ hDur hreg hspeed hsep hrange hLip
  dsimp only at htemp
  subst τ'
  have hbb : b ≤ b + E.u₂ := by linarith
  let unit (s : ℝ) (hs : s ∈ Icc 0 τ) : UnitTime :=
    ⟨s / τ, div_nonneg hs.1 hτ.le, (div_le_one hτ).mpr hs.2⟩
  have ht1 : E.u₁ ∈ Icc 0 τ := ⟨h₀, hb₁.trans (hbb.trans hb₂)⟩
  have ht2 : b ∈ Icc 0 τ := ⟨h₀.trans hb₁, hbb.trans hb₂⟩
  have ht3 : b + E.u₂ ∈ Icc 0 τ := ⟨ht2.1.trans hbb, hb₂⟩
  let p : ReplayWitness := ((τ, γ), unit E.u₁ ht1, unit b ht2, unit (b + E.u₂) ht3)
  have hStart₁ : p.start₁ = E.u₁ / τ := rfl
  have hEnd₁ : p.end₁ = b / τ := rfl
  have hStart₂ : p.start₂ = (b + E.u₂) / τ := rfl
  have hDur' : p.duration = τ := rfl
  have hVal (s : ℝ) (hs : s ∈ Icc 0 τ) : (q s, v s) = p.state (s / τ) := by
    have hu := heval (s / τ) (unit s hs).prop
    rw [mul_div_cancel₀ _ hτ.ne'] at hu
    exact hu.symm
  let R : RealizedArc m E.c E.C p.1 := ⟨q, v, hreg, hVal, hspeed, hsep⟩
  have ht₁ : p.duration * p.start₁ = E.u₁ := by rw [hDur', hStart₁, mul_div_cancel₀ _ hτ.ne']
  have ht₂ : p.duration * p.end₁ = b := by rw [hDur', hEnd₁, mul_div_cancel₀ _ hτ.ne']
  have ht₃ : p.duration * p.start₂ = b + E.u₂ := by rw [hDur', hStart₂, mul_div_cancel₀ _ hτ.ne']
  have hab : p.start₁ ≤ p.end₁ := by
    rw [hStart₁, hEnd₁]
    exact div_le_div_of_nonneg_right hb₁ hτ.le
  have hbd : p.end₁ ≤ p.start₂ := by
    rw [hEnd₁, hStart₂]
    exact div_le_div_of_nonneg_right hbb hτ.le
  have ht : E.timing p := by
    refine ⟨hab, hbd, ht₁, ?_⟩
    rw [mul_sub, ht₂, ht₃, add_sub_cancel_left]
  have hP : p ∈ E.witnesses m I := by
    refine ⟨⟨hγ, trivial⟩, ht, ?_, ?_, ?_, ?_⟩
    · apply launchCondition_of_realizedArc I.firstLeg R hτ le_rfl p.2.1.prop.1 p.2.1.prop.2
      intro t hs
      change t ∈ Icc (p.duration * 0) (p.duration * p.start₁) at hs
      rw [mul_zero, ht₁] at hs
      exact hLaunch₁ t hs
    · apply launchCondition_of_realizedArc I.secondLeg R hτ p.2.2.1.prop.1 hbd p.2.2.2.prop.2
      intro t hs
      rw [ht₂, ht₃] at hs
      exact hLaunch₂ t hs
    · apply closedTickCondition_of_realizedArc hm I.firstLeg R hτ p.2.1.prop.1 hab p.2.2.1.prop.2
      · simpa only [ht₁, ht₂] using hTick₁.1
      · intro t ht'
        rw [ht₁, ht₂] at ht'
        exact ⟨(hTick₁.2 t ht').1, (hTick₁.2 t ht').2.1⟩
      · intro t ht'
        rw [ht₁, ht₂] at ht'
        simpa only [ht₁] using (hTick₁.2 t ht').2.2
    · apply closedTickCondition_of_realizedArc hm I.secondLeg R hτ p.2.2.2.prop.1 p.2.2.2.prop.2 le_rfl
      · change (I.secondLeg.motion m hm q v).phaseAt (I.secondLeg.pair m hm)
          (p.duration * p.start₂) (p.duration * 1) = E.K₂
        rw [ht₃, mul_one, hDur']
        exact hTick₂.1
      · intro t ht'
        rw [ht₃, mul_one, hDur'] at ht'
        exact ⟨(hTick₂.2 t ht').1, (hTick₂.2 t ht').2.1⟩
      · intro t ht'
        rw [ht₃, mul_one, hDur'] at ht'
        simpa only [ht₃] using (hTick₂.2 t ht').2.2
  refine ⟨p, hP, ?_⟩
  have hS₀ := (hVal 0 ⟨le_rfl, hτ.le⟩).symm
  rw [zero_div] at hS₀
  have hS₁ : p.state p.end₁ = (q b, v b) := (hVal b ht2).symm
  have hS₂ := (hVal τ ⟨hτ.le, le_rfl⟩).symm
  rw [div_self hτ.ne'] at hS₂
  dsimp only
  rw [hS₀, hS₁, hS₂]

end TwoArrivals
