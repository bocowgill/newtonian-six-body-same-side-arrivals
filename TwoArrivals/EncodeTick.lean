module

public import TwoArrivals.EncodeArc
public import TwoArrivals.ScheduledCuts

/-! # Transferring the scalar phase cuts to compact event witnesses -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody

set_option maxHeartbeats 650000 in
theorem closedTickCondition_of_realizedArc {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    (I : TripleLabels) {arr : Label} {c C σ A K : ℝ}
    {a b : ReplayWitness → ℝ} {p : ReplayWitness} (R : RealizedArc m c C p.1)
    (hT : 0 < p.duration) (ha : 0 ≤ a p) (hab : a p ≤ b p) (hb : b p ≤ 1)
    (hPhase : (I.motion m hm R.q R.v).phaseAt (I.pair m hm) (p.duration * a p) (p.duration * b p) = K)
    (hPair : ∀ t ∈ Icc (p.duration * a p) (p.duration * b p),
      ‖R.q t I.first - R.q t I.second‖ ≤ C ∧ pairEnergy m I.first I.second (R.q t) (R.v t) ≤ -c)
    (hGap : ∀ t ∈ Icc (p.duration * a p) (p.duration * b p),
      let θ := (I.motion m hm R.q R.v).phaseAt (I.pair m hm) (p.duration * a p) t
      FlightGap I.binary I.third arr σ (outKernel A θ) (inKernel A K θ) K⁻¹ (R.q t)) :
    closedTickCondition m I arr c C σ A K a b p := by
  refine ⟨(R.arcPhase_eq_physical hT I hm ha hab hb).trans hPhase, ?_⟩
  intro u
  dsimp only
  let s := intervalTime (a p) (b p) u
  let t := p.duration * s
  have hs : s ∈ Icc (a p) (b p) := intervalTime_mem hab u
  have ht : t ∈ Icc (p.duration * a p) (p.duration * b p) :=
    ⟨mul_le_mul_of_nonneg_left hs.1 hT.le, mul_le_mul_of_nonneg_left hs.2 hT.le⟩
  have he := R.state_mul_duration hT ⟨ha.trans hs.1, hs.2.trans hb⟩
  have hp := R.arcPhase_eq_physical hT I hm ha hs.1 (hs.2.trans hb)
  change arcPhase _ c I.first I.second p.1 (a p) s = _ at hp
  rw [← he, hp]
  have hsep := R.sep t (replayWitness_mem_duration p hT ha hb ht) I.second I.first I.first_ne_second.symm
  have hpair := hPair t ht
  refine ⟨hpair.1, ?_, ?_⟩
  · rw [max_eq_right hsep]
    exact hpair.2
  · intro i j hn he
    have h := hGap t ht i j hn he
    unfold onEdge at h ⊢
    by_cases hout : edgeAt I.binary I.third i j
    · simpa only [ite_eq_left hout, outKernel, div_inv_eq_mul, t, ReplayWitness.duration] using h
    · by_cases hin : edgeAt I.binary arr i j
      · simpa only [ite_eq_right hout, ite_eq_left hin, inKernel, div_inv_eq_mul, ← add_sub_assoc, t, ReplayWitness.duration] using h
      · simpa only [ite_eq_right hout, ite_eq_right hin, div_inv_eq_mul] using h

theorem launchCondition_of_realizedArc {m : Label → ℝ} (I : TripleLabels) {c C f L : ℝ}
    {a b : ReplayWitness → ℝ} {p : ReplayWitness} (R : RealizedArc m c C p.1)
    (hT : 0 < p.duration) (ha : 0 ≤ a p) (hab : a p ≤ b p) (hb : b p ≤ 1)
    (hFar : ∀ t ∈ Icc (p.duration * a p) (p.duration * b p), ∀ i j, i ≠ j →
      (i ∉ I.labels ∨ j ∉ I.labels) → f * L ≤ ‖R.q t j - R.q t i‖) :
    launchCondition I f L a b p := by
  intro u i j hn hi
  let s := intervalTime (a p) (b p) u
  have hs : s ∈ Icc (a p) (b p) := intervalTime_mem hab u
  have ht : p.duration * s ∈ Icc (p.duration * a p) (p.duration * b p) :=
    ⟨mul_le_mul_of_nonneg_left hs.1 hT.le, mul_le_mul_of_nonneg_left hs.2 hT.le⟩
  change f * L ≤ ‖(p.state s).1 j - (p.state s).1 i‖
  rw [← R.state_mul_duration hT ⟨ha.trans hs.1, hs.2.trans hb⟩]
  exact hFar _ ht i j hn hi

end TwoArrivals
