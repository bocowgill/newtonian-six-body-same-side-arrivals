module

public import TwoArrivals.CompactReplay
public import TwoArrivals.ReplayChart

/-! # Compact graphs of the initial state and two arrival records -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set Metric SixBody
open scoped NNReal

/-- Uniform bounds and a single choice of the two delays and phase ticks. -/
structure EventSlice where
  c : ℝ
  C : ℝ
  σ : ℝ
  f : ℝ
  L : ℝ
  A₁ : ℝ
  A₂ : ℝ
  K₁ : ℝ
  K₂ : ℝ
  u₁ : ℝ
  u₂ : ℝ
  lowerDuration : ℝ
  upperDuration : ℝ
  rangeBound : ℝ
  lipschitzBound : ℝ≥0

def EventSlice.timing (Q : EventSlice) (p : ReplayWitness) : Prop :=
  p.start₁ ≤ p.end₁ ∧ p.end₁ ≤ p.start₂ ∧
  p.duration * p.start₁ = Q.u₁ ∧ p.duration * (p.start₂ - p.end₁) = Q.u₂

theorem EventSlice.isClosed_timing (Q : EventSlice) : IsClosed {p | Q.timing p} :=
  (isClosed_le ReplayWitness.continuous_start₁ ReplayWitness.continuous_end₁).inter
    ((isClosed_le ReplayWitness.continuous_end₁ ReplayWitness.continuous_start₂).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)))

def EventSlice.arcSet (Q : EventSlice) (m : Label → ℝ) : Set TimedArc :=
  ((Icc Q.lowerDuration Q.upperDuration ×ˢ arcBox (closedBall 0 Q.rangeBound) Q.lipschitzBound) ∩
    {p | ArcSolves (cutField m Q.c) p}) ∩ {p | boundedRegularArc Q.c Q.C p}

theorem EventSlice.isCompact_arcSet (Q : EventSlice) (m : Label → ℝ) (hc : 0 < Q.c) :
    IsCompact (Q.arcSet m) :=
  (isCompact_solvedArcs (continuous_cutField m hc) (isCompact_closedBall _ _) _ _ _).inter_right
    (closed_boundedRegularArc Q.c Q.C)

def EventSlice.witnesses (Q : EventSlice) (m : Label → ℝ) (I : Itinerary) : Set ReplayWitness :=
  (Q.arcSet m ×ˢ univ) ∩
    {p | Q.timing p ∧
      launchCondition I.firstLeg Q.f Q.L (fun _ ↦ 0) ReplayWitness.start₁ p ∧
      launchCondition I.secondLeg Q.f Q.L ReplayWitness.end₁ ReplayWitness.start₂ p ∧
      closedTickCondition m I.firstLeg I.target₁ Q.c Q.C Q.σ Q.A₁ Q.K₁
        ReplayWitness.start₁ ReplayWitness.end₁ p ∧
      closedTickCondition m I.secondLeg I.target₂ Q.c Q.C Q.σ Q.A₂ Q.K₂
        ReplayWitness.start₂ (fun _ ↦ 1) p}

theorem EventSlice.isCompact_witnesses (Q : EventSlice) (m : Label → ℝ) (I : Itinerary) (hc : 0 < Q.c) :
    IsCompact (Q.witnesses m I) := by
  let _ : CompactSpace UnitTime := isCompact_iff_compactSpace.mp isCompact_Icc
  apply ((Q.isCompact_arcSet m hc).prod isCompact_univ).inter_right
  exact Q.isClosed_timing.inter
    ((isClosed_launchCondition _ _ _ continuous_const ReplayWitness.continuous_start₁).inter
      ((isClosed_launchCondition _ _ _ ReplayWitness.continuous_end₁ ReplayWitness.continuous_start₂).inter
        ((isClosed_closedTickCondition _ _ _ hc ReplayWitness.continuous_start₁ ReplayWitness.continuous_end₁).inter
          (isClosed_closedTickCondition _ _ _ hc ReplayWitness.continuous_start₂ continuous_const))))

theorem continuous_record (m : Label → ℝ) (B : Finset Label) (d : Label) :
    Continuous (record m B d) :=
  (continuous_apply d).sub (continuous_center m B)

def EventSlice.observations (Q : EventSlice) (m : Label → ℝ) (I : Itinerary) :
    Set (Phase × Space × Space) :=
  (fun p : ReplayWitness ↦ (p.state 0,
    record m I.firstLeg.binary I.target₁ (p.state p.end₁).1,
    record m I.secondLeg.binary I.target₂ (p.state 1).1)) '' Q.witnesses m I

theorem EventSlice.isCompact_observations (Q : EventSlice) (m : Label → ℝ) (I : Itinerary)
    (hc : 0 < Q.c) : IsCompact (Q.observations m I) := by
  have hp (t : ReplayWitness → ℝ) (ht : Continuous t) : Continuous (fun p : ReplayWitness ↦ p.state (t p)) :=
    ReplayWitness.continuous_state.comp (continuous_id.prodMk ht)
  exact (Q.isCompact_witnesses m I hc).image ((hp _ continuous_const).prodMk
    (((continuous_record _ _ _).comp ((hp _ ReplayWitness.continuous_end₁).fst)).prodMk
      ((continuous_record _ _ _).comp ((hp _ continuous_const).fst))))

end TwoArrivals
