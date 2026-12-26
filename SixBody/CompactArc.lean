module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Compact families of ordinary differential equation segments

All curves use the fixed compact parameter interval \([0,1]\). A duration is a scalar
in front of the integral of the field. This supports closed conditions even when both
the initial data and the terminal times vary.
-/

@[expose] public noncomputable section

namespace SixBody

open Filter Metric Set MeasureTheory
open scoped NNReal Topology

abbrev UnitTime := Icc (0 : ℝ) 1
abbrev Arc (E : Type*) [PseudoMetricSpace E] := BoundedContinuousFunction UnitTime E

def unitTime (t : ℝ) : UnitTime := projIcc 0 1 zero_le_one t

@[fun_prop]
theorem continuous_unitTime : Continuous unitTime :=
  continuous_projIcc (h := zero_le_one)

def evalArc {E : Type*} [PseudoMetricSpace E] (γ : Arc E) (t : ℝ) : E :=
  γ (unitTime t)

@[fun_prop]
theorem continuous_evalArc {E : Type*} [PseudoMetricSpace E] :
    Continuous (fun p : Arc E × ℝ ↦ evalArc p.1 p.2) := by
  unfold evalArc
  exact continuous_eval.comp (continuous_fst.prodMk (continuous_unitTime.comp continuous_snd))

section Compact

variable {E : Type*} [PseudoMetricSpace E]

/-- The rays of the compactness argument are ordinary bounded Lipschitz arcs. -/
def arcBox (K : Set E) (M : ℝ≥0) : Set (Arc E) :=
  {γ | LipschitzWith M γ ∧ ∀ t : UnitTime, γ t ∈ K}

theorem isClosed_arcBox {K : Set E} (hK : IsClosed K) (M : ℝ≥0) :
    IsClosed (arcBox K M) := by
  have hl := (isClosed_setOfPred_lipschitzWith M (α := UnitTime) (β := E)).preimage
    (continuous_coeFun : Continuous fun f : Arc E ↦ (f : UnitTime → E))
  have hK' : IsClosed (⋂ t : UnitTime, (fun γ : Arc E ↦ γ t) ⁻¹' K) :=
    isClosed_iInter fun t ↦ hK.preimage (continuous_eval_const t)
  convert hl.inter hK' using 1
  ext γ
  simp [arcBox]

/-- Uniformly Lipschitz curves in a common compact range form a compact set. -/
theorem isCompact_arcBox [T2Space E] {K : Set E} (hK : IsCompact K) (M : ℝ≥0) :
    IsCompact (arcBox K M) := by
  apply BoundedContinuousFunction.arzela_ascoli₂ K hK _ (isClosed_arcBox hK.isClosed M)
  · exact fun _ t h ↦ h.2 t
  · exact (LipschitzWith.uniformEquicontinuous
      (fun γ : arcBox K M ↦ (γ.val : UnitTime → E)) M fun γ ↦ γ.property.1).equicontinuous

end Compact

section IntegralEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The rescaled integral equation for an arc and its duration. -/
def ArcSolves (F : E → E) (p : ℝ × Arc E) : Prop :=
  ∀ t : UnitTime,
    evalArc p.2 t = evalArc p.2 0 + p.1 • ∫ s in 0..(t : ℝ), F (evalArc p.2 s)

/-- Integral equations with a continuous field are closed in the topology of uniform
convergence of arcs, even when their durations vary. -/
theorem isClosed_arcSolves {F : E → E} (hF : Continuous F) :
    IsClosed {p : ℝ × Arc E | ArcSolves F p} := by
  have hev (s : ℝ) : Continuous (fun p : ℝ × Arc E ↦ evalArc p.2 s) :=
    continuous_evalArc.comp (continuous_snd.prodMk continuous_const)
  have hfun : Continuous (fun z : (ℝ × Arc E) × ℝ ↦ F (evalArc z.1.2 z.2)) :=
    hF.comp (continuous_evalArc.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hh (t : UnitTime) :
      IsClosed {p : ℝ × Arc E | evalArc p.2 t =
        evalArc p.2 0 + p.1 • ∫ s in 0..(t : ℝ), F (evalArc p.2 s)} := by
    refine isClosed_eq (hev t) ((hev 0).add (continuous_fst.smul ?_))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hfun 0 t
  convert isClosed_iInter hh using 1
  ext p
  simp [ArcSolves]

/-- Length of the duration interval and a uniform bound on arc speed give a compact family
of solutions to the rescaled integral equations. -/
theorem isCompact_solvedArcs {F : E → E} (hF : Continuous F)
    {K : Set E} (hK : IsCompact K) (M : ℝ≥0) (a b : ℝ) :
    IsCompact ((Icc a b ×ˢ arcBox K M) ∩ {p : ℝ × Arc E | ArcSolves F p}) :=
  (isCompact_Icc.prod (isCompact_arcBox hK M)).inter_right (isClosed_arcSolves hF)

/-- Restrict a continuous map to the unit interval. -/
def ofCurve (f : ℝ → E) (hf : ContinuousOn f (Icc 0 1)) : Arc E := by
  let : CompactSpace UnitTime := isCompact_iff_compactSpace.mp isCompact_Icc
  exact BoundedContinuousFunction.mkOfCompact
    ⟨fun t ↦ f t, continuousOn_iff_continuous_domRestrict.mp hf⟩

omit [NormedSpace ℝ E] in
theorem evalArc_ofCurve {f : ℝ → E} (hf : ContinuousOn f (Icc 0 1))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    evalArc (ofCurve f hf) s = f s := by
  unfold evalArc ofCurve unitTime
  rw [projIcc_of_mem _ hs]
  rfl

/-- An actual differentiable trajectory represents an integral arc. -/
theorem ofCurve_solves [CompleteSpace E] {F : E → E} (hF : Continuous F)
    {τ : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Icc 0 1))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (τ • F (f s)) s) :
    ArcSolves F (τ, ofCurve f hf) := by
  intro t
  let γ := ofCurve f hf
  change evalArc γ t = evalArc γ 0 + τ • ∫ s in 0..(t : ℝ), F (evalArc γ s)
  have hi : Continuous (fun s : ℝ ↦ τ • F (evalArc γ s)) :=
    continuous_const.smul (hF.comp (continuous_evalArc.comp (continuous_const.prodMk continuous_id)))
  have ht : (t : ℝ) ∈ Icc (0 : ℝ) 1 := t.property
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f)
    (a := 0) (b := (t : ℝ)) (f' := fun s ↦ τ • F (evalArc γ s)) ?_
    (hi.intervalIntegrable _ _)
  · rw [intervalIntegral.integral_smul] at he
    rw [evalArc_ofCurve hf ht, evalArc_ofCurve hf (left_mem_Icc.mpr zero_le_one), he]
    abel
  · rw [uIcc_of_le ht.1]
    intro s hs
    have hs' := Icc_subset_Icc_right ht.2 hs
    simpa [γ, evalArc_ofCurve hf hs'] using hd s hs'

/-- An integral arc recovers the differential equation on the closed interval. -/
theorem ArcSolves.hasDerivWithinAt [CompleteSpace E] {F : E → E} (hF : Continuous F)
    {p : ℝ × Arc E} (hp : ArcSolves F p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (evalArc p.2) (p.1 • F (evalArc p.2 t)) (Icc 0 1) t := by
  have hi : Continuous (fun s : ℝ ↦ F (evalArc p.2 s)) :=
    hF.comp (continuous_evalArc.comp (continuous_const.prodMk continuous_id))
  have hh := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := t)
    (hi.intervalIntegrable _ _) hi.aestronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt
  have hv := ((hh.const_smul p.1).const_add (evalArc p.2 0)).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
  refine hv.congr ?_ ?_
  · intro s hs
    exact hp ⟨s, hs⟩
  · exact hp ⟨t, ht⟩

/-- Extend an integral arc to a differentiable ambient curve. Its equation and values
agree with the original arc throughout the closed physical time interval. -/
theorem ArcSolves.exists_ambient [CompleteSpace E] {F : E → E} (hF : Continuous F)
    {p : ℝ × Arc E} (hp : ArcSolves F p) (hp₀ : 0 < p.1) :
    ∃ γ : ℝ → E, ∀ s ∈ Icc 0 p.1,
      γ s = evalArc p.2 (s / p.1) ∧ HasDerivAt γ (F (γ s)) s := by
  let f := fun s ↦ F (evalArc p.2 s)
  have hf : Continuous f :=
    hF.comp (continuous_evalArc.comp (continuous_const.prodMk continuous_id))
  let γ := fun s ↦ evalArc p.2 0 + p.1 • ∫ r in 0..(s / p.1), f r
  refine ⟨γ, fun s hs ↦ ?_⟩
  have hmem : s / p.1 ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1 hp₀.le, (div_le_one hp₀).mpr hs.2⟩
  have heq : γ s = evalArc p.2 (s / p.1) := (hp ⟨s / p.1, hmem⟩).symm
  refine ⟨heq, ?_⟩
  have hder := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := s / p.1)
    (hf.intervalIntegrable _ _) hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hd := ((hder.scomp s ((hasDerivAt_id' s).div_const p.1)).const_smul p.1).const_add
    (evalArc p.2 0)
  rw [heq]
  simpa [γ, smul_smul, mul_inv_cancel₀ hp₀.ne'] using hd

end IntegralEquation

end SixBody
