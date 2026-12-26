module

public import SixBody.Comparison
public import SixBody.Model

/-!
# Reparametrizing the actual relative motions
-/

@[expose] public noncomputable section

namespace SixBody

open Set Kepler
open FiveBodyGlobalMotion (Space PairMass grav)

structure TripleMotion where
  x : ℝ → Space
  u : ℝ → Space
  y : ℝ → Space
  v : ℝ → Space
  exterior : ℝ → Space × Space

def TripleMotion.Solves (X : TripleMotion) (p : PairMass) (m₃ : ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I,
    let f := tripleCoupling p m₃ (X.x t) (X.y t)
    HasDerivAt X.x (X.u t) t ∧ HasDerivAt X.y (X.v t) t ∧
      HasDerivAt X.u ((-p.total) • grav (X.x t) + (f.1 + (X.exterior t).1)) t ∧
      HasDerivAt X.v (f.2 + (X.exterior t).2) t

def TripleMotion.Elliptic (X : TripleMotion) (p : PairMass) (c C : ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I,
    ‖X.x t‖ ∈ Icc c C ∧ energy p.total (X.x t) (X.u t) ≤ -c ∧
      ‖X.u t‖ ≤ 2 * C ∧ ‖X.v t‖ ≤ 2 * C

def TripleLabels.motion (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (Q U : ℝ → Config) : TripleMotion :=
  let p := I.pair m hm
  let a := fun t i ↦ externalField I.labelsᶜ m (Q t) (Q t i)
  ⟨fun t ↦ Q t I.second - Q t I.first, fun t ↦ U t I.second - U t I.first,
    fun t ↦ Q t I.third - p.center (Q t I.first) (Q t I.second),
    fun t ↦ U t I.third - p.center (U t I.first) (U t I.second),
    fun t ↦ (a t I.second - a t I.first, a t I.third - p.center (a t I.first) (a t I.second))⟩

theorem TripleLabels.motion_solves (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    {Q U : ℝ → Config} {J : Set ℝ} (h : IsRegularOn m Q U J) :
    (I.motion m hm Q U).Solves (I.pair m hm) (m I.third) J := by
  intro t ht
  obtain ⟨hx, hy, hu, hv⟩ := I.relative_dynamics m hm ht h
  refine ⟨hx, hy, ?_, hv⟩
  apply hu.congr_deriv
  exact add_assoc _ _ _

def TripleMotion.slow (X : TripleMotion) (p : PairMass) (clock : ℝ ≃o ℝ) (θ : ℝ) : SlowTriple :=
  let t := clock.symm θ
  (slowBinary p.total θ (X.x t) (X.u t), X.v t)

def TripleMotion.parameters (X : TripleMotion) (p : PairMass) (clock : ℝ ≃o ℝ) (θ : ℝ) :
    ForcingInput :=
  let t := clock.symm θ
  ((Real.cos θ, Real.sin θ), energy p.total (X.x t) (X.u t),
    eccentricityVector p.total (X.x t) (X.u t), X.x t, X.u t)

def TripleMotion.inverseRate (X : TripleMotion) (p : PairMass) (clock : ℝ ≃o ℝ) (θ : ℝ) : ℝ :=
  let t := clock.symm θ
  ‖X.x t‖ / Real.sqrt (-2 * energy p.total (X.x t) (X.u t))

theorem TripleMotion.phase_dynamics (X : TripleMotion) (p : PairMass) {m₃ : ℝ} {I : Set ℝ}
    {clock : ℝ ≃o ℝ} {θ c C : ℝ} (hc : 0 < c)
    (hSolves : X.Solves p m₃ I) (hEllipse : X.Elliptic p c C I)
    (ht : clock.symm θ ∈ I)
    (hclock : HasDerivAt clock (phaseRate p.total (X.x (clock.symm θ)) (X.u (clock.symm θ)))
      (clock.symm θ)) :
    let t := clock.symm θ
    let r := X.inverseRate p clock θ
    HasDerivAt (X.slow p clock)
      (phaseTripleOperator (X.parameters p clock θ) r
        (tripleCoupling p m₃ (X.x t) (X.y t) + X.exterior t)) θ ∧
    HasDerivAt (fun α ↦ X.y (clock.symm α)) (r • X.v t) θ := by
  dsimp only
  let t := clock.symm θ
  have hEll := hEllipse t ht
  have hx₀ := norm_pos_iff.mp (hc.trans_le hEll.1.1)
  have he := hEll.2.1.trans_lt (neg_lt_zero.mpr hc)
  have hν : 0 < Real.sqrt (-2 * energy p.total (X.x t) (X.u t)) := Real.sqrt_pos_of_pos (by linarith)
  have hr : 0 < phaseRate p.total (X.x t) (X.u t) := div_pos hν (norm_pos_iff.mpr hx₀)
  have hinv := HasDerivAt.of_local_left_inverse clock.symm.continuous.continuousAt hclock hr.ne'
    (Filter.Eventually.of_forall fun t ↦ clock.apply_symm_apply t)
  obtain ⟨hx, hy, hu, hv⟩ := hSolves t ht
  refine ⟨?_, ?_⟩
  · have h := slowBinary_hasDerivAt_phase hx₀ he hx hu hclock
    have h' := hv.scomp θ hinv
    unfold TripleMotion.slow phaseTripleOperator TripleMotion.parameters
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, smul_apply]
    change HasDerivAt (fun α ↦
      (slowBinary p.total α (X.x (clock.symm α)) (X.u (clock.symm α)), X.v (clock.symm α)))
      (phaseOperator ((Real.cos θ, Real.sin θ), energy p.total (X.x t) (X.u t),
        eccentricityVector p.total (X.x t) (X.u t), X.x t, X.u t)
        ((tripleCoupling p m₃ (X.x t) (X.y t) + X.exterior t).1),
        X.inverseRate p clock θ • ((tripleCoupling p m₃ (X.x t) (X.y t) + X.exterior t).2)) θ
    rw [phaseOperator_apply]
    exact h.prodMk (h'.congr_deriv (by simp only [TripleMotion.inverseRate, phaseRate,
      inv_div, Prod.snd_add, t]))
  · exact (hy.scomp θ hinv).congr_deriv (by simp only [TripleMotion.inverseRate, phaseRate, inv_div, t])

theorem TripleMotion.phaseRate_continuousOn (X : TripleMotion) (p : PairMass)
    {m₃ c C a b : ℝ} (hc : 0 < c) (hSolves : X.Solves p m₃ (Icc a b))
    (hEllipse : X.Elliptic p c C (Icc a b)) :
    ContinuousOn (fun t ↦ phaseRate p.total (X.x t) (X.u t)) (Icc a b) := by
  have hx : ContinuousOn X.x (Icc a b) := fun t ht ↦ (hSolves t ht).1.continuousAt.continuousWithinAt
  have hu : ContinuousOn X.u (Icc a b) := fun t ht ↦
    (hSolves t ht).2.2.1.continuousAt.continuousWithinAt
  have hr t (ht : t ∈ Icc a b) : ‖X.x t‖ ≠ 0 := (hc.trans_le (hEllipse t ht).1.1).ne'
  have he : ContinuousOn (fun t ↦ energy p.total (X.x t) (X.u t)) (Icc a b) := by
    unfold energy FiveBodyGlobalMotion.newton
    exact (hu.norm.pow 2 |>.div_const 2).add
      (continuousOn_const.mul (continuousOn_const.div hx.norm hr).neg)
  exact (he.const_mul (-2) |>.sqrt).div hx.norm hr

def TripleMotion.phaseAt (X : TripleMotion) (p : PairMass) (a t : ℝ) : ℝ :=
  ∫ s in a..t, phaseRate p.total (X.x s) (X.u s)

theorem TripleMotion.exists_clock (X : TripleMotion) (p : PairMass) {m₃ c C a b : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hab : a ≤ b)
    (hSolves : X.Solves p m₃ (Icc a b)) (hEllipse : X.Elliptic p c C (Icc a b)) :
    let rateMin := Real.sqrt (2 * c) / C
    let rateMax := Real.sqrt (2 * (p.total / c)) / c
    ∃ clock : ℝ ≃o ℝ, clock a = 0 ∧
      (∀ s ∈ Icc a b, HasDerivAt clock (phaseRate p.total (X.x s) (X.u s)) s) ∧
      (∀ s t : ℝ, s ≤ t → clock t - clock s ∈ Icc (rateMin * (t - s)) (rateMax * (t - s))) ∧
      (∀ t ∈ Icc a b, X.phaseAt p a t = clock t) := by
  dsimp only
  have hw := X.phaseRate_continuousOn p hc hSolves hEllipse
  obtain ⟨clock, h₀, hd, _, hb⟩ := exists_phaseClock hab
    (div_pos (Real.sqrt_pos_of_pos (by positivity)) hC) hw
    (fun t ht ↦ phaseRate_mem p.total_pos hc (hEllipse t ht).1 (hEllipse t ht).2.1)
  refine ⟨clock, h₀, hd, hb, fun t ht ↦ ?_⟩
  unfold TripleMotion.phaseAt
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := (clock : ℝ → ℝ))
    (a := a) (b := t)
    (by rw [uIcc_of_le ht.1]; exact fun s hs ↦ hd s (Icc_subset_Icc_right ht.2 hs))
    ((hw.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
  simpa only [h₀, sub_zero] using hh

theorem TripleMotion.phaseAt_injectiveOn (X : TripleMotion) (p : PairMass) {m₃ c C a b : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hab : a ≤ b)
    (hSolves : X.Solves p m₃ (Icc a b)) (hEllipse : X.Elliptic p c C (Icc a b)) :
    Set.InjOn (X.phaseAt p a) (Icc a b) := by
  obtain ⟨clock, _, _, _, hphase⟩ := X.exists_clock p hc hC hab hSolves hEllipse
  intro t ht s hs he
  exact clock.injective ((hphase t ht).symm.trans (he.trans (hphase s hs)))

end SixBody

