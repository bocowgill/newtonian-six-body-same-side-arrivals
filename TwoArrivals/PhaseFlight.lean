module

public import TwoArrivals.FlightForces
public import TwoArrivals.Memory

/-! # Common-phase coordinates for a complete flight -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set Finset SixBody SixBody.Kepler
open FiveBodyGlobalMotion (PairMass grav)

variable {m : Label → ℝ} {hm : ∀ i, 0 < m i}
  {I : TripleLabels} {arr : Label} {c C σ A K : ℝ}

/-- The physical curves are evaluated at their own clock inverse. The
separation bounds on this phase interval permit different physical durations. -/
structure PhaseFlight (m : Label → ℝ) (hm : ∀ i, 0 < m i) (I : TripleLabels)
    (arr : Label) (c C σ A K : ℝ) where
  q : ℝ → Config
  v : ℝ → Config
  clock : ℝ ≃o ℝ
  regular : IsRegularOn m q v (clock.symm '' Icc 0 K)
  elliptic : (I.motion m hm q v).Elliptic (I.pair m hm) c C (clock.symm '' Icc 0 K)
  speed : ∀ θ ∈ Icc 0 K, ‖v (clock.symm θ)‖ ≤ C
  rate : ∀ θ ∈ Icc 0 K, HasDerivAt clock
    (phaseRate (I.pair m hm).total ((I.motion m hm q v).x (clock.symm θ))
      ((I.motion m hm q v).u (clock.symm θ))) (clock.symm θ)
  separated : ∀ θ ∈ Icc 0 K,
    FlightGap I.binary I.third arr σ (outKernel A θ) (inKernel A K θ) K⁻¹ (q (clock.symm θ))

namespace PhaseFlight

variable (F : PhaseFlight m hm I arr c C σ A K)

def position (θ : ℝ) : Config := F.q (F.clock.symm θ)

def velocity (θ : ℝ) : Config := F.v (F.clock.symm θ)

def centerPosition (θ : ℝ) : Config := collapseBinary m I.binary (F.position θ)

def centerVelocity (θ : ℝ) : Config := collapseBinary m I.binary (F.velocity θ)

def chart (θ : ℝ) : SlowBinary := ((I.motion m hm F.q F.v).slow (I.pair m hm) F.clock θ).1

def slowState (θ : ℝ) : SlowBinary × Config := (F.chart θ, F.centerVelocity θ)

def clockFactor (θ : ℝ) : ℝ := (I.motion m hm F.q F.v).inverseRate (I.pair m hm) F.clock θ

def parameters (θ : ℝ) : ForcingInput := (I.motion m hm F.q F.v).parameters (I.pair m hm) F.clock θ

def field (θ : ℝ) : Config := fieldOutsidePair m I.binary (F.position θ)

def stateDeriv (θ : ℝ) : SlowBinary × Config :=
  (phaseOperator (F.parameters θ) (F.field θ I.second - F.field θ I.first),
    F.clockFactor θ • collapseBinary m I.binary (F.field θ))

theorem binary_nonempty : I.binary.Nonempty := ⟨I.first, by simp [TripleLabels.binary]⟩

theorem centerVelocity_norm {θ : ℝ} (hθ : θ ∈ Icc 0 K) : ‖F.centerVelocity θ‖ ≤ C :=
  (collapse_norm hm (binary_nonempty (I := I)) _).trans (F.speed θ hθ)

theorem clock_inverse_deriv (hc : 0 < c) {θ : ℝ} (hθ : θ ∈ Icc 0 K) :
    HasDerivAt F.clock.symm (F.clockFactor θ) θ := by
  have ht := mem_image_of_mem F.clock.symm hθ
  let X := I.motion m hm F.q F.v
  let p := I.pair m hm
  have hE := F.elliptic (F.clock.symm θ) ht
  have hx : 0 < ‖X.x (F.clock.symm θ)‖ := hc.trans_le hE.1.1
  have he : 0 < Real.sqrt (-2 * energy p.total (X.x (F.clock.symm θ)) (X.u (F.clock.symm θ))) :=
    Real.sqrt_pos_of_pos (by linarith [hE.2.1])
  have hp : 0 < phaseRate p.total (X.x (F.clock.symm θ)) (X.u (F.clock.symm θ)) :=
    div_pos he hx
  have hh := HasDerivAt.of_local_left_inverse F.clock.symm.continuous.continuousAt
    (F.rate θ hθ) hp.ne' (Filter.Eventually.of_forall fun t ↦ F.clock.apply_symm_apply t)
  simpa only [phaseRate, inv_div, clockFactor, TripleMotion.inverseRate] using hh

theorem centerPosition_deriv (hc : 0 < c) {θ : ℝ} (hθ : θ ∈ Icc 0 K) :
    HasDerivAt F.centerPosition (F.clockFactor θ • F.centerVelocity θ) θ := by
  have ht := mem_image_of_mem F.clock.symm hθ
  have hp := collapse_hasDerivAt m I.binary (F.regular _ ht).2.1
  exact hp.scomp θ (F.clock_inverse_deriv hc hθ)

theorem slowState_deriv (hc : 0 < c) {θ : ℝ} (hθ : θ ∈ Icc 0 K) :
    HasDerivAt F.slowState (F.stateDeriv θ) θ := by
  let t := F.clock.symm θ
  let X := I.motion m hm F.q F.v
  let p := I.pair m hm
  have ht := mem_image_of_mem F.clock.symm hθ
  obtain ⟨_, hq, hv⟩ := F.regular t ht
  have hE := F.elliptic t ht
  have hx : X.x t ≠ 0 := norm_pos_iff.mp (hc.trans_le hE.1.1)
  have he : energy p.total (X.x t) (X.u t) < 0 := hE.2.1.trans_lt (neg_lt_zero.mpr hc)
  have hR : HasDerivAt X.x (X.u t) t :=
    ((hasDerivAt_pi.mp hq) I.second).fun_sub ((hasDerivAt_pi.mp hq) I.first)
  have hU : HasDerivAt X.u (((-p.total) • grav (X.x t)) +
      (F.field θ I.second - F.field θ I.first)) t := by
    have hh := ((hasDerivAt_pi.mp hv) I.second).fun_sub ((hasDerivAt_pi.mp hv) I.first)
    refine hh.congr_deriv ?_
    exact binary_relative_acceleration m I (F.q t)
  have h₁ := slowBinary_hasDerivAt_phase hx he hR hU (F.rate θ hθ)
  have h₂ := (collapse_hasDerivAt m I.binary hv).scomp θ (F.clock_inverse_deriv hc hθ)
  refine (h₁.prodMk h₂).congr_deriv ?_
  unfold stateDeriv
  rw [phaseOperator_apply, collapse_acceleration]
  rfl

end PhaseFlight

theorem chart_pair_error (F G : PhaseFlight m hm I arr c C σ A K) (θ : ℝ) :
    ‖(I.motion m hm F.q F.v).slow (I.pair m hm) F.clock θ -
        (I.motion m hm G.q G.v).slow (I.pair m hm) G.clock θ‖ ≤
      2 * ‖F.slowState θ - G.slowState θ‖ := by
  let e := ‖F.slowState θ - G.slowState θ‖
  rw [Prod.norm_def, max_le_iff]
  constructor
  · exact (norm_fst_le (F.slowState θ - G.slowState θ)).trans
      (by linarith [norm_nonneg (F.slowState θ - G.slowState θ)])
  · let a := F.centerVelocity θ - G.centerVelocity θ
    have hnorm : ‖a‖ ≤ e := by
      simpa only [a, e, PhaseFlight.slowState, Prod.snd_sub] using
        norm_snd_le (F.slowState θ - G.slowState θ)
    have ha (j : Label) : ‖a j‖ ≤ e := (norm_le_pi_norm a j).trans hnorm
    have hfa : a I.first =
        (I.pair m hm).center (F.velocity θ I.first) (F.velocity θ I.second) -
        (I.pair m hm).center (G.velocity θ I.first) (G.velocity θ I.second) := by
      have hi : I.first ∈ I.binary := by simp [TripleLabels.binary]
      simp only [a, Pi.sub_apply, PhaseFlight.centerVelocity, collapseBinary, ite_eq_left hi,
        I.center_binary m hm]
    have hda : a I.third = F.velocity θ I.third - G.velocity θ I.third := by
      simp [a, PhaseFlight.centerVelocity, collapseBinary, I.third_notMem_binary]
    have hh := (norm_sub_le (a I.third) (a I.first)).trans (add_le_add (ha I.third) (ha I.first))
    rw [hda, hfa] at hh
    change ‖(I.motion m hm F.q F.v).v (F.clock.symm θ) -
      (I.motion m hm G.q G.v).v (G.clock.symm θ)‖ ≤ 2 * e
    refine (le_of_eq ?_).trans (hh.trans_eq (by ring))
    congr 1
    simp only [TripleLabels.motion, PhaseFlight.velocity]
    abel

end TwoArrivals

