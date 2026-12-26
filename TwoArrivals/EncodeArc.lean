module

public import TwoArrivals.EventVolume
public import SixBody.ObservationMembership

/-! # Encoding an observed regular trajectory in the compact arc family -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set Metric SixBody

set_option maxHeartbeats 650000 in
theorem EventSlice.encode_arc (E : EventSlice) {m : Label → ℝ} {q v : ℝ → Config} {τ : ℝ}
    (hc : 0 < E.c) (hτ : 0 < τ) (hDur : τ ∈ Icc E.lowerDuration E.upperDuration)
    (hreg : IsRegularOn m q v (Icc 0 τ))
    (hspeed : ∀ t ∈ Icc 0 τ, ‖v t‖ ≤ E.C)
    (hsep : ∀ t ∈ Icc 0 τ, ∀ i j, i ≠ j → E.c ≤ ‖q t j - q t i‖)
    (hrange : ∀ t ∈ Icc 0 τ, ‖(q t, v t)‖ ≤ E.rangeBound)
    (hLip : ∀ t ∈ Icc 0 τ, ‖τ • ((v t, acceleration m (q t)) : Phase)‖ ≤
      (E.lipschitzBound : ℝ)) :
    ∃ p ∈ E.arcSet m, p.1 = τ ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      evalArc p.2 s = (q (τ * s), v (τ * s)) := by
  let f := fun s ↦ (q (τ * s), v (τ * s))
  have hm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : τ * s ∈ Icc 0 τ :=
    ⟨mul_nonneg hτ.le hs.1, mul_le_of_le_one_right hτ.le hs.2⟩
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt f (τ • ((v (τ * s), acceleration m (q (τ * s))) : Phase)) s := by
    have h := hreg (τ * s) (hm s hs)
    have htime := (hasDerivAt_id' s).const_mul τ
    simpa only [f, Function.comp_def, mul_one, Prod.smul_mk] using (h.2.1.scomp s htime).prodMk (h.2.2.scomp s htime)
  have hf : ContinuousOn f (Icc 0 1) := fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt
  let p := (τ, ofCurve f hf)
  have hsolves : ArcSolves (cutField m E.c) p := by
    apply ofCurve_solves (continuous_cutField m hc)
    intro r hr
    have he := cutAcceleration_eq m (hsep _ (hm r hr))
    simpa only [f, cutField, he] using hd r hr
  have hb (s : UnitTime) : p.2 s = f s := rfl
  have hlip : LipschitzOnWith E.lipschitzBound f (Icc 0 1) := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun s hs ↦ (hd s hs).hasDerivWithinAt)
    intro s hs
    exact_mod_cast hLip _ (hm s hs)
  refine ⟨p, ⟨⟨⟨hDur, hlip.to_restrict, ?_⟩, hsolves⟩, ?_⟩, rfl, ?_⟩
  · intro s
    rw [hb, mem_closedBall, dist_zero_right]
    exact hrange _ (hm s s.prop)
  · intro s
    rw [hb]
    refine ⟨fun i ↦ (norm_le_pi_norm _ i).trans (hspeed _ (hm s s.prop)), ?_⟩
    exact fun i j hij ↦ hsep _ (hm s s.prop) j i hij.symm
  · intro s hs
    exact evalArc_ofCurve hf hs

end TwoArrivals
