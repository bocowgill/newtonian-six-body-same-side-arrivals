module

public import TwoArrivals.RealizeArc

/-! # Matching a compact witness with its ordinary-time legs -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody SixBody.Kepler

theorem norm_relative_velocity_le {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : TripleLabels)
    {q v : ℝ → Config} {s C : ℝ} (h : ‖v s‖ ≤ C) :
    ‖(I.motion m hm q v).u s‖ ≤ 2 * C ∧ ‖(I.motion m hm q v).v s‖ ≤ 2 * C := by
  have hB : I.binary.Nonempty := PhaseFlight.binary_nonempty
  have hv := fun i ↦ (norm_le_pi_norm (v s) i).trans h
  constructor
  · change ‖v s I.second - v s I.first‖ ≤ 2 * C
    exact (norm_sub_le _ _).trans ((add_le_add (hv _) (hv _)).trans_eq (by ring))
  · change ‖v s I.third - (I.pair m hm).center (v s I.first) (v s I.second)‖ ≤ 2 * C
    rw [← I.center_binary m hm]
    exact (norm_sub_le _ _).trans ((add_le_add (hv _)
      ((norm_center_le_config hm hB _).trans h)).trans_eq (by ring))

theorem RealizedArc.state_mul_duration {m : Label → ℝ} {c C : ℝ} {p : ReplayWitness}
    (R : RealizedArc m c C p.1) (hT : 0 < p.duration) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (R.q (p.duration * s), R.v (p.duration * s)) = p.state s := by
  change 0 < p.1.1 at hT
  have h := R.eval_eq (p.1.1 * s)
    ⟨mul_nonneg hT.le hs.1, mul_le_of_le_one_right hT.le hs.2⟩
  rw [mul_div_cancel_left₀ _ hT.ne'] at h
  exact h

set_option maxHeartbeats 650000 in
theorem flight_of_closedTickCondition {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : TripleLabels)
    {arr : Label} {c C σ A K : ℝ} {a b : ReplayWitness → ℝ} {p : ReplayWitness}
    (R : RealizedArc m c C p.1) (hc : 0 < c) (hC : 0 < C) (hT : 0 < p.duration)

    (ha : 0 ≤ a p) (hab : a p ≤ b p) (hb : b p ≤ 1)
    (hTick : closedTickCondition m I arr c C σ A K a b p) :
    ∃ F : PhaseFlight m hm I arr c C σ A K,
      (F.position 0, F.velocity 0) = p.state (a p) ∧
      (F.position K, F.velocity K) = p.state (b p) ∧
      (I.motion m hm R.q R.v).phaseAt (I.pair m hm) (p.duration * a p) (p.duration * b p) = K ∧
      InjOn ((I.motion m hm R.q R.v).phaseAt (I.pair m hm) (p.duration * a p))
        (Icc (p.duration * a p) (p.duration * b p)) := by
  let a₀ := p.duration * a p
  let b₀ := p.duration * b p
  let X := I.motion m hm R.q R.v
  have hab₀ : a₀ ≤ b₀ := mul_le_mul_of_nonneg_left hab hT.le
  have hsub : Icc a₀ b₀ ⊆ Icc 0 p.1.1 :=
    fun _ hs ↦ replayWitness_mem_duration p hT ha hb hs
  have hreg : IsRegularOn m R.q R.v (Icc a₀ b₀) := fun t ht ↦ R.regular t (hsub ht)
  have hnorm (t : ℝ) (ht : t ∈ Icc a₀ b₀) : t / p.duration ∈ Icc (a p) (b p) := by
    exact ⟨(le_div_iff₀ hT).mpr (by simpa only [a₀, mul_comm] using ht.1),
      (div_le_iff₀ hT).mpr (by simpa only [b₀, mul_comm] using ht.2)⟩
  have hstate (t : ℝ) (ht : t ∈ Icc a₀ b₀) :
      (R.q t, R.v t) = p.state (t / p.duration) := R.eval_eq _ (hsub ht)
  have hbound (t : ℝ) (ht : t ∈ Icc a₀ b₀) :
      ‖R.q t I.first - R.q t I.second‖ ≤ C ∧
      pairEnergy m I.first I.second (R.q t) (R.v t) ≤ -c := by
    obtain ⟨r, hr⟩ := exists_intervalTime (hnorm t ht)
    have h := hTick.2 r
    dsimp only at h
    rw [hr, ← hstate t ht] at h
    have hsep := R.sep t (hsub ht) I.second I.first I.first_ne_second.symm
    rw [max_eq_right hsep] at h
    exact ⟨h.1, h.2.1⟩
  have hEll : X.Elliptic (I.pair m hm) c C (Icc a₀ b₀) := by
    intro t ht
    have h := hbound t ht
    have hn := norm_relative_velocity_le hm I (q := R.q) (R.speed t (hsub ht))
    have hsep := R.sep t (hsub ht) I.first I.second I.first_ne_second
    refine ⟨⟨hsep, ?_⟩, ?_, hn⟩
    · simpa only [X, TripleLabels.motion, norm_sub_rev] using h.1
    · change energy (m I.first + m I.second) (R.q t I.second - R.q t I.first)
        (R.v t I.second - R.v t I.first) ≤ -c
      unfold energy pairEnergy FiveBodyGlobalMotion.newton at *
      rw [norm_sub_rev (R.q t I.second), norm_sub_rev (R.v t I.second)]
      rw [show (m I.first + m I.second) * -(1 / ‖R.q t I.first - R.q t I.second‖) =
        -((m I.first + m I.second) / ‖R.q t I.first - R.q t I.second‖) by ring]
      exact h.2
  have hPhase : X.phaseAt (I.pair m hm) a₀ b₀ = K :=
    (R.arcPhase_eq_physical hT I hm ha hab hb).symm.trans hTick.1
  have hGap (t : ℝ) (ht : t ∈ Icc a₀ b₀) :
      let θ := X.phaseAt (I.pair m hm) a₀ t
      FlightGap I.binary I.third arr σ (outKernel A θ) (inKernel A K θ) K⁻¹ (R.q t) := by
    dsimp only
    have htn := hnorm t ht
    have hPhaseAt := R.arcPhase_eq_physical hT I hm ha htn.1 (htn.2.trans hb)
    change arcPhase _ c I.first I.second p.1 (a p) (t / p.duration) =
      X.phaseAt (I.pair m hm) a₀ (p.duration * (t / p.duration)) at hPhaseAt
    rw [mul_div_cancel₀ _ hT.ne'] at hPhaseAt
    obtain ⟨r, hr⟩ := exists_intervalTime htn
    have h := hTick.2 r
    dsimp only at h
    rw [hr, hPhaseAt, ← hstate t ht] at h
    intro i j hn he
    have hfar := h.2.2 i j hn he
    unfold onEdge at *
    by_cases hd : edgeAt I.binary I.third i j
    · simpa only [ite_eq_left hd, outKernel, div_inv_eq_mul] using hfar
    · by_cases hi : edgeAt I.binary arr i j
      · rw [ite_eq_right hd, ite_eq_left hi, inKernel, div_inv_eq_mul]
        simpa only [ite_eq_right hd, ite_eq_left hi, ← add_sub_assoc] using hfar
      · simpa only [ite_eq_right hd, ite_eq_right hi, div_inv_eq_mul] using hfar
  obtain ⟨F, hq₀, hv₀, hq₁, hv₁⟩ := exists_phaseFlight_of_tick hm I hc hC hab₀
    hreg hEll (fun t ht ↦ R.speed t (hsub ht)) hPhase hGap
  have hinj := X.phaseAt_injectiveOn (I.pair m hm) hc hC hab₀ (I.motion_solves m hm hreg) hEll
  refine ⟨F, ?_, ?_, hPhase, hinj⟩
  · rw [hq₀, hv₀]
    exact R.state_mul_duration hT ⟨ha, hab.trans hb⟩
  · rw [hq₁, hv₁]
    exact R.state_mul_duration hT ⟨ha.trans hab, hb⟩

end TwoArrivals
