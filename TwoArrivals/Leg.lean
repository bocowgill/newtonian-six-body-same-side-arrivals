module

public import TwoArrivals.Launch

/-! # One leg from a triple, including a bounded launch delay -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody

/-- A short regular arc with one possibly interacting triple. Its independent
time variable starts at the preceding observation or tick. -/
structure LaunchArc (m : Label → ℝ) (I : TripleLabels) (c f L u : ℝ) where
  q : ℝ → Config
  v : ℝ → Config
  regular : IsRegularOn m q v (Icc 0 u)
  near : ∀ t ∈ Icc 0 u, ∀ i j, i ≠ j → c ≤ ‖q t j - q t i‖
  far : ∀ t ∈ Icc 0 u, ∀ i j, i ≠ j → (i ∉ I.labels ∨ j ∉ I.labels) →
    f * L ≤ ‖q t j - q t i‖

structure Leg (m : Label → ℝ) (hm : ∀ i, 0 < m i) (I : TripleLabels)
    (arr : Label) (c C σ f L A K u : ℝ) where
  launch : LaunchArc m I c f L u
  flight : PhaseFlight m hm I arr c C σ A K
  launch_pos : flight.position 0 = launch.q u
  launch_vel : flight.velocity 0 = launch.v u

namespace Leg

variable {m : Label → ℝ} {hm : ∀ i, 0 < m i} {I : TripleLabels} {arr : Label}
  {c C σ f L A K u : ℝ}

def start (F : Leg m hm I arr c C σ f L A K u) : Phase := (F.launch.q 0, F.launch.v 0)

def finish (F : Leg m hm I arr c C σ f L A K u) : Phase := (F.flight.position K, F.flight.velocity K)

def arrival (F : Leg m hm I arr c C σ f L A K u) : Space := record m I.binary arr F.finish.1

theorem arrival_dist (F G : Leg m hm I arr c C σ f L A K u) (harr : arr ∉ I.binary) :
    F.flight.incomingError G.flight = ‖F.arrival - G.arrival‖ := by
  rw [PhaseFlight.incomingError_eq_record _ _ harr, arrival, arrival, record_sub]
  rfl

end Leg

theorem delayState_le {D : Finset Label} {i₀ : Label} (hi₀ : i₀ ∈ D)
    {q p v w : Config} {δ L : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hrel : RelativeError D (q - p) δ) :
    ‖delayState D i₀ L (q, v) - delayState D i₀ L (p, w)‖ ≤
      δ + ‖v - w‖ + L⁻¹ ^ 3 * ‖q - p‖ := by
  simp only [delayState, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_le_iff, ← smul_sub, norm_smul]
  have hi := internal_le_of_relativeError hi₀ hδ hrel
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ L⁻¹ ^ 3)]
  have hv := norm_nonneg (v - w)
  have hq := mul_nonneg (by positivity : 0 ≤ L⁻¹ ^ 3) (norm_nonneg (q - p))
  exact ⟨hi.trans (by linarith), by linarith, by linarith⟩

set_option maxHeartbeats 900000 in
theorem exists_leg_estimates {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : TripleLabels)
    {c C σ : ℝ} (hc : 0 < c) (hC : 0 < C) (hσ : 0 < σ) :
    ∃ A ≥ (1 : ℝ), ∀ {f T ρ : ℝ}, 0 < f → 0 ≤ T → 1 ≤ ρ → ∃ H ≥ (1 : ℝ),
    ∀ {arr L K u}, arr ∉ I.binary → 1 ≤ L → A ≤ K → L ≤ ρ * K → K ≤ ρ * L →
      u ∈ Icc 0 T →
      ∀ (F G : Leg m hm I arr c C σ f L A K u) {δ S : ℝ},
        0 ≤ δ → RelativeError I.labels (F.start.1 - G.start.1) δ →
        δ + ‖F.start.2 - G.start.2‖ + ‖F.start.1 - G.start.1‖ * L⁻¹ ^ 2 ≤ S →
        let y := ‖F.arrival - G.arrival‖
        ‖(F.finish.1 - G.finish.1) - (F.start.1 - G.start.1)‖ ≤ H * (L * S + y) ∧
        ‖F.finish.2 - G.finish.2‖ ≤ H * (S + y) ∧
        (y = 0 → RelativeError (insert arr I.binary) (F.finish.1 - G.finish.1) (H * S)) := by
  obtain ⟨A, J, hA, hJ, hFlight⟩ := exists_flight_integrated hm I hc hC hσ
  obtain ⟨B, hB, hLaunch⟩ := exists_launch_estimate hm I hc hC
  refine ⟨A, hA, ?_⟩
  intro f T ρ hf hT hρ
  have hi : I.first ∈ I.labels := by simp [TripleLabels.labels]
  obtain ⟨R, hR, hDelay⟩ := delay_comparison hm (i₀ := I.first) (D := I.labels) hc hf hT
  let M := B * (3 * R + (1 + R) * ρ ^ 2)
  let H := R + J * (ρ * M + 1)
  have hR₀ := zero_le_one.trans hR
  have hB₀ := zero_le_one.trans hB
  have hJ₀ := zero_le_one.trans hJ
  have hρ₀ := zero_le_one.trans hρ
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hB
    (by linarith only [hR, mul_nonneg (show 0 ≤ 1 + R by positivity) (sq_nonneg ρ)])
  have hM₀ := zero_le_one.trans hM
  have hH : 1 ≤ H := by
    unfold H
    linarith only [hR, mul_nonneg hJ₀ (show 0 ≤ ρ * M + 1 by positivity)]
  refine ⟨H, hH, ?_⟩
  intro arr L K u harr hL hK hLK hKL hu F G δ S hδ hrel hS
  dsimp only
  let e := F.start.1 - G.start.1
  let w := F.start.2 - G.start.2
  let y := ‖F.arrival - G.arrival‖
  have hy : 0 ≤ y := norm_nonneg _
  have hL₀ := zero_lt_one.trans_le hL
  have hK₀ := zero_lt_one.trans_le (hA.trans hK)
  have hiL := (inv_le_one₀ hL₀).mpr hL
  have hS₀ : 0 ≤ S := by
    refine le_trans ?_ hS
    positivity [norm_nonneg w, norm_nonneg e]
  have hE : ‖delayState I.labels I.first L F.start - delayState I.labels I.first L G.start‖ ≤ S := by
    refine (delayState_le hi hL₀.le hδ hrel).trans (le_trans ?_ hS)
    change δ + ‖w‖ + L⁻¹ ^ 3 * ‖e‖ ≤ δ + ‖w‖ + ‖e‖ * L⁻¹ ^ 2
    have hh : L⁻¹ ^ 3 * ‖e‖ ≤ L⁻¹ ^ 2 * ‖e‖ := mul_le_mul_of_nonneg_right
      (by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hiL) (norm_nonneg _)
    linarith only [hh]
  obtain ⟨hPos, hVel, hDrift⟩ := hDelay hL hu F.launch.regular G.launch.regular
    (fun t ht i _ j _ hn ↦ ⟨F.launch.near t ht i j hn, G.launch.near t ht i j hn⟩)
    (fun t ht i j hn he ↦ ⟨F.launch.far t ht i j hn he, G.launch.far t ht i j hn he⟩)
  have hPos₁ : ‖internalConfig I.labels I.first (F.launch.q u) -
      internalConfig I.labels I.first (G.launch.q u)‖ ≤ R * S :=
    hPos.trans (mul_le_mul_of_nonneg_left hE hR₀)
  have hVel₁ : ‖F.flight.velocity 0 - G.flight.velocity 0‖ ≤ R * S := by
    rw [F.launch_vel, G.launch_vel]
    exact hVel.trans (mul_le_mul_of_nonneg_left hE hR₀)
  have hDrift₁ : ‖F.flight.fullPositionError G.flight 0 - e‖ ≤ R * S := by
    unfold PhaseFlight.fullPositionError
    rw [F.launch_pos, G.launch_pos]
    exact hDrift.trans (mul_le_mul_of_nonneg_left hE hR₀)
  have hRel₁ : RelativeError I.labels (F.flight.fullPositionError G.flight 0) (2 * (R * S)) := by
    unfold PhaseFlight.fullPositionError
    rw [F.launch_pos, G.launch_pos]
    exact relativeError_of_internal hPos₁
  have hPos₀ : ‖F.flight.fullPositionError G.flight 0‖ ≤ R * S + ‖e‖ := by
    have hh := norm_add_le (F.flight.fullPositionError G.flight 0 - e) e
    rw [sub_add_cancel] at hh
    exact hh.trans (add_le_add hDrift₁ le_rfl)
  have hKinv : K⁻¹ ≤ ρ * L⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hL₀).mpr (by
      rw [mul_comm, ← div_eq_mul_inv]
      exact (div_le_iff₀ hK₀).mpr hLK)
  have hSq : K⁻¹ ^ 2 ≤ ρ ^ 2 * L⁻¹ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hKinv 2
  have hweighted : ‖F.flight.fullPositionError G.flight 0‖ * K⁻¹ ^ 2 ≤
      ((1 + R) * ρ ^ 2) * S := by
    have h₁ : ‖e‖ * L⁻¹ ^ 2 ≤ S := by
      change δ + ‖w‖ + ‖e‖ * L⁻¹ ^ 2 ≤ S at hS
      linarith only [hS, hδ, norm_nonneg w]
    have h₂ : (R * S) * L⁻¹ ^ 2 ≤ R * S :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hiL)
    calc
      _ ≤ (R * S + ‖e‖) * (ρ ^ 2 * L⁻¹ ^ 2) :=
        mul_le_mul hPos₀ hSq (by positivity) (by positivity)
      _ = ρ ^ 2 * ((R * S) * L⁻¹ ^ 2 + ‖e‖ * L⁻¹ ^ 2) := by ring
      _ ≤ ρ ^ 2 * (R * S + S) := mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (sq_nonneg _)
      _ = _ := by ring
  have hinit : F.flight.initialError G.flight ≤ M * S := by
    refine (hLaunch F.flight G.flight hK₀.le (by positivity) hRel₁).trans ?_
    unfold M
    calc
      _ ≤ B * ((2 * (R * S) + R * S) + (1 + R) * ρ ^ 2 * S) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hVel₁) hweighted) hB₀
      _ = _ := by ring
  have hh := hFlight hK F.flight G.flight
  rw [F.arrival_dist G harr] at hh
  change ‖(F.finish.1 - G.finish.1) - F.flight.fullPositionError G.flight 0‖ ≤
      J * (K * F.flight.initialError G.flight + y) ∧
      ‖F.finish.2 - G.finish.2‖ ≤ J * (F.flight.initialError G.flight + y) ∧
      ‖F.flight.binaryError G.flight K‖ ≤ J * (F.flight.initialError G.flight + y) at hh
  have hJH : J * M + J ≤ H := by
    unfold H
    have ha := le_mul_of_one_le_left hM₀ hρ
    nlinarith only [hR₀, mul_le_mul_of_nonneg_left ha hJ₀]
  have hvel : J * (F.flight.initialError G.flight + y) ≤ H * (S + y) := by
    have ha := mul_le_mul_of_nonneg_left (add_le_add_right hinit y) hJ₀
    nlinarith only [ha, mul_le_mul_of_nonneg_right hJH hS₀, mul_le_mul_of_nonneg_right hJH hy,
      mul_nonneg (mul_nonneg hJ₀ hM₀) hy, mul_nonneg hJ₀ hS₀]
  refine ⟨?_, hh.2.1.trans hvel, ?_⟩
  · have hKterm : K * F.flight.initialError G.flight ≤ (ρ * M) * (L * S) := by
      calc
        _ ≤ (ρ * L) * (M * S) := mul_le_mul hKL hinit
          (by unfold PhaseFlight.initialError PhaseFlight.outgoingError; positivity [F.flight.error_nonneg G.flight 0])
          (by positivity)
        _ = _ := by ring
    have hd := norm_sub_le (F.finish.1 - G.finish.1 - F.flight.fullPositionError G.flight 0)
        (e - F.flight.fullPositionError G.flight 0)
    rw [sub_sub_sub_cancel_right] at hd
    rw [norm_sub_rev e (F.flight.fullPositionError G.flight 0)] at hd
    refine hd.trans ((add_le_add (hh.1.trans
      (mul_le_mul_of_nonneg_left (add_le_add hKterm le_rfl) hJ₀)) hDrift₁).trans ?_)
    have hLS := le_mul_of_one_le_left hS₀ hL
    unfold H
    nlinarith only [mul_le_mul_of_nonneg_left hLS hR₀, mul_nonneg hR₀ hy,
      mul_nonneg (mul_nonneg hJ₀ (mul_nonneg hρ₀ hM₀)) hy,
      mul_nonneg hJ₀ (mul_nonneg hL₀.le hS₀)]
  · intro hy₀
    have hv := hh.2.2.trans hvel
    change y = 0 at hy₀
    rw [hy₀, add_zero] at hv
    exact F.flight.relativeError_arrival G.flight harr (by positivity [zero_le_one.trans hH, hS₀])
      (by simpa only [F.arrival_dist G harr] using hy₀) hv

end TwoArrivals
