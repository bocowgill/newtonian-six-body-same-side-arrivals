module

public import TwoArrivals.RealizeTick

/-! # Choosing a uniformly buffered integer phase cut on a raw flight -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody SixBody.Kepler

def rateLower (c C : ℝ) : ℝ := Real.sqrt (2 * c) / C

def rateUpper {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : TripleLabels) (c : ℝ) : ℝ :=
  Real.sqrt (2 * ((I.pair m hm).total / c)) / c

set_option maxHeartbeats 750000 in
theorem exists_rawCut {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : TripleLabels) {arr : Label}
    (harr : arr ∉ I.binary) {Q U : ℝ → Config} {c C H L a₀ b₀ a d A σ : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hσ : 0 < σ) (hA : 1 ≤ A)
    (hInt : a₀ + H ≤ a) (had : a ≤ d) (hEnd : d ≤ b₀ - H)
    (hFly : regularFlight m Q U I.first I.second I.third arr c C H L a₀ b₀)
    (hReg : IsRegularOn m Q U (Icc a d)) (hSpeed : ∀ t ∈ Icc a d, ‖U t‖ ≤ C)
    (hLen : A + 1 ≤ rateLower c C * (d - a))
    (hSig : 2 * σ * rateUpper hm I c ≤ c)
    (hStartPad : A / rateUpper hm I c ≤ a - a₀)
    (hEndPad : A / rateUpper hm I c ≤ b₀ - d)
    (hStartSize : 4 * C ≤ c * (a - a₀)) (hEndSize : 4 * C ≤ c * (b₀ - d))
    (hFar : σ * (rateUpper hm I c * (d - a)) + 2 * C ≤ c * L) :
    ∃ k : ℕ, ∃ b ∈ Icc a d,
      d - b ≤ (rateLower c C)⁻¹ ∧
      A ≤ k ∧ rateLower c C * (d - a) - 1 ≤ k ∧ (k : ℝ) ≤ rateUpper hm I c * (d - a) ∧
      (I.motion m hm Q U).phaseAt (I.pair m hm) a b = k ∧
      (∀ t ∈ Icc a b,
        let θ := (I.motion m hm Q U).phaseAt (I.pair m hm) a t
        FlightGap I.binary I.third arr σ (outKernel A θ) (inKernel A k θ) (k : ℝ)⁻¹ (Q t)) := by
  have hR : 0 < rateUpper hm I c := by unfold rateUpper; positivity [(I.pair m hm).total_pos]
  have hr : 0 < rateLower c C := by unfold rateLower; positivity
  have hsub : Icc a d ⊆ Icc (a₀ + H) (b₀ - H) := Icc_subset_Icc hInt hEnd
  let X := I.motion m hm Q U
  have hEll : X.Elliptic (I.pair m hm) c C (Icc a d) := by
    intro t ht
    have h := hFly t (hsub ht)
    have hn := norm_relative_velocity_le hm I (q := Q) (hSpeed t ht)
    refine ⟨?_, ?_, hn⟩
    · change ‖Q t I.second - Q t I.first‖ ∈ Icc c C
      rw [norm_sub_rev]
      exact h.1
    · change energy (m I.first + m I.second) (Q t I.second - Q t I.first)
        (U t I.second - U t I.first) ≤ -c
      have hEnergy := h.2.1
      unfold energy pairEnergy FiveBodyGlobalMotion.newton at *
      rw [norm_sub_rev (Q t I.second), norm_sub_rev (U t I.second)]
      rw [show (m I.first + m I.second) * -(1 / ‖Q t I.first - Q t I.second‖) =
        -((m I.first + m I.second) / ‖Q t I.first - Q t I.second‖) by ring]
      exact hEnergy
  obtain ⟨clock, hzero, _, hLip, hAt⟩ := X.exists_clock (I.pair m hm) hc hC had
    (I.motion_solves m hm hReg) hEll
  obtain ⟨k, hb, hTail, hk₁, hk₂⟩ := exists_integer_tick hr had hzero hLip
  let b := clock.symm k
  have hkb : clock b = k := clock.apply_symm_apply _
  have hkA : A ≤ (k : ℝ) := by linarith
  have htB : Icc a b ⊆ Icc a d := Icc_subset_Icc_right hb.2
  have hPad : A / rateUpper hm I c ≤ b₀ - b := hEndPad.trans (by linarith [hb.2])
  refine ⟨k, b, hb, hTail, hkA, hk₁, hk₂, (hAt b hb).trans hkb, ?_⟩
  intro t ht
  dsimp only
  let θ := X.phaseAt (I.pair m hm) a t
  have hθeq : θ = clock t := hAt t (htB ht)
  have hθ : θ ∈ Icc 0 (k : ℝ) := by
    rw [hθeq, ← hzero, ← hkb]
    exact ⟨clock.monotone ht.1, clock.monotone ht.2⟩
  have hh₀ : clock.symm θ = t := by rw [hθeq, OrderIso.symm_apply_apply]
  have hDistances := phase_distances hR hStartPad hPad hzero hkb hLip hθ
  rw [hh₀] at hDistances
  have hLeft := (div_le_iff₀ hR).mp hDistances.1
  have hRight := (div_le_iff₀ hR).mp hDistances.2
  have hstart : 4 * C ≤ c * (t - a₀) :=
    hStartSize.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.1 _) hc.le)
  have hend : 4 * C ≤ c * (b₀ - t) :=
    hEndSize.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (ht.2.trans hb.2) _) hc.le)
  have hStart₀ : 0 ≤ t - a₀ := le_trans
    (by positivity : 0 ≤ A / rateUpper hm I c)
    (hStartPad.trans (sub_le_sub_right ht.1 _))
  have hEnd₀ : 0 ≤ b₀ - t := le_trans
    (by positivity : 0 ≤ A / rateUpper hm I c)
    (hEndPad.trans (sub_le_sub_left (ht.2.trans hb.2) _))
  apply regularFlight_particleGap hm I harr hFly (hsub (htB ht))
  · change σ / outKernel A θ + 2 * C ≤ _
    rw [outKernel, div_inv_eq_mul]
    nlinarith only [hstart, mul_le_mul_of_nonneg_left hLeft hσ.le,
      mul_le_mul_of_nonneg_right hSig hStart₀]
  · change σ / inKernel A k θ + 2 * C ≤ _
    rw [inKernel, div_inv_eq_mul]
    nlinarith only [hend, mul_le_mul_of_nonneg_left hRight hσ.le,
      mul_le_mul_of_nonneg_right hSig hEnd₀]
  · rw [div_inv_eq_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hk₂ hσ.le) le_rfl).trans hFar

end TwoArrivals
