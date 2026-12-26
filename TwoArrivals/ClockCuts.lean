module

public import TwoArrivals.PhaseFlight
public import Mathlib.Algebra.Order.Floor.Ring

/-! # Rounding a terminal cut without losing separation or phase length -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody

theorem exists_integer_tick {clock : ℝ ≃o ℝ} {a b r R : ℝ}
    (hr : 0 < r) (hab : a ≤ b) (hzero : clock a = 0)
    (hlip : ∀ s t : ℝ, s ≤ t → clock t - clock s ∈ Icc (r * (t - s)) (R * (t - s))) :
    ∃ k : ℕ, clock.symm k ∈ Icc a b ∧ b - clock.symm k ≤ r⁻¹ ∧
      r * (b - a) - 1 ≤ k ∧ (k : ℝ) ≤ R * (b - a) := by
  let k := ⌊clock b⌋₊
  have hb : 0 ≤ clock b := hzero ▸ clock.monotone hab
  have hk₁ : (k : ℝ) ≤ clock b := Nat.floor_le hb
  have hk₂ : clock b < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hck : clock.symm k ∈ Icc a b := (clock_inverse_bounds hzero hlip
    ⟨Nat.cast_nonneg k, hk₁⟩).1
  have hcb := hlip (clock.symm k) b hck.2
  rw [OrderIso.apply_symm_apply] at hcb
  have hlb := hlip a b hab
  rw [hzero, sub_zero] at hlb
  refine ⟨k, hck, ?_, by linarith [hlb.1], hk₁.trans hlb.2⟩
  rw [← one_div, le_div_iff₀ hr]
  nlinarith only [hcb.1, hk₂]

theorem phase_distances {clock : ℝ ≃o ℝ} {a₀ a b b₀ r R A K : ℝ}
    (hR : 0 < R) (ha : A / R ≤ a - a₀) (hb : A / R ≤ b₀ - b)
    (ha₀ : clock a = 0) (hb₀ : clock b = K)
    (hlip : ∀ s t : ℝ, s ≤ t → clock t - clock s ∈ Icc (r * (t - s)) (R * (t - s)))
    {θ : ℝ} (hθ : θ ∈ Icc 0 K) :
    (A + θ) / R ≤ clock.symm θ - a₀ ∧
      (A + K - θ) / R ≤ b₀ - clock.symm θ := by
  have ht : clock.symm θ ∈ Icc a b := (clock_inverse_bounds ha₀ hlip
    ⟨hθ.1, hb₀.symm ▸ hθ.2⟩).1
  have hleft := (hlip a (clock.symm θ) ht.1).2
  have hright := (hlip (clock.symm θ) b ht.2).2
  rw [OrderIso.apply_symm_apply, ha₀, sub_zero] at hleft
  rw [OrderIso.apply_symm_apply, hb₀] at hright
  have hl := (div_le_iff₀ hR).mp ha
  have hr := (div_le_iff₀ hR).mp hb
  constructor <;> rw [div_le_iff₀ hR]
  · nlinarith only [hleft, hl]
  · nlinarith only [hright, hr]

theorem exists_phaseFlight_of_tick {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    (I : TripleLabels) {arr : Label} {c C σ A K a b : ℝ} {q v : ℝ → Config}
    (hc : 0 < c) (hC : 0 < C) (hab : a ≤ b)
    (hreg : IsRegularOn m q v (Icc a b))
    (he : (I.motion m hm q v).Elliptic (I.pair m hm) c C (Icc a b))
    (hv : ∀ t ∈ Icc a b, ‖v t‖ ≤ C)
    (hphase : (I.motion m hm q v).phaseAt (I.pair m hm) a b = K)
    (hgap : ∀ t ∈ Icc a b,
      let θ := (I.motion m hm q v).phaseAt (I.pair m hm) a t
      FlightGap I.binary I.third arr σ (outKernel A θ) (inKernel A K θ) K⁻¹ (q t)) :
    ∃ F : PhaseFlight m hm I arr c C σ A K,
      F.position 0 = q a ∧ F.velocity 0 = v a ∧ F.position K = q b ∧ F.velocity K = v b := by
  obtain ⟨clock, hzero, hder, hlip, hAt⟩ := (I.motion m hm q v).exists_clock
    (I.pair m hm) hc hC hab (I.motion_solves m hm hreg) he
  have hb : clock b = K := (hAt b ⟨hab, le_rfl⟩).symm.trans hphase
  have ht (θ : ℝ) (hθ : θ ∈ Icc 0 K) : clock.symm θ ∈ Icc a b :=
    (clock_inverse_bounds hzero hlip ⟨hθ.1, hb.symm ▸ hθ.2⟩).1
  have hsub : clock.symm '' Icc 0 K ⊆ Icc a b := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact ht θ hθ
  refine ⟨⟨q, v, clock, fun s hs ↦ hreg s (hsub hs), fun s hs ↦ he s (hsub hs),
    fun θ hθ ↦ hv _ (ht θ hθ), fun θ hθ ↦ hder _ (ht θ hθ), ?_⟩, ?_⟩
  · intro θ hθ
    have hg := hgap (clock.symm θ) (ht θ hθ)
    dsimp only at hg
    rw [hAt _ (ht θ hθ), OrderIso.apply_symm_apply] at hg
    exact hg
  · dsimp only [PhaseFlight.position, PhaseFlight.velocity]
    rw [← hzero, ← hb, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact ⟨rfl, rfl, rfl, rfl⟩

end TwoArrivals
