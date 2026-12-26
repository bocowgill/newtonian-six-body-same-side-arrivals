module

public import TwoArrivals.EncodeReplay

/-! # Moving the observation to time zero without changing the phase record -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody

theorem physicalTickCondition_shift {m : Label → ℝ} {hm : ∀ i, 0 < m i}
    {I : TripleLabels} {arr : Label} {q v : ℝ → Config} {c C σ A K a b ζ : ℝ}
    (h : physicalTickCondition m hm I arr q v c C σ A K a b) :
    physicalTickCondition m hm I arr (fun t ↦ q (ζ + t)) (fun t ↦ v (ζ + t))
      c C σ A K (a - ζ) (b - ζ) := by
  let X := I.motion m hm q v
  let Y := I.motion m hm (fun t ↦ q (ζ + t)) (fun t ↦ v (ζ + t))
  let mass := I.pair m hm
  have hPhase (s : ℝ) : Y.phaseAt mass (a - ζ) s = X.phaseAt mass a (ζ + s) := by
    unfold TripleMotion.phaseAt
    let g := fun t ↦ Kepler.phaseRate mass.total (X.x t) (X.u t)
    change (∫ t in a - ζ..s, g (ζ + t)) = ∫ t in a..ζ + s, g t
    rw [intervalIntegral.integral_comp_add_left g ζ, add_sub_cancel]
  constructor
  · change Y.phaseAt mass (a - ζ) (b - ζ) = K
    rw [hPhase, add_sub_cancel]
    exact h.1
  · intro t ht
    have hts : ζ + t ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hRadius, hEnergy, hGap⟩ := h.2 (ζ + t) hts
    refine ⟨hRadius, hEnergy, ?_⟩
    change FlightGap I.binary I.third arr σ (outKernel A (Y.phaseAt mass (a - ζ) t))
      (inKernel A K (Y.phaseAt mass (a - ζ) t)) K⁻¹ (q (ζ + t))
    rw [hPhase]
    exact hGap

theorem ChosenCut.physicalTickCondition {m : Label → ℝ} {hm : ∀ i, 0 < m i} {I : TripleLabels}
    {arr : Label} {q v : ℝ → Config} {c C σ A L ρ a d : ℝ}
    (F : ChosenCut hm I arr q v c C σ A L ρ a d)
    {H lo hi : ℝ} (ha : lo + H ≤ a) (hd : d ≤ hi - H)
    (hFly : regularFlight m q v I.first I.second I.third arr c C H L lo hi) :
    physicalTickCondition m hm I arr q v c C σ A F.tick a F.time := by
  refine ⟨F.phase, fun t ht ↦ ?_⟩
  have hrs := hFly t ⟨ha.trans ht.1, ht.2.trans (F.time_mem.2.trans hd)⟩
  exact ⟨hrs.1.2, hrs.2.1, F.gap t ht⟩

end TwoArrivals
