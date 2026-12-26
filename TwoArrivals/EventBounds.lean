module

public import TwoArrivals.TickUnion
public import TwoArrivals.RawReplay

/-! # Compact normalized snapshots and their one-tick-pair measure bound -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set MeasureTheory Metric SixBody
open scoped ENNReal NNReal

def snapshotConstraint (m : Label → ℝ) (I : Itinerary) (A W C R D J Y L : ℝ)
    (p : ReplayCoordinates × Space × Space) : Prop :=
  (p.1.1.1, p.2.1, p.2.2) ∈ replayPrefixBox A W C R Y ∧
  ‖p.1.1.2.1‖ ≤ R ∧ ‖p.1.1.2.2‖ ≤ D * L ∧ ‖p.1.2.1‖ ≤ D * L ∧ ‖p.1.2.2‖ ≤ D * L ∧
  ‖spinShift m I p.1 + m I.last • FiveBodyGlobalMotion.spin p.1.1.2.2 p.1.1.2.1‖ ≤ J * W

@[local fun_prop]
theorem continuous_spin_comp {X : Type*} [TopologicalSpace X] {f g : X → Space}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ FiveBodyGlobalMotion.spin (f x) (g x)) :=
  FiveBodyGlobalMotion.continuous_spin.comp (hf.prodMk hg)

set_option maxHeartbeats 900000 in
theorem isClosed_snapshotConstraint (m : Label → ℝ) (I : Itinerary) (A W C R D J Y L : ℝ) :
    IsClosed {p | snapshotConstraint m I A W C R D J Y L p} := by
  have hPrefix : IsClosed (replayPrefixBox A W C R Y) :=
    isClosed_closedBall.prod isClosed_closedBall |>.prod
      (isClosed_closedBall.prod isClosed_closedBall |>.prod isClosed_closedBall) |>.prod
      (isClosed_closedBall.prod isClosed_closedBall)
  have hSpin : Continuous (fun p : ReplayCoordinates × Space × Space ↦
      spinShift m I p.1 + m I.last • FiveBodyGlobalMotion.spin p.1.1.2.2 p.1.1.2.1) := by
    let Z := ReplayCoordinates × Space × Space
    have h₁ : Continuous (fun p : Z ↦ FiveBodyGlobalMotion.spin p.1.1.1.2.1.1 (p.1.1.1.2.2 0)) := by
      apply continuous_spin_comp <;> fun_prop
    have h₂ : Continuous (fun p : Z ↦ FiveBodyGlobalMotion.spin p.1.1.1.2.1.2 (p.1.1.1.2.2 1)) := by
      apply continuous_spin_comp <;> fun_prop
    have h₃ : Continuous (fun p : Z ↦ FiveBodyGlobalMotion.spin p.1.2.1 (p.1.1.1.2.2 2)) := by
      apply continuous_spin_comp <;> fun_prop
    have h₄ : Continuous (fun p : Z ↦ FiveBodyGlobalMotion.spin p.1.2.2 (p.1.1.1.2.2 3)) := by
      apply continuous_spin_comp <;> fun_prop
    have h₅ : Continuous (fun p : Z ↦ FiveBodyGlobalMotion.spin p.1.1.2.2 p.1.1.2.1) := by
      apply continuous_spin_comp <;> fun_prop
    exact ((((h₁.const_smul (m I.second)).add (h₂.const_smul (m I.departure))).add
      (h₃.const_smul (m I.target₁))).add (h₄.const_smul (m I.target₂))).add
      (h₅.const_smul (m I.last))
  change IsClosed ({p : ReplayCoordinates × Space × Space | (p.1.1.1, p.2.1, p.2.2) ∈ replayPrefixBox A W C R Y} ∩
    ({p | ‖p.1.1.2.1‖ ≤ R} ∩ ({p | ‖p.1.1.2.2‖ ≤ D * L} ∩
      ({p | ‖p.1.2.1‖ ≤ D * L} ∩ ({p | ‖p.1.2.2‖ ≤ D * L} ∩
        {p | ‖spinShift m I p.1 + m I.last •
          FiveBodyGlobalMotion.spin p.1.1.2.2 p.1.1.2.1‖ ≤ J * W})))))
  refine IsClosed.inter (hPrefix.preimage ?_) (IsClosed.inter ?_ (IsClosed.inter ?_
    (IsClosed.inter ?_ (IsClosed.inter ?_ (isClosed_le hSpin.norm continuous_const)))))
  · fun_prop
  all_goals apply isClosed_le _ continuous_const; fun_prop

def EventSlice.normalizedSnapshot (Q : EventSlice) {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    (I : Itinerary) (A W C R D J Y : ℝ) : Set Phase :=
  replayChart m hm I ⁻¹'
    (Prod.fst '' (Q.chartGraph hm I ∩ {p | snapshotConstraint m I A W C R D J Y Q.L p}))

theorem EventSlice.isCompact_normalizedSnapshot (Q : EventSlice) {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    (I : Itinerary) (hc : 0 < Q.c) (A W C R D J Y : ℝ) :
    IsCompact (Q.normalizedSnapshot hm I A W C R D J Y) :=
  (replayChart m hm I).toContinuousLinearEquiv.toHomeomorph.isCompact_preimage.mpr
    (((Q.isCompact_chartGraph hm I hc).inter_right (isClosed_snapshotConstraint m I A W C R D J Y Q.L)).image
      continuous_fst)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1000000 in
theorem exists_normalized_snapshot_volume {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : Itinerary)
    {c C σ : ℝ} (hc : 0 < c) (hC : 0 < C) (hσ : 0 < σ) :
    ∃ A₁ A₂ : ℝ, 1 ≤ A₁ ∧ 1 ≤ A₂ ∧
      ∀ {f T ρ : ℝ}, 0 < f → 0 ≤ T → 1 ≤ ρ →
      ∃ B ≥ (1 : ℝ), ∀ {A C₀ R D J Y : ℝ}, 0 ≤ A → 0 ≤ C₀ → 0 < R → 0 ≤ D → 0 ≤ J → 0 ≤ Y →
      ∃ M ≥ (0 : ℝ), ∀ (Q : EventSlice), Q.c = c → Q.C = C → Q.σ = σ → Q.f = f →
        Q.A₁ = A₁ → Q.A₂ = A₂ → 0 < Q.lowerDuration → 1 ≤ Q.L → 2 * B ≤ Q.L →
        A₁ ≤ Q.K₁ → Q.L ≤ ρ * Q.K₁ → Q.K₁ ≤ ρ * Q.L → Q.u₁ ∈ Icc 0 T →
        A₂ ≤ Q.K₂ → Q.L ≤ ρ * Q.K₂ → Q.K₂ ≤ ρ * Q.L → Q.u₂ ∈ Icc 0 T →
        ∀ {W : ℝ}, 1 ≤ W →
          volume (Q.normalizedSnapshot hm I A W C₀ R D J Y) ≤ ENNReal.ofReal (M * W ^ 5 * Q.L) := by
  obtain ⟨A₁, A₂, hA₁, hA₂, hComparison⟩ := exists_arrivals_chart_estimates hm I hc hC hσ
  obtain ⟨factor, hFactor⟩ := exists_replay_chart_volumeFactor hm I
  refine ⟨A₁, A₂, hA₁, hA₂, ?_⟩
  intro f T ρ hf hT hρ
  obtain ⟨B, hB, hBound⟩ := hComparison hf hT hρ
  refine ⟨B, hB, ?_⟩
  intro A C₀ R D J Y hA hC₀ hR hD hJ hY
  obtain ⟨M, hM, hVol⟩ := volume_of_one_tick_pair hm I (B := ⟨B, zero_le_one.trans hB⟩) hA hC₀ hR hD hJ hY
  refine ⟨factor * M, by positivity, ?_⟩
  intro Q hqc hqC hqσ hqf hqA₁ hqA₂ hmin hL hwide hk₁ hlk₁ hk₁l hu₁ hk₂ hlk₂ hk₂l hu₂ W hW
  have hqc₀ : 0 < Q.c := hqc ▸ hc
  have hqC₀ : 0 < Q.C := hqC ▸ hC
  let G := Q.chartGraph hm I ∩ {p | snapshotConstraint m I A W C₀ R D J Y Q.L p}
  let S := Prod.fst '' G
  have hG : IsCompact G := (Q.isCompact_chartGraph hm I hqc₀).inter_right
    (isClosed_snapshotConstraint m I A W C₀ R D J Y Q.L)
  obtain ⟨f₁, f₂, hf₁, hf₂, hRec⟩ := continuous_records_of_compact_graph hG
    ((Q.chartGraph_injOn hm I hqc₀ hqC₀ hmin).mono inter_subset_left)
  have hData (p : ReplayCoordinates) (hp : p ∈ S) :
      (p, f₁ p, f₂ p) ∈ G ∧
      ∃ F : Arrivals m hm I Q.c Q.C Q.σ Q.f Q.L Q.A₁ Q.A₂ Q.K₁ Q.K₂ Q.u₁ Q.u₂,
        p = replayChart m hm I F.first.start ∧ f₁ p = F.first.arrival ∧ f₂ p = F.second.arrival := by
    obtain ⟨⟨_, y₁, y₂⟩, hy, rfl⟩ := hp
    have hEq := hRec _ hy
    refine ⟨?_, ?_⟩
    · rw [show (f₁ _, f₂ _) = (y₁, y₂) from hEq]
      exact hy
    · obtain ⟨_, ⟨r, hr, rfl⟩, hh⟩ := hy.1
      obtain ⟨F, h₀, h₁, h₂⟩ := Q.realizes_witness hm I hqc₀ hqC₀ hmin hr
      exact ⟨F, (congrArg Prod.fst hh).symm.trans (congrArg (replayChart m hm I) h₀.symm),
        (congrArg Prod.fst hEq).trans ((congrArg (fun x : ReplayCoordinates × Space × Space ↦ x.2.1)
          hh).symm.trans h₁.symm),
        (congrArg Prod.snd hEq).trans ((congrArg (fun x : ReplayCoordinates × Space × Space ↦ x.2.2)
          hh).symm.trans h₂.symm)⟩
  have hPair : ∀ p ∈ S, ∀ q ∈ S, p.1.1 = q.1.1 → p.1.2.1 = q.1.2.1 →
      let D := positionDiscrepancy p q
      dist (positionOne p) (positionOne q) ≤ B * (D / Q.L + dist (f₁ p) (f₁ q)) ∧
      (f₁ p = f₁ q → dist (positionTwo p) (positionTwo q) ≤ B * (D / Q.L + dist (f₂ p) (f₂ q))) := by
    intro p hp q hq he hv
    obtain ⟨_, F, rfl, hF₁, hF₂⟩ := hData p hp
    obtain ⟨_, E, rfl, hE₁, hE₂⟩ := hData q hq
    rw [hF₁, hF₂, hE₁, hE₂]
    rw [← hqc, ← hqC, ← hqσ, ← hqf, ← hqA₁, ← hqA₂] at hBound
    exact hBound hL (hqA₁ ▸ hk₁) hlk₁ hk₁l hu₁ (hqA₂ ▸ hk₂) hlk₂ hk₂l hu₂ F E he hv
  have hs := hVol hW hL hwide (hG.image continuous_fst) hf₁ hf₂
    (fun p hp ↦ (hData p hp).1.2.1) (fun p hp ↦ by
      have h := (hData p hp).1.2
      exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
    (fun p hp ↦ (hData p hp).1.2.2.2.2.2.2) hPair
  let E := Q.normalizedSnapshot hm I A W C₀ R D J Y
  have hE : MeasurableSet E := (Q.isCompact_normalizedSnapshot hm I hqc₀ _ _ _ _ _ _ _).measurableSet
  rw [hFactor E hE, show replayChart m hm I '' E = S from (replayChart m hm I).surjective.image_preimage S]
  exact (mul_le_mul_right hs _).trans_eq (by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul factor.coe_nonneg]
    congr 1
    ring)

end TwoArrivals
