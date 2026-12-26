module

public import TwoArrivals.SnapshotConstraints

/-! # A normalized raw trajectory meets the compact snapshot constraints -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set Finset MeasureTheory Metric SixBody
open scoped NNReal

structure RawSnapshot (m : Label → ℝ) (I : Itinerary) (c C H L : ℝ) where
  q : ℝ → Config
  v : ℝ → Config
  s₁ : ℝ
  s₂ : ℝ
  len₁ : s₁ ∈ Icc (c * L) (C * L)
  len₂ : s₂ - s₁ ∈ Icc (c * L) (C * L)
  regular : IsRegularOn m q v (Icc 0 s₂)
  speed : ∀ t ∈ Icc 0 s₂, ‖v t‖ ≤ C
  sep : ∀ t ∈ Icc 0 s₂, ∀ i j, i ≠ j → c ≤ ‖q t j - q t i‖
  initialDiameter : ∀ i j, ‖q 0 j - q 0 i‖ ≤ C * L
  triple₀ : smallTriple I.firstTriple (q 0) C
  triple₁ : smallTriple I.middleTriple (q s₁) C
  triple₂ : smallTriple I.lastTriple (q s₂) C
  raw₁ : regularFlight m q v I.first I.second I.departure I.target₁ c C H L 0 s₁
  raw₂ : regularFlight m q v I.nextFirst I.nextSecond I.nextDeparture I.target₂ c C H L s₁ s₂

theorem acceleration_norm_bounded {m : Label → ℝ} (hm : ∀ i, 0 < m i) {c : ℝ} (hc : 0 < c)
    {q : Config} (hSep : ∀ i j, i ≠ j → c ≤ ‖q j - q i‖) :
    ‖acceleration m q‖ ≤ (∑ i, m i) / c ^ 2 := by
  have hN : 0 ≤ ∑ i, m i := sum_nonneg fun i _ ↦ (hm i).le
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  unfold acceleration
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ univ.erase i, (m j / c ^ 2) := by
      apply sum_le_sum
      intro j hj
      have hs := hSep i j (ne_of_mem_erase hj).symm
      have hp := hc.trans_le hs
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hm j).le (pow_nonneg hp.le 3))]
      calc
        _ = m j / ‖q j - q i‖ ^ 2 := by field_simp
        _ ≤ m j / c ^ 2 := div_le_div_of_nonneg_left (hm j).le (pow_pos hc 2)
          (pow_le_pow_left₀ hc.le hs 2)
    _ ≤ ∑ j : Label, m j / c ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ ↦ by positivity [(hm j).le]
    _ = _ := by rw [sum_div]

def snapshotDiameterBound (C : ℝ) : ℝ := C + 4 * C ^ 2

def snapshotRange (A W C L : ℝ) : ℝ := A * W ^ 2 + snapshotDiameterBound C * L + C

def snapshotLipschitz (m : Label → ℝ) (c C L : ℝ) : ℝ≥0 :=
  Real.toNNReal (2 * C * L * max C ((∑ i, m i) / c ^ 2))

def snapshotSpin (m : Label → ℝ) (A : ℝ) : ℝ := A + (∑ i, m i) * A ^ 2

theorem RawSnapshot.separation_variation {m : Label → ℝ} {I : Itinerary} {c C H L : ℝ}
    (P : RawSnapshot m I c C H L) {s : ℝ} (hs : s ∈ Icc 0 P.s₂) (i j : Label) :
    ‖P.q s j - P.q s i‖ ≤ C * L + 2 * C * s := by
  have h := position_displacement hs.1
    (fun t ht ↦ P.regular t (Icc_subset_Icc_right hs.2 ht))
    (fun t ht ↦ P.speed t (Icc_subset_Icc_right hs.2 ht))
  have hi := (norm_le_pi_norm (P.q s - P.q 0) i).trans h
  have hj := (norm_le_pi_norm (P.q s - P.q 0) j).trans h
  change ‖P.q s i - P.q 0 i‖ ≤ _ at hi
  change ‖P.q s j - P.q 0 j‖ ≤ _ at hj
  rw [show P.q s j - P.q s i =
    (P.q 0 j - P.q 0 i) + ((P.q s j - P.q 0 j) - (P.q s i - P.q 0 i)) by abel]
  exact (norm_add_le _ _).trans ((add_le_add (P.initialDiameter _ _)
    ((norm_sub_le _ _).trans (add_le_add hj hi))).trans_eq (by ring))

set_option maxHeartbeats 1000000 in
theorem RawSnapshot.choose_observation {m : Label → ℝ} {hm : ∀ i, 0 < m i} {I : Itinerary}
    {c C H σ A₁ A₂ L : ℝ} (J : CutSchedule m hm I c C H σ A₁ A₂)
    (hc : 0 < c) (hC : 0 < C) (hσ : 0 < σ) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂)
    (hL : J.threshold ≤ L) {f A W ζ : ℝ} (hW : 0 < W) (hζ : ζ ∈ Icc (0 : ℝ) 1)
    (hDelay : f * L + 2 * C * (2 * J.buffer + J.radius) ≤ σ * (L / J.ratio))
    (P : RawSnapshot m I c C H L)
    (hZ : ∀ s ∈ Icc 0 P.s₂, ‖center m univ (P.q s)‖ ≤ A * W ^ 2 ∧
      ‖center m univ (P.v s)‖ ≤ A / W ∧
      ‖FiveBodyGlobalMotion.totalSpin m (P.q s) (P.v s)‖ ≤ A * W) :
    ∃ k₁ k₂ : ℕ, A₁ ≤ k₁ ∧ A₂ ≤ k₂ ∧ L ≤ J.ratio * k₁ ∧ L ≤ J.ratio * k₂ ∧
      (k₁ : ℝ) ≤ J.ratio * L ∧ (k₂ : ℝ) ≤ J.ratio * L ∧
      (P.q ζ, P.v ζ) ∈
        (scheduledSlice J L f (snapshotRange A W C L) (snapshotLipschitz m c C L) k₁ k₂).normalizedSnapshot hm I A W (3 * C) (6 * C) (3 * C)
            (snapshotSpin m A) (C + 2 * C * (J.buffer + J.radius)) := by
  have hL₁ := J.scaleLower.trans hL
  have hL₀ := zero_le_one.trans hL₁
  have hB₀ : 0 ≤ J.buffer := zero_le_one.trans J.nearBuffer
  have hMax : P.s₂ ≤ 2 * C * L := by linarith [P.len₁.2, P.len₂.2]
  have hRange (s : ℝ) (hs : s ∈ Icc 0 P.s₂) : ‖(P.q s, P.v s)‖ ≤ snapshotRange A W C L := by
    obtain ⟨hQ, _, _⟩ := hZ s hs
    have hD (i j : Label) : ‖P.q s j - P.q s i‖ ≤ snapshotDiameterBound C * L := by
      have h := P.separation_variation hs i j
      unfold snapshotDiameterBound
      nlinarith only [h, mul_le_mul_of_nonneg_left (hs.2.trans hMax) (show 0 ≤ 2 * C by positivity)]
    have hPos (i : Label) : ‖P.q s i‖ ≤ snapshotDiameterBound C * L + A * W ^ 2 := by
      have hh := norm_sub_center_le hm (univ_nonempty (α := Label)) (e := P.q s) (u := P.q s i)
        (fun j _ ↦ hD j i)
      have hz := norm_add_le (P.q s i - center m univ (P.q s)) (center m univ (P.q s))
      rw [sub_add_cancel] at hz
      exact hz.trans (add_le_add hh hQ)
    have hPos₀ : 0 ≤ snapshotDiameterBound C * L + A * W ^ 2 :=
      (norm_nonneg _).trans (hPos 0)
    rw [Prod.norm_def]
    unfold snapshotRange
    refine max_le ?_ ((P.speed s hs).trans ?_)
    · exact ((pi_norm_le_iff_of_nonneg hPos₀).mpr hPos).trans (by linarith)
    · linarith
  have hLip (s : ℝ) (hs : s ∈ Icc 0 P.s₂) :
      ‖(2 * C * L) • ((P.v s, acceleration m (P.q s)) : Phase)‖ ≤ (snapshotLipschitz m c C L : ℝ) := by
    unfold snapshotLipschitz
    rw [Real.coe_toNNReal _ (by positivity), norm_smul, Real.norm_of_nonneg (by positivity), Prod.norm_def]
    exact mul_le_mul_of_nonneg_left (max_le ((P.speed s hs).trans (le_max_left _ _))
      ((acceleration_norm_bounded hm hc (P.sep s hs)).trans (le_max_right _ _))) (by positivity)
  obtain ⟨k₁, k₂, hA₁', hA₂', hk₁, hk₂, hU₁, hU₂, b₁, b₂, hb₁, hb₂, hTail₁, hTail₂, hObs⟩ :=
    raw_path_observed J hc hC hσ hA₁ hA₂ hL hζ P.len₁ P.len₂ P.raw₁ P.raw₂ P.regular P.speed
      P.sep hRange hLip hDelay
  have h12 : P.s₁ ≤ P.s₂ := by linarith [P.len₂.1, mul_nonneg hc.le hL₀]
  have hζ' : ζ ∈ Icc 0 P.s₂ := ⟨hζ.1, by linarith [hb₁.1, hb₁.2]⟩
  have hBound (i j : Label) : ‖P.q ζ j - P.q ζ i‖ ≤ 3 * C * L := by
    nlinarith only [P.separation_variation hζ' i j, mul_le_mul_of_nonneg_left hζ.2 hC.le,
      mul_le_mul_of_nonneg_left hL₁ hC.le]
  have hInternal (i j : Label) (hi : i ∈ I.firstTriple) (hj : j ∈ I.firstTriple) :
      ‖P.q ζ j - P.q ζ i‖ ≤ 3 * C := by
    have h := position_displacement hζ.1
      (fun s hs ↦ P.regular s (Icc_subset_Icc_right hζ'.2 hs))
      (fun s hs ↦ P.speed s (Icc_subset_Icc_right hζ'.2 hs))
    have hi' := (norm_le_pi_norm (P.q ζ - P.q 0) i).trans h
    have hj' := (norm_le_pi_norm (P.q ζ - P.q 0) j).trans h
    change ‖P.q ζ i - P.q 0 i‖ ≤ _ at hi'
    change ‖P.q ζ j - P.q 0 j‖ ≤ _ at hj'
    rw [show P.q ζ j - P.q ζ i =
      (P.q 0 j - P.q 0 i) + ((P.q ζ j - P.q 0 j) - (P.q ζ i - P.q 0 i)) by abel]
    have hh := (norm_add_le _ _).trans (add_le_add (P.triple₀ j hj i hi)
      ((norm_sub_le _ _).trans (add_le_add hj' hi')))
    linarith only [hh, mul_le_mul_of_nonneg_left hζ.2 hC.le]
  have hc₁ : smallTriple (insert I.target₁ I.firstLeg.binary) (P.q P.s₁) C := by
    rw [I.firstLeg_arrival]
    exact P.triple₁
  have hc₂ : smallTriple (insert I.target₂ I.secondLeg.binary) (P.q P.s₂) C := by
    convert P.triple₂ using 1
    change insert I.target₂ {I.nextFirst, I.nextSecond} = {I.nextFirst, I.nextSecond, I.target₂}
    ext i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hsub₁ : Icc b₁ P.s₁ ⊆ Icc 0 P.s₂ :=
    Icc_subset_Icc (by linarith [hζ.1, hb₁.1]) h12
  have hsub₂ : Icc b₂ P.s₂ ⊆ Icc 0 P.s₂ :=
    Icc_subset_Icc (by linarith [hζ.1, hb₁.1, hb₂.1,
      (inv_nonneg.mpr (show 0 < rateLower c C by unfold rateLower; positivity).le).trans J.firstRate]) le_rfl
  have hY₁ := arrival_record_bound hm (PhaseFlight.binary_nonempty (I := I.firstLeg))
    (by linarith [hb₁.2]) (fun t ht ↦ P.regular t (hsub₁ ht)) (fun t ht ↦ P.speed t (hsub₁ ht)) hTail₁ hc₁
  have hY₂ := arrival_record_bound hm (PhaseFlight.binary_nonempty (I := I.secondLeg))
    (by linarith [hb₂.2]) (fun t ht ↦ P.regular t (hsub₂ ht)) (fun t ht ↦ P.speed t (hsub₂ ht)) hTail₂ hc₂
  refine ⟨k₁, k₂, hA₁', hA₂', hk₁, hk₂, hU₁, hU₂, ?_⟩
  let z : Phase := (P.q ζ, P.v ζ)
  let y₁ := record m I.firstLeg.binary I.target₁ (P.q b₁)
  let y₂ := record m I.secondLeg.binary I.target₂ (P.q b₂)
  obtain ⟨hQ, hV, hS⟩ := hZ ζ hζ'
  have hFirst : I.first ∈ I.firstTriple := by simp [Itinerary.firstTriple]
  have hSecond : I.second ∈ I.firstTriple := by simp [Itinerary.firstTriple]
  have hThird : I.departure ∈ I.firstTriple := by simp [Itinerary.firstTriple]
  refine ⟨(replayChart m hm I z, y₁, y₂), ⟨?_, ?_⟩, rfl⟩
  · exact ⟨(z, y₁, y₂), hObs, rfl⟩
  · have hA : 0 ≤ A :=
      nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hQ) (pow_pos hW 2)
    have hVel : ∀ i : Label, ‖z.2 i‖ ≤ 3 * C := fun i ↦
      (norm_le_pi_norm (P.v ζ) i).trans ((P.speed ζ hζ').trans (by linarith))
    have hh := snapshotConstraint_of_geometry (z := z) (D := 3 * C) (L := L) hm I
      hA hW (by positivity) hQ hV hS ⟨hInternal _ _ hFirst hSecond, hInternal _ _ hFirst hThird⟩
      hVel (hBound I.first) hY₁ hY₂
    rw [show (2 : ℝ) * (3 * C) = 6 * C by ring] at hh
    exact hh

end TwoArrivals
