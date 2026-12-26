module

public import SixBody.FlightComparison

/-!
# Bounds on the early part of an admissible physical flight
-/

@[expose] public noncomputable section

namespace SixBody

open Set Finset Kepler
open FiveBodyGlobalMotion (Space PairMass change_le_const)

structure Outbound (m : Label → ℝ) (D : Finset Label) (c C s₀ L : ℝ)
    (F : Flight) (Q U : ℝ → Config) : Prop where
  regular : IsRegularOn m Q U (Icc 0 F.endpoint)
  admissible : F.IsAdmissible m D c C s₀ L Q U
  speeds : ∀ s ∈ Icc 0 F.endpoint, ∀ i, ‖U s i‖ ≤ C
  core : ∀ s ∈ Icc 0 s₀, ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ‖Q s j - Q s i‖ ∈ Icc c C
  exterior : ∀ i j : Label, i ≠ j → (i ∉ D ∨ j ∉ D) →
    ‖Q 0 j - Q 0 i‖ ∈ Icc (c * L) (C * L)

variable {m : Label → ℝ} {D : Finset Label} {c C s₀ L : ℝ}
  {F : Flight} {Q U : ℝ → Config}

theorem Outbound.elliptic (b : Outbound m D c C s₀ L F Q U) (hm : ∀ i, 0 < m i)
    (I : TripleLabels) (hf : F.first = I.first) (hs : F.second = I.second)
    {a t : ℝ} (ha₀ : 0 ≤ a) (ha : s₀ ≤ a) (ht : t ≤ F.endpoint) :
    (I.motion m hm Q U).Elliptic (I.pair m hm) c C (Icc a t) := by
  intro s hst
  have hb := b.admissible.2.2.2.2.2.2.2.2.2 s ⟨ha.trans hst.1, hst.2.trans ht⟩
  obtain ⟨hR, hE, _, _⟩ := hb
  have hmem : s ∈ Icc 0 F.endpoint := ⟨ha₀.trans hst.1, hst.2.trans ht⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [TripleLabels.motion, norm_sub_rev (Q s I.second), hf, hs] using hR
  · simpa only [TripleLabels.motion, TripleLabels.pair, PairMass.total,
      energy, pairEnergy, FiveBodyGlobalMotion.newton, mul_neg, mul_one_div, ← sub_eq_add_neg,
      norm_sub_rev (Q s I.second), norm_sub_rev (U s I.second), hf, hs] using hE
  · dsimp [TripleLabels.motion]
    exact (norm_sub_le _ _).trans (by linarith [b.speeds s hmem I.first, b.speeds s hmem I.second])
  · dsimp [TripleLabels.motion]
    have hb := (I.pair m hm).center_norm (b.speeds s hmem I.first) (b.speeds s hmem I.second)
    exact (norm_sub_le _ _).trans (by linarith [b.speeds s hmem I.third])


theorem Outbound.external_gap (b : Outbound m D c C s₀ L F Q U)
    {B : ℝ} (hC : 0 ≤ C) (hB : B ≤ F.endpoint) (hsmall : 4 * C * B ≤ c * L)
    {t : ℝ} (ht : t ∈ Icc 0 B) {i j : Label} (hij : i ≠ j) (he : i ∉ D ∨ j ∉ D) :
    c * L / 2 ≤ ‖Q t j - Q t i‖ :=
  exterior_separation_early hC hB hsmall b.regular b.speeds
    (fun i j hij he ↦ (b.exterior i j hij he).1) ht hij he

theorem Outbound.external_field (b : Outbound m D c C s₀ L F Q U) (hm : ∀ i, 0 < m i)
    (hc : 0 < c) (hC : 0 ≤ C) (hL : 0 < L)
    {B : ℝ} (hB : B ≤ F.endpoint) (hsmall : 4 * C * B ≤ c * L)
    {t : ℝ} (ht : t ∈ Icc 0 B) {i : Label} (hi : i ∈ D) :
    ‖externalField Dᶜ m (Q t) (Q t i)‖ ≤ (4 * (∑ j, m j) / c ^ 2) / L ^ 2 := by
  have hd : 0 < c * L / 2 := by positivity
  have hM : (∑ j ∈ Dᶜ, m j) ≤ ∑ j, m j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ ↦ (hm j).le
  refine (externalField_norm_le Dᶜ m (Q t) (fun j _ ↦ (hm j).le) hd
    (fun j hj ↦ b.external_gap hC hB hsmall ht
      (fun hij ↦ (mem_compl.mp hj) (hij ▸ hi)) (Or.inr (mem_compl.mp hj)))).trans ?_
  exact (div_le_div_of_nonneg_right hM (by positivity)).trans_eq (by
    field_simp
    ring)

theorem Outbound.internal_gap (b : Outbound m D c C s₀ L F Q U)
    (hc : 0 < c) (hs₀ : 2 ≤ s₀) {t : ℝ} (ht : t ∈ Icc 0 F.endpoint)
    {i j : Label} (hi : i ∈ D) (hj : j ∈ D) (hij : i ≠ j) :
    c ≤ ‖Q t j - Q t i‖ := by
  by_cases hts : t ≤ s₀
  · exact (b.core t ⟨ht.1, hts⟩ i hi j hj hij).1
  · have hs : t ∈ Icc s₀ F.endpoint := ⟨le_of_not_ge hts, ht.2⟩
    let B := F.binary
    by_cases hboth : i ∈ B ∧ j ∈ B
    · have hin k (hk : k ∈ B) : k = F.first ∨ k = F.second := by simpa [B, Flight.binary] using hk
      have hab := (b.admissible.2.2.2.2.2.2.2.2.2 t hs).1.1
      rcases hin i hboth.1 with hx | hx <;> rcases hin j hboth.2 with hy | hy
      · exact (hij (hx.trans hy.symm)).elim
      · simpa [hx, hy, norm_sub_rev (Q t F.second)] using hab
      · simpa [hx, hy] using hab
      · exact (hij (hx.trans hy.symm)).elim
    · have hmin : 1 ≤ min t (1 + F.endpoint - t) := le_min (by linarith [hs.1]) (by linarith [ht.2])
      have h₁ : c ≤ c * min t (1 + F.endpoint - t) := le_mul_of_one_le_right hc.le hmin
      rcases not_and_or.mp hboth with h | h
      · have hc₁ : IsCenter F.binary {i} := Or.inr ⟨i, h, rfl⟩
        exact h₁.trans (center_separation F b.admissible hc₁
          (mem_singleton_self i) (by simpa [Finset.mem_singleton] using hij.symm) hs)
      · have hc₂ : IsCenter F.binary {j} := Or.inr ⟨j, h, rfl⟩
        rw [norm_sub_rev]
        exact h₁.trans (center_separation F b.admissible hc₂
          (mem_singleton_self j) (by simpa [Finset.mem_singleton] using hij) hs)

theorem Outbound.binary_to_third_gaps (b : Outbound m D c C s₀ L F Q U)
    (hm : ∀ i, 0 < m i) (I : TripleLabels) (hf : F.first = I.first) (hs : F.second = I.second)
    {t : ℝ} (ht : t ∈ Icc s₀ F.endpoint) (ht' : 2 * t ≤ F.endpoint) :
    let X := I.motion m hm Q U
    let p := I.pair m hm
    c * t ≤ ‖X.y t + p.l • X.x t‖ ∧ c * t ≤ ‖X.y t + p.r • X.x t‖ := by
  dsimp [TripleLabels.motion]
  rw [(I.pair m hm).particle_one, (I.pair m hm).particle_two]
  have h₀ : IsCenter F.binary F.binary := Or.inl rfl
  have hn : I.third ∉ F.binary := by simp [Flight.binary, hf, hs, I.first_ne_third.symm, I.second_ne_third.symm]
  have hmin : min t (1 + F.endpoint - t) = t := min_eq_left (by linarith)
  have h1 : I.first ∈ F.binary := by simp [Flight.binary, hf]
  have h2 : I.second ∈ F.binary := by simp [Flight.binary, hs]
  exact ⟨by simpa only [hmin] using center_separation F b.admissible h₀ h1 hn ht,
    by simpa only [hmin] using center_separation F b.admissible h₀ h2 hn ht⟩

theorem TripleLabels.motion_exterior_bound (I : TripleLabels) (hm : ∀ i, 0 < m i)
    (b : Outbound m I.labels c C s₀ L F Q U) (hc : 0 < c) (hC : 0 ≤ C) (hL : 0 < L)
    {B : ℝ} (hB : B ≤ F.endpoint) (hsmall : 4 * C * B ≤ c * L)
    {t : ℝ} (ht : t ∈ Icc 0 B) :
    ‖(I.motion m hm Q U).exterior t‖ ≤ (8 * (∑ j, m j) / c ^ 2) / L ^ 2 := by
  have hb i (hi : i ∈ I.labels) := b.external_field hm hc hC hL hB hsmall ht hi
  have h1 := hb I.first (by simp [TripleLabels.labels])
  have h2 := hb I.second (by simp [TripleLabels.labels])
  have h3 := hb I.third (by simp [TripleLabels.labels])
  have h4 := (I.pair m hm).center_norm h1 h2
  rw [TripleLabels.motion, Prod.norm_def, max_le_iff]
  constructor
  · exact (norm_sub_le _ _).trans ((add_le_add h2 h1).trans_eq (by ring))
  · exact (norm_sub_le _ _).trans ((add_le_add h3 h4).trans_eq (by ring))

private theorem TripleLabels.compare_initial (I : TripleLabels) (hm : ∀ i, 0 < m i)
    {Q U P V : ℝ → Config} {t B : ℝ} (hB : 0 ≤ B)
    (h : ‖internalPhase I.labels I.first (Q t, U t) - internalPhase I.labels I.first (P t, V t)‖ ≤ B) :
    let X := I.motion m hm Q U
    let Y := I.motion m hm P V
    ‖(X.x t, X.u t) - (Y.x t, Y.u t)‖ ≤ 2 * B ∧
    ‖X.y t - Y.y t‖ ≤ 2 * B ∧ ‖X.v t - Y.v t‖ ≤ 2 * B := by
  dsimp only [TripleLabels.motion]
  let p := I.pair m hm
  have hq : ‖internalConfig I.labels I.first (Q t) - internalConfig I.labels I.first (P t)‖ ≤ B :=
    (norm_fst_le (internalPhase I.labels I.first (Q t, U t) -
      internalPhase I.labels I.first (P t, V t))).trans h
  have hu : ‖internalConfig I.labels I.first (U t) - internalConfig I.labels I.first (V t)‖ ≤ B :=
    (norm_snd_le (internalPhase I.labels I.first (Q t, U t) -
      internalPhase I.labels I.first (P t, V t))).trans h
  have hEach {a b : Config} (h : ‖internalConfig I.labels I.first a - internalConfig I.labels I.first b‖ ≤ B)
      (i : Label) (hi : i ∈ I.labels) :
      ‖a i - a I.first - (b i - b I.first)‖ ≤ B :=
    (norm_le_pi_norm (internalConfig I.labels I.first a - internalConfig I.labels I.first b)
      ⟨i, hi⟩).trans h
  have hl : ‖p.l‖ ≤ 1 := by
    rw [PairMass.l, Real.norm_of_nonneg (div_nonneg p.hb.le p.total_pos.le)]
    exact (div_le_one p.total_pos).mpr (by unfold PairMass.total; linarith [p.ha])
  have hRel {a b : Config} (h : ‖internalConfig I.labels I.first a - internalConfig I.labels I.first b‖ ≤ B) :
      ‖a I.third - p.center (a I.first) (a I.second) -
        (b I.third - p.center (b I.first) (b I.second))‖ ≤ 2 * B := by
    unfold PairMass.center
    rw [show a I.third - (a I.first + p.l • (a I.second - a I.first)) -
        (b I.third - (b I.first + p.l • (b I.second - b I.first))) =
        ((a I.third - a I.first) - (b I.third - b I.first)) -
        p.l • ((a I.second - a I.first) - (b I.second - b I.first)) by module]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, two_mul]
    exact add_le_add (hEach h I.third (by simp [TripleLabels.labels]))
      (mul_le_of_le_one_left (norm_nonneg _) hl |>.trans (hEach h I.second (by simp [TripleLabels.labels])))
  refine ⟨?_, hRel hq, hRel hu⟩
  rw [Prod.norm_def, max_le_iff]
  exact ⟨(hEach hq I.second (by simp [TripleLabels.labels])).trans (by linarith),
    (hEach hu I.second (by simp [TripleLabels.labels])).trans (by linarith)⟩

/-- Two outward admissible flights with the same normalized internal triple data have
sample times of order \(L\) at which their relative triple velocities differ by \(O(1/L)\). -/
theorem TripleLabels.outbound_comparison (I : TripleLabels) (hm : ∀ i, 0 < m i)
    (hc : 0 < c) (hC : 1 ≤ C) (hs₀ : 2 ≤ s₀) :
    ∃ A α B L₀ : ℝ, s₀ ≤ A ∧ 0 < α ∧ 0 ≤ B ∧ 2 ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ f g : Flight, ∀ Q U P V : ℝ → Config,
      f.first = I.first → f.second = I.second → g.first = I.first → g.second = I.second →
      Outbound m I.labels c C s₀ L f Q U → Outbound m I.labels c C s₀ L g P V →
      internalPhase I.labels I.first (Q 0, U 0) = internalPhase I.labels I.first (P 0, V 0) →
      ∃ t s : ℝ,
        let T := c / (8 * C) * L
        t ∈ Icc A T ∧ s ∈ Icc A T ∧ α * L ≤ t ∧ α * L ≤ s ∧
        (I.motion m hm Q U).phaseAt (I.pair m hm) A t = (Real.sqrt (2 * c) / C) * (T - A) ∧
        (I.motion m hm P V).phaseAt (I.pair m hm) A s = (Real.sqrt (2 * c) / C) * (T - A) ∧
        ‖((I.motion m hm Q U).u t, (I.motion m hm Q U).v t) -
          ((I.motion m hm P V).u s, (I.motion m hm P V).v s)‖ ≤ B / L := by
  let Ms := ∑ j, m j
  have hMs : 0 ≤ Ms := sum_nonneg fun j _ ↦ (hm j).le
  let β := c / (8 * C)
  have hC' : 0 < C := by linarith
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβc : 2 * β ≤ c := by
    unfold β
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 8 * C)]
    nlinarith [mul_le_mul_of_nonneg_left hC hc.le]
  let E := 8 * Ms / c ^ 2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨A, α, hA₀, hA₁, hα, hCompare⟩ := exists_flight_comparison (I.pair m hm)
    (A₀ := s₀) (E := E) (hm I.third) hc hC' hβ hE
  let K := max 1 ((∑ j ∈ I.labels, m j) * (88 / c ^ 3))
  let E₀ := 2 * (4 / K * (Real.exp (K * A) - 1)) * (4 * Ms / c ^ 2)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hA : 0 ≤ A := by linarith
  have hExp : 0 ≤ Real.exp (K * A) - 1 := sub_nonneg.mpr
    (Real.one_le_exp (mul_nonneg hK.le hA))
  have hE₀ : 0 ≤ E₀ := by dsimp [E₀]; positivity
  obtain ⟨B, hB, hCompare⟩ := hCompare E₀ hE₀
  let L₀ := max 2 (A / β)
  refine ⟨A, α, B, L₀, hA₀, hα, hB, le_max_left _ _, ?_⟩
  intro L hL f g Q U P V hf₁ hf₂ hg₁ hg₂ hf hg hSame
  have hL₂ : 2 ≤ L := (le_max_left _ _).trans hL
  have hL' : 0 < L := by linarith
  have hAL : A ≤ β * L := by
    rw [mul_comm]
    exact (div_le_iff₀ hβ).mp ((le_max_right _ _).trans hL)
  let T := β * L
  have hTf : 2 * T ≤ f.endpoint := calc
    _ = (2 * β) * L := by unfold T; ring
    _ ≤ c * L := mul_le_mul_of_nonneg_right hβc hL'.le
    _ ≤ _ := hf.admissible.2.2.2.1.1
  have hTg : 2 * T ≤ g.endpoint := calc
    _ = (2 * β) * L := by unfold T; ring
    _ ≤ c * L := mul_le_mul_of_nonneg_right hβc hL'.le
    _ ≤ _ := hg.admissible.2.2.2.1.1
  have htf : T ≤ f.endpoint := by linarith
  have htg : T ≤ g.endpoint := by linarith
  have hsmall : 4 * C * T ≤ c * L := by
    have he : 4 * C * T = c * L / 2 := by dsimp [T, β]; field_simp; ring
    rw [he]
    linarith [mul_pos hc hL']
  let X := I.motion m hm Q U
  let Y := I.motion m hm P V
  have hq : IsRegularOn m Q U (Icc 0 A) := fun t ht ↦ hf.regular t
    (Icc_subset_Icc_right (hAL.trans htf) ht)
  have hp : IsRegularOn m P V (Icc 0 A) := fun t ht ↦ hg.regular t
    (Icc_subset_Icc_right (hAL.trans htg) ht)
  have hinit := central_comparison (fun j ↦ (hm j).le)
    (show I.first ∈ I.labels by simp [TripleLabels.labels]) hc hA (by positivity : 0 ≤ (4 * Ms / c ^ 2) / L ^ 2)
    hq hp hSame
    (fun t ht i hi j hj hij ↦ hf.internal_gap hc hs₀ (Icc_subset_Icc_right (hAL.trans htf) ht) hi hj hij)
    (fun t ht i hi j hj hij ↦ hg.internal_gap hc hs₀ (Icc_subset_Icc_right (hAL.trans htg) ht) hi hj hij)
    (fun t ht i hi ↦ hf.external_field hm hc hC'.le hL' htf hsmall (Icc_subset_Icc_right hAL ht) hi)
    (fun t ht i hi ↦ hg.external_field hm hc hC'.le hL' htg hsmall (Icc_subset_Icc_right hAL ht) hi)
  obtain ⟨hInitXY, hInitY, hInitV⟩ := I.compare_initial hm (by positivity) hinit
  have he : 2 * (4 / K * (Real.exp (K * A) - 1) * ((4 * Ms / c ^ 2) / L ^ 2)) = E₀ / L ^ 2 := by
    unfold E₀
    ring
  rw [he] at hInitXY hInitY hInitV
  have hx := I.motion_solves m hm (J := Icc A T)
    (fun t ht ↦ hf.regular t ⟨hA.trans ht.1, ht.2.trans htf⟩)
  have hy := I.motion_solves m hm (J := Icc A T)
    (fun t ht ↦ hg.regular t ⟨hA.trans ht.1, ht.2.trans htg⟩)
  have hAcc W (hw : W ∈ ({X, Y} : Set TripleMotion)) t (ht : t ∈ Icc A T) :
      c * t ≤ ‖W.y t + (I.pair m hm).l • W.x t‖ ∧ c * t ≤ ‖W.y t + (I.pair m hm).r • W.x t‖ ∧
      ‖W.exterior t‖ ≤ E / L ^ 2 := by
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact ⟨(hf.binary_to_third_gaps hm I hf₁ hf₂ ⟨hA₀.trans ht.1, ht.2.trans htf⟩ (by linarith [ht.2])).1,
        (hf.binary_to_third_gaps hm I hf₁ hf₂ ⟨hA₀.trans ht.1, ht.2.trans htf⟩ (by linarith [ht.2])).2,
        I.motion_exterior_bound hm hf hc hC'.le hL' htf hsmall ⟨hA.trans ht.1, ht.2⟩⟩
    · rw [Set.mem_singleton_iff.mp hw]
      exact ⟨(hg.binary_to_third_gaps hm I hg₁ hg₂ ⟨hA₀.trans ht.1, ht.2.trans htg⟩ (by linarith [ht.2])).1,
        (hg.binary_to_third_gaps hm I hg₁ hg₂ ⟨hA₀.trans ht.1, ht.2.trans htg⟩ (by linarith [ht.2])).2,
        I.motion_exterior_bound hm hg hc hC'.le hL' htg hsmall ⟨hA.trans ht.1, ht.2⟩⟩
  obtain ⟨t, s, ht, hs, hαt, hαs, hPt, hPs, hvel⟩ := hCompare L (by linarith) hAL X Y hx hy
    (hf.elliptic hm I hf₁ hf₂ hA hA₀ htf) (hg.elliptic hm I hg₁ hg₂ hA hA₀ htg)
    hAcc hInitXY hInitY hInitV
  exact ⟨t, s, ht, hs, hαt, hαs, hPt, hPs, hvel⟩

end SixBody

