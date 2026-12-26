module

public import SixBody.AdmissibleDynamics
public import SixBody.ObservationMembership

/-!
# Changing the speed scale and the observation time
-/

@[expose] public noncomputable section

namespace SixBody

open Set

/-- The same physical endpoint after translating the scaled clock and changing speed
units by a factor \(a\). -/
def Flight.changeClock (F : Flight) (a ζ : ℝ) : Flight :=
  {F with endpoint := a ^ 3 * (F.endpoint - ζ)}

private theorem scaled_norm_sub (a : ℝ) (ha : 0 ≤ a) (q : Config) (i j : Label) :
    ‖(a • q) i - (a • q) j‖ = a * ‖q i - q j‖ := by
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg ha]

theorem energy_scale (m : Label → ℝ) (i j : Label) {a : ℝ} (ha : 0 < a)
    (q v : Config) : pairEnergy m i j (a ^ 2 • q) (a⁻¹ • v) = a⁻¹ ^ 2 * pairEnergy m i j q v := by
  unfold pairEnergy
  rw [scaled_norm_sub _ (sq_nonneg a), scaled_norm_sub _ (inv_nonneg.mpr ha.le), mul_pow]
  simp only [div_eq_mul_inv, mul_inv, inv_pow]
  ring

theorem angular_scale {a : ℝ} (ha : 0 < a) (q v : Config) (i j : Label) :
    ‖cross ((a ^ 2 • q) i - (a ^ 2 • q) j) ((a⁻¹ • v) i - (a⁻¹ • v) j)‖ =
      a * ‖cross (q i - q j) (v i - v j)‖ := by
  simp only [Pi.smul_apply, ← smul_sub]
  change ‖FiveBodyGlobalMotion.spin (a ^ 2 • (q i - q j)) (a⁻¹ • (v i - v j))‖ = _
  rw [FiveBodyGlobalMotion.spin_smul_left, FiveBodyGlobalMotion.spin_smul_right,
    smul_smul, show a ^ 2 * a⁻¹ = a by field_simp, norm_smul, Real.norm_of_nonneg ha.le]
  rfl

/-- Enlarging the central interval and weakening the geometric constants preserves the
outgoing flight after a bounded shift and a dyadic change of speed and distance units. -/
theorem Flight.admissible_changeClock {F : Flight} {m : Label → ℝ} {D : Finset Label}
    {c C s₀ L a ζ L' C' : ℝ} {Q U : ℝ → Config}
    (hF : F.IsAdmissible m D c C s₀ L Q U)
    (hc : 0 < c) (hC : 1 ≤ C) (hs₀ : 2 ≤ s₀) (hL : 1 ≤ L)
    (ha : a ∈ Icc (1 / 2 : ℝ) 1) (hζ : ζ ∈ Icc (-1 : ℝ) 1)
    (hL' : L' ∈ Icc (L / 8) L) (hlarge : 16 * (s₀ + 2) ≤ c * L)
    (hC' : 8 * (C + 1) ≤ C') :
    (F.changeClock a ζ).IsAdmissible m D (c / 32) C' (s₀ + 2) L'
      (fun t ↦ a ^ 2 • Q (ζ + t / a ^ 3)) (fun t ↦ a⁻¹ • U (ζ + t / a ^ 3)) := by
  obtain ⟨hne, hbin, _, hFL, hE, hG, hEG, hOut, hEnd, hTail⟩ := hF
  let S := F.endpoint
  let S' := a ^ 3 * (S - ζ)
  have ha' : 0 < a := (by norm_num : 0 < (1 / 2 : ℝ)).trans_le ha.1
  have ha₂ : a ^ 2 ∈ Icc (1 / 4 : ℝ) 1 := by
    constructor
    · have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) ha.1 2
      norm_num at h
      exact h
    · exact pow_le_one₀ ha'.le ha.2
  have ha₃ : a ^ 3 ∈ Icc (1 / 8 : ℝ) 1 := by
    constructor
    · have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) ha.1 3
      norm_num at h
      exact h
    · exact pow_le_one₀ ha'.le ha.2
  have ha₃' : 0 < a ^ 3 := pow_pos ha' _
  have hCL : 0 ≤ C * L := by positivity
  have hS₀ : c * L ≤ S := hFL.1
  have hS₁ : S ≤ C * L := hFL.2
  have hShalf : c * L / 2 ≤ S - ζ := by linarith [hζ.2]
  have hcL : 0 ≤ c * L := by positivity
  have hS'₀ : c * L / 16 ≤ S' := by
    calc
      _ = (1 / 8 : ℝ) * (c * L / 2) := by ring
      _ ≤ _ := mul_le_mul ha₃.1 hShalf (by positivity) ha₃'.le
  have hS'₁ : S' ≤ C' * L' := by
    have hA : 0 ≤ S - ζ := (by positivity : 0 ≤ c * L / 2).trans hShalf
    calc
      _ ≤ S - ζ := mul_le_of_le_one_left hA ha₃.2
      _ ≤ C * L + 1 := by linarith [hζ.1]
      _ ≤ (C + 1) * L := by linarith
      _ = (8 * (C + 1)) * (L / 8) := by ring
      _ ≤ _ := mul_le_mul hC' hL'.1 (by positivity) (by linarith)
  have hCC' : C ≤ C' := by linarith
  have hTL : (c / 32) * L' ≤ S' := by
    refine (mul_le_mul_of_nonneg_left hL'.2 (by positivity)).trans ?_
    linarith
  have hs'₀ : s₀ + 2 ≤ S' := by linarith
  refine ⟨hne, hbin, hs'₀, ⟨hTL, hS'₁⟩, hE, hG, hEG, hOut, ?_, ?_⟩
  · have he : ζ + S' / a ^ 3 = S := by dsimp [S']; field_simp; ring
    change ‖center m F.contact₁ (a ^ 2 • Q (ζ + S' / a ^ 3)) -
      center m F.contact₂ (a ^ 2 • Q (ζ + S' / a ^ 3))‖ ≤ C'
    rw [he, center_smul, center_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (sq_nonneg a)]
    exact ((mul_le_of_le_one_left (norm_nonneg _) ha₂.2).trans hEnd).trans hCC'
  · intro t ht
    let s := ζ + t / a ^ 3
    have ht₀ : s₀ + 2 ≤ t := ht.1
    have ht₁ : t ≤ S' := ht.2
    have ht' : 0 ≤ t := by linarith
    have hts : t ≤ t / a ^ 3 := (le_div_iff₀ ha₃').mpr (mul_le_of_le_one_right ht' ha₃.2)
    have hss : s₀ ≤ s := by dsimp [s]; linarith [hζ.1]
    have hss' : s ≤ S := by
      have htS : t / a ^ 3 ≤ S - ζ := by apply (div_le_iff₀ ha₃').mpr; simpa [S', mul_comm] using ht₁
      dsimp [s]
      linarith
    obtain ⟨hRadius, hEnergy, hAng, hSep⟩ := hTail s ⟨hss, hss'⟩
    have hInv : 1 ≤ a⁻¹ ^ 2 := one_le_pow₀ (one_le_inv_iff₀.mpr ⟨ha', ha.2⟩)
    have hmin : min t (1 + S' - t) ≤ 2 * min s (1 + S - s) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : 0 ≤ (2 : ℝ))]
      apply le_min
      · exact (min_le_left _ _).trans (by dsimp [s]; linarith [hζ.1])
      · have he : S' - t = a ^ 3 * (S - s) := by
          dsimp [S', s]
          field_simp
          ring
        have hd := mul_le_of_le_one_left (sub_nonneg.mpr hss') ha₃.2
        exact (min_le_right _ _).trans (by linarith)
    have hSp {d : ℝ} (h : c * min s (1 + S - s) ≤ d) :
        c / 32 * min t (1 + S' - t) ≤ a ^ 2 * d := by
      have hh : 0 ≤ min s (1 + S - s) := le_min (by linarith) (by linarith)
      calc
        _ ≤ c / 32 * (2 * min s (1 + S - s)) := mul_le_mul_of_nonneg_left hmin (by positivity)
        _ ≤ (1 / 4 : ℝ) * (c * min s (1 + S - s)) := by nlinarith [mul_nonneg hc.le hh]
        _ ≤ _ := mul_le_mul ha₂.1 h (mul_nonneg hc.le hh) (sq_nonneg a)
    change ‖(a ^ 2 • Q s) F.first - (a ^ 2 • Q s) F.second‖ ∈ Icc (c / 32) C' ∧
      pairEnergy m F.first F.second (a ^ 2 • Q s) (a⁻¹ • U s) ≤ -(c / 32) ∧
      c / 32 ≤ ‖cross ((a ^ 2 • Q s) F.first - (a ^ 2 • Q s) F.second)
        ((a⁻¹ • U s) F.first - (a⁻¹ • U s) F.second)‖ ∧ _
    rw [energy_scale _ _ _ ha', angular_scale ha', scaled_norm_sub _ (sq_nonneg a)]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · exact (by linarith : c / 32 ≤ (1 / 4 : ℝ) * c).trans
        (mul_le_mul ha₂.1 hRadius.1 hc.le (sq_nonneg a))
    · exact ((mul_le_of_le_one_left (norm_nonneg _) ha₂.2).trans hRadius.2).trans hCC'
    · exact (mul_le_mul_of_nonneg_left hEnergy (sq_nonneg _)).trans
        ((mul_le_mul_of_nonpos_right hInv (neg_nonpos.mpr hc.le)).trans (by linarith))
    · exact (by linarith : c / 32 ≤ (1 / 2 : ℝ) * c).trans
        (mul_le_mul ha.1 hAng hc.le ha'.le)
    · intro E G hE hG hEG
      obtain ⟨h₁, h₂⟩ := hSep E G hE hG hEG
      refine ⟨?_, fun i hi j hj ↦ ?_⟩
      · rw [center_smul, center_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (sq_nonneg a)]
        exact hSp h₁
      · rw [scaled_norm_sub _ (sq_nonneg a)]
        exact hSp (h₂ i hi j hj)

/-- Round the speed down to a dyadic scale, then round the rescaled flight duration
scale down to the next dyadic scale. -/
theorem exists_dyadic_rounding {V L : ℝ} (hV : 2 ≤ V) (hL : 4 ≤ L) :
    ∃ n k : ℕ, let W := (2 : ℝ) ^ n
      let a := W / V
      W ≤ V ∧ V < 2 * W ∧ 2 ≤ W ∧
      a ∈ Icc (1 / 2 : ℝ) 1 ∧ (2 : ℝ) ^ k ∈ Icc (L / 8) L := by
  obtain ⟨n, hW, hV'⟩ := exists_nat_pow_near (show 1 ≤ V by linarith) (by norm_num : (1 : ℝ) < 2)
  let W := (2 : ℝ) ^ n
  let a := W / V
  have hV₀ : 0 < V := by linarith
  have hWV : V < 2 * W := by simpa only [pow_succ, mul_comm] using hV'
  have hW₂ : 2 ≤ W := by
    cases n with
    | zero => norm_num [W] at hWV; linarith
    | succ n =>
      simp only [W, pow_succ]
      have h : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      nlinarith
  have ha : a ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨(le_div_iff₀ hV₀).mpr (by linarith), (div_le_one hV₀).mpr hW⟩
  have ha₂ : (1 / 4 : ℝ) ≤ a ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) ha.1 2
    norm_num at h
    exact h
  have hL' : 1 ≤ a ^ 2 * L := by nlinarith [mul_le_mul_of_nonneg_right ha₂ (show 0 ≤ L by linarith)]
  obtain ⟨k, hk₁, hk₂⟩ := exists_nat_pow_near hL' (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, k, hW, hWV, hW₂, ha, ?_, ?_⟩
  · rw [pow_succ (2 : ℝ) k] at hk₂
    nlinarith [mul_le_mul_of_nonneg_right ha₂ (show 0 ≤ L by linarith)]
  · exact hk₁.trans (mul_le_of_le_one_left (by linarith) (pow_le_one₀ (by linarith [ha.1]) ha.2))

theorem Outbound.position_change_bound {m : Label → ℝ} {D : Finset Label}
    {c C s₀ L : ℝ} {f : Flight} {Q U : ℝ → Config}
    (h : Outbound m D c C s₀ L f Q U) {t : ℝ} (ht : t ∈ Icc 0 f.endpoint) (i : Label) :
    ‖Q t i - Q 0 i‖ ≤ t * C := by
  simpa only [sub_zero] using
    FiveBodyGlobalMotion.change_le_const (C := C) ht.1 (f := fun s ↦ Q s i)
      (fun s hs ↦ ⟨U s i, (hasDerivAt_pi.mp (h.regular s (Icc_subset_Icc_right ht.2 hs)).2.1) i,
        h.speeds s (Icc_subset_Icc_right ht.2 hs) i⟩)

/-- The same central triple bounds with a larger time interval and a relaxed upper radius. -/
theorem Outbound.extended_core {m : Label → ℝ} {D : Finset Label}
    {c C s₀ L : ℝ} {f : Flight} {Q U : ℝ → Config}
    (h : Outbound m D c C s₀ L f Q U) (hc : 0 < c) (hs₀ : 2 ≤ s₀)
    {t : ℝ} (ht : t ∈ Icc 0 f.endpoint) {i j : Label} (hi : i ∈ D) (hj : j ∈ D) (hij : i ≠ j) :
    ‖Q t j - Q t i‖ ∈ Icc c (C + 2 * t * C) := by
  refine ⟨h.internal_gap hc hs₀ ht hi hj hij, ?_⟩
  have hcore := (h.core 0 ⟨le_rfl, by linarith⟩ i hi j hj hij).2
  have hEq : Q t j - Q t i = ((Q 0 j - Q 0 i) + (Q t j - Q 0 j)) - (Q t i - Q 0 i) := by abel
  rw [hEq]
  have hxy := (norm_add_le (Q 0 j - Q 0 i) (Q t j - Q 0 j)).trans
    (add_le_add hcore (h.position_change_bound ht j))
  refine (norm_sub_le _ _).trans ((add_le_add hxy (h.position_change_bound ht i)).trans_eq ?_)
  ring

theorem Outbound.exterior_shift_bound {m : Label → ℝ} {D : Finset Label}
    {c C s₀ L : ℝ} {f : Flight} {Q U : ℝ → Config}
    (h : Outbound m D c C s₀ L f Q U) (hC : 0 ≤ C) (hF : 1 ≤ f.endpoint)
    {t : ℝ} (ht : t ∈ Icc 0 1) {i j : Label} (hij : i ≠ j) (he : i ∉ D ∨ j ∉ D)
    (hscale : 4 * C ≤ c * L) :
    ‖Q t j - Q t i‖ ∈ Icc (c * L / 2) (C * L + 2 * C) := by
  refine ⟨h.external_gap hC hF (by simpa using hscale) ht hij he, ?_⟩
  have hh := Icc_subset_Icc_right hF ht
  have hEq : Q t j - Q t i = ((Q 0 j - Q 0 i) + (Q t j - Q 0 j)) - (Q t i - Q 0 i) := by abel
  rw [hEq]
  have htC := mul_le_of_le_one_left hC ht.2
  have hxy := (norm_add_le (Q 0 j - Q 0 i) (Q t j - Q 0 j)).trans
    (add_le_add (h.exterior i j hij he).2 ((h.position_change_bound hh j).trans htC))
  exact (norm_sub_le _ _).trans ((add_le_add hxy ((h.position_change_bound hh i).trans htC)).trans_eq
    (by ring))

/-- Every point in a bounded scaled time window about an encounter lies in the
same enlarged observation event after the scale change. -/
theorem rounded_observation_of_outbound {m : Label → ℝ} {D : Finset Label} (hD : D.card = 3)
    {c C s₀ L a ζ L' : ℝ} {f b : Flight} {Q U : ℝ → Config}
    (hc : 0 < c) (hC : 1 ≤ C) (hs₀ : 2 ≤ s₀) (hL : 1 ≤ L)
    (ha : a ∈ Icc (1 / 2 : ℝ) 1) (hζ : ζ ∈ Icc (-1 : ℝ) 1)
    (hL' : L' ∈ Icc (L / 8) L) (hlarge : 16 * (s₀ + 2) ≤ c * L)
    (hfar : 4 * C ≤ c * L)
    (hglobal : IsRegularOn m Q U (Icc (-b.endpoint) f.endpoint))
    (hF : Outbound m D c C s₀ L f Q U)
    (hB : Outbound m D c C s₀ L b (fun s ↦ Q (-s)) (fun s ↦ -U (-s))) :
    (a ^ 2 • Q ζ, a⁻¹ • U ζ) ∈ allObserved m (c / 32) (64 * C * (s₀ + 2)) (s₀ + 2) L' := by
  let C' := 64 * C * (s₀ + 2)
  let f' := f.changeClock a ζ
  let b' := b.changeClock a (-ζ)
  let FQ := fun t : ℝ ↦ a ^ 2 • Q (ζ + t / a ^ 3)
  let FU := fun t : ℝ ↦ a⁻¹ • U (ζ + t / a ^ 3)
  let BQ := fun t : ℝ ↦ a ^ 2 • Q (ζ + -(t / a ^ 3))
  let BU := fun t : ℝ ↦ -(a⁻¹ • U (ζ + -(t / a ^ 3)))
  have ha' : 0 < a := (by norm_num : 0 < (1 / 2 : ℝ)).trans_le ha.1
  have ha₃' : 0 < a ^ 3 := by positivity
  have ha₃ : (1 / 8 : ℝ) ≤ a ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) ha.1 3
    norm_num at h
    exact h
  have ha₂ : (1 / 4 : ℝ) ≤ a ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) ha.1 2
    norm_num at h
    exact h
  have ha₂' : a ^ 2 ≤ 1 := pow_le_one₀ ha'.le ha.2
  have hC' : 8 * (C + 1) ≤ C' := by
    dsimp [C']
    nlinarith [mul_le_mul_of_nonneg_left hs₀ (show 0 ≤ C by linarith)]
  have hζ' : -ζ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
  have hf := Flight.admissible_changeClock hF.admissible hc hC hs₀ hL ha hζ hL' hlarge hC'
  have hbOld := Flight.admissible_changeClock hB.admissible hc hC hs₀ hL ha hζ' hL' hlarge hC'
  have hb : b'.IsAdmissible m D (c / 32) C' (s₀ + 2) L' BQ BU := by
    simpa only [BQ, BU, neg_add, neg_neg, neg_add_cancel_left, neg_add_cancel_right, smul_neg] using hbOld
  have hfl : c * L ≤ f.endpoint := hF.admissible.2.2.2.1.1
  have hbl : c * L ≤ b.endpoint := hB.admissible.2.2.2.1.1
  let H := 1 + 8 * (s₀ + 2)
  have hHf : H ≤ f.endpoint := by dsimp [H]; linarith
  have hHb : H ≤ b.endpoint := by dsimp [H]; linarith
  have hFmem {t : ℝ} (ht : t ∈ Icc 0 f'.endpoint) :
      ζ + t / a ^ 3 ∈ Icc (-b.endpoint) f.endpoint := by
    constructor
    · linarith [hζ.1, div_nonneg ht.1 ha₃'.le]
    · have he : t / a ^ 3 ≤ f.endpoint - ζ := (div_le_iff₀ ha₃').mpr (by
        simpa only [f', Flight.changeClock, mul_comm] using ht.2)
      linarith
  have hBmem {t : ℝ} (ht : t ∈ Icc 0 b'.endpoint) :
      ζ + -(t / a ^ 3) ∈ Icc (-b.endpoint) f.endpoint := by
    constructor
    · have he : t / a ^ 3 ≤ b.endpoint - (-ζ) := (div_le_iff₀ ha₃').mpr (by
        simpa only [b', Flight.changeClock, mul_comm] using ht.2)
      linarith
    · linarith [hζ.2, div_nonneg ht.1 ha₃'.le]
  have hrf : IsRegularOn m FQ FU (Icc 0 f'.endpoint) := by
    have h := regular_rescale hglobal ζ a 1 ha' (by norm_num)
    dsimp only at h
    simp only [one_div, inv_mul_eq_div] at h
    exact fun t ht ↦ h t (hFmem ht)
  have hrb : IsRegularOn m BQ BU (Icc 0 b'.endpoint) := by
    have h := regular_rescale hglobal ζ a (-1) ha' (by norm_num)
    dsimp only at h
    simp only [neg_div, one_div, neg_mul, inv_mul_eq_div, neg_smul] at h
    exact fun t ht ↦ h t (hBmem ht)
  have hspeed {t : ℝ} (ht : t ∈ Icc (-b.endpoint) f.endpoint) (i : Label) : ‖U t i‖ ≤ C := by
    by_cases ht' : 0 ≤ t
    · exact hF.speeds t ⟨ht', ht.2⟩ i
    · have ht'' : -t ∈ Icc 0 b.endpoint := ⟨by linarith, by linarith [ht.1]⟩
      simpa only [neg_neg, Pi.neg_apply, norm_neg] using hB.speeds (-t) ht'' i
  have hinv : a⁻¹ ≤ 2 := by
    have hh := inv_le_inv₀ ha' (by norm_num : 0 < (1 / 2 : ℝ))
    norm_num at hh
    exact hh.mpr ha.1
  have hscaled_speed {t : ℝ} (ht : t ∈ Icc (-b.endpoint) f.endpoint) (i : Label) :
      ‖(a⁻¹ • U t) i‖ ≤ C' := by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha'.le)]
    exact (mul_le_mul hinv (hspeed ht i) (norm_nonneg _) (by norm_num)).trans (by linarith)
  have hnorm {t : ℝ} (ht : t ∈ Icc (-H) H) {i j : Label}
      (hi : i ∈ D) (hj : j ∈ D) (hij : i ≠ j) :
      ‖Q t j - Q t i‖ ∈ Icc c (C + 2 * H * C) := by
    by_cases ht' : 0 ≤ t
    · have h := hF.extended_core hc hs₀ ⟨ht', ht.2.trans hHf⟩ hi hj hij
      exact ⟨h.1, h.2.trans (by gcongr; exact ht.2)⟩
    · have ht'' : -t ∈ Icc 0 b.endpoint := ⟨by linarith, by linarith [ht.1]⟩
      have h := hB.extended_core hc hs₀ ht'' hi hj hij
      rw [neg_neg] at h
      exact ⟨h.1, h.2.trans (by gcongr; linarith [ht.1])⟩
  have hShift {t : ℝ} (ht : t ∈ Icc 0 (s₀ + 2)) :
      ζ + t / a ^ 3 ∈ Icc (-H) H ∧ ζ + -(t / a ^ 3) ∈ Icc (-H) H := by
    have h : t / a ^ 3 ≤ 8 * (s₀ + 2) := (div_le_iff₀ ha₃').mpr (ht.2.trans (by
      have hh := mul_le_mul_of_nonneg_left ha₃ (show 0 ≤ 8 * (s₀ + 2) by linarith)
      linarith))
    have h₀ := div_nonneg ht.1 ha₃'.le
    dsimp [H]
    exact ⟨⟨by linarith [hζ.1], by linarith [hζ.2]⟩,
      ⟨by linarith [hζ.1], by linarith [hζ.2]⟩⟩
  have hScaled {t : ℝ} (ht : t ∈ Icc (-H) H) {i j : Label}
      (hi : i ∈ D) (hj : j ∈ D) (hij : i ≠ j) :
      ‖(a ^ 2 • Q t) i - (a ^ 2 • Q t) j‖ ∈ Icc (c / 32) C' := by
    have he := hnorm ht hj hi hij.symm
    rw [scaled_norm_sub _ (sq_nonneg a)]
    refine ⟨(by linarith : c / 32 ≤ (1 / 4 : ℝ) * c).trans
      (mul_le_mul ha₂ he.1 hc.le (sq_nonneg a)), ?_⟩
    refine (mul_le_of_le_one_left (norm_nonneg _) ha₂').trans (he.2.trans ?_)
    dsimp [H, C']
    nlinarith [mul_le_mul_of_nonneg_left hs₀ (show 0 ≤ C by linarith)]
  have hExt {i j : Label} (hij : i ≠ j) (he : i ∉ D ∨ j ∉ D) :
      ‖Q ζ j - Q ζ i‖ ∈ Icc (c * L / 2) (C * L + 2 * C) := by
    by_cases hz : 0 ≤ ζ
    · exact hF.exterior_shift_bound (by linarith) (by linarith) ⟨hz, hζ.2⟩ hij he hfar
    · have hh := hB.exterior_shift_bound (by linarith) (by linarith)
        (t := -ζ) ⟨by linarith, by linarith [hζ.1]⟩ hij he hfar
      simpa only [neg_neg] using hh
  have hExt' : ∀ i j : Label, i ≠ j → i ∉ D ∨ j ∉ D →
      ‖FQ 0 i - FQ 0 j‖ ∈ Icc (c / 32 * L') (C' * L') := by
    intro i j hij he
    have hh := hExt hij.symm he.symm
    simp only [FQ, zero_div, add_zero]
    rw [scaled_norm_sub _ (sq_nonneg a)]
    constructor
    · refine le_trans ?_ (mul_le_mul ha₂ hh.1 (by positivity) (sq_nonneg a))
      exact (mul_le_mul_of_nonneg_left hL'.2 (by positivity)).trans (by ring_nf; gcongr; norm_num)
    · refine (mul_le_of_le_one_left (norm_nonneg _) ha₂').trans (hh.2.trans ?_)
      calc
        _ ≤ (3 * C) * L := by nlinarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ C by linarith)]
        _ = (24 * C) * (L / 8) := by ring
        _ ≤ _ := mul_le_mul (by dsimp [C']; nlinarith [mul_le_mul_of_nonneg_left hs₀ (show 0 ≤ C by linarith)])
          hL'.1 (by positivity) (by linarith)
  have hObs := mem_allObserved_of_flights (Q := FQ) (U := FU) (Q' := BQ) (U' := BU)
    (by positivity : 0 < c / 32) (by linarith : 0 < s₀ + 2) hD hf hb hrf hrb
    (fun s hs i hi j hj hij ↦ hScaled (hShift hs).1 hi hj hij)
    (fun s hs i hi j hj hij ↦ hScaled (hShift hs).2 hi hj hij)
    (fun s hs i ↦ hscaled_speed (hFmem hs) i)
    (fun s hs i ↦ by simpa only [BU, Pi.neg_apply, norm_neg] using hscaled_speed (hBmem hs) i)
    hExt' (by simp [FQ, BQ]) (by simp [FU, BU])
  simpa only [FQ, FU, zero_div, add_zero] using hObs

end SixBody

