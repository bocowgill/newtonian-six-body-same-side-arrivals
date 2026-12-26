module

public import SixBody.ObservedEvent
public import SixBody.Scaling
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Actual regular flights give compact arc observations
-/

@[expose] public noncomputable section

namespace SixBody

open Set Metric MeasureTheory
open scoped NNReal

/-- Normalize a physical flight of duration \(S\) to the unit interval. -/
def flightArc (S : ℝ) (Q U : ℝ → Config)
    (hq : ContinuousOn (fun r ↦ (Q (S * r), U (S * r))) (Icc 0 1)) : TimedArc :=
  (S, ofCurve (fun r ↦ (Q (S * r), U (S * r))) hq)

@[simp]
theorem flightArc_fst {S : ℝ} {Q U : ℝ → Config}
    {hq : ContinuousOn (fun r ↦ (Q (S * r), U (S * r))) (Icc 0 1)} :
    (flightArc S Q U hq).1 = S := rfl

theorem eval_flightArc {S : ℝ} {Q U : ℝ → Config}
    {hq : ContinuousOn (fun r ↦ (Q (S * r), U (S * r))) (Icc 0 1)}
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    evalArc (flightArc S Q U hq).2 s = (Q (S * s), U (S * s)) :=
  evalArc_ofCurve hq hs

private theorem duration_mul_mem {S s : ℝ} (hS : 0 ≤ S) (hs : s ∈ Icc (0 : ℝ) 1) :
    S * s ∈ Icc 0 S := by
  exact ⟨mul_nonneg hS hs.1, by simpa using mul_le_mul_of_nonneg_left hs.2 hS⟩

/-- Differential equations after the linear normalization of flight time. -/
theorem flightArc_deriv {m : Label → ℝ} {S : ℝ} {Q U : ℝ → Config}
    (hS : 0 ≤ S) (hreg : IsRegularOn m Q U (Icc 0 S)) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ (Q (S * t), U (S * t)))
      (S • ((U (S * r), acceleration m (Q (S * r))) : Phase)) r := by
  have hz := hreg (S * r) (duration_mul_mem hS hr)
  exact ((hz.2.1.prodMk hz.2.2).scomp r ((hasDerivAt_id' r).const_mul S)) |>.congr_deriv
    (by simp)

theorem Flight.tailConditions_of_admissible {F : Flight} {m : Label → ℝ}
    {D : Finset Label} {c C s₀ L : ℝ} {Q U : ℝ → Config}
    (hF : F.IsAdmissible m D c C s₀ L Q U) (hc : 0 < c) (h₀ : 0 < s₀)
    (hq : ContinuousOn (fun r ↦ (Q (F.endpoint * r), U (F.endpoint * r))) (Icc 0 1)) :
    F.TailConditions m c C s₀ (flightArc F.endpoint Q U hq) := by
  rcases hF with ⟨_, _, hS₀, _, _, _, _, _, hContact, hTail⟩
  have hS : 0 < F.endpoint := h₀.trans_le hS₀
  refine ⟨?_, ?_⟩
  · simpa [eval_flightArc (right_mem_Icc.mpr zero_le_one)] using hContact
  · intro r
    dsimp only [tailState, flightArc_fst]
    rw [max_eq_right hS₀]
    let s := s₀ + (F.endpoint - s₀) * (r : ℝ)
    have hs : s ∈ Icc s₀ F.endpoint := by
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hS₀) r.property.1)
      · have hl := mul_le_of_le_one_right (sub_nonneg.mpr hS₀) r.property.2
        dsimp [s]
        linarith
    have hr : s / F.endpoint ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (h₀.le.trans hs.1) hS.le, (div_le_one hS).mpr hs.2⟩
    change _ ∈ Icc c C ∧ _ ≤ _ ∧ _ ≤ _ ∧ _
    have hphase := eval_flightArc (hq := hq) hr
    rw [show F.endpoint * (s / F.endpoint) = s by field_simp] at hphase
    change let a := evalArc (flightArc F.endpoint Q U hq).2 (s / F.endpoint)
      let x := a.1 F.first - a.1 F.second
      let u := a.2 F.first - a.2 F.second
      ‖x‖ ∈ Icc c C ∧ ‖x‖ * (‖u‖ ^ 2 / 2 + c) ≤ m F.first + m F.second ∧
      c ≤ ‖cross x u‖ ∧
      ∀ E G, IsCenter F.binary E → IsCenter F.binary G → E ≠ G →
        c * min s (1 + F.endpoint - s) ≤ ‖center m E a.1 - center m G a.1‖ ∧
        ∀ i ∈ E, ∀ j ∈ G, c * min s (1 + F.endpoint - s) ≤ ‖a.1 i - a.1 j‖
    rw [hphase]
    obtain ⟨hRadius, hEnergy, hAngular, hsep⟩ := hTail s hs
    refine ⟨hRadius, ?_, hAngular, hsep⟩
    unfold pairEnergy at hEnergy
    have hquot : ‖U s F.first - U s F.second‖ ^ 2 / 2 + c ≤
        (m F.first + m F.second) / ‖Q s F.first - Q s F.second‖ := by linarith
    exact (mul_comm _ _).le.trans ((le_div_iff₀ (hc.trans_le hRadius.1)).mp hquot)

/-- Any regular flight with the indicated uniform bounds gives an element of the compact
arc set. The extra norm bound specifies the uniform Lipschitz constant for the time curves. -/
theorem Flight.mem_scopedFlight {F : Flight} {m : Label → ℝ} {D : Finset Label}
    {δ c C s₀ L R : ℝ} {M : ℝ≥0} {Q U : ℝ → Config}
    (hδ : 0 < δ) (hc : 0 < c) (h₀ : 0 < s₀)
    (hF : F.IsAdmissible m D c C s₀ L Q U)
    (hReg : IsRegularOn m Q U (Icc 0 F.endpoint))
    (hCore : ∀ s ∈ Icc 0 s₀, ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ‖Q s i - Q s j‖ ∈ Icc c C)
    (hGap : ∀ s ∈ Icc 0 F.endpoint, ∀ i j, i ≠ j → δ ≤ ‖Q s i - Q s j‖)
    (hSpeed : ∀ s ∈ Icc 0 F.endpoint, ∀ i, ‖U s i‖ ≤ C)
    (hRange : ∀ s ∈ Icc 0 F.endpoint, ‖(Q s, U s)‖ ≤ R)
    (hBound : ∀ s ∈ Icc 0 F.endpoint,
      ‖F.endpoint • ((U s, acceleration m (Q s)) : Phase)‖ ≤ (M : ℝ)) :
    ∃ hq, flightArc F.endpoint Q U hq ∈ ScopedFlight F m D δ c C s₀ L R M := by
  have hS₀ := hF.2.2.1
  have hSL := hF.2.2.2.1
  have hS : 0 < F.endpoint := h₀.trans_le hS₀
  let f := fun r ↦ (Q (F.endpoint * r), U (F.endpoint * r))
  have hd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :=
    flightArc_deriv hS.le hReg hr
  have hf : ContinuousOn f (Icc 0 1) := fun r hr ↦ (hd r hr).continuousAt.continuousWithinAt
  let p := flightArc F.endpoint Q U hf
  refine ⟨hf, ?_⟩
  have hLift (r : UnitTime) : p.2 r = f r := rfl
  have hLip : LipschitzOnWith M f (Icc 0 1) := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun r hr ↦ (hd r hr).hasDerivWithinAt)
    intro r hr
    exact_mod_cast hBound (F.endpoint * r) (duration_mul_mem hS.le hr)
  have hsolves : ArcSolves (cutField m δ) p := by
    apply ofCurve_solves (continuous_cutField m hδ)
    intro r hr
    have he : cutAcceleration m δ (Q (F.endpoint * r)) =
        acceleration m (Q (F.endpoint * r)) :=
      cutAcceleration_eq m fun i j hij ↦ hGap _ (duration_mul_mem hS.le hr) j i hij.symm
    simpa [f, cutField, he] using hd r hr
  have hlabels : F.LabelsValid D :=
    ⟨hF.1, hF.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1,
      hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.1⟩
  refine ⟨⟨⟨⟨max_le hS₀ hSL.1, hSL.2⟩, ?_, ?_⟩, hsolves⟩, hlabels,
    F.tailConditions_of_admissible hF hc h₀ hf, ?_, ?_⟩
  · exact hLip.to_restrict
  · intro r
    rw [hLift, mem_closedBall, dist_zero_right]
    exact hRange _ (duration_mul_mem hS.le r.property)
  · intro r i hi j hj hij
    let s := s₀ * (r : ℝ)
    have hs : s ∈ Icc 0 s₀ := duration_mul_mem h₀.le r.property
    have hat : s / F.endpoint ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 hS.le, (div_le_one hS).mpr (hs.2.trans hS₀)⟩
    have hn : F.endpoint * (s / F.endpoint) = s := by field_simp
    change ‖(evalArc p.2 (s / max s₀ F.endpoint)).1 i -
      (evalArc p.2 (s / max s₀ F.endpoint)).1 j‖ ∈ Icc c C
    rw [max_eq_right hS₀, eval_flightArc hat, hn]
    exact hCore s hs i hi j hj hij
  · intro r
    rw [hLift]
    exact ⟨hSpeed _ (duration_mul_mem hS.le r.property),
      hGap _ (duration_mul_mem hS.le r.property)⟩

/-- Recover a physical trajectory from a compact observation arc, including the Newton
equations at its endpoints and all the one-flight conditions. -/
theorem Flight.exists_regular_of_mem_scopedFlight {F : Flight} {m : Label → ℝ}
    {D : Finset Label} {δ c C s₀ L R : ℝ} {M : ℝ≥0} {p : TimedArc}
    (hδ : 0 < δ) (hc : 0 < c) (hs₀ : 0 < s₀)
    (hp : p ∈ ScopedFlight F m D δ c C s₀ L R M) :
    let f := {F with endpoint := p.1}
    ∃ (Q U : ℝ → Config),
      IsRegularOn m Q U (Icc 0 p.1) ∧
      f.IsAdmissible m D c C s₀ L Q U ∧
      (∀ s ∈ Icc 0 s₀, ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ‖Q s i - Q s j‖ ∈ Icc c C) ∧
      (∀ s ∈ Icc 0 p.1, ∀ i, ‖U s i‖ ≤ C) ∧
      (Q 0, U 0) = evalArc p.2 0 := by
  obtain ⟨⟨⟨hS, -⟩, hEq⟩, hLab, hTail, hCore, hReg⟩ := hp
  have hS₀ : s₀ ≤ p.1 := (le_max_left _ _).trans hS.1
  have hS' : 0 < p.1 := hs₀.trans_le hS₀
  obtain ⟨γ, hγ⟩ := hEq.exists_ambient (continuous_cutField m hδ) hS'
  let Q := fun s ↦ (γ s).1
  let U := fun s ↦ (γ s).2
  have hmem {s : ℝ} (hs : s ∈ Icc 0 p.1) : s / p.1 ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1 hS'.le, (div_le_one hS').mpr hs.2⟩
  have heval {s : ℝ} (hs : s ∈ Icc 0 p.1) : γ s = p.2 ⟨s / p.1, hmem hs⟩ := by
    rw [(hγ s hs).1]
    unfold evalArc unitTime
    rw [projIcc_of_mem _ (hmem hs)]
  have hgap s (hs : s ∈ Icc 0 p.1) i j (hij : i ≠ j) : δ ≤ ‖Q s i - Q s j‖ := by
    dsimp [Q]
    rw [heval hs]
    exact (hReg ⟨s / p.1, hmem hs⟩).2 i j hij
  refine ⟨Q, U, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hd := (hγ s hs).2
    refine ⟨fun i j he ↦ ?_, hd.fst, ?_⟩
    · by_contra hne
      have h := hgap s hs i j hne
      rw [he, sub_self, norm_zero] at h
      exact hδ.not_ge h
    · have he : cutAcceleration m δ (Q s) = acceleration m (Q s) :=
        cutAcceleration_eq m fun i j hij ↦ hgap s hs j i hij.symm
      have hh : HasDerivAt U (cutAcceleration m δ (Q s)) s := hd.snd
      rwa [he] at hh
  · obtain ⟨hne, hbin, hl, hr, hd, hout⟩ := hLab
    refine ⟨hne, hbin, hS₀, ⟨(le_max_right _ _).trans hS.1, hS.2⟩,
      hl, hr, hd, hout, ?_, ?_⟩
    · dsimp [Q]
      rw [(hγ p.1 (right_mem_Icc.mpr hS'.le)).1, div_self hS'.ne']
      exact hTail.1
    · dsimp only
      intro s hs
      have hs' : s ∈ Icc 0 p.1 := ⟨hs₀.le.trans hs.1, hs.2⟩
      let r : UnitTime := ⟨if s₀ = p.1 then 0 else (s - s₀) / (p.1 - s₀), by
        split
        · exact left_mem_Icc.mpr zero_le_one
        · rename_i hh
          have hp := sub_pos.mpr (lt_of_le_of_ne hS₀ hh)
          exact ⟨div_nonneg (sub_nonneg.mpr hs.1) hp.le, (div_le_one hp).mpr (by linarith [hs.2])⟩⟩
      have hpar : s₀ + (p.1 - s₀) * (r : ℝ) = s := by
        dsimp [r]
        split
        · rename_i hh
          have hss : s = s₀ := le_antisymm (hs.2.trans_eq hh.symm) hs.1
          simp [hss]
        · rename_i hh
          have hp := sub_pos.mpr (lt_of_le_of_ne hS₀ hh)
          field_simp
          ring
      have hstate : tailState s₀ (r : ℝ) p = γ s := by
        rw [tailState, max_eq_right hS₀, hpar, (hγ s hs').1]
      have ht := hTail.2 r
      dsimp only at ht
      rw [hstate, hpar] at ht
      obtain ⟨hR, hE, hA, hSep⟩ := ht
      refine ⟨hR, ?_, hA, hSep⟩
      unfold pairEnergy
      dsimp [Q, U]
      have hh : ‖(γ s).2 F.first - (γ s).2 F.second‖ ^ 2 / 2 + c ≤
          (m F.first + m F.second) / ‖(γ s).1 F.first - (γ s).1 F.second‖ :=
        (le_div_iff₀ (hc.trans_le hR.1)).mpr (by simpa only [mul_comm] using hE)
      linarith
  · intro s hs i hi j hj hij
    have hs' : s ∈ Icc 0 p.1 := ⟨hs.1, hs.2.trans hS₀⟩
    let r : UnitTime := ⟨s / s₀, ⟨div_nonneg hs.1 hs₀.le, (div_le_one hs₀).mpr hs.2⟩⟩
    have hstate : coreState s₀ (r : ℝ) p = γ s := by
      rw [coreState, max_eq_right hS₀, (hγ s hs').1]
      have hmul : s₀ * (r : ℝ) = s := by dsimp [r]; field_simp
      rw [hmul]
    have he := hCore r i hi j hj hij
    rwa [hstate] at he
  · intro s hs i
    change ‖(γ s).2 i‖ ≤ C
    rw [heval hs]
    exact (hReg ⟨s / p.1, hmem hs⟩).1 i
  · simpa only [Q, U, Prod.eta, zero_div] using (hγ 0 (left_mem_Icc.mpr hS'.le)).1

/-- Labels of one flight as a finite index type. -/
structure FlightLabels where
  first : Label
  second : Label
  contact₁ : Finset Label
  contact₂ : Finset Label
  deriving Fintype

def FlightLabels.flight (F : FlightLabels) (endpoint : ℝ) : Flight :=
  ⟨F.first, F.second, endpoint, F.contact₁, F.contact₂⟩

def Flight.labels (F : Flight) : FlightLabels :=
  ⟨F.first, F.second, F.contact₁, F.contact₂⟩

@[simp] theorem Flight.labels_flight (F : Flight) : F.labels.flight F.endpoint = F := rfl

theorem Flight.labels_irrel_observed {m : Label → ℝ} {D : Finset Label}
    {δ c C s₀ L R : ℝ} {M : ℝ≥0} (f b : Flight) (S₁ S₂ : ℝ) :
    observed (f.labels.flight S₁) (b.labels.flight S₂) m D δ c C s₀ L R M =
    observed f b m D δ c C s₀ L R M := rfl

/-- Borel containing set, exhausting regular arcs by their gaps and uniform bounds. -/
def allObserved (m : Label → ℝ) (c C s₀ L : ℝ) : Set Phase :=
  ⋃ (n : ℕ) (D : Finset Label) (f : FlightLabels) (b : FlightLabels),
    observed (f.flight 0) (b.flight 0) m D (1 / ((n : ℝ) + 1)) c C s₀ L (n + 1) (n + 1)

/-- Borel set of physical phase points at fixed dyadic speed and distance scales. -/
def dyadicObserved (m : Label → ℝ) (c C s₀ : ℝ) (n k : ℕ) : Set Phase :=
  (fun z : Phase ↦ ((2 : ℝ) ^ (2 * n) • z.1, ((2 : ℝ) ^ n)⁻¹ • z.2)) ⁻¹'
    allObserved m c C s₀ ((2 : ℝ) ^ k)

theorem measurableSet_allObserved (m : Label → ℝ) (c C : ℝ) {s₀ : ℝ}
    (h₀ : 0 < s₀) (L : ℝ) : MeasurableSet (allObserved m c C s₀ L) := by
  unfold allObserved
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.iUnion
  intro D
  apply MeasurableSet.iUnion
  intro f
  apply MeasurableSet.iUnion
  intro b
  exact (isCompact_observed (f.flight 0) (b.flight 0) m D (by positivity) c C h₀ L
    (n + 1) (n + 1)).measurableSet

theorem measurableSet_dyadicObserved (m : Label → ℝ) (c C : ℝ) {s₀ : ℝ}
    (h₀ : 0 < s₀) (n k : ℕ) : MeasurableSet (dyadicObserved m c C s₀ n k) :=
  (measurableSet_allObserved m c C h₀ _).preimage
    ((by fun_prop : Continuous fun z : Phase ↦
      ((2 : ℝ) ^ (2 * n) • z.1, ((2 : ℝ) ^ n)⁻¹ • z.2)).measurable)

private theorem exists_caps {m : Label → ℝ} {S : ℝ} {Q U : ℝ → Config}
    (hS : 0 ≤ S) (hr : IsRegularOn m Q U (Icc 0 S)) :
    ∃ d > (0 : ℝ), ∃ R M : ℝ,
      (∀ s ∈ Icc 0 S, ∀ i j : Label, i ≠ j → d ≤ ‖Q s i - Q s j‖) ∧
      (∀ s ∈ Icc 0 S, ‖(Q s, U s)‖ ≤ R) ∧
      (∀ s ∈ Icc 0 S, ‖S • ((U s, acceleration m (Q s)) : Phase)‖ ≤ M) := by
  obtain ⟨d, hd, hgap⟩ := hr.toRegular.uniform_gap hS
  have hgap' s (hs : s ∈ Icc (0 : ℝ) S) (i j : Label) (hij : i ≠ j) : d ≤ ‖Q s i - Q s j‖ := by
    rw [norm_sub_rev]
    exact hgap s hs i j hij
  have hc : ContinuousOn (fun s ↦ (Q s, U s)) (Icc 0 S) :=
    fun s hs ↦ ((hr s hs).2.1.prodMk (hr s hs).2.2).continuousAt.continuousWithinAt
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hfield := (continuous_cutField m hd).comp_continuousOn hc
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hfield.const_smul S)
  refine ⟨d, hd, R, M, hgap', hR, fun s hs ↦ ?_⟩
  have he : cutAcceleration m d (Q s) = acceleration m (Q s) :=
    cutAcceleration_eq m (fun i j hij ↦ hgap' s hs j i hij.symm)
  simpa [cutField, he] using hM s hs

/-- A regular pair of outgoing flights satisfying the encounter inequalities belongs
to the Borel observation set. All bounds used in the compact exhaustion can depend on
the particular pair of finite segments. -/
theorem mem_allObserved_of_flights {f b : Flight} {m : Label → ℝ} {D : Finset Label}
    {c C s₀ L : ℝ} {Q U Q' U' : ℝ → Config}
    (hc : 0 < c) (h₀ : 0 < s₀) (hD : D.card = 3)
    (hf : f.IsAdmissible m D c C s₀ L Q U)
    (hb : b.IsAdmissible m D c C s₀ L Q' U')
    (hrf : IsRegularOn m Q U (Icc 0 f.endpoint))
    (hrb : IsRegularOn m Q' U' (Icc 0 b.endpoint))
    (hcf : ∀ s ∈ Icc 0 s₀, ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ‖Q s i - Q s j‖ ∈ Icc c C)
    (hcb : ∀ s ∈ Icc 0 s₀, ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ‖Q' s i - Q' s j‖ ∈ Icc c C)
    (hsf : ∀ s ∈ Icc 0 f.endpoint, ∀ i, ‖U s i‖ ≤ C)
    (hsb : ∀ s ∈ Icc 0 b.endpoint, ∀ i, ‖U' s i‖ ≤ C)
    (hext : ∀ i j : Label, i ≠ j → (i ∉ D ∨ j ∉ D) →
      ‖Q 0 i - Q 0 j‖ ∈ Icc (c * L) (C * L))
    (hq : Q 0 = Q' 0) (hu : U 0 = - U' 0) :
    (Q 0, U 0) ∈ allObserved m c C s₀ L := by
  obtain ⟨d, hd, R, M, hGap, hRange, hBound⟩ :=
    exists_caps (h₀.le.trans hf.2.2.1) hrf
  obtain ⟨d', hd', R', M', hGap', hRange', hBound'⟩ :=
    exists_caps (h₀.le.trans hb.2.2.1) hrb
  obtain ⟨n, hn⟩ := exists_nat_ge (max (max d⁻¹ (d')⁻¹) (max (max R R') (max M M')))
  have hdₙ : 1 / ((n : ℝ) + 1) ≤ d := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
    have hd₁ := (le_max_left d⁻¹ (d')⁻¹).trans ((le_max_left _ _).trans hn)
    have hh := (inv_le_iff_one_le_mul₀ hd).mp hd₁
    nlinarith
  have hdₙ' : 1 / ((n : ℝ) + 1) ≤ d' := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
    have hd₁ := (le_max_right d⁻¹ (d')⁻¹).trans ((le_max_left _ _).trans hn)
    have hh := (inv_le_iff_one_le_mul₀ hd').mp hd₁
    nlinarith
  have hR : max R R' ≤ (n : ℝ) + 1 :=
    ((le_max_left _ (max M M')).trans ((le_max_right _ _).trans hn)).trans (by linarith)
  have hM : max M M' ≤ (n : ℝ) + 1 :=
    ((le_max_right (max R R') _).trans ((le_max_right _ _).trans hn)).trans (by linarith)
  obtain ⟨hQ, hF⟩ := f.mem_scopedFlight (R := (n : ℝ) + 1) (M := (n : ℝ≥0) + 1)
    (by positivity) hc h₀ hf hrf hcf (fun s hs i j hij ↦ hdₙ.trans (hGap s hs i j hij))
    hsf (fun s hs ↦ (hRange s hs).trans ((le_max_left R R').trans hR))
    (fun s hs ↦ by simpa using (hBound s hs).trans ((le_max_left M M').trans hM))
  obtain ⟨hQ', hB⟩ := b.mem_scopedFlight (R := (n : ℝ) + 1) (M := (n : ℝ≥0) + 1)
    (by positivity) hc h₀ hb hrb hcb (fun s hs i j hij ↦ hdₙ'.trans (hGap' s hs i j hij))
    hsb (fun s hs ↦ (hRange' s hs).trans ((le_max_right R R').trans hR))
    (fun s hs ↦ by simpa using (hBound' s hs).trans ((le_max_right M M').trans hM))
  unfold allObserved
  refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨D, mem_iUnion.mpr ⟨f.labels,
    mem_iUnion.mpr ⟨b.labels, ?_⟩⟩⟩⟩
  rw [Flight.labels_irrel_observed f b]
  let pf := flightArc f.endpoint Q U hQ
  let pb := flightArc b.endpoint Q' U' hQ'
  have hpf : evalArc pf.2 0 = (Q 0, U 0) := by
    simpa [pf] using eval_flightArc (hq := hQ) (left_mem_Icc.mpr zero_le_one)
  have hpb : evalArc pb.2 0 = (Q' 0, U' 0) := by
    simpa [pb] using eval_flightArc (hq := hQ') (left_mem_Icc.mpr zero_le_one)
  refine ⟨(pf, pb), ⟨⟨hF, hB⟩, hD, ?_⟩, hpf⟩
  exact ⟨fun i j hij hd ↦ by simpa [hpf] using hext i j hij hd,
    by simpa only [hpf, hpb] using hq, by simpa only [hpf, hpb] using hu⟩

/-- Reversing the velocities preserves the geometric one-flight conditions. -/
theorem Flight.admissible_neg_velocity {F : Flight} {m : Label → ℝ} {D : Finset Label}
    {c C s₀ L : ℝ} {Q U : ℝ → Config}
    (h : F.IsAdmissible m D c C s₀ L Q U) :
    F.IsAdmissible m D c C s₀ L Q (fun s ↦ -U s) := by
  rcases h with ⟨hne, hbin, h₀, hS, hl, hr, hd, he, hh, ht⟩
  refine ⟨hne, hbin, h₀, hS, hl, hr, hd, he, hh, fun s hs ↦ ?_⟩
  obtain ⟨hsize, henergy, hcross, hcenter⟩ := ht s hs
  refine ⟨hsize, ?_, ?_, hcenter⟩
  · unfold pairEnergy at *
    simpa only [Pi.neg_apply, neg_sub_neg, norm_sub_rev (U s F.second)] using henergy
  · have hneg (x y : Space) : cross x (-y) = -cross x y := by
      change FiveBodyGlobalMotion.spin x (-y) = -FiveBodyGlobalMotion.spin x y
      simpa using FiveBodyGlobalMotion.spin_smul_right (-1 : ℝ) x y
    simp only [Pi.neg_apply]
    rw [show -U s F.first - -U s F.second = -(U s F.first - U s F.second) by abel,
      hneg, norm_neg]
    exact hcross

/-- An encounter witness supplies a phase point in the measurable normalized observation
set. The position is at the central encounter time. -/
theorem observation_of_encounter {m : Label → ℝ} {T c C s₀ V R : ℝ} {z : Phase}
    (hc : 0 < c) (h₀ : 0 < s₀) (h : HasEncounter m T c C s₀ V R z) :
    ∃ (q v : ℝ → Config) (t τ : ℝ),
      τ ∈ Icc 0 T ∧ t ∈ Icc 0 τ ∧ IsRegularOn m q v (Icc 0 τ) ∧
      (q 0, v 0) = z ∧
      (V ^ 2 • q t, V⁻¹ • v t) ∈ allObserved m c C s₀ (V ^ 2 * R) := by
  obtain ⟨hV, _, _, q, v, t₀, D, f, b, hD, hleft, hright, hqi, hvi,
    hReg, hCore, hExt, hVel, hF, hB⟩ := h
  let Q := fun s ↦ V ^ 2 • q (t₀ + s / V ^ 3)
  let U := fun s ↦ V⁻¹ • v (t₀ + s / V ^ 3)
  let τ := t₀ + f.endpoint / V ^ 3
  have hV' : 0 < V := by linarith
  have hVp : 0 < V ^ 3 := by positivity
  have hf : 0 ≤ f.endpoint := h₀.le.trans hF.2.2.1
  have hb : 0 ≤ b.endpoint := h₀.le.trans hB.2.2.1
  have ht₀ : 0 ≤ t₀ := by linarith [div_nonneg hb hVp.le]
  have htτ : t₀ ≤ τ := le_add_of_nonneg_right (div_nonneg hf hVp.le)
  refine ⟨q, v, t₀, τ, ⟨ht₀.trans htτ, hright⟩, ⟨ht₀, htτ⟩, hReg,
    Prod.ext hqi hvi, ?_⟩
  suffices hh : (Q 0, U 0) ∈ allObserved m c C s₀ (V ^ 2 * R) by
    simpa [Q, U] using hh
  · have hrF : IsRegularOn m Q U (Icc 0 f.endpoint) := by
      have hScale := regular_rescale hReg t₀ V 1 hV' (by norm_num)
      dsimp only at hScale
      simp only [one_div, inv_mul_eq_div] at hScale
      intro s hs
      apply hScale
      change t₀ + s / V ^ 3 ∈ Icc 0 τ
      exact ⟨add_nonneg ht₀ (div_nonneg hs.1 hVp.le),
        add_le_add_right (div_le_div_of_nonneg_right hs.2 hVp.le) t₀⟩
    have hrB : IsRegularOn m (fun s ↦ Q (-s)) (fun s ↦ -U (-s)) (Icc 0 b.endpoint) := by
      have hScale := regular_rescale hReg t₀ V (-1) hV' (by norm_num)
      dsimp only at hScale
      simp only [neg_div, one_div, neg_mul, inv_mul_eq_div, neg_smul] at hScale
      intro s hs
      have hs' : t₀ + -(s / V ^ 3) ∈ Icc 0 τ := by
        constructor
        · linarith [div_le_div_of_nonneg_right hs.2 hVp.le]
        · linarith [div_nonneg hs.1 hVp.le]
      simpa [Q, U, neg_div] using hScale s hs'
    apply mem_allObserved_of_flights (f := f) (b := b)
      (Q := Q) (U := U) (Q' := fun s ↦ Q (-s)) (U' := fun s ↦ -U (-s))
      hc h₀ hD hF (Flight.admissible_neg_velocity hB) hrF hrB
    · intro s hs
      exact hCore s ⟨by linarith [hs.1], hs.2⟩
    · intro s hs
      exact hCore (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · intro s hs i
      exact hVel s ⟨by linarith [hs.1], hs.2⟩ i
    · intro s hs i
      change ‖-(U (-s) i)‖ ≤ C
      rw [norm_neg]
      exact hVel (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ i
    · exact hExt
    · simp
    · simp

end SixBody
