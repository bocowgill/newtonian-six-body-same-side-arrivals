module

public import SixBody.FiberRays

/-!
# Two signed ray tests for the observed Borel events
-/

@[expose] public noncomputable section

namespace SixBody

open Set Finset
open FiveBodyGlobalMotion (Space)

theorem FlightLabels.exists_tripleLabels (F : FlightLabels) {D : Finset Label}
    (hD : D.card = 3) (hd : F.first ≠ F.second) (hsub : (F.flight 0).binary ⊆ D) :
    ∃ I : TripleLabels, I.labels = D ∧ F.first = I.first ∧ F.second = I.second := by
  have h₁ : F.first ∈ D := hsub (by simp [Flight.binary, FlightLabels.flight])
  have h₂ : F.second ∈ D := hsub (by simp [Flight.binary, FlightLabels.flight])
  have h₂' : F.second ∈ D.erase F.first := mem_erase.mpr ⟨hd.symm, h₂⟩
  have hcard : ((D.erase F.first).erase F.second).card = 1 := by
    rw [card_erase_of_mem h₂', card_erase_of_mem h₁, hD]
  obtain ⟨i, hi⟩ := card_eq_one.mp hcard
  have ht : i ∈ (D.erase F.first).erase F.second := by rw [hi]; simp
  obtain ⟨ht₂, ht₁, _⟩ := mem_erase.mp ht |>.imp_right mem_erase.mp
  refine ⟨⟨F.first, F.second, i, hd, ht₁.symm, ht₂.symm⟩, ?_, rfl, rfl⟩
  change {F.first, F.second, i} = D
  rw [← hi, insert_erase h₂', insert_erase h₁]

private theorem phase_anchor (D : Finset Label) {i j : Label} (hj : j ∈ D)
    {z w : Phase} (h : internalPhase D i z = internalPhase D i w) :
    internalPhase D j z = internalPhase D j w := by
  have eq₁ (k : D) : z.1 k - z.1 i = w.1 k - w.1 i := congrFun (congrArg Prod.fst h) k
  have eq₂ (k : D) : z.2 k - z.2 i = w.2 k - w.2 i := congrFun (congrArg Prod.snd h) k
  apply Prod.ext
  · funext k
    change z.1 k - z.1 j = w.1 k - w.1 j
    rw [show z.1 k - z.1 j = (z.1 k - z.1 i) - (z.1 j - z.1 i) by abel,
      eq₁ k, eq₁ ⟨j, hj⟩]
    abel
  · funext k
    change z.2 k - z.2 j = w.2 k - w.2 j
    rw [show z.2 k - z.2 j = (z.2 k - z.2 i) - (z.2 j - z.2 i) by abel,
      eq₂ k, eq₂ ⟨j, hj⟩]
    abel

theorem Flight.collapsedEdge_neg (F : Flight) (m : Label → ℝ) (D : Finset Label) (q : Config) :
    F.collapsedEdge m D (-q) = -(F.collapsedEdge m D q) := by
  have h (P : Finset Label) : center m P (-q) = -center m P q := by
    simpa only [neg_one_smul] using center_smul m P (-1) q
  simp only [Flight.collapsedEdge, h, neg_sub_neg, neg_sub]

/-- Both signs apply to all observed states in one fixed internal fiber. The shifts
are chosen for the fiber and work for all cutoffs and compact exhaustion bounds. -/
theorem two_signed_rays_on_observed_fiber (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    {c C s₀ : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (hs₀ : 2 ≤ s₀)
    (D : Finset Label) (hD : D.card = 3) (f g : FlightLabels)
    (hf : (f.flight 0).LabelsValid D) (hg : (g.flight 0).LabelsValid D) :
    ∃ J L₀ : ℝ, 0 ≤ J ∧ 2 ≤ L₀ ∧
      ∀ L ≥ L₀, ∀ z₀ : Phase, ∀ i₀ : Label,
      ∃ b₁ b₂ : Space, ‖b₁‖ ≤ 4 * C ∧ ‖b₂‖ ≤ 4 * C ∧
        ∀ (δ R : ℝ) (N : NNReal), 0 < δ → ∀ z : Phase,
        z ∈ observed (f.flight 0) (g.flight 0) m D δ c C s₀ L R N →
        internalPhase D i₀ z = internalPhase D i₀ z₀ →
        ∃ a₁ ∈ Icc c C, ∃ a₂ ∈ Icc c C,
          ‖L⁻¹ • (f.flight 0).collapsedEdge m D z.1 +
            a₁ • ((f.flight 0).collapsedEdge m D z.2 + b₁)‖ ≤ J * (1 + Real.log (1 + C * L)) / L ∧
          ‖L⁻¹ • (g.flight 0).collapsedEdge m D z.1 -
            a₂ • ((g.flight 0).collapsedEdge m D z.2 + b₂)‖ ≤ J * (1 + Real.log (1 + C * L)) / L := by
  obtain ⟨I, hI, hi₁, hi₂⟩ := f.exists_tripleLabels hD hf.1 hf.2.1
  obtain ⟨K, hK, hk₁, hk₂⟩ := g.exists_tripleLabels hD hg.1 hg.2.1
  obtain ⟨J₁, L₁, hJ₁, hL₁, hF⟩ := I.outward_ray_on_fiber m hm hc hC hs₀ f hi₁ hi₂
  obtain ⟨J₂, L₂, hJ₂, hL₂, hG⟩ := K.outward_ray_on_fiber m hm hc hC hs₀ g hk₁ hk₂
  refine ⟨max J₁ J₂, max L₁ L₂, hJ₁.trans (le_max_left _ _), hL₁.trans (le_max_left _ _), ?_⟩
  intro L hL z₀ i₀
  have hL' : 0 < L := by linarith [hL₁.trans ((le_max_left L₁ L₂).trans hL)]
  have hs : ∀ a : ℝ, a ≤ max J₁ J₂ →
      a * (1 + Real.log (1 + C * L)) / L ≤ max J₁ J₂ * (1 + Real.log (1 + C * L)) / L := by
    intro a ha
    have hp : 0 ≤ C * L := mul_nonneg (by linarith) hL'.le
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha
      (by linarith [Real.log_nonneg (by linarith : 1 ≤ 1 + C * L)])) hL'.le
  obtain ⟨b₁, hb₁, hF⟩ := hF L ((le_max_left _ _).trans hL) (internalPhase I.labels I.first z₀)
  obtain ⟨b₂, hb₂, hG⟩ := hG L ((le_max_right _ _).trans hL)
    (internalPhase K.labels K.first (z₀.1, -z₀.2))
  refine ⟨b₁, -b₂, hb₁, by rwa [norm_neg], ?_⟩
  intro δ R N hδ z hz hfiber
  obtain ⟨⟨pa, pb⟩, ⟨⟨hpa, hpb⟩, _, hExterior, hq, hv⟩, hz⟩ := hz
  obtain ⟨Q, U, hreg, hadm, hcore, hspeed, hinit⟩ :=
    Flight.exists_regular_of_mem_scopedFlight hδ hc (by linarith) hpa
  obtain ⟨P, V, hreg', hadm', hcore', hspeed', hinit'⟩ :=
    Flight.exists_regular_of_mem_scopedFlight hδ hc (by linarith) hpb
  change evalArc pa.2 0 = z at hz
  have hzQ : (evalArc pa.2 0).1 = z.1 := congrArg Prod.fst hz
  have hzU : (evalArc pa.2 0).2 = z.2 := congrArg Prod.snd hz
  have hstart : (Q 0, U 0) = z := hinit.trans hz
  have hstart' : (P 0, V 0) = (z.1, -z.2) := by
    apply Prod.ext
    · exact (congrArg Prod.fst hinit').trans (hq.symm.trans hzQ)
    · exact (congrArg Prod.snd hinit').trans (by
        have := hzU.symm.trans hv
        simpa using (congrArg Neg.neg this).symm)
  have hQ0 : Q 0 = z.1 := congrArg Prod.fst hstart
  have hU0 : U 0 = z.2 := congrArg Prod.snd hstart
  have hP0 : P 0 = z.1 := congrArg Prod.fst hstart'
  have hV0 : V 0 = -z.2 := congrArg Prod.snd hstart'
  have hD₁ : I.first ∈ D := hI ▸ (by simp [TripleLabels.labels] : I.first ∈ I.labels)
  have hD₂ : K.first ∈ D := hK ▸ (by simp [TripleLabels.labels] : K.first ∈ K.labels)
  have hExt i j (hij : i ≠ j) (hd : i ∉ D ∨ j ∉ D) :
      ‖z.1 j - z.1 i‖ ∈ Icc (c * L) (C * L) := by
    simpa only [hz] using hExterior j i hij.symm (hd.symm)
  have hOut : Outbound m D c C s₀ L (f.flight pa.1) Q U :=
    ⟨hreg, hadm, hspeed,
      fun s hs i hi j hj hij ↦ hcore s hs j hj i hi hij.symm,
      fun i j hij hd ↦ by rw [hQ0]; exact hExt i j hij hd⟩
  have hOut' : Outbound m D c C s₀ L (g.flight pb.1) P V :=
    ⟨hreg', hadm', hspeed',
      fun s hs i hi j hj hij ↦ hcore' s hs j hj i hi hij.symm,
      fun i j hij hd ↦ by rw [hP0]; exact hExt i j hij hd⟩
  have hfiber₁ := phase_anchor D hD₁ hfiber
  have hfiber₂ : internalPhase D K.first (z.1, -z.2) =
      internalPhase D K.first (z₀.1, -z₀.2) := by
    have h := phase_anchor D hD₂ hfiber
    apply Prod.ext
    · have he := congrArg Prod.fst h
      exact he
    · funext k
      have hh : z.2 k - z.2 K.first = z₀.2 k - z₀.2 K.first :=
        congrFun (congrArg Prod.snd h) k
      simp only [internalPhase, internalConfig, Pi.neg_apply, neg_sub_neg]
      exact congrArg Neg.neg hh |>.trans (neg_sub _ _) |> fun h' ↦ (neg_sub _ _).symm.trans h'
  have h1 := hF pa.1 Q U (hI ▸ hOut) (by rw [hI, hstart]; exact hfiber₁)
  have h2 := hG pb.1 P V (hK ▸ hOut') (by rw [hK, hstart']; exact hfiber₂)
  have hp₁ : pa.1 / L ∈ Icc c C := by
    have hp := hadm.2.2.2.1
    exact ⟨(le_div_iff₀ hL').mpr hp.1, (div_le_iff₀ hL').mpr hp.2⟩
  have hp₂ : pb.1 / L ∈ Icc c C := by
    have hp := hadm'.2.2.2.1
    exact ⟨(le_div_iff₀ hL').mpr hp.1, (div_le_iff₀ hL').mpr hp.2⟩
  refine ⟨pa.1 / L, hp₁, pb.1 / L, hp₂, ?_, ?_⟩
  · simpa only [Flight.collapsedEdge, FlightLabels.flight, hI, hQ0, hU0]
      using h1.trans (hs J₁ (le_max_left _ _))
  · have he (P : Config) : (g.flight pb.1).collapsedEdge m D P =
        (g.flight 0).collapsedEdge m D P := rfl
    dsimp only at h2
    rw [hK, hP0, hV0, he, he, Flight.collapsedEdge_neg] at h2
    rw [show -(g.flight 0).collapsedEdge m D z.2 + b₂ =
      -((g.flight 0).collapsedEdge m D z.2 + -b₂) by abel, smul_neg, ← sub_eq_add_neg] at h2
    exact h2.trans (hs J₂ (le_max_right _ _))

end SixBody

