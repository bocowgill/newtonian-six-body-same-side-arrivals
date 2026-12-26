module

public import SixBody.ContactCenters
public import SixBody.ObservationMembership

/-!
# Uniform ray tests on fibers of fixed internal triple data
-/

@[expose] public noncomputable section

namespace SixBody

open Set Finset
open FiveBodyGlobalMotion (Space)

def Flight.edge (f : Flight) (m : Label → ℝ) (q : Config) : Space :=
  center m f.contact₁ q - center m f.contact₂ q

def Flight.collapsedEdge (f : Flight) (m : Label → ℝ) (D : Finset Label) (q : Config) : Space :=
  center m (collapsed D f.contact₁) q - center m (collapsed D f.contact₂) q

private theorem collapsed_nonempty {D E : Finset Label} (hD : D.Nonempty) (hE : E.Nonempty) :
    (collapsed D E).Nonempty := by unfold collapsed; split <;> assumption

private theorem Flight.collapsedEdge_norm_le (f : Flight) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    {D : Finset Label} (hD : D.Nonempty) (h₁ : IsCenter f.binary f.contact₁)
    (h₂ : IsCenter f.binary f.contact₂)
    {C : ℝ} {q : Config} (hq : ∀ i, ‖q i‖ ≤ C) :
    ‖f.collapsedEdge m D q‖ ≤ 2 * C := by
  exact (norm_sub_le _ _).trans ((add_le_add
    (center_norm_le m hm q (collapsed_nonempty hD (isCenter_nonempty f h₁)) (fun i _ ↦ hq i))
    (center_norm_le m hm q (collapsed_nonempty hD (isCenter_nonempty f h₂)) (fun i _ ↦ hq i)))
      |>.trans_eq (by ring))

private theorem Flight.collapsedEdge_error (f : Flight) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    {D : Finset Label} (h₁ : IsCenter f.binary f.contact₁) (h₂ : IsCenter f.binary f.contact₂)
    {C : ℝ} (hC : 0 ≤ C) {q : Config} (hq : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ‖q i - q j‖ ≤ C) :
    ‖f.collapsedEdge m D q - f.edge m q‖ ≤ 2 * C := by
  have hb {P : Finset Label} (hP : P.Nonempty) : ‖center m (collapsed D P) q - center m P q‖ ≤ C := by
    unfold collapsed
    split
    · rename_i hp
      rw [norm_sub_rev]
      exact center_difference_bound m hm q hp hP hC hq
    · simpa using hC
  unfold Flight.collapsedEdge Flight.edge
  rw [show center m (collapsed D f.contact₁) q - center m (collapsed D f.contact₂) q -
      (center m f.contact₁ q - center m f.contact₂ q) =
      (center m (collapsed D f.contact₁) q - center m f.contact₁ q) -
      (center m (collapsed D f.contact₂) q - center m f.contact₂ q) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add (hb (isCenter_nonempty f h₁))
    (hb (isCenter_nonempty f h₂))).trans_eq (by ring))

private theorem Flight.edge_velocity_error {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    (I : TripleLabels) {c C s₀ L β : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hL : 0 < L)
    {f : Flight} {Q U : ℝ → Config} (hf : Outbound m I.labels c C s₀ L f Q U)
    (hi : f.binary = I.binary)
    (hT : β * L ≤ f.endpoint) (hsmall : 4 * C * (β * L) ≤ c * L)
    {t : ℝ} (ht : t ∈ Icc 0 (β * L)) :
    let k := I.contactCoeff m hm f.contact₁ - I.contactCoeff m hm f.contact₂
    ‖f.edge m (U t) - f.collapsedEdge m I.labels (U 0) - k • (I.motion m hm Q U).v t‖ ≤
      2 * ((β * (4 * (∑ j, m j) / c ^ 2)) / L) := by
  dsimp only
  have hD : I.labels.Nonempty := ⟨I.first, by simp [TripleLabels.labels]⟩
  have hf₁ := hf.admissible.2.2.2.2.1
  have hf₂ := hf.admissible.2.2.2.2.2.1
  have h1 := hf.collapsed_velocity_drift hm hc hC hL hD hf.admissible.2.1 hf₁ hT hsmall ht
  have h2 := hf.collapsed_velocity_drift hm hc hC hL hD hf.admissible.2.1 hf₂ hT hsmall ht
  have he₁ := I.center_difference m hm (U t) (hi ▸ hf₁)
  have he₂ := I.center_difference m hm (U t) (hi ▸ hf₂)
  have hEq : f.edge m (U t) - f.collapsedEdge m I.labels (U 0) -
      (I.contactCoeff m hm f.contact₁ - I.contactCoeff m hm f.contact₂) • (I.motion m hm Q U).v t =
      (center m (collapsed I.labels f.contact₁) (U t) - center m (collapsed I.labels f.contact₁) (U 0)) -
      (center m (collapsed I.labels f.contact₂) (U t) - center m (collapsed I.labels f.contact₂) (U 0)) := by
    unfold Flight.edge Flight.collapsedEdge
    rw [show center m f.contact₁ (U t) = center m (collapsed I.labels f.contact₁) (U t) +
      I.contactCoeff m hm f.contact₁ • (I.motion m hm Q U).v t by
      have := sub_eq_iff_eq_add.mp he₁
      rw [add_comm]
      exact this]
    rw [show center m f.contact₂ (U t) = center m (collapsed I.labels f.contact₂) (U t) +
      I.contactCoeff m hm f.contact₂ • (I.motion m hm Q U).v t by
      have := sub_eq_iff_eq_add.mp he₂
      rw [add_comm]
      exact this]
    rw [sub_smul]
    abel
  rw [hEq, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

private theorem Flight.edge_sample_comparison {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    (I : TripleLabels) {c C s₀ L β B : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hL : 0 < L)
    {f g : Flight} {Q U P V : ℝ → Config}
    (hf : Outbound m I.labels c C s₀ L f Q U) (hg : Outbound m I.labels c C s₀ L g P V)
    (hf' : f.binary = I.binary) (hg' : g.binary = I.binary)
    (he₁ : f.contact₁ = g.contact₁) (he₂ : f.contact₂ = g.contact₂)
    (hTf : β * L ≤ f.endpoint) (hTg : β * L ≤ g.endpoint) (hsmall : 4 * C * (β * L) ≤ c * L)
    {t s : ℝ} (ht : t ∈ Icc 0 (β * L)) (hs : s ∈ Icc 0 (β * L))
    (hv : ‖(I.motion m hm Q U).v t - (I.motion m hm P V).v s‖ ≤ B / L) :
    ‖f.edge m (U t) - f.collapsedEdge m I.labels (U 0) -
        (g.edge m (V s) - g.collapsedEdge m I.labels (V 0))‖ ≤
      (2 * B + 4 * (β * (4 * (∑ j, m j) / c ^ 2))) / L := by
  let k := I.contactCoeff m hm f.contact₁ - I.contactCoeff m hm f.contact₂
  have hk : ‖k‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (I.contactCoeff_norm m hm _) (I.contactCoeff_norm m hm _)).trans_eq (by norm_num))
  have h1 := f.edge_velocity_error hm I hc hC hL hf hf' hTf hsmall ht
  have h2 := g.edge_velocity_error hm I hc hC hL hg hg' hTg hsmall hs
  have h2' : ‖g.edge m (V s) - g.collapsedEdge m I.labels (V 0) -
      k • (I.motion m hm P V).v s‖ ≤ 2 * ((β * (4 * (∑ j, m j) / c ^ 2)) / L) := by
    simpa only [k, he₁, he₂] using h2
  let A := f.edge m (U t) - f.collapsedEdge m I.labels (U 0)
  let A' := g.edge m (V s) - g.collapsedEdge m I.labels (V 0)
  let v := (I.motion m hm Q U).v t
  let w := (I.motion m hm P V).v s
  change ‖A - A'‖ ≤ _
  rw [show A - A' = ((A - k • v) - (A' - k • w)) + k • (v - w) by rw [smul_sub]; abel]
  have hk' : ‖k • (v - w)‖ ≤ 2 * (B / L) := by
    rw [norm_smul]
    exact mul_le_mul hk hv (norm_nonneg _) (by norm_num)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2')) hk').trans_eq ?_)
  ring

set_option maxHeartbeats 800000 in
/-- For fixed normalized internal triple data and fixed contact labels, one shift
works for every outward flight in the fiber. The backward ray is obtained by the
physical velocity sign change. -/
theorem TripleLabels.outward_ray_on_fiber (I : TripleLabels) (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    {c C s₀ : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (hs₀ : 2 ≤ s₀)
    (F : FlightLabels) (hf₁ : F.first = I.first) (hf₂ : F.second = I.second) :
    ∃ J L₀ : ℝ, 0 ≤ J ∧ 2 ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ z, ∃ b : Space, ‖b‖ ≤ 4 * C ∧
    ∀ S Q U, Outbound m I.labels c C s₀ L (F.flight S) Q U →
      internalPhase I.labels I.first (Q 0, U 0) = z →
      let f := F.flight S
      ‖L⁻¹ • f.collapsedEdge m I.labels (Q 0) +
        (S / L) • (f.collapsedEdge m I.labels (U 0) + b)‖ ≤
        J * (1 + Real.log (1 + C * L)) / L := by
  obtain ⟨A, α, B, L₀, hA, hα, hB, hL₀, hCompare⟩ := I.outbound_comparison hm hc hC hs₀
  let β := c / (8 * C)
  let M := ∑ j, m j
  let Aforce := 2 * M / (c / (1 + s₀)) ^ 2
  let E := 2 * B + 4 * (β * (4 * M / c ^ 2))
  let J := 3 * C + Aforce * (2 + C / α) + C * E
  have hC' : 0 < C := by linarith
  have hM : 0 ≤ M := sum_nonneg fun j _ ↦ (hm j).le
  have hβ : 0 < β := by dsimp [β]; positivity
  have hAf : 0 ≤ Aforce := by dsimp [Aforce]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hb₁ : ∀ S, (F.flight S).first = I.first := fun _ ↦ hf₁
  have hb₂ : ∀ S, (F.flight S).second = I.second := fun _ ↦ hf₂
  have hb : ∀ S, (F.flight S).binary = I.binary := by
    intro S
    rw [Flight.binary, hb₁, hb₂, TripleLabels.binary]
  refine ⟨J, L₀, hJ, hL₀, ?_⟩
  intro L hL z
  by_cases hex : ∃ S Q U, Outbound m I.labels c C s₀ L (F.flight S) Q U ∧
      internalPhase I.labels I.first (Q 0, U 0) = z
  · obtain ⟨Sref, P, V, href, href₀⟩ := hex
    let g := F.flight Sref
    obtain ⟨_, sRef, _, hsRef, _, _, _, hpRef, _⟩ :=
      hCompare L hL g g P V P V (hb₁ _) (hb₂ _) (hb₁ _) (hb₂ _) href href rfl
    let b := g.edge m (V sRef) - g.collapsedEdge m I.labels (V 0)
    have hL₂ := hL₀.trans hL
    have hL' : 0 < L := by linarith
    have hβc : 2 * β ≤ c := by
      unfold β
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 8 * C)]
      nlinarith [mul_le_mul_of_nonneg_left hC hc.le]
    have hspan {f : Flight} {Q U : ℝ → Config} (h : Outbound m I.labels c C s₀ L f Q U) :
        2 * (β * L) ≤ f.endpoint := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hβc hL'.le).trans h.admissible.2.2.2.1.1
    have hwindow : 4 * C * (β * L) ≤ c * L := by
      have he : 4 * C * (β * L) = c * L / 2 := by dsimp [β]; field_simp; ring
      rw [he]
      linarith [mul_pos hc hL']
    have hTg : β * L ≤ g.endpoint := by linarith [hspan href, mul_nonneg hβ.le hL'.le]
    have hAs : 0 ≤ A := by linarith
    have hAb : A ≤ β * L := hsRef.1.trans hsRef.2
    have hD : I.labels.Nonempty := ⟨I.first, by simp [TripleLabels.labels]⟩
    have hbound : ‖b‖ ≤ 4 * C := by
      have hs : sRef ∈ Icc 0 g.endpoint := ⟨hAs.trans hsRef.1, hsRef.2.trans hTg⟩
      have hzero : 0 ∈ Icc 0 g.endpoint := ⟨le_rfl, hs.1.trans hs.2⟩
      have hg₁ := href.admissible.2.2.2.2.1
      have hg₂ := href.admissible.2.2.2.2.2.1
      have hraw : ‖g.edge m (V sRef)‖ ≤ 2 * C :=
        (norm_sub_le _ _).trans ((add_le_add
          (center_norm_le m hm _ (isCenter_nonempty g hg₁) (fun i _ ↦ href.speeds _ hs i))
          (center_norm_le m hm _ (isCenter_nonempty g hg₂) (fun i _ ↦ href.speeds _ hs i)))
          |>.trans_eq (by ring))
      have hbase := g.collapsedEdge_norm_le m hm hD hg₁ hg₂ (href.speeds 0 hzero)
      exact (norm_sub_le _ _).trans ((add_le_add hraw hbase).trans_eq (by ring))
    refine ⟨b, hbound, ?_⟩
    intro S Q U h h₀
    let f := F.flight S
    obtain ⟨t, s, ht, hs, hαt, _, _, hp, hvel⟩ :=
      hCompare L hL f g Q U P V (hb₁ _) (hb₂ _) (hb₁ _) (hb₂ _) h href (h₀.trans href₀.symm)
    have hsEq : s = sRef := (I.motion m hm P V).phaseAt_injectiveOn (I.pair m hm) hc hC' hAb
      (I.motion_solves m hm (fun t ht ↦ href.regular t ⟨hAs.trans ht.1, ht.2.trans hTg⟩))
      (href.elliptic hm I (hb₁ _) (hb₂ _) hAs hA hTg) hs hsRef (hp.trans hpRef.symm)
    have hTf : β * L ≤ f.endpoint := by linarith [hspan h, mul_nonneg hβ.le hL'.le]
    have ht₀ : 0 ≤ t := hAs.trans ht.1
    have hvel' := (norm_snd_le (((I.motion m hm Q U).u t, (I.motion m hm Q U).v t) -
      ((I.motion m hm P V).u s, (I.motion m hm P V).v s))).trans hvel
    have hshift := f.edge_sample_comparison hm I hc hC'.le hL' h href (hb _) (hb _) rfl rfl
      hTf hTg hwindow ⟨ht₀, ht.2⟩ ⟨hAs.trans hs.1, hs.2⟩ hvel'
    rw [hsEq] at hshift
    have hshift' : ‖f.edge m (U t) - (f.collapsedEdge m I.labels (U 0) + b)‖ ≤ E / L := by
      convert hshift using 2
      unfold b
      abel
    have hS : S ∈ Icc (c * L) (C * L) := h.admissible.2.2.2.1
    have hS₀ : 0 ≤ S := (mul_nonneg hc.le hL'.le).trans hS.1
    have hline := f.contact_extrapolation hm hc hC'.le hs₀ hL₂ (hA.trans ht.1)
      (by linarith [hspan h, ht.2]) (by
        exact (mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 4 * C)).trans hwindow)
      h.regular h.speeds (fun r hr i hi j hj hij ↦ (h.core r hr i hi j hj hij).1)
      (fun i j hij he ↦ (h.exterior i j hij he).1) h.admissible
    have htt : t ≤ S := ht.2.trans hTf
    let l := Real.log (1 + C * L)
    have hl : 0 ≤ l := Real.log_nonneg (by nlinarith [mul_pos hC' hL'])
    have hlog₁ : Real.log (1 + t) ≤ l :=
      Real.log_le_log (by linarith) (by linarith [htt, hS.2])
    have hlog₂ : Real.log (1 + S - t) ≤ l :=
      Real.log_le_log (by linarith [htt]) (by linarith [hS.2])
    have hratio : S / (1 + t) ≤ C / α := by
      refine (div_le_div_of_nonneg_right hS.2 (by linarith : 0 ≤ 1 + t)).trans ?_
      calc
        _ ≤ C * L / (α * L) := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ = _ := by field_simp
    have hline' : ‖f.edge m (Q S) - f.edge m (Q 0) - S • f.edge m (U t)‖ ≤
        Aforce * (2 * l + C / α) := by
      refine hline.trans (mul_le_mul_of_nonneg_left ?_ hAf)
      change Real.log (1 + t) + S / (1 + t) + Real.log (1 + S - t) ≤ 2 * l + C / α
      linarith
    have hpos := f.collapsedEdge_error m hm h.admissible.2.2.2.2.1 h.admissible.2.2.2.2.2.1
      hC'.le (fun i hi j hj hij ↦ (h.core 0 ⟨le_rfl, by linarith⟩ j hj i hi hij.symm).2)
    have hcontact : ‖f.edge m (Q S)‖ ≤ C := h.admissible.2.2.2.2.2.2.2.2.1
    have htest := signed_ray_of_sample (σ := 1) (p := f.collapsedEdge m I.labels (U 0))
      (b := b) hS₀ hL' hcontact hline' (by simpa only [one_smul] using hshift') hpos
    have htest' : ‖L⁻¹ • f.collapsedEdge m I.labels (Q 0) +
        (S / L) • (f.collapsedEdge m I.labels (U 0) + b)‖ ≤
        (C + Aforce * (2 * l + C / α) + S * (E / L) + 2 * C) / L := by
      simpa only [one_mul] using htest
    dsimp only
    refine htest'.trans ?_
    apply div_le_div_of_nonneg_right _ hL'.le
    have hprod : S * (E / L) ≤ C * E := by
      exact (mul_le_mul_of_nonneg_right hS.2 (div_nonneg hE hL'.le)).trans_eq (by field_simp)
    have hJ₀ : 3 * C + Aforce * (C / α) + C * E ≤ J := by
      dsimp [J]
      nlinarith
    have hJ₁ : 2 * Aforce ≤ J := by
      dsimp [J]
      nlinarith [mul_nonneg hC'.le hE, mul_nonneg hAf (div_nonneg hC'.le hα.le)]
    change C + Aforce * (2 * l + C / α) + S * (E / L) + 2 * C ≤ J * (1 + l)
    nlinarith [mul_le_mul_of_nonneg_right hJ₁ hl]
  · refine ⟨0, by simpa using (show 0 ≤ 4 * C by positivity), ?_⟩
    exact fun S Q U h h₀ ↦ (hex ⟨S, Q, U, h, h₀⟩).elim

end SixBody

