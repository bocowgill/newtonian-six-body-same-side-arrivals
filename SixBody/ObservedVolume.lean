module

public import SixBody.LabeledObservation

/-!
# Phase volume of the labeled two-sided observation event
-/

@[expose] public noncomputable section

namespace SixBody

open Set MeasureTheory
open scoped ENNReal NNReal

set_option synthInstance.maxSize 512 in
private theorem prefixBox_volume {A W C : ℝ} (hA : 0 ≤ A) (hW : 0 < W) (hC : 0 ≤ C) :
    volume (siteBox (A * W ^ 2) (A / W) ×ˢ (siteBox C (2 * C) ×ˢ siteBox C (2 * C))) ≤
      ENNReal.ofReal ((64 * A ^ 6 * (64 * C ^ 3 * (2 * C) ^ 3) ^ 2) * W ^ 3) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod (α := Site) (β := Site),
    Measure.prod_prod]
  refine (mul_le_mul' (siteBox_volume (by positivity) (by positivity))
    (mul_le_mul' (siteBox_volume hC (by positivity)) (siteBox_volume hC (by positivity)))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
/-- The full normalized phase-volume estimate for fixed contact labels. The smallness
conditions on the ray radius hold above a fixed length threshold. -/
theorem labeled_observed_volume (m : Label → ℝ) (hm : ∀ i, 0 < m i)
    (D : Finset Label) (hD : D.card = 3) (f g : FlightLabels)
    (hf : (f.flight 0).LabelsValid D) (hg : (g.flight 0).LabelsValid D)
    {c C s₀ A : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (hs₀ : 2 ≤ s₀) (hA : 0 ≤ A) :
    ∃ J L₀ K : ℝ, 0 < J ∧ 2 ≤ L₀ ∧ 0 ≤ K ∧
      ∀ L ≥ L₀, ∀ W > (0 : ℝ),
        let d := J * (1 + Real.log (1 + C * L)) / L
        d ≤ 1 → d / c ≤ 1 →
        volume (labeledObserved m D f g c C s₀ L ∩ scaledConserved m A W) ≤
          ENNReal.ofReal (K * W ^ 5 * L ^ 7 * d ^ 4) := by
  obtain ⟨I, hI, hI₁, hI₂⟩ := f.exists_tripleLabels hD hf.1 hf.2.1
  have hf' : (f.flight 0).LabelsValid I.labels := by rwa [hI]
  have hg' : (g.flight 0).LabelsValid I.labels := by rwa [hI]
  have hD' : I.labels.card = 3 := by rwa [hI]
  have hC₀ : 0 ≤ C := by linarith
  obtain ⟨j₁, j₂, hj, hj₁, hj₂⟩ := exists_contact_vertices (f.flight 0) hf'
  obtain ⟨k₁, k₂, hk, hk₁, hk₂⟩ := exists_contact_vertices (g.flight 0) hg'
  -- In the repeated case we use the adjacent chart with its unused second edge.
  obtain ⟨p, disjoint, repeated, hp₁, hp₂, hp₃⟩ :
      ∃ (p : Fin 4 ≃ Vertex I.labels) (disjoint repeated : Bool),
        SameEdge j₁ j₂ (p 0) (p 1) ∧
        SameEdge k₁ k₂ (p (if disjoint then 2 else 0))
          (p (if repeated then 1 else if disjoint then 3 else 2)) ∧
        (repeated = true → disjoint = false) := by
    obtain ⟨q, hq, hq'⟩ := order_two_edges (card_vertex hD') hj hk
    rcases hq' with h | h | h
    · exact ⟨q, false, true, hq, h, fun _ ↦ rfl⟩
    · exact ⟨q, false, false, hq, h, by simp⟩
    · exact ⟨q, true, false, hq, h, by simp⟩
  obtain ⟨σ, hσ, horient₁⟩ := orient_contact_edge m hj₁ hj₂ hp₁
  obtain ⟨ρ, hρ, h2⟩ := orient_contact_edge m hk₁ hk₂ hp₂
  obtain ⟨J₀, L₀, hJ₀, hL₀, hRays⟩ :=
    two_signed_rays_on_labeled_fiber m hm I.labels hD' f g hf' hg' hc hC hs₀
  let J := max 1 J₀
  let M := orderedMass p ⟨I.first, by simp [TripleLabels.labels]⟩ m hm
  let μ := (M.r disjoint).μ
  let e := observationChart I m hm p disjoint
  obtain ⟨κ, hκ⟩ := exists_volume_linear_image_factor e
  have hμ : 0 < μ := (M.r disjoint).μ_pos
  let B := 2 * C
  let U := 4 * C
  let C₁ := (8 * B ^ 3 * (4 * Real.pi * (1 + C * (B + U)) ^ 3)) ^ 2 * (512 * C * B)
  let C₂ := (4 * Real.pi * (1 + 2 * U) ^ 3 / c ^ 2) *
    (4 * Real.pi * (1 + C * (B + U)) ^ 3) * (64 * B ^ 3 * C ^ 3) * (512 * C * B)
  let C₃ := (64 * A ^ 6 * (64 * C ^ 3 * (2 * C) ^ 3) ^ 2)
  let K := (κ : ℝ) * (C₃ * max C₁ C₂ * (A / μ) ^ 2)
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁, B, U]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂, B, U]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp [C₃]; positivity
  have hJ : 0 < J := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨J, L₀, K, hJ, hL₀, by positivity [hC₁.trans (le_max_left C₁ C₂)], ?_⟩
  intro L hL W hW
  dsimp only
  intro hd₁ hdc
  let d := J * (1 + Real.log (1 + C * L)) / L
  have hL' : 0 < L := by linarith
  have hlog : 0 ≤ Real.log (1 + C * L) := Real.log_nonneg (by nlinarith)
  have hd : 0 < d := by dsimp [d]; positivity
  have hRad : J₀ * (1 + Real.log (1 + C * L)) / L ≤ d :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hL'.le
  let Z := labeledObserved m I.labels f g c C s₀ L ∩ scaledConserved m A W
  let S := e '' Z
  let P := siteBox (A * W ^ 2) (A / W) ×ˢ (siteBox C (2 * C) ×ˢ siteBox C (2 * C))
  let V₁ := C₃ * W ^ 3
  let V₂ := max C₁ C₂ * L ^ 7 * d ^ 4 * ((A / μ) * W) ^ 2
  have hZ : MeasurableSet Z := (measurableSet_labeledObserved m I.labels f g c C
    (by linarith) L).inter (isClosed_scaledConserved m A W).measurableSet
  let me := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hS : MeasurableSet S := me.measurableSet_image.mpr hZ
  have hP : MeasurableSet P := (measurableSet_closedBall.prod measurableSet_closedBall).prod
    ((measurableSet_closedBall.prod measurableSet_closedBall).prod
      (measurableSet_closedBall.prod measurableSet_closedBall))
  have hV₁ : 0 ≤ V₁ := by dsimp [V₁]; positivity
  have hV₂ : 0 ≤ V₂ := by dsimp [V₂]; positivity [hC₁.trans (le_max_left C₁ C₂)]
  have hvol : volume S ≤ ENNReal.ofReal (V₁ * V₂) := by
    apply FiveBodyGlobalMotion.slice_bound hS hP hV₁ hV₂ (prefixBox_volume hA hW hC₀)
    · intro a b hh
      obtain ⟨z, hz, he⟩ := hh
      change (a, b).1 ∈ P
      rw [← he]
      exact observationChart_scaled_prefix I m hm p disjoint (geometry_of_labeledObserved hz.1) hz.2
    · intro a _
      let T := Prod.mk a ⁻¹' S
      have hT : MeasurableSet T := measurable_prodMk_left hS
      by_cases hEmpty : T.Nonempty
      · obtain ⟨r, hr⟩ := hEmpty
        obtain ⟨z₀, hz₀, hza⟩ := hr
        obtain ⟨u, v, hu, hv, hTube⟩ := hRays L hL z₀ I.first
        have hbase (y : RayPair × RayPair) (x : Site) (hh : (y, x) ∈ T) :
            ∃ z ∈ Z, e z = (a, y, x) ∧ internalPhase I.labels I.first z =
              internalPhase I.labels I.first z₀ := by
          obtain ⟨z, hz, he⟩ := hh
          exact ⟨z, hz, he, observationChart_fiber (by rw [he, hza])⟩
        have hwindow (y : RayPair × RayPair) :
            ∃ s : Space, ∀ x u, (y, (x, u)) ∈ T →
              ‖x‖ ≤ C * L ∧ ‖u‖ ≤ B ∧
              ‖FiveBodyGlobalMotion.spin x u - s‖ ≤ (A / μ) * W := by
          refine ⟨(-μ⁻¹) • chartSpinShift I m hm p disjoint a y, fun x u hh ↦ ?_⟩
          obtain ⟨z, hz, he, _⟩ := hbase y (x, u) hh
          have hbox := observationChart_last_box I m hm p disjoint hC₀ hL'.le
            (geometry_of_labeledObserved hz.1)
          have hspin := observationChart_scaled_spin I m hm p disjoint hz.2
          change (e z).2.2 ∈ _ at hbox
          change ‖FiveBodyGlobalMotion.spin (e z).2.2.1 (e z).2.2.2 -
            (-μ⁻¹) • chartSpinShift I m hm p disjoint (e z).1 (e z).2.1‖ ≤ _ at hspin
          rw [he] at hbox hspin
          exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hbox.1,
            by simpa only [Metric.mem_closedBall, dist_zero_right] using hbox.2, hspin⟩
        have hEdge (z : Phase) :
            let w := vertexState I.labels m z
            let s := w (p 1) - w (p 0)
            let t := if repeated then s else if disjoint then w (p 3) - w (p 2) else w (p 2) - w (p 0)
            (f.flight 0).collapsedEdge m I.labels z.1 = σ • s.1 ∧
            (f.flight 0).collapsedEdge m I.labels z.2 = σ • s.2 ∧
            (g.flight 0).collapsedEdge m I.labels z.1 = ρ • t.1 ∧
            (g.flight 0).collapsedEdge m I.labels z.2 = ρ • t.2 := by
          dsimp only
          refine ⟨(horient₁ z).1, (horient₁ z).2, ?_, ?_⟩
          · cases repeated <;> cases disjoint <;> simp_all only [Bool.false_eq_true, ite_false, ite_true,
              Bool.true_eq_false, imp_false, not_true_eq_false, Prod.fst_sub]
          · cases repeated <;> cases disjoint <;> simp_all only [Bool.false_eq_true, ite_false, ite_true,
              Bool.true_eq_false, imp_false, not_true_eq_false, Prod.snd_sub]
        have hSig (y : RayPair × RayPair) (x : Site) (hh : (y, x) ∈ T) :
            ‖y.1.1‖ ≤ B ∧ ‖y.2.1‖ ≤ B ∧
            ∃ s ∈ Icc c C, ∃ t ∈ Icc c C,
              ‖L⁻¹ • y.1.2 + s • (y.1.1 + σ • u)‖ ≤ d ∧
              (if repeated then ‖L⁻¹ • y.1.2 - t • (y.1.1 + ρ • v)‖ ≤ d
                else ‖L⁻¹ • y.2.2 + t • (y.2.1 - ρ • v)‖ ≤ d) := by
          obtain ⟨z, hz, he, hfiber⟩ := hbase y x hh
          obtain ⟨s, hs, t, ht, hfwd, hrev⟩ := hTube z hz.1 hfiber
          obtain ⟨h₁, h₂, h₃, h₄⟩ := hEdge z
          have he' := observationChart_edges I m hm p disjoint z
          have hv' := observationChart_edges_speed I m hm p disjoint (geometry_of_labeledObserved hz.1)
          change (e z).2.1 = _ at he'
          change ‖(e z).2.1.1.1‖ ≤ B ∧ ‖(e z).2.1.2.1‖ ≤ B at hv'
          rw [he] at he' hv'
          dsimp only at he'
          rw [h₁, h₂] at hfwd
          rw [h₃, h₄] at hrev
          refine ⟨hv'.1, hv'.2, s, hs, t, ht, ?_, ?_⟩
          · rw [he']
            exact (orient_ray hσ hfwd).trans hRad
          · have hh := (orient_ray_backward hρ hrev).trans hRad
            cases repeated
            · rw [he']
              rw [sub_eq_add_neg, ← smul_neg] at hh
              simpa only [Bool.false_eq_true, ite_false, sub_eq_add_neg, ← neg_add] using hh
            · rw [he']
              simpa only [ite_true] using hh
        have hu' : ‖σ • u‖ ≤ U := by rwa [norm_smul, unitEdgeSign_norm hσ, one_mul]
        have hv' : ‖ρ • v‖ ≤ U := by rwa [norm_smul, unitEdgeSign_norm hρ, one_mul]
        cases hcase : repeated
        · have hproj : ∀ y xp, (y, xp) ∈ T →
              y ∈ lengthScaledRay L B C d (σ • u) ×ˢ lengthScaledRay L B C d (-(ρ • v)) := by
            intro y x hh
            obtain ⟨ha, hb, s, hs, t, ht, h₁, h₂⟩ := hSig y x hh
            rw [hcase] at h₂
            exact ⟨⟨by simpa only [unscaleRayPosition, Metric.mem_closedBall, dist_zero_right] using ha,
              mem_position_tube_of_test (by linarith) ⟨hc.le.trans hs.1, hs.2⟩ h₁⟩,
              ⟨by simpa only [unscaleRayPosition, Metric.mem_closedBall, dist_zero_right] using hb,
              mem_position_tube_of_test (by linarith) ⟨hc.le.trans ht.1, ht.2⟩ h₂⟩⟩
          have hh := distinct_edges_outer_volume hT hL' (by positivity : 0 ≤ B) hC₀ hd hd₁
            (by linarith : 0 < C) (by positivity : 0 ≤ (A / μ) * W) hu'
            (by rwa [norm_neg] : ‖-(ρ • v)‖ ≤ U) hproj hwindow
          refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
          change C₁ * L ^ 7 * d ^ 4 * ((A / μ) * W) ^ 2 ≤ V₂
          unfold V₂
          gcongr
          exact le_max_left _ _
        · have hproj : ∀ y xp, (y, xp) ∈ T →
              y ∈ pairedRaySet L B c C d (σ • u) (ρ • v) ×ˢ siteBox B (C * L) := by
            intro y x hh
            obtain ⟨ha, hb, s, hs, t, ht, h₁, h₂⟩ := hSig y x hh
            rw [hcase] at h₂
            refine ⟨⟨ha, s, hs, t, ht, h₁, h₂⟩, ⟨?_, ?_⟩⟩
            · simpa only [Metric.mem_closedBall, dist_zero_right] using hb
            · obtain ⟨z, hz, he, _⟩ := hbase y x hh
              have he' := observationChart_edges I m hm p disjoint z
              change (e z).2.1 = _ at he'
              rw [he] at he'
              have hgap := vertexState_position_gap
                (show I.labels.Nonempty from ⟨I.first, by simp [TripleLabels.labels]⟩) m hm
                (u := z.2) (mul_nonneg hC₀ hL'.le) (geometry_of_labeledObserved hz.1).outside (p 2) (p 0)
              change y = _ at he'
              rw [he', hp₃ hcase]
              simpa only [Metric.mem_closedBall, dist_zero_right, Bool.false_eq_true, ite_false, Prod.fst_sub, Prod.eta] using hgap
          have hh := same_edge_outer_volume hT hL' (by positivity : 0 ≤ B) hc (by linarith)
            hd hd₁ hdc (by linarith : 0 < C) (by positivity : 0 ≤ (A / μ) * W)
            hu' hv' hproj hwindow
          refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
          change C₂ * L ^ 7 * d ^ 4 * ((A / μ) * W) ^ 2 ≤ V₂
          unfold V₂
          gcongr
          exact le_max_right _ _
      · change volume T ≤ _
        rw [Set.not_nonempty_iff_eq_empty.mp hEmpty, measure_empty]
        exact zero_le
  change volume (labeledObserved m D f g c C s₀ L ∩ scaledConserved m A W) ≤
    ENNReal.ofReal (K * W ^ 5 * L ^ 7 * d ^ 4)
  rw [← hI]
  change volume Z ≤ _
  rw [hκ Z hZ]
  refine (mul_le_mul_right hvol _).trans_eq ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul κ.coe_nonneg]
  congr 1
  dsimp [K, V₁, V₂]
  ring

end SixBody

