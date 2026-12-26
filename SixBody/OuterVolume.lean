module

public import SixBody.ScaledRays

/-!
# Volume for both configurations of the two tested edges
-/

@[expose] public noncomputable section

namespace SixBody

open Set Metric MeasureTheory
open scoped ENNReal

/-- Two signed contact conditions on a single relative position and velocity pair. -/
def pairedRaySet (L B c C d : ℝ) (u v : E3) : Set RayPair :=
  {px | ‖px.1‖ ≤ B ∧ ∃ a ∈ Icc c C, ∃ b ∈ Icc c C,
    ‖L⁻¹ • px.2 + a • (px.1 + u)‖ ≤ d ∧ ‖L⁻¹ • px.2 - b • (px.1 + v)‖ ≤ d}

theorem isClosed_pairedRaySet (L B c C d : ℝ) (u v : E3) : IsClosed (pairedRaySet L B c C d u v) := by
  let I := Icc c C
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let f := fun z : RayPair × (I × I) ↦ ‖L⁻¹ • z.1.2 + (z.2.1 : ℝ) • (z.1.1 + u)‖
  let g := fun z : RayPair × (I × I) ↦ ‖L⁻¹ • z.1.2 - (z.2.2 : ℝ) • (z.1.1 + v)‖
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hV : IsClosed {z : RayPair × (I × I) | ‖z.1.1‖ ≤ B} :=
    isClosed_le (by fun_prop) continuous_const
  convert isClosedMap_fst_of_compactSpace _
    (hV.inter ((isClosed_le hf (continuous_const (y := d))).inter (isClosed_le hg continuous_const))) using 1
  ext px
  constructor
  · rintro ⟨hp, a, ha, b, hb, h₁, h₂⟩
    exact ⟨(px, ⟨a, ha⟩, ⟨b, hb⟩), ⟨hp, h₁, h₂⟩, rfl⟩
  · rintro ⟨⟨px, a, b⟩, ⟨hp, h₁, h₂⟩, rfl⟩
    exact ⟨hp, a, a.property, b, b.property, h₁, h₂⟩

set_option synthInstance.maxSize 512 in
/-- A positive ray and a separate negative ray have the same volume factors after
orienting the second velocity coordinate according to its time direction. -/
theorem distinct_edges_outer_volume {S : Set ((RayPair × RayPair) × RayPair)}
    (hS : MeasurableSet S) {L B C d H J U : ℝ} {u v : E3}
    (hL : 0 < L) (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hH : 0 < H) (hJ : 0 ≤ J) (hu : ‖u‖ ≤ U) (hv : ‖v‖ ≤ U)
    (hproj : ∀ y xp, (y, xp) ∈ S → y ∈ lengthScaledRay L B C d u ×ˢ lengthScaledRay L B C d v)
    (hwin : ∀ y, ∃ z : E3, ∀ x p, (y, (x, p)) ∈ S →
      ‖x‖ ≤ H * L ∧ ‖p‖ ≤ B ∧ ‖FiveBodyGlobalMotion.spin x p - z‖ ≤ J) :
    volume S ≤ ENNReal.ofReal
      ((8 * B ^ 3 * (4 * Real.pi * (1 + C * (B + U)) ^ 3)) ^ 2 *
        (512 * H * B) * L ^ 7 * d ^ 4 * J ^ 2) := by
  have hU : 0 ≤ U := (norm_nonneg u).trans hu
  let A := 8 * B ^ 3 * (4 * Real.pi * (1 + C * (B + U)) ^ 3)
  let F := L ^ 3 * A * d ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hRay {b : E3} (hb : ‖b‖ ≤ U) : volume (lengthScaledRay L B C d b) ≤ ENNReal.ofReal F := by
    refine (lengthScaledRay_volume hL hB hC hd hd₁).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ L ^ 3 * (8 * B ^ 3 * (4 * Real.pi * (1 + C * (B + U)) ^ 3 * d ^ 2)) := by gcongr
      _ = F := by dsimp [F, A]; ring
  have h := joint_angular_volume hS (measurableSet_lengthScaledRay L B C d u)
    (measurableSet_lengthScaledRay L B C d v) hF hF (mul_pos hH hL) hB hJ
    (hRay hu) (hRay hv) hproj hwin
  exact h.trans_eq (by congr 1; dsimp [F, A]; ring)

set_option synthInstance.maxSize 512 in
/-- A repeated tested edge gives two powers of radius from velocity confinement
and two from position confinement. An unrestricted second edge costs a box. -/
theorem same_edge_outer_volume {S : Set ((RayPair × RayPair) × RayPair)}
    (hS : MeasurableSet S) {L B c C d H J U : ℝ} {u v : E3}
    (hL : 0 < L) (hB : 0 ≤ B) (hc : 0 < c) (hC : 0 < C) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hdc : d / c ≤ 1) (hH : 0 < H) (hJ : 0 ≤ J) (hu : ‖u‖ ≤ U) (hv : ‖v‖ ≤ U)
    (hproj : ∀ y xp, (y, xp) ∈ S → y ∈ pairedRaySet L B c C d u v ×ˢ siteBox B (H * L))
    (hwin : ∀ y, ∃ z : E3, ∀ x p, (y, (x, p)) ∈ S →
      ‖x‖ ≤ H * L ∧ ‖p‖ ≤ B ∧ ‖FiveBodyGlobalMotion.spin x p - z‖ ≤ J) :
    volume S ≤ ENNReal.ofReal
      ((4 * Real.pi * (1 + 2 * U) ^ 3 / c ^ 2) *
        (4 * Real.pi * (1 + C * (B + U)) ^ 3) *
        (64 * B ^ 3 * H ^ 3) * (512 * H * B) * L ^ 7 * d ^ 4 * J ^ 2) := by
  have hU : 0 ≤ U := (norm_nonneg u).trans hu
  have hu' : ‖v - u‖ ≤ 2 * U := (norm_sub_le _ _).trans ((add_le_add hv hu).trans_eq (by ring))
  let A := (4 * Real.pi * (1 + 2 * U) ^ 3 / c ^ 2) *
    (4 * Real.pi * (1 + C * (B + U)) ^ 3)
  let F := L ^ 3 * A * d ^ 4
  let G := 64 * B ^ 3 * (H * L) ^ 3
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  let X := pairedRaySet L B c C d u v
  have hX := (isClosed_pairedRaySet L B c C d u v).measurableSet
  have hXvol : volume X ≤ ENNReal.ofReal F := by
    have h := lengthScaledSameEdge_volume hX hL hc hC hd hd₁ hdc (add_nonneg hB hU)
      (u := u) (v := v) fun p x hx ↦ ⟨(norm_add_le _ _).trans (add_le_add hx.1 hu), hx.2⟩
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ L ^ 3 * ((4 * Real.pi * (1 + 2 * U) ^ 3 * (d / c) ^ 2) *
        (4 * Real.pi * (1 + C * (B + U)) ^ 3 * d ^ 2)) := by gcongr
      _ = F := by dsimp [F, A]; ring
  have hY : MeasurableSet (siteBox B (H * L)) := measurableSet_closedBall.prod measurableSet_closedBall
  have h := joint_angular_volume hS hX hY hF hG (mul_pos hH hL) hB hJ hXvol
    (siteBox_volume hB (mul_nonneg hH.le hL.le)) hproj hwin
  exact h.trans_eq (by congr 1; dsimp [F, G, A]; ring)

end SixBody

