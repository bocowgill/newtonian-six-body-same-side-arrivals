module

public import TwoArrivals.EventGraph
public import TwoArrivals.ChartComparison

/-! # Realizing a bounded integral arc as a regular Newtonian trajectory -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody SixBody.Kepler

structure RealizedArc (m : Label → ℝ) (c C : ℝ) (p : TimedArc) where
  q : ℝ → Config
  v : ℝ → Config
  regular : IsRegularOn m q v (Icc 0 p.1)
  eval_eq : ∀ s ∈ Icc 0 p.1, (q s, v s) = evalArc p.2 (s / p.1)
  speed : ∀ s ∈ Icc 0 p.1, ‖v s‖ ≤ C
  sep : ∀ s ∈ Icc 0 p.1, ∀ i j, i ≠ j → c ≤ ‖q s j - q s i‖

theorem exists_realizedArc {m : Label → ℝ} {c C : ℝ} {p : TimedArc} (hc : 0 < c) (hT : 0 < p.1)
    (hs : ArcSolves (cutField m c) p) (hb : boundedRegularArc c C p) :
    Nonempty (RealizedArc m c C p) := by
  obtain ⟨γ, hγ⟩ := hs.exists_ambient (continuous_cutField m hc) hT
  let q := fun s ↦ (γ s).1
  let v := fun s ↦ (γ s).2
  have hθ (s : ℝ) (hs : s ∈ Icc 0 p.1) : s / p.1 ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1 hT.le, (div_le_one hT).mpr hs.2⟩
  have hsep (s : ℝ) (hs : s ∈ Icc 0 p.1) (i j : Label) (hne : i ≠ j) :
      c ≤ ‖q s j - q s i‖ := by
    unfold q
    rw [(hγ s hs).1]
    exact (hb (unitTime (s / p.1))).2 j i hne.symm
  have hreg : IsRegularOn m q v (Icc 0 p.1) := by
    intro s hs
    have hd := (hγ s hs).2
    refine ⟨?_, hd.fst, ?_⟩
    · intro i j he
      by_contra hne
      have hh := hsep s hs i j hne
      rw [he, sub_self, norm_zero] at hh
      exact (not_le.mpr hc) hh
    · have hd' : HasDerivAt v (cutAcceleration m c (q s)) s := hd.snd
      exact hd'.congr_deriv (cutAcceleration_eq m (hsep s hs))
  refine ⟨⟨q, v, hreg, fun s hs ↦ (hγ s hs).1, ?_, hsep⟩⟩
  intro s hs
  have hC : 0 ≤ C := (norm_nonneg _).trans ((hb (unitTime (s / p.1))).1 (0 : Label))
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  unfold v
  rw [(hγ s hs).1]
  exact (hb (unitTime (s / p.1))).1 i

theorem time_translate_regular {m : Label → ℝ} {q v : ℝ → Config} {u a : ℝ}
    (h : IsRegularOn m q v (Icc a (a + u))) :
    IsRegularOn m (fun s ↦ q (a + s)) (fun s ↦ v (a + s)) (Icc 0 u) := by
  intro s hs
  obtain ⟨hi, hq, hv⟩ := h (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact ⟨hi, HasDerivAt.comp_const_add a s hq, HasDerivAt.comp_const_add a s hv⟩

theorem replayWitness_mem_duration (p : ReplayWitness) (hT : 0 < p.duration)
    {a b s : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hs : s ∈ Icc (p.duration * a) (p.duration * b)) :
    s ∈ Icc 0 p.duration :=
  ⟨(mul_nonneg hT.le ha).trans hs.1, hs.2.trans (mul_le_of_le_one_right hT.le hb)⟩

theorem RealizedArc.arcPhase_eq_physical {m : Label → ℝ} {c C : ℝ} {p : TimedArc}
    (R : RealizedArc m c C p) (hT : 0 < p.1) (I : TripleLabels) (hm : ∀ i, 0 < m i)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    arcPhase (m I.first + m I.second) c I.first I.second p a b =
    (I.motion m hm R.q R.v).phaseAt (I.pair m hm) (p.1 * a) (p.1 * b) := by
  let X := I.motion m hm R.q R.v
  let rate := fun s ↦ phaseRate (I.pair m hm).total (X.x s) (X.u s)
  have hphys (s : ℝ) (hs : s ∈ Icc a b) : p.1 * s ∈ Icc 0 p.1 :=
    ⟨mul_nonneg hT.le (ha.trans hs.1), mul_le_of_le_one_right hT.le (hs.2.trans hb)⟩
  have heval (s : ℝ) (hs : s ∈ Icc a b) : (R.q (p.1 * s), R.v (p.1 * s)) = evalArc p.2 s := by
    have hh := R.eval_eq _ (hphys s hs)
    rw [mul_div_cancel_left₀ _ hT.ne'] at hh
    exact hh
  rw [arcPhase_eq _ _ _ _ hab (fun s hs ↦ by
    rw [← heval s hs]
    exact R.sep _ (hphys s hs) _ _ I.first_ne_second)]
  change _ = ∫ s in p.1 * a..p.1 * b, rate s
  rw [← intervalIntegral.smul_integral_comp_mul_left rate]
  change _ = p.1 * _
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hab] at hs
  rw [← heval s hs]
  rfl

end TwoArrivals
