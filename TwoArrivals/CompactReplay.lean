module

public import TwoArrivals.CompactClock

/-! # Compact candidates for two successive discrete arrival observations -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set Metric SixBody
open scoped NNReal

abbrev ReplayWitness := TimedArc × UnitTime × UnitTime × UnitTime

namespace ReplayWitness

def start₁ (p : ReplayWitness) : ℝ := p.2.1

def end₁ (p : ReplayWitness) : ℝ := p.2.2.1

def start₂ (p : ReplayWitness) : ℝ := p.2.2.2

def state (p : ReplayWitness) (t : ℝ) : Phase := evalArc p.1.2 t

def duration (p : ReplayWitness) : ℝ := p.1.1

@[fun_prop] theorem continuous_start₁ : Continuous start₁ := by unfold start₁; fun_prop
@[fun_prop] theorem continuous_end₁ : Continuous end₁ := by unfold end₁; fun_prop
@[fun_prop] theorem continuous_start₂ : Continuous start₂ := by unfold start₂; fun_prop

@[fun_prop] theorem continuous_duration : Continuous duration := by unfold duration; fun_prop

@[fun_prop] theorem continuous_state : Continuous (fun p : ReplayWitness × ℝ ↦ p.1.state p.2) :=
  continuous_evalArc.comp (by fun_prop : Continuous (fun p : ReplayWitness × ℝ ↦ (p.1.1.2, p.2)))

end ReplayWitness

def intervalTime (a b : ℝ) (t : UnitTime) : ℝ := a + (t : ℝ) * (b - a)

theorem intervalTime_mem {a b : ℝ} (h : a ≤ b) (t : UnitTime) :
    intervalTime a b t ∈ Icc a b := by
  unfold intervalTime
  have h₁ := mul_nonneg t.prop.1 (sub_nonneg.mpr h)
  have h₂ := mul_le_of_le_one_left (sub_nonneg.mpr h) t.prop.2
  exact ⟨by linarith, by linarith⟩

theorem exists_intervalTime {a b t : ℝ} (h : t ∈ Icc a b) :
    ∃ r : UnitTime, intervalTime a b r = t := by
  rcases h.1.eq_or_lt with h₀ | h₀
  · exact ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, by simp [intervalTime, h₀]⟩
  have hp : 0 < b - a := sub_pos.mpr (h₀.trans_le h.2)
  let r : UnitTime := ⟨(t - a) / (b - a), div_nonneg (sub_nonneg.mpr h.1) hp.le,
    (div_le_one hp).mpr (sub_le_sub_right h.2 _)⟩
  exact ⟨r, by simp only [intervalTime, r, div_mul_cancel₀ _ hp.ne']; ring⟩

theorem isClosed_all {X ι : Type*} [TopologicalSpace X] {P : ι → X → Prop}
    (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  simpa only [ofPred_forall] using isClosed_iInter h

theorem isClosed_const_imp {X : Type*} [TopologicalSpace X] {P : Prop} {Q : X → Prop}
    (h : P → IsClosed {x | Q x}) : IsClosed {x | P → Q x} := by
  by_cases hp : P
  · simpa only [hp, true_implies] using h hp
  · simp [hp]

theorem continuous_energy_cut (m : Label → ℝ) {c : ℝ} (hc : 0 < c) (i j : Label) :
    Continuous (fun z : Phase ↦ ‖z.2 i - z.2 j‖ ^ 2 / 2 -
      (m i + m j) / max c ‖z.1 i - z.1 j‖) := by
  have hR : Continuous (fun z : Phase ↦ max c ‖z.1 i - z.1 j‖) := by fun_prop
  have hv : Continuous (fun z : Phase ↦ ‖z.2 i - z.2 j‖ ^ 2 / 2) := by fun_prop
  exact hv.sub (continuous_const.div hR fun _ ↦ (hc.trans_le (le_max_left _ _)).ne')

def closedTickCondition (m : Label → ℝ) (I : TripleLabels) (arr : Label)
    (c C σ A K : ℝ) (a b : ReplayWitness → ℝ) (p : ReplayWitness) : Prop :=
  arcPhase (m I.first + m I.second) c I.first I.second p.1 (a p) (b p) = K ∧
  ∀ r : UnitTime,
    let t := intervalTime (a p) (b p) r
    let z := p.state t
    let θ := arcPhase (m I.first + m I.second) c I.first I.second p.1 (a p) t
    ‖z.1 I.first - z.1 I.second‖ ≤ C ∧
    ‖z.2 I.first - z.2 I.second‖ ^ 2 / 2 -
      (m I.first + m I.second) / max c ‖z.1 I.first - z.1 I.second‖ ≤ -c ∧
    ∀ i j : Label, i ≠ j → ¬ (i ∈ I.binary ∧ j ∈ I.binary) →
      σ * onEdge I.binary I.third arr (A + θ) (A + K - θ) K i j ≤ ‖z.1 j - z.1 i‖

theorem isClosed_closedTickCondition (m : Label → ℝ) (I : TripleLabels) (arr : Label)
    {c C σ A K : ℝ} (hc : 0 < c) {a b : ReplayWitness → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    IsClosed {p | closedTickCondition m I arr c C σ A K a b p} := by
  have hphase {f : ReplayWitness → ℝ} (hf : Continuous f) :
      Continuous (fun p : ReplayWitness ↦ arcPhase (m I.first + m I.second) c
        I.first I.second p.1 (a p) (f p)) :=
    (continuous_arcPhase _ hc _ _).comp (continuous_fst.prodMk (ha.prodMk hf))
  refine (isClosed_eq (hphase hb) continuous_const).inter (isClosed_all fun r ↦ ?_)
  let t := fun p ↦ intervalTime (a p) (b p) r
  have ht : Continuous t := by unfold t intervalTime; fun_prop
  let z := fun p : ReplayWitness ↦ p.state (t p)
  have hz : Continuous z := ReplayWitness.continuous_state.comp (continuous_id.prodMk ht)
  let θ := fun p : ReplayWitness ↦ arcPhase (m I.first + m I.second) c I.first I.second p.1 (a p) (t p)
  have hθ : Continuous θ := hphase ht
  have hq (i j : Label) : Continuous (fun p ↦ ‖(z p).1 j - (z p).1 i‖) := by fun_prop
  change IsClosed ({p | ‖(z p).1 I.first - (z p).1 I.second‖ ≤ C} ∩
    ({p | ‖(z p).2 I.first - (z p).2 I.second‖ ^ 2 / 2 -
      (m I.first + m I.second) / max c ‖(z p).1 I.first - (z p).1 I.second‖ ≤ -c} ∩
    {p | ∀ i j : Label, i ≠ j → ¬ (i ∈ I.binary ∧ j ∈ I.binary) →
      σ * onEdge I.binary I.third arr (A + θ p) (A + K - θ p) K i j ≤
        ‖(z p).1 j - (z p).1 i‖}))
  refine (isClosed_le (hq _ _) continuous_const).inter
    ((isClosed_le ((continuous_energy_cut m hc _ _).comp hz) continuous_const).inter
      (isClosed_all fun i ↦ isClosed_all fun j ↦ isClosed_const_imp fun _ ↦ isClosed_const_imp fun _ ↦ ?_))
  apply isClosed_le _ (hq i j)
  unfold onEdge
  split
  · fun_prop
  · split <;> fun_prop

def launchCondition (I : TripleLabels) (f L : ℝ) (a b : ReplayWitness → ℝ)
    (p : ReplayWitness) : Prop :=
  ∀ r : UnitTime, ∀ i j : Label, i ≠ j → (i ∉ I.labels ∨ j ∉ I.labels) →
    f * L ≤ ‖(p.state (intervalTime (a p) (b p) r)).1 j -
      (p.state (intervalTime (a p) (b p) r)).1 i‖

theorem isClosed_launchCondition (I : TripleLabels) (f L : ℝ) {a b : ReplayWitness → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    IsClosed {p | launchCondition I f L a b p} := by
  unfold launchCondition
  iterate 3 apply isClosed_all; intro
  iterate 2 apply isClosed_const_imp; intro
  apply isClosed_le continuous_const
  unfold intervalTime
  fun_prop

end TwoArrivals
