module

public import SixBody.CompactArc
public import SixBody.Model
public import FiveBodyGlobalMotion.Frame
public import Mathlib.Tactic

/-!
# Compact six-body encounter observations

Each time direction is recorded by a curve on the unit interval, together with its
duration. Radius lower bounds permit a continuous cutoff of the Newtonian force.
The cutoff agrees with the force everywhere on an admitted curve.
-/

@[expose] public noncomputable section

namespace SixBody

open Set Metric MeasureTheory
open scoped NNReal BigOperators

/-- Cut off each inverse-cube denominator at the minimum permitted separation. -/
def cutAcceleration (m : Label → ℝ) (δ : ℝ) (q : Config) : Config :=
  fun i ↦ ∑ j ∈ Finset.univ.erase i, (m j / max δ ‖q j - q i‖ ^ 3) • (q j - q i)

/-- First-order phase field for equations with the cutoff. -/
def cutField (m : Label → ℝ) (δ : ℝ) (z : Phase) : Phase :=
  (z.2, cutAcceleration m δ z.1)

@[fun_prop]
theorem continuous_cutAcceleration (m : Label → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (cutAcceleration m δ) := by
  apply continuous_pi
  intro i
  unfold cutAcceleration
  refine continuous_finsetSum _ fun j _ ↦ ?_
  apply Continuous.fun_smul _ (by fun_prop)
  apply continuous_const.div (by fun_prop)
  intro q
  exact pow_ne_zero _ (hδ.trans_le (le_max_left _ _)).ne'

theorem continuous_cutField (m : Label → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (cutField m δ) :=
  continuous_snd.prodMk ((continuous_cutAcceleration m hδ).comp continuous_fst)

theorem cutAcceleration_eq (m : Label → ℝ) {δ : ℝ} {q : Config}
    (h : ∀ i j, i ≠ j → δ ≤ ‖q j - q i‖) :
    cutAcceleration m δ q = acceleration m q := by
  ext i : 1
  unfold cutAcceleration acceleration
  apply Finset.sum_congr rfl
  intro j hj
  rw [max_eq_right (h i j (Finset.ne_of_mem_erase hj).symm)]

@[fun_prop]
theorem continuous_center (m : Label → ℝ) (E : Finset Label) :
    Continuous (center m E) := by
  unfold center
  exact continuous_const.fun_smul
    (continuous_finsetSum E (fun i _ ↦ continuous_const.fun_smul (continuous_apply i)))

abbrev TimedArc := ℝ × Arc Phase

@[fun_prop]
theorem continuous_arcEval (r : ℝ) : Continuous (fun p : TimedArc ↦ evalArc p.2 r) :=
  continuous_evalArc.comp (continuous_snd.prodMk continuous_const)

/-- State at elapsed time \(s₀+(S-s₀)r\), with \(S\) the duration of the arc. -/
def tailState (s₀ r : ℝ) (p : TimedArc) : Phase :=
  evalArc p.2 ((s₀ + (p.1 - s₀) * r) / max s₀ p.1)

@[fun_prop]
theorem continuous_tailState {s₀ : ℝ} (h₀ : 0 < s₀) (r : ℝ) :
    Continuous (tailState s₀ r) := by
  unfold tailState
  have hquot : Continuous (fun p : TimedArc ↦ (s₀ + (p.1 - s₀) * r) / max s₀ p.1) :=
    (show Continuous (fun p : TimedArc ↦ s₀ + (p.1 - s₀) * r) by fun_prop).div
      (by fun_prop) (fun _ ↦ (h₀.trans_le (le_max_left _ _)).ne')
  exact continuous_evalArc.comp (continuous_snd.prodMk hquot)

/-- The discrete labels of a flight. The duration is taken separately from the arc. -/
def Flight.LabelsValid (F : Flight) (D : Finset Label) : Prop :=
  F.first ≠ F.second ∧ F.binary ⊆ D ∧
  IsCenter F.binary F.contact₁ ∧ IsCenter F.binary F.contact₂ ∧
  F.contact₁ ≠ F.contact₂ ∧ ∃ i ∈ F.contact₁ ∪ F.contact₂, i ∉ D

/-- Geometric conditions on an outgoing tail in the arc description. The energy inequality
has been multiplied by the positive binary radius. -/
def Flight.TailConditions (F : Flight) (m : Label → ℝ) (c C s₀ : ℝ)
    (p : TimedArc) : Prop :=
  ‖center m F.contact₁ (evalArc p.2 1).1 - center m F.contact₂ (evalArc p.2 1).1‖ ≤ C ∧
  ∀ r : UnitTime,
    let a := tailState s₀ (r : ℝ) p
    let s := s₀ + (p.1 - s₀) * (r : ℝ)
    let x := a.1 F.first - a.1 F.second
    let u := a.2 F.first - a.2 F.second
    ‖x‖ ∈ Icc c C ∧
    ‖x‖ * (‖u‖ ^ 2 / 2 + c) ≤ m F.first + m F.second ∧
    c ≤ ‖cross x u‖ ∧
    ∀ E G, IsCenter F.binary E → IsCenter F.binary G → E ≠ G →
      c * min s (1 + p.1 - s) ≤ ‖center m E a.1 - center m G a.1‖ ∧
      ∀ i ∈ E, ∀ j ∈ G,
        c * min s (1 + p.1 - s) ≤ ‖a.1 i - a.1 j‖

private theorem closed_and {α : Type*} [TopologicalSpace α] {P Q : α → Prop}
    (hp : IsClosed {x | P x}) (hq : IsClosed {x | Q x}) : IsClosed {x | P x ∧ Q x} :=
  hp.inter hq

private theorem closed_all {α ι : Type*} [TopologicalSpace α] {P : ι → α → Prop}
    (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  convert isClosed_iInter h using 1
  ext x
  simp

private theorem closed_imp {α : Type*} [TopologicalSpace α] {P : Prop} {Q : α → Prop}
    (h : P → IsClosed {x | Q x}) : IsClosed {x | P → Q x} := by
  by_cases hp : P
  · simpa [hp] using h hp
  · simp [hp]

@[fun_prop]
theorem continuous_cross : Continuous (fun p : Space × Space ↦ cross p.1 p.2) :=
  FiveBodyGlobalMotion.continuous_spin

/-- The contact and flight conditions form a closed test in the arc topology. -/
theorem Flight.closed_tailConditions (F : Flight) (m : Label → ℝ) (c C : ℝ)
    {s₀ : ℝ} (h₀ : 0 < s₀) : IsClosed {p | F.TailConditions m c C s₀ p} := by
  unfold Flight.TailConditions
  apply closed_and
  · apply isClosed_le (by fun_prop) continuous_const
  apply closed_all
  intro r
  dsimp only
  have hT := continuous_tailState h₀ (r : ℝ)
  have hx : Continuous fun p : TimedArc ↦
      (tailState s₀ r p).1 F.first - (tailState s₀ r p).1 F.second := by fun_prop
  have hu : Continuous fun p : TimedArc ↦
      (tailState s₀ r p).2 F.first - (tailState s₀ r p).2 F.second := by fun_prop
  apply closed_and (isClosed_Icc.preimage hx.norm)
  apply closed_and (isClosed_le (hx.norm.mul (hu.norm.pow 2 |>.div_const 2 |>.add continuous_const))
    continuous_const)
  apply closed_and (isClosed_le continuous_const (continuous_cross.comp (hx.prodMk hu)).norm)
  apply closed_all
  intro E
  apply closed_all
  intro G
  apply closed_imp
  intro _
  apply closed_imp
  intro _
  apply closed_imp
  intro _
  apply closed_and (isClosed_le (by fun_prop) (by fun_prop))
  apply closed_all
  intro i
  apply closed_imp
  intro _
  apply closed_all
  intro j
  apply closed_imp
  intro _
  apply isClosed_le (by fun_prop) (by fun_prop)

/-- Phase state at a point of the central interval, in the outward time direction. -/
def coreState (s₀ r : ℝ) (p : TimedArc) : Phase :=
  evalArc p.2 (s₀ * r / max s₀ p.1)

@[fun_prop]
theorem continuous_coreState {s₀ : ℝ} (h₀ : 0 < s₀) (r : ℝ) :
    Continuous (coreState s₀ r) := by
  unfold coreState
  have hquot : Continuous (fun p : TimedArc ↦ s₀ * r / max s₀ p.1) :=
    continuous_const.div (by fun_prop) (fun _ ↦ (h₀.trans_le (le_max_left _ _)).ne')
  exact continuous_evalArc.comp (continuous_snd.prodMk hquot)

def coreCondition (D : Finset Label) (c C s₀ : ℝ) (p : TimedArc) : Prop :=
  ∀ r : UnitTime, ∀ i ∈ D, ∀ j ∈ D, i ≠ j →
    ‖(coreState s₀ r p).1 i - (coreState s₀ r p).1 j‖ ∈ Icc c C

theorem closed_coreCondition (D : Finset Label) (c C : ℝ) {s₀ : ℝ} (h₀ : 0 < s₀) :
    IsClosed {p | coreCondition D c C s₀ p} := by
  unfold coreCondition
  apply closed_all
  intro r
  have hf := continuous_coreState h₀ (r : ℝ)
  apply closed_all
  intro i
  apply closed_imp
  intro _
  apply closed_all
  intro j
  apply closed_imp
  intro _
  apply closed_imp
  intro _
  apply isClosed_Icc.preimage (by fun_prop)

def exteriorAtOrigin (D : Finset Label) (a b : ℝ) (p : TimedArc) : Prop :=
  ∀ i j : Label, i ≠ j → (i ∉ D ∨ j ∉ D) →
    ‖(evalArc p.2 0).1 i - (evalArc p.2 0).1 j‖ ∈ Icc a b

theorem closed_exteriorAtOrigin (D : Finset Label) (a b : ℝ) :
    IsClosed {p | exteriorAtOrigin D a b p} := by
  unfold exteriorAtOrigin
  apply closed_all
  intro i
  apply closed_all
  intro j
  apply closed_imp
  intro _
  apply closed_imp
  intro _
  apply isClosed_Icc.preimage (by fun_prop)

def boundedRegularArc (δ C : ℝ) (p : TimedArc) : Prop :=
  ∀ r : UnitTime,
    (∀ i, ‖(p.2 r).2 i‖ ≤ C) ∧
    ∀ i j : Label, i ≠ j → δ ≤ ‖(p.2 r).1 i - (p.2 r).1 j‖

theorem closed_boundedRegularArc (δ C : ℝ) :
    IsClosed {p | boundedRegularArc δ C p} := by
  unfold boundedRegularArc
  apply closed_all
  intro r
  have hf : Continuous (fun p : TimedArc ↦ p.2 r) :=
    (continuous_eval_const r).comp continuous_snd
  apply closed_and
  · apply closed_all
    intro i
    apply isClosed_le (by fun_prop) continuous_const
  · apply closed_all
    intro i
    apply closed_all
    intro j
    apply closed_imp
    intro _
    apply isClosed_le continuous_const (by fun_prop)

def ScopedFlight (F : Flight) (m : Label → ℝ) (D : Finset Label)
    (δ c C s₀ L R : ℝ) (M : ℝ≥0) : Set TimedArc :=
  ((Icc (max s₀ (c * L)) (C * L) ×ˢ arcBox (closedBall (0 : Phase) R) M) ∩
    {p | ArcSolves (cutField m δ) p}) ∩
    {p | F.LabelsValid D ∧ F.TailConditions m c C s₀ p ∧
      coreCondition D c C s₀ p ∧ boundedRegularArc δ C p}

set_option synthInstance.maxSize 512 in
theorem isCompact_scopedFlight (F : Flight) (m : Label → ℝ) (D : Finset Label)
    {δ : ℝ} (hδ : 0 < δ) (c C : ℝ) {s₀ : ℝ} (h₀ : 0 < s₀) (L R : ℝ) (M : ℝ≥0) :
    IsCompact (ScopedFlight F m D δ c C s₀ L R M) := by
  apply (isCompact_solvedArcs (continuous_cutField m hδ) (isCompact_closedBall _ _) M _ _).inter_right
  apply closed_and isClosed_const
  exact closed_and (F.closed_tailConditions m c C h₀)
    (closed_and (closed_coreCondition D c C h₀) (closed_boundedRegularArc δ C))

/-- Both outward arcs share an observation point and have opposite time orientations. -/
def twinCondition (D : Finset Label) (a b : ℝ) (p : TimedArc × TimedArc) : Prop :=
  exteriorAtOrigin D a b p.1 ∧
    (evalArc p.1.2 0).1 = (evalArc p.2.2 0).1 ∧
    (evalArc p.1.2 0).2 = -(evalArc p.2.2 0).2

theorem closed_twinCondition (D : Finset Label) (a b : ℝ) :
    IsClosed {p | twinCondition D a b p} := by
  unfold twinCondition
  apply closed_and ((closed_exteriorAtOrigin D a b).preimage continuous_fst)
  exact closed_and (isClosed_eq (by fun_prop) (by fun_prop))
    (isClosed_eq (by fun_prop) (by fun_prop))

/-- Instantaneous observations at fixed scaled lengths, with a positive cutoff and finite
arc bounds. The instantaneous phase point is recovered from the forward arc at zero. -/
def observed (forward backward : Flight) (m : Label → ℝ) (D : Finset Label)
    (δ c C s₀ L R : ℝ) (M : ℝ≥0) : Set Phase :=
  (fun p : TimedArc × TimedArc ↦ evalArc p.1.2 0) ''
    ((ScopedFlight forward m D δ c C s₀ L R M ×ˢ
       ScopedFlight backward m D δ c C s₀ L R M) ∩
      {p | D.card = 3 ∧ twinCondition D (c * L) (C * L) p})

set_option synthInstance.maxSize 512 in
theorem isCompact_observed (forward backward : Flight) (m : Label → ℝ) (D : Finset Label)
    {δ : ℝ} (hδ : 0 < δ) (c C : ℝ) {s₀ : ℝ} (h₀ : 0 < s₀) (L R : ℝ) (M : ℝ≥0) :
    IsCompact (observed forward backward m D δ c C s₀ L R M) := by
  unfold observed
  apply IsCompact.image _ (by fun_prop)
  exact ((isCompact_scopedFlight forward m D hδ c C h₀ L R M).prod
    (isCompact_scopedFlight backward m D hδ c C h₀ L R M)).inter_right
    (closed_and isClosed_const (closed_twinCondition D (c * L) (C * L)))

end SixBody
