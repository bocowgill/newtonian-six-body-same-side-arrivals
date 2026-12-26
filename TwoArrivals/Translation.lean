module

public import TwoArrivals.TwoLegs

/-! # Aligning the initial triple in two configurations -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody

def translate (x : Space) (q : Config) : Config := q + fun _ ↦ x

theorem relative_translate (x : Space) (q : Config) (i j : Label) :
    translate x q j - translate x q i = q j - q i := by
  simp only [translate, Pi.add_apply, add_sub_add_right_eq_sub]

theorem acceleration_translate (m : Label → ℝ) (x : Space) (q : Config) :
    acceleration m (translate x q) = acceleration m q := by
  ext i
  simp only [acceleration, relative_translate]

theorem regular_translate {m : Label → ℝ} {q v : ℝ → Config} {J : Set ℝ}
    (x : Space) (h : IsRegularOn m q v J) : IsRegularOn m (fun t ↦ translate x (q t)) v J := by
  intro t ht
  obtain ⟨hi, hq, hv⟩ := h t ht
  refine ⟨?_, hq.add_const _, ?_⟩
  · intro i j he
    apply hi
    exact add_right_cancel he
  · rwa [acceleration_translate]

theorem center_translate {m : Label → ℝ} (hm : ∀ i, 0 < m i) {D : Finset Label}
    (hD : D.Nonempty) (x : Space) (q : Config) :
    center m D (translate x q) = center m D q + x := by
  unfold translate
  rw [center_add, center_const m D (Finset.sum_pos (fun i _ ↦ hm i) hD).ne']

theorem record_translate {m : Label → ℝ} (hm : ∀ i, 0 < m i) {D : Finset Label}
    (hD : D.Nonempty) (d : Label) (x : Space) (q : Config) :
    record m D d (translate x q) = record m D d q := by
  unfold record
  rw [center_translate hm hD]
  exact add_sub_add_right_eq_sub .. 

namespace PhaseFlight

variable {m : Label → ℝ} {hm : ∀ i, 0 < m i} {I : TripleLabels}
  {arr : Label} {c C σ A K : ℝ}

def shift (F : PhaseFlight m hm I arr c C σ A K) (x : Space) : PhaseFlight m hm I arr c C σ A K where
  q t := translate x (F.q t)
  v := F.v
  clock := F.clock
  regular := regular_translate x F.regular
  elliptic := by
    intro t ht
    have h := F.elliptic t ht
    simpa only [TripleLabels.motion, relative_translate] using h
  speed := F.speed
  rate := fun t ht ↦ by simpa only [TripleLabels.motion, relative_translate] using F.rate t ht
  separated := fun t ht i j hn hb ↦ by
    simpa only [relative_translate] using F.separated t ht i j hn hb

end PhaseFlight

namespace LaunchArc

variable {m : Label → ℝ} {I : TripleLabels} {c f L u : ℝ}

def shift (F : LaunchArc m I c f L u) (x : Space) : LaunchArc m I c f L u where
  q t := translate x (F.q t)
  v := F.v
  regular := regular_translate x F.regular
  near := fun t ht i j hn ↦ by simpa only [relative_translate] using F.near t ht i j hn
  far := fun t ht i j hn he ↦ by simpa only [relative_translate] using F.far t ht i j hn he

end LaunchArc

namespace Leg

variable {m : Label → ℝ} {hm : ∀ i, 0 < m i} {I : TripleLabels}
  {arr : Label} {c C σ f L A K u : ℝ}

def shift (F : Leg m hm I arr c C σ f L A K u) (x : Space) : Leg m hm I arr c C σ f L A K u where
  launch := F.launch.shift x
  flight := F.flight.shift x
  launch_pos := congrArg (translate x) F.launch_pos
  launch_vel := F.launch_vel

theorem shift_arrival (F : Leg m hm I arr c C σ f L A K u) (x : Space) :
    (F.shift x).arrival = F.arrival :=
  record_translate hm (PhaseFlight.binary_nonempty (I := I)) arr x F.finish.1

end Leg

namespace TwoLegs

variable {m : Label → ℝ} {hm : ∀ i, 0 < m i} {I₁ I₂ : TripleLabels}
  {a₁ a₂ : Label} {c C σ f L A₁ A₂ K₁ K₂ u₁ u₂ : ℝ}

def shift (F : TwoLegs m hm I₁ I₂ a₁ a₂ c C σ f L A₁ A₂ K₁ K₂ u₁ u₂) (x : Space) :
    TwoLegs m hm I₁ I₂ a₁ a₂ c C σ f L A₁ A₂ K₁ K₂ u₁ u₂ where
  first := F.first.shift x
  second := F.second.shift x
  join := congrArg (Prod.map (translate x) id) F.join

end TwoLegs

end TwoArrivals
