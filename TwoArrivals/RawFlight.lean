module

public import TwoArrivals.ClockCuts
public import TwoArrivals.Model

/-! # Deriving particle separation from the center conditions in the theorem -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody

def centerOf (B : Finset Label) (i : Label) : Finset Label :=
  if i ∈ B then B else {i}

theorem isCenter_centerOf (B : Finset Label) (i : Label) : IsCenter B (centerOf B i) := by
  by_cases hi : i ∈ B
  · exact Or.inl (ite_eq_left hi)
  · exact Or.inr ⟨i, hi, ite_eq_right hi⟩

theorem centerOf_ne {B : Finset Label} {i j : Label} (hne : i ≠ j)
    (h : ¬ (i ∈ B ∧ j ∈ B)) : centerOf B i ≠ centerOf B j := by
  by_cases hi : i ∈ B <;> by_cases hj : j ∈ B
  · exact (h ⟨hi, hj⟩).elim
  · simp only [centerOf, ite_eq_left hi, ite_eq_right hj]
    intro he
    rw [he] at hj
    exact hj (by simp)
  · simp only [centerOf, ite_eq_right hi, ite_eq_left hj]
    intro he
    rw [← he] at hi
    exact hi (by simp)
  · rw [centerOf, centerOf, ite_eq_right hi, ite_eq_right hj]
    exact fun h ↦ hne (Finset.singleton_inj.mp h)

theorem collapse_eq_centerOf {m : Label → ℝ} (hm : ∀ i, 0 < m i) (B : Finset Label)
    (q : Config) (i : Label) : collapseBinary m B q i = center m (centerOf B i) q := by
  by_cases hi : i ∈ B
  · simp [collapseBinary, centerOf, hi]
  · simp [collapseBinary, centerOf, hi, center_singleton m q (hm i).ne']

theorem centerOf_eq_iff_mem {B : Finset Label} (i : Label) : centerOf B i = B ↔ i ∈ B := by
  by_cases hi : i ∈ B
  · simp [centerOf, hi]
  · simp only [centerOf, hi, iff_false]
    intro he
    exact hi (he ▸ Finset.mem_singleton_self i)

theorem centerOf_eq_single_iff {B : Finset Label} {a i : Label} (ha : a ∉ B) :
    centerOf B i = {a} ↔ i = a := by
  by_cases hi : i ∈ B
  · simp only [centerOf, ite_eq_left hi]
    constructor
    · intro h
      exact (ha (h.symm ▸ Finset.mem_singleton_self a)).elim
    · rintro rfl
      exact (ha hi).elim
  · simp [centerOf, hi]

theorem Flight.center_distance_imp_particleDistance {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    (I : TripleLabels) {q : Config} {C R : ℝ} (hBin : ‖q I.second - q I.first‖ ≤ C)
    {i j : Label} (hFar : R + 2 * C ≤ ‖center m (centerOf I.binary j) q -
      center m (centerOf I.binary i) q‖) :
    R ≤ ‖q j - q i‖ := by
  have hO := (offset_norm hm I q).trans hBin
  have h (k : Label) : ‖(q - collapseBinary m I.binary q) k‖ ≤ C :=
    (norm_le_pi_norm _ k).trans hO
  have hEq :
      center m (centerOf I.binary j) q - center m (centerOf I.binary i) q =
      (q j - q i) - ((q - collapseBinary m I.binary q) j - (q - collapseBinary m I.binary q) i) := by
    rw [← collapse_eq_centerOf hm, ← collapse_eq_centerOf hm]
    simp only [Pi.sub_apply]
    abel
  rw [hEq] at hFar
  have h' := (norm_sub_le (q j - q i) _).trans
    (add_le_add le_rfl ((norm_sub_le _ _).trans (add_le_add (h j) (h i))))
  linarith only [hFar, h']

theorem regularFlight_particleGap {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    (I : TripleLabels) {arr : Label} (harr : arr ∉ I.binary)
    {Q U : ℝ → Config} {c C H L a b t : ℝ}
    (hFly : regularFlight m Q U I.first I.second I.third arr c C H L a b)
    (ht : t ∈ Icc (a + H) (b - H))
    {σ r h k : ℝ}
    (hr : σ / r + 2 * C ≤ c * (t - a)) (hh : σ / h + 2 * C ≤ c * (b - t))
    (hk : σ / k + 2 * C ≤ c * L) :
    FlightGap I.binary I.third arr σ r h k (Q t) := by
  intro i j hne he
  have h := hFly t ht
  have hi := isCenter_centerOf I.binary i
  have hj := isCenter_centerOf I.binary j
  have hn := centerOf_ne hne he
  apply Flight.center_distance_imp_particleDistance hm I (C := C)
    (by simpa only [norm_sub_rev] using h.1.2)
  rw [norm_sub_rev]
  have hoff := h.2.2.2 (centerOf I.binary i) (centerOf I.binary j) hi hj hn
  simp only [flightSeparation, TripleLabels.binary] at hoff
  change c * (if (centerOf I.binary i = I.binary ∧ centerOf I.binary j = {I.third}) ∨
      (centerOf I.binary j = I.binary ∧ centerOf I.binary i = {I.third}) then t - a
    else if (centerOf I.binary i = I.binary ∧ centerOf I.binary j = {arr}) ∨
      (centerOf I.binary j = I.binary ∧ centerOf I.binary i = {arr}) then b - t else L) ≤ _ at hoff
  simp only [centerOf_eq_iff_mem, centerOf_eq_single_iff I.third_notMem_binary,
    centerOf_eq_single_iff harr] at hoff
  change c * (if edgeAt I.binary I.third i j then t - a
    else if edgeAt I.binary arr i j then b - t else L) ≤ _ at hoff
  unfold onEdge
  by_cases hout : edgeAt I.binary I.third i j
  · rw [ite_eq_left hout] at hoff ⊢
    exact hr.trans hoff
  · rw [ite_eq_right hout] at hoff ⊢
    by_cases hin : edgeAt I.binary arr i j
    · rw [ite_eq_left hin] at hoff ⊢
      exact hh.trans hoff
    · rw [ite_eq_right hin] at hoff ⊢
      exact hk.trans hoff

end TwoArrivals
