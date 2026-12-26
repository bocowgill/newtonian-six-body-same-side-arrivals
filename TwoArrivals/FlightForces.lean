module

public import TwoArrivals.Collapse
public import TwoArrivals.Exchange

/-! # Separated forces on a flight with one departing and one arriving center -/

@[expose] public noncomputable section

namespace TwoArrivals

open Finset SixBody
open FiveBodyGlobalMotion (grav grav_norm)

variable {m : Label → ℝ}

def edgeAt (B : Finset Label) (d i j : Label) : Prop :=
  (i ∈ B ∧ j = d) ∨ (j ∈ B ∧ i = d)

instance (B : Finset Label) (d i j : Label) : Decidable (edgeAt B d i j) :=
  inferInstanceAs (Decidable ((i ∈ B ∧ j = d) ∨ (j ∈ B ∧ i = d)))

def onEdge (B : Finset Label) (dep arr : Label) (r h k : ℝ) (i j : Label) : ℝ :=
  if edgeAt B dep i j then r else if edgeAt B arr i j then h else k

def flightRate (r h k : ℝ) : ℝ := r ^ 2 + h ^ 2 + k ^ 2

def flightVariation (r h k E b y d : ℝ) : ℝ :=
  flightRate r h k * E + r ^ 3 * b + h ^ 3 * y + k ^ 3 * d

def FlightGap (B : Finset Label) (dep arr : Label) (σ r h k : ℝ) (q : Config) : Prop :=
  ∀ i j, i ≠ j → ¬ (i ∈ B ∧ j ∈ B) → σ / onEdge B dep arr r h k i j ≤ ‖q j - q i‖

private theorem force_bounds_at_edge {x p : Space} {σ l M E z : ℝ}
    (hσ : 0 < σ) (hl : 0 < l) (hl₁ : l ≤ 1) (hM : 0 ≤ M) (hE : 0 ≤ E) (hz : 0 ≤ z)
    (hx : σ / l ≤ ‖x‖) (hp : σ / l ≤ ‖p‖) (hd : ‖x - p‖ ≤ z + 2 * (M * E)) :
    ‖grav p‖ ≤ (1 / σ ^ 2) * l ^ 2 ∧
    ‖grav x - grav p‖ ≤ (22 / σ ^ 3 * (1 + 2 * M)) * (l ^ 2 * E + l ^ 3 * z) := by
  have hn : 0 < σ / l := div_pos hσ hl
  constructor
  · have h := FiveBodyGlobalMotion.grav_le hn hp
    exact h.trans_eq (by field_simp)
  · have h := grav_lipschitz_away hn hp hx
    have h1 := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 22 / (σ / l) ^ 3)
    have h3 : l ^ 3 ≤ l ^ 2 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (sq_nonneg _) hl₁
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 2 * (M * E))
    calc
      _ ≤ (22 / (σ / l) ^ 3) * (z + 2 * (M * E)) := h.trans h1
      _ = (22 / σ ^ 3) * (l ^ 3 * (z + 2 * (M * E))) := by field_simp
      _ ≤ (22 / σ ^ 3) * ((1 + 2 * M) * (l ^ 2 * E + l ^ 3 * z)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [h4, mul_nonneg (sq_nonneg l) hE,
          mul_nonneg (by positivity : 0 ≤ 2 * M) (mul_nonneg (pow_nonneg hl.le 3) hz)]
      _ = _ := by ring

/-- Uniform envelopes for the acceleration field without the internal binary
force, using the appropriate relative position error on each distinguished edge. -/
theorem field_flight_bounds (hm : ∀ i, 0 < m i)
    {B : Finset Label} {dep arr : Label} {q p : Config}
    {σ r h k M E b y d : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (hh : 0 < h) (hk : 0 < k)
    (hr₁ : r ≤ 1) (hh₁ : h ≤ 1) (hk₁ : k ≤ 1)
    (hM : 0 ≤ M) (hE : 0 ≤ E) (hb : 0 ≤ b) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (hQ : FlightGap B dep arr σ r h k q) (hP : FlightGap B dep arr σ r h k p)
    (hOffset : ‖binaryOffset m B q - binaryOffset m B p‖ ≤ M * E)
    (hCenter : ∀ i j,
      ‖(collapseBinary m B q - collapseBinary m B p) j -
        (collapseBinary m B q - collapseBinary m B p) i‖ ≤ onEdge B dep arr b y d i j) :
    ‖fieldOutsidePair m B p‖ ≤ ((∑ j, m j) / σ ^ 2) * flightRate r h k ∧
    ‖fieldOutsidePair m B q - fieldOutsidePair m B p‖ ≤
      ((∑ j, m j) * (22 / σ ^ 3 * (1 + 2 * M))) * flightVariation r h k E b y d := by
  let C := 1 / σ ^ 2
  let W := 22 / σ ^ 3 * (1 + 2 * M)
  have hC : 0 ≤ C := by unfold C; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  have hrate : 0 ≤ flightRate r h k := by unfold flightRate; positivity
  have hvar : 0 ≤ flightVariation r h k E b y d := by
    unfold flightVariation
    positivity
  have hEdge (i j : Label) :
      ‖crossForce B p i j‖ ≤ C * flightRate r h k ∧
      ‖crossForce B q i j - crossForce B p i j‖ ≤ W * flightVariation r h k E b y d := by
    by_cases he : i = j ∨ (i ∈ B ∧ j ∈ B)
    · simp only [crossForce, ite_eq_left he, sub_self, norm_zero]
      exact ⟨mul_nonneg hC hrate, mul_nonneg hW hvar⟩
    have hne := not_or.mp he
    have hp (l z : ℝ) (hl : 0 < l) (hl₁ : l ≤ 1) (hlr : l ^ 2 ≤ flightRate r h k)
        (hz : 0 ≤ z) (hf : l ^ 2 * E + l ^ 3 * z ≤ flightVariation r h k E b y d)
        (hs : onEdge B dep arr r h k i j = l) (heq : onEdge B dep arr b y d i j = z) :
        ‖grav (p j - p i)‖ ≤ C * flightRate r h k ∧
        ‖grav (q j - q i) - grav (p j - p i)‖ ≤ W * flightVariation r h k E b y d := by
      have hdiff : (q j - q i) - (p j - p i) =
        ((collapseBinary m B q - collapseBinary m B p) j - (collapseBinary m B q - collapseBinary m B p) i) +
        ((binaryOffset m B q - binaryOffset m B p) j - (binaryOffset m B q - binaryOffset m B p) i) := by
        simp only [binaryOffset, Pi.sub_apply]
        abel
      have hcd := hCenter i j
      rw [heq] at hcd
      have hqg := hQ i j hne.1 hne.2
      have hpg := hP i j hne.1 hne.2
      rw [hs] at hqg hpg
      have hdist : ‖(q j - q i) - (p j - p i)‖ ≤ z + 2 * (M * E) := by
        rw [hdiff]
        refine (norm_add_le _ _).trans (add_le_add hcd ?_)
        refine (norm_sub_le _ _).trans ((add_le_add ((norm_le_pi_norm _ _).trans hOffset)
          ((norm_le_pi_norm _ _).trans hOffset)).trans_eq (by ring))
      obtain ⟨hg, hg'⟩ := force_bounds_at_edge hσ hl hl₁ hM hE hz hqg hpg hdist
      exact ⟨hg.trans (mul_le_mul_of_nonneg_left hlr hC),
        hg'.trans (mul_le_mul_of_nonneg_left hf hW)⟩
    simp only [crossForce, ite_eq_right he]
    have hg (l z : ℝ) (h₁ : l ^ 2 ≤ flightRate r h k) (h₂ : l ^ 3 * z ≤ r ^ 3 * b + h ^ 3 * y + k ^ 3 * d) :
        l ^ 2 * E + l ^ 3 * z ≤ flightVariation r h k E b y d := by
      have hp := add_le_add (mul_le_mul_of_nonneg_right h₁ hE) h₂
      unfold flightVariation
      linarith only [hp]
    have h1 : r ^ 2 ≤ flightRate r h k := by unfold flightRate; nlinarith [sq_nonneg h, sq_nonneg k]
    have h2 : h ^ 2 ≤ flightRate r h k := by unfold flightRate; nlinarith [sq_nonneg r, sq_nonneg k]
    have h3 : k ^ 2 ≤ flightRate r h k := by unfold flightRate; nlinarith [sq_nonneg r, sq_nonneg h]
    by_cases ho : edgeAt B dep i j
    · exact hp r b hr hr₁ h1 hb
        (hg r b h1 (by nlinarith [mul_nonneg (pow_nonneg hh.le 3) hy, mul_nonneg (pow_nonneg hk.le 3) hd]))
        (by simp [onEdge, ho]) (by simp [onEdge, ho])
    by_cases hn : edgeAt B arr i j
    · exact hp h y hh hh₁ h2 hy
        (hg h y h2 (by nlinarith [mul_nonneg (pow_nonneg hr.le 3) hb, mul_nonneg (pow_nonneg hk.le 3) hd]))
        (by simp [onEdge, ho, hn]) (by simp [onEdge, ho, hn])
    exact hp k d hk hk₁ h3 hd
      (hg k d h3 (by nlinarith [mul_nonneg (pow_nonneg hr.le 3) hb, mul_nonneg (pow_nonneg hh.le 3) hy]))
      (by simp [onEdge, ho, hn]) (by simp [onEdge, ho, hn])
  have hmass : 0 ≤ ∑ j, m j := sum_nonneg fun j _ ↦ (hm j).le
  constructor
  · refine ((pi_norm_le_iff_of_nonneg (mul_nonneg hmass (mul_nonneg hC hrate))).mpr ?_).trans_eq ?_
    · intro i
      unfold fieldOutsidePair
      refine (norm_sum_le _ _).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun j _ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (hm j).le]
      exact mul_le_mul_of_nonneg_left (hEdge i j).1 (hm j).le
    · unfold C; ring
  · refine ((pi_norm_le_iff_of_nonneg (mul_nonneg hmass (mul_nonneg hW hvar))).mpr ?_).trans_eq ?_
    · intro i
      simp only [Pi.sub_apply, fieldOutsidePair, ← sum_sub_distrib, ← smul_sub]
      refine (norm_sum_le _ _).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun j _ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (hm j).le]
      exact mul_le_mul_of_nonneg_left (hEdge i j).2 (hm j).le
    · unfold W; ring

end TwoArrivals

