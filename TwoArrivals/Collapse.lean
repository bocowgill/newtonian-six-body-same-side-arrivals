module

public import SixBody.ContactCenters
public import TwoArrivals.Model

/-! # Newtonian equations in binary-center and relative variables -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set Finset SixBody
open FiveBodyGlobalMotion (grav grav_neg grav_zero)

variable {m : Label → ℝ}

def collapseBinary (m : Label → ℝ) (B : Finset Label) (q : Config) : Config :=
  fun i ↦ if i ∈ B then center m B q else q i

def binaryOffset (m : Label → ℝ) (B : Finset Label) (q : Config) : Config :=
  q - collapseBinary m B q

theorem collapse_sub (m : Label → ℝ) (B : Finset Label) (q p : Config) :
    collapseBinary m B (q - p) = collapseBinary m B q - collapseBinary m B p := by
  funext i
  by_cases hi : i ∈ B <;> simp [collapseBinary, Pi.sub_apply, hi, center_sub]

theorem offset_sub (m : Label → ℝ) (B : Finset Label) (q p : Config) :
    binaryOffset m B (q - p) = binaryOffset m B q - binaryOffset m B p := by
  rw [binaryOffset, collapse_sub, binaryOffset, binaryOffset]
  abel

theorem collapse_norm (hm : ∀ i, 0 < m i) {B : Finset Label} (hB : B.Nonempty)
    (q : Config) : ‖collapseBinary m B q‖ ≤ ‖q‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  by_cases hi : i ∈ B
  · simpa only [collapseBinary, ite_eq_left hi] using
      center_norm_le m hm q hB (fun j _ ↦ norm_le_pi_norm q j)
  · simpa only [collapseBinary, ite_eq_right hi] using norm_le_pi_norm q i

theorem offset_norm {m : Label → ℝ} (hm : ∀ i, 0 < m i) (I : TripleLabels) (q : Config) :
    ‖binaryOffset m I.binary q‖ ≤ ‖q I.second - q I.first‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  by_cases hi : i ∈ I.binary
  · have hi' := hi
    simp only [TripleLabels.binary, Finset.mem_insert, Finset.mem_singleton] at hi'
    let p := I.pair m hm
    let x := q I.second - q I.first
    have hcen := I.center_binary m hm q
    rcases hi' with rfl | rfl
    · have hx := p.particle_one (q I.first) (q I.second) (p.center (q I.first) (q I.second))
      rw [sub_self, zero_add] at hx
      have he : q I.first - p.center (q I.first) (q I.second) = -(p.l • x) := by
        unfold x
        rw [hx]
        abel
      simp only [binaryOffset, collapseBinary, Pi.sub_apply, ite_eq_left hi, hcen]
      change ‖q I.first - p.center (q I.first) (q I.second)‖ ≤ ‖x‖
      rw [he, norm_neg]
      exact p.left_norm x
    · have hx := p.particle_two (q I.first) (q I.second) (p.center (q I.first) (q I.second))
      rw [sub_self, zero_add] at hx
      have he : q I.second - p.center (q I.first) (q I.second) = -(p.r • x) := by
        unfold x
        rw [hx]
        abel
      simp only [binaryOffset, collapseBinary, Pi.sub_apply, ite_eq_left hi, hcen]
      change ‖q I.second - p.center (q I.first) (q I.second)‖ ≤ ‖x‖
      rw [he, norm_neg]
      exact p.right_norm x
  · simpa only [binaryOffset, collapseBinary, Pi.sub_apply, ite_eq_right hi, sub_self, norm_zero]
      using norm_nonneg (q I.second - q I.first)

theorem collapse_hasDerivAt (m : Label → ℝ) (B : Finset Label) {q : ℝ → Config} {t : ℝ}
    {v : Config} (h : HasDerivAt q v t) :
    HasDerivAt (fun s ↦ collapseBinary m B (q s)) (collapseBinary m B v) t := by
  apply hasDerivAt_pi.mpr
  intro i
  by_cases hi : i ∈ B
  · simpa only [collapseBinary, ite_eq_left hi] using center_hasDerivAt m B h
  · simpa only [collapseBinary, ite_eq_right hi] using (hasDerivAt_pi.mp h) i

/-- The force kernel from a different center, with the binary's self-interaction removed. -/
def crossForce (B : Finset Label) (q : Config) (i j : Label) : Space :=
  if i = j ∨ (i ∈ B ∧ j ∈ B) then 0 else grav (q j - q i)

def fieldOutsidePair (m : Label → ℝ) (B : Finset Label) (q : Config) : Config :=
  fun i ↦ ∑ j, m j • crossForce B q i j

theorem fieldOutsidePair_of_mem (m : Label → ℝ) {B : Finset Label} (q : Config)
    {i : Label} (hi : i ∈ B) :
    fieldOutsidePair m B q i = externalField Bᶜ m q (q i) := by
  classical
  unfold fieldOutsidePair externalField
  trans ∑ j ∈ (univ : Finset Label).filter (fun j ↦ j ∉ B), m j • grav (q j - q i)
  · rw [sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ B
    · simp [crossForce, hi, hj]
    · have hij : i ≠ j := fun he ↦ hj (he ▸ hi)
      simp [crossForce, hi, hj, hij]
  · congr 1
    ext j
    simp

theorem fieldOutsidePair_of_notMem (m : Label → ℝ) {B : Finset Label} (q : Config)
    {i : Label} (hi : i ∉ B) :
    fieldOutsidePair m B q i = acceleration m q i := by
  rw [acceleration_eq_force]
  unfold fieldOutsidePair FiveBodyGlobalMotion.force FiveBodyGlobalMotion.field
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases h : i = j
  · subst j
    simp [crossForce, grav_zero]
  · simp [crossForce, hi, h]

theorem collapse_acceleration (m : Label → ℝ) (B : Finset Label) (q : Config) :
    collapseBinary m B (acceleration m q) = collapseBinary m B (fieldOutsidePair m B q) := by
  funext i
  by_cases hi : i ∈ B
  · simp only [collapseBinary, ite_eq_left hi]
    rw [center_acceleration, SixBody.center]
    congr 1
    exact sum_congr rfl fun j hj ↦ by rw [fieldOutsidePair_of_mem m q hj]
  · simp only [collapseBinary, ite_eq_right hi, fieldOutsidePair_of_notMem m q hi]

/-- The restored relative binary acceleration uses only the field from other centers. -/
theorem binary_relative_acceleration (m : Label → ℝ) (I : TripleLabels) (q : Config) :
    acceleration m q I.second - acceleration m q I.first =
      (-(m I.first + m I.second)) • grav (q I.second - q I.first) +
        (fieldOutsidePair m I.binary q I.second - fieldOutsidePair m I.binary q I.first) := by
  rw [acceleration_partition m q I.binary I.second, acceleration_partition m q I.binary I.first,
    fieldOutsidePair_of_mem m q (i := I.second) (by simp [TripleLabels.binary]),
    fieldOutsidePair_of_mem m q (i := I.first) (by simp [TripleLabels.binary])]
  unfold externalField
  simp only [TripleLabels.binary, sum_pair I.first_ne_second, sub_self, grav_zero, smul_zero,
    zero_add, add_zero]
  rw [show q I.first - q I.second = -(q I.second - q I.first) by abel, grav_neg]
  module

end TwoArrivals

