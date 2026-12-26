module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The six-body encounter event

The Newtonian equations are imposed along a regular trajectory from the stated initial
condition. Either long flight may use a different binary within the central triple.
-/

@[expose] public section

open Set
open scoped BigOperators

namespace SixBody

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Label := Fin 6
abbrev Config := Label → Space
abbrev Phase := Config × Config

/-- Cross product with the Euclidean norm on the output. -/
def cross (x y : Space) : Space := WithLp.toLp 2 (crossProduct (WithLp.ofLp x) (WithLp.ofLp y))

/-- Newtonian acceleration with gravitational constant one. -/
noncomputable def acceleration (m : Label → ℝ) (q : Config) : Config :=
  fun i ↦ ∑ j ∈ Finset.univ.erase i, (m j / ‖q j - q i‖ ^ 3) • (q j - q i)

/-- A solution regular on the indicated interval. The ambient curves provide derivatives at
both endpoints. -/
def IsRegularOn (m : Label → ℝ) (q v : ℝ → Config) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, Function.Injective (q t) ∧
    HasDerivAt q (v t) t ∧ HasDerivAt v (acceleration m (q t)) t

/-- Mass-weighted position of a group. All groups used for centers are nonempty. -/
noncomputable def center (m : Label → ℝ) (E : Finset Label) (q : Config) : Space :=
  (∑ i ∈ E, m i)⁻¹ • ∑ i ∈ E, m i • q i

/-- The binary and the single labels form the centers of one flight. -/
def IsCenter (B E : Finset Label) : Prop := E = B ∨ ∃ i ∉ B, E = {i}

/-- The two labels of the binary and the endpoint contact in one time direction. -/
structure Flight where
  first : Label
  second : Label
  endpoint : ℝ
  contact₁ : Finset Label
  contact₂ : Finset Label

/-- The two labels of the binary during a flight. -/
def Flight.binary (F : Flight) : Finset Label := {F.first, F.second}

/-- Kepler energy per unit of reduced mass. -/
noncomputable def pairEnergy (m : Label → ℝ) (i j : Label) (q v : Config) : ℝ :=
  ‖v i - v j‖ ^ 2 / 2 - (m i + m j) / ‖q i - q j‖

/-- One outgoing time direction, expressed using the outward time parameter. Changing the sign
of every velocity leaves the energy and angular momentum norm conditions unchanged. -/
def Flight.IsAdmissible (F : Flight) (m : Label → ℝ) (D : Finset Label)
    (c C s₀ L : ℝ) (Q U : ℝ → Config) : Prop :=
  F.first ≠ F.second ∧
    F.binary ⊆ D ∧
    s₀ ≤ F.endpoint ∧ F.endpoint ∈ Icc (c * L) (C * L) ∧
    IsCenter F.binary F.contact₁ ∧ IsCenter F.binary F.contact₂ ∧
    F.contact₁ ≠ F.contact₂ ∧
    (∃ i ∈ F.contact₁ ∪ F.contact₂, i ∉ D) ∧
    ‖center m F.contact₁ (Q F.endpoint) - center m F.contact₂ (Q F.endpoint)‖ ≤ C ∧
    ∀ s ∈ Icc s₀ F.endpoint,
      ‖Q s F.first - Q s F.second‖ ∈ Icc c C ∧
      pairEnergy m F.first F.second (Q s) (U s) ≤ -c ∧
      c ≤ ‖cross (Q s F.first - Q s F.second) (U s F.first - U s F.second)‖ ∧
      ∀ E G, IsCenter F.binary E → IsCenter F.binary G → E ≠ G →
        c * min s (1 + F.endpoint - s) ≤ ‖center m E (Q s) - center m G (Q s)‖ ∧
        ∀ i ∈ E, ∀ j ∈ G, c * min s (1 + F.endpoint - s) ≤ ‖Q s i - Q s j‖

/-- Existence of an isolated triple encounter at scales \(V,R\). All trajectory conditions use
the same solution from time zero to the far endpoint of the forward flight. -/
def HasEncounter (m : Label → ℝ) (T c C s₀ V R : ℝ) (z : Phase) : Prop :=
  let L := V ^ 2 * R
  2 ≤ V ∧ 0 < R ∧ 1 ≤ L ∧
  ∃ (q v : ℝ → Config) (t₀ : ℝ) (D : Finset Label) (forward backward : Flight),
    D.card = 3 ∧
    0 ≤ t₀ - backward.endpoint / V ^ 3 ∧ t₀ + forward.endpoint / V ^ 3 ≤ T ∧
    q 0 = z.1 ∧ v 0 = z.2 ∧
    IsRegularOn m q v (Icc 0 (t₀ + forward.endpoint / V ^ 3)) ∧
    let Q := fun s ↦ V ^ 2 • q (t₀ + s / V ^ 3)
    let U := fun s ↦ V⁻¹ • v (t₀ + s / V ^ 3)
    (∀ s ∈ Icc (-s₀) s₀, ∀ i ∈ D, ∀ j ∈ D, i ≠ j →
      ‖Q s i - Q s j‖ ∈ Icc c C) ∧
    (∀ i j : Label, i ≠ j → (i ∉ D ∨ j ∉ D) →
      ‖Q 0 i - Q 0 j‖ ∈ Icc (c * L) (C * L)) ∧
    (∀ s ∈ Icc (-backward.endpoint) forward.endpoint, ∀ i, ‖U s i‖ ≤ C) ∧
    forward.IsAdmissible m D c C s₀ L Q U ∧
    backward.IsAdmissible m D c C s₀ L (fun s ↦ Q (-s)) (fun s ↦ U (-s))

/-- There are encounters at unbounded speed scales with all geometric constants fixed. -/
def Exceptional (m : Label → ℝ) (K : Set Phase) (T c C s₀ : ℝ) : Set Phase :=
  {z | z ∈ K ∧ ∀ M : ℝ, ∃ V ≥ M, ∃ R, HasEncounter m T c C s₀ V R z}

/-- Exact target of the conditional null-set theorem. -/
def NullTheorem : Prop :=
  ∀ (m : Label → ℝ), (∀ i, 0 < m i) →
  ∀ (K : Set Phase), IsCompact K → (∀ z ∈ K, Function.Injective z.1) →
  ∀ (T c C s₀ : ℝ), 0 < T → 0 < c → c < 1 → 1 < C → 2 ≤ s₀ →
    MeasureTheory.volume (Exceptional m K T c C s₀) = 0

end SixBody
