module

public import SixBody.Model

/-!
# Two successive Newtonian encounters on one side of an observation

The first arriving body may become a member of the second binary. The second
arriving body is distinct from the initial triple and the first arriving body.
-/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody

/-- Ordering of the initial triple, the first and second targets and the last
exterior body. The permutation gives the next binary and departing single in
the triple formed by the first encounter. -/
structure Itinerary where
  order : Fin 6 ≃ Label
  exchange : Equiv.Perm (Fin 3)
  deriving DecidableEq

def Itinerary.atFirst (I : Itinerary) (i : Fin 3) : Label :=
  I.order (if i = 2 then 3 else i.castSucc.castSucc.castSucc)

def Itinerary.first (I : Itinerary) : Label := I.order 0

def Itinerary.second (I : Itinerary) : Label := I.order 1

def Itinerary.departure (I : Itinerary) : Label := I.order 2

def Itinerary.target₁ (I : Itinerary) : Label := I.order 3

def Itinerary.target₂ (I : Itinerary) : Label := I.order 4

def Itinerary.last (I : Itinerary) : Label := I.order 5

def Itinerary.nextFirst (I : Itinerary) : Label := I.atFirst (I.exchange 0)

def Itinerary.nextSecond (I : Itinerary) : Label := I.atFirst (I.exchange 1)

def Itinerary.nextDeparture (I : Itinerary) : Label := I.atFirst (I.exchange 2)

def Itinerary.firstTriple (I : Itinerary) : Finset Label :=
  {I.first, I.second, I.departure}

def Itinerary.middleTriple (I : Itinerary) : Finset Label :=
  {I.first, I.second, I.target₁}

def Itinerary.lastTriple (I : Itinerary) : Finset Label :=
  {I.nextFirst, I.nextSecond, I.target₂}

def smallTriple (D : Finset Label) (q : Config) (C : ℝ) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, ‖q i - q j‖ ≤ C

/-- Distance between two specified centers during a flight. The only potentially
short center distances are the binary to the departing and arriving singles. -/
def flightSeparation (B : Finset Label) (dep arr : Label)
    (E G : Finset Label) (a b L s : ℝ) : ℝ :=
  if (E = B ∧ G = {dep}) ∨ (G = B ∧ E = {dep}) then s - a
  else if (E = B ∧ G = {arr}) ∨ (G = B ∧ E = {arr}) then b - s
  else L

def regularFlight (m : Label → ℝ) (Q U : ℝ → Config) (i j dep arr : Label)
    (c C H L a b : ℝ) : Prop :=
  ∀ s ∈ Icc (a + H) (b - H),
    ‖Q s i - Q s j‖ ∈ Icc c C ∧
    pairEnergy m i j (Q s) (U s) ≤ -c ∧
    c ≤ ‖cross (Q s i - Q s j) (U s i - U s j)‖ ∧
    let B : Finset Label := {i, j}
    ∀ E G, IsCenter B E → IsCenter B G → E ≠ G →
      c * flightSeparation B dep arr E G a b L s ≤
        ‖center m E (Q s) - center m G (Q s)‖

/-- The same regular trajectory realizes both contacts in forward time. -/
def HasTwoArrivals (m : Label → ℝ) (T c C H V L : ℝ) (z : Phase) : Prop :=
  (Nat.cast (R := ℝ) 2) ≤ V ∧ 1 ≤ L ∧
  ∃ (q v : ℝ → Config) (t₀ s₁ s₂ : ℝ) (I : Itinerary),
    0 ≤ t₀ ∧ t₀ + s₂ / V ^ 3 ≤ T ∧
    s₁ ∈ Icc (c * L) (C * L) ∧ s₂ - s₁ ∈ Icc (c * L) (C * L) ∧
    (q 0, v 0) = z ∧ IsRegularOn m q v (Icc 0 (t₀ + s₂ / V ^ 3)) ∧
    let Q := fun s ↦ V ^ 2 • q (t₀ + s / V ^ 3)
    let U := fun s ↦ V⁻¹ • v (t₀ + s / V ^ 3)
    (∀ i j, ‖Q 0 i - Q 0 j‖ ≤ C * L) ∧
    (∀ s ∈ Icc 0 s₂, ∀ i, ‖U s i‖ ≤ C) ∧
    (∀ s ∈ Icc 0 s₂, ∀ i j, i ≠ j → c ≤ ‖Q s i - Q s j‖) ∧
    smallTriple I.firstTriple (Q 0) C ∧ smallTriple I.middleTriple (Q s₁) C ∧
    smallTriple I.lastTriple (Q s₂) C ∧
    regularFlight m Q U I.first I.second I.departure I.target₁ c C H L 0 s₁ ∧
    regularFlight m Q U I.nextFirst I.nextSecond I.nextDeparture I.target₂ c C H L s₁ s₂

def Exceptional (m : Label → ℝ) (K : Set Phase) (T c C H : ℝ) : Set Phase :=
  {z | z ∈ K ∧ ∀ M : ℝ, ∃ V ≥ M, ∃ L ≥ M, HasTwoArrivals m T c C H V L z}

def NullTheorem : Prop :=
  ∀ (m : Label → ℝ), (∀ i, 0 < m i) →
  ∀ (K : Set Phase), IsCompact K → (∀ z ∈ K, Function.Injective z.1) →
  ∀ (T c C H : ℝ), 0 < T → 0 < c → c < 1 → 1 < C → 1 ≤ H →
    MeasureTheory.volume (Exceptional m K T c C H) = 0

end TwoArrivals

