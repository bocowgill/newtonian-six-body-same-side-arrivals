module

public import TwoArrivals.Model
public import SixBody.ContactCenters

/-! # The finite collection of possible binary exchanges -/

@[expose] public noncomputable section

namespace TwoArrivals

open SixBody

instance : Finite Itinerary := Finite.of_injective (fun I : Itinerary ↦ (I.order, I.exchange))
  (by intro I J h; cases I; cases J; simp_all)

instance : Fintype Itinerary := Fintype.ofFinite Itinerary

namespace Itinerary

private def middleIndex (i : Fin 3) : Fin 6 :=
  if i = 2 then 3 else ⟨i.val, by omega⟩

private theorem middleIndex_injective : Function.Injective middleIndex := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [middleIndex]

theorem atFirst_injective (I : Itinerary) : Function.Injective I.atFirst :=
  I.order.injective.comp middleIndex_injective

def firstLeg (I : Itinerary) : TripleLabels where
  first := I.first
  second := I.second
  third := I.departure
  first_ne_second := fun h ↦ (by decide : (0 : Fin 6) ≠ 1) (I.order.injective h)
  first_ne_third := fun h ↦ (by decide : (0 : Fin 6) ≠ 2) (I.order.injective h)
  second_ne_third := fun h ↦ (by decide : (1 : Fin 6) ≠ 2) (I.order.injective h)

def secondLeg (I : Itinerary) : TripleLabels where
  first := I.nextFirst
  second := I.nextSecond
  third := I.nextDeparture
  first_ne_second := fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (I.exchange.injective (I.atFirst_injective h))
  first_ne_third := fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (I.exchange.injective (I.atFirst_injective h))
  second_ne_third := fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (I.exchange.injective (I.atFirst_injective h))

theorem firstLeg_labels (I : Itinerary) : I.firstLeg.labels = I.firstTriple := rfl

theorem firstLeg_arrival (I : Itinerary) :
    insert I.target₁ I.firstLeg.binary = I.middleTriple := by
  change insert I.target₁ {I.first, I.second} = {I.first, I.second, I.target₁}
  ext i
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem atFirst_mem (I : Itinerary) (i : Fin 3) : I.atFirst i ∈ I.middleTriple := by
  fin_cases i <;> simp [Itinerary.atFirst, middleTriple, first, second, target₁]

theorem secondLeg_labels (I : Itinerary) : I.secondLeg.labels = I.middleTriple := by
  ext i
  constructor
  · simp only [TripleLabels.labels, secondLeg, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact I.atFirst_mem _
    · exact I.atFirst_mem _
    · exact I.atFirst_mem _
  · simp only [middleTriple, Finset.mem_insert, Finset.mem_singleton]
    intro hi
    obtain ⟨j, rfl⟩ : ∃ j, I.atFirst j = i := by
      rcases hi with rfl | rfl | rfl
      · exact ⟨0, by simp [atFirst, first]⟩
      · exact ⟨1, by simp [atFirst, second]⟩
      · exact ⟨2, by simp [atFirst, target₁]⟩
    obtain ⟨k, rfl⟩ := I.exchange.surjective j
    fin_cases k <;> simp [secondLeg, TripleLabels.labels, nextFirst, nextSecond, nextDeparture]

theorem target₁_notMem_firstBinary (I : Itinerary) : I.target₁ ∉ I.firstLeg.binary := by
  change I.order 3 ∉ ({I.order 0, I.order 1} : Finset Label)
  simp only [Finset.mem_insert, Finset.mem_singleton, I.order.apply_eq_iff_eq]
  decide

theorem target₂_notMem_middle (I : Itinerary) : I.target₂ ∉ I.middleTriple := by
  change I.order 4 ∉ ({I.order 0, I.order 1, I.order 3} : Finset Label)
  simp only [Finset.mem_insert, Finset.mem_singleton, I.order.apply_eq_iff_eq]
  decide

theorem target₂_notMem_secondBinary (I : Itinerary) : I.target₂ ∉ I.secondLeg.binary := by
  intro h
  apply I.target₂_notMem_middle
  rw [← I.secondLeg_labels]
  simp only [TripleLabels.binary, TripleLabels.labels, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  tauto

end Itinerary

end TwoArrivals
