module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

/-!
# Ordering four vertices for two tested edges
-/

@[expose] public noncomputable section

namespace SixBody

open Finset

/-- Equality of unordered endpoints while retaining the possible orientation. -/
def SameEdge {ι : Type*} (a b x y : ι) : Prop :=
  (a = x ∧ b = y) ∨ (a = y ∧ b = x)

private theorem orderFour {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = 4) (a b c d : ι)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ p : Fin 4 ≃ ι, p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d := by
  let f : Fin 4 → ι := ![a, b, c, d]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hf' : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by simpa using hcard.symm⟩
  exact ⟨Equiv.ofBijective f hf', rfl, rfl, rfl, rfl⟩

private theorem exists_fourth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = 4) (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d : ι, a ≠ d ∧ b ≠ d ∧ c ≠ d := by
  have hS : ({a, b, c} : Finset ι).card = 3 := by
    simp [Finset.card_insert_of_notMem, hab, hac, hbc]
  have h : ({a, b, c} : Finset ι) ≠ univ := by
    intro he
    rw [he, card_univ, hcard] at hS
    omega
  obtain ⟨d, hd⟩ := not_forall.mp (mt eq_univ_of_forall h)
  have hd' : d ≠ a ∧ d ≠ b ∧ d ≠ c := by simpa using hd
  exact ⟨d, hd'.1.symm, hd'.2.1.symm, hd'.2.2.symm⟩

private theorem exists_third_fourth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = 4) (a b : ι) (hab : a ≠ b) :
    ∃ p : Fin 4 ≃ ι, p 0 = a ∧ p 1 = b := by
  have hS : ({a, b} : Finset ι).card = 2 := by simp [card_insert_of_notMem, hab]
  have h : ({a, b} : Finset ι) ≠ univ := by
    intro he
    rw [he, card_univ, hcard] at hS
    omega
  obtain ⟨c, hc⟩ := not_forall.mp (mt eq_univ_of_forall h)
  have hc' : c ≠ a ∧ c ≠ b := by simpa using hc
  obtain ⟨d, hda, hdb, hdc⟩ := exists_fourth hcard a b c hab hc'.1.symm hc'.2.symm
  obtain ⟨p, ha, hb, _, _⟩ := orderFour hcard a b c d hab hc'.1.symm hda hc'.2.symm hdb hdc
  exact ⟨p, ha, hb⟩

theorem order_two_edges {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = 4) {a b x y : ι} (hab : a ≠ b) (hxy : x ≠ y) :
    ∃ p : Fin 4 ≃ ι, SameEdge a b (p 0) (p 1) ∧
      (SameEdge x y (p 0) (p 1) ∨ SameEdge x y (p 0) (p 2) ∨ SameEdge x y (p 2) (p 3)) := by
  by_cases hsame : SameEdge x y a b
  · obtain ⟨p, hp₀, hp₁⟩ := exists_third_fourth hcard a b hab
    exact ⟨p, Or.inl ⟨hp₀.symm, hp₁.symm⟩, Or.inl (by rwa [hp₀, hp₁])⟩
  have core {a b x : ι} (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) :
      ∃ p : Fin 4 ≃ ι, p 0 = a ∧ p 1 = b ∧ p 2 = x := by
    obtain ⟨d, ha, hb, hx⟩ := exists_fourth hcard a b x hab hax hbx
    obtain ⟨p, h₀, h₁, h₂, _⟩ := orderFour hcard a b x d hab hax ha hbx hb hx
    exact ⟨p, h₀, h₁, h₂⟩
  by_cases hxa : x = a
  · subst x
    have hyb : b ≠ y := fun h ↦ hsame (Or.inl ⟨rfl, h.symm⟩)
    obtain ⟨p, hp₀, hp₁, hp₂⟩ := core hab hxy hyb
    exact ⟨p, Or.inl ⟨hp₀.symm, hp₁.symm⟩, Or.inr (Or.inl (Or.inl ⟨hp₀.symm, hp₂.symm⟩))⟩
  by_cases hxb : x = b
  · subst x
    have hyb : a ≠ y := fun h ↦ hsame (Or.inr ⟨rfl, h.symm⟩)
    obtain ⟨p, hp₀, hp₁, hp₂⟩ := core hab.symm hxy hyb
    exact ⟨p, Or.inr ⟨hp₁.symm, hp₀.symm⟩, Or.inr (Or.inl (Or.inl ⟨hp₀.symm, hp₂.symm⟩))⟩
  by_cases hya : y = a
  · subst y
    obtain ⟨p, hp₀, hp₁, hp₂⟩ := core hab (Ne.symm hxa) (Ne.symm hxb)
    exact ⟨p, Or.inl ⟨hp₀.symm, hp₁.symm⟩, Or.inr (Or.inl (Or.inr ⟨hp₂.symm, hp₀.symm⟩))⟩
  by_cases hyb : y = b
  · subst y
    obtain ⟨p, hp₀, hp₁, hp₂⟩ := core hab.symm (Ne.symm hxb) (Ne.symm hxa)
    exact ⟨p, Or.inr ⟨hp₁.symm, hp₀.symm⟩, Or.inr (Or.inl (Or.inr ⟨hp₂.symm, hp₀.symm⟩))⟩
  obtain ⟨p, hp₀, hp₁, hp₂, hp₃⟩ :=
    orderFour hcard a b x y hab (Ne.symm hxa) (Ne.symm hya) (Ne.symm hxb) (Ne.symm hyb) hxy
  exact ⟨p, Or.inl ⟨hp₀.symm, hp₁.symm⟩, Or.inr (Or.inr (Or.inl ⟨hp₂.symm, hp₃.symm⟩))⟩

end SixBody

