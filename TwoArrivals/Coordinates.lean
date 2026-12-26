module

public import TwoArrivals.Translation
public import TwoArrivals.Itinerary
public import SixBody.VolumeCoordinates

/-! # Barycentric coordinates for the two arrival replacements -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set Finset SixBody

abbrev FiveVectors := Fin 5 → Space

def fill (o : Fin 6 ≃ Label) (a : Space) (x : FiveVectors) : Config :=
  fun i ↦ Fin.cases a x (o.symm i)

@[simp] theorem fill_zero_index (o : Fin 6 ≃ Label) (a : Space) (x : FiveVectors) :
    fill o a x (o 0) = a := by simp [fill]

@[simp] theorem fill_succ (o : Fin 6 ≃ Label) (a : Space) (x : FiveVectors) (i : Fin 5) :
    fill o a x (o i.succ) = x i := by simp [fill]

def massMoment (m : Label → ℝ) (q : Config) : Space := ∑ i, m i • q i

theorem massMoment_fill (m : Label → ℝ) (o : Fin 6 ≃ Label) (a : Space) (x : FiveVectors) :
    massMoment m (fill o a x) = m (o 0) • a + ∑ i : Fin 5, m (o i.succ) • x i := by
  unfold massMoment
  rw [← Equiv.sum_comp o, Fin.sum_univ_succ]
  simp

theorem smul_center_univ {m : Label → ℝ} (hm : ∀ i, 0 < m i) (q : Config) :
    (∑ i, m i) • center m univ q = massMoment m q := by
  have hM := sum_pos (fun i _ ↦ hm i) univ_nonempty
  simp only [SixBody.center, massMoment, smul_smul, mul_inv_cancel₀ hM.ne', one_smul]

theorem center_eq_zero_iff_massMoment_eq_zero {m : Label → ℝ} (hm : ∀ i, 0 < m i) (q : Config) :
    center m univ q = 0 ↔ massMoment m q = 0 := by
  rw [← smul_center_univ hm, smul_eq_zero]
  have hM := sum_pos (fun i _ ↦ hm i) univ_nonempty
  simp [hM.ne']

def positionCoordinates (m : Label → ℝ) (hm : ∀ i, 0 < m i) (o : Fin 6 ≃ Label) :
    Config ≃ₗ[ℝ] (Space × FiveVectors) where
  toFun q := (center m univ q, fun i ↦ q (o i.succ) - q (o 0))
  invFun x := translate (x.1 - center m univ (fill o 0 x.2)) (fill o 0 x.2)
  left_inv q := by
    let x : FiveVectors := fun i ↦ q (o i.succ) - q (o 0)
    have hq : translate (q (o 0)) (fill o 0 x) = q := by
      ext i
      obtain ⟨j, rfl⟩ := o.surjective i
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp [translate]
      · simp [translate, x]
    change translate (center m univ q - center m univ (fill o 0 x)) (fill o 0 x) = q
    conv in center m univ q => rw [← hq]
    rw [center_translate hm univ_nonempty, add_sub_cancel_left, hq]
  right_inv x := by
    rcases x with ⟨a, x⟩
    change (center m univ (translate (a - center m univ (fill o 0 x)) (fill o 0 x)),
      fun i ↦ _ - _) = (a, x)
    refine Prod.ext ?_ (funext fun i ↦ ?_)
    · rw [center_translate hm univ_nonempty]
      abel
    · change translate (a - center m univ (fill o 0 x)) (fill o 0 x) (o i.succ) -
        translate (a - center m univ (fill o 0 x)) (fill o 0 x) (o 0) = x i
      rw [relative_translate, fill_succ, fill_zero_index, sub_zero]
  map_add' q p := by
    refine Prod.ext (center_add _ _ _ _) (funext fun i ↦ ?_)
    simp only [Pi.add_apply, Prod.snd_add]
    abel
  map_smul' a q := by
    refine Prod.ext (center_smul _ _ _ _) (funext fun i ↦ ?_)
    change a • q (o i.succ) - a • q (o 0) = a • (q (o i.succ) - q (o 0))
    exact (smul_sub _ _ _).symm

def velocityResidual (m : Label → ℝ) (o : Fin 6 ≃ Label) (v : FiveVectors) : Config :=
  fill o (-(m (o 0))⁻¹ • (∑ i : Fin 5, m (o i.succ) • v i)) v

theorem center_velocityResidual (m : Label → ℝ) (hm : ∀ i, 0 < m i) (o : Fin 6 ≃ Label)
    (v : FiveVectors) : center m univ (velocityResidual m o v) = 0 := by
  rw [center_eq_zero_iff_massMoment_eq_zero hm, velocityResidual, massMoment_fill, smul_smul,
    mul_neg, mul_inv_cancel₀ (hm (o 0)).ne', neg_one_smul, neg_add_cancel]

def velocityCoordinates (m : Label → ℝ) (hm : ∀ i, 0 < m i) (o : Fin 6 ≃ Label) :
    Config ≃ₗ[ℝ] (Space × FiveVectors) where
  toFun v := (center m univ v, fun i ↦ v (o i.succ) - center m univ v)
  invFun x := translate x.1 (velocityResidual m o x.2)
  left_inv v := by
    let c := center m univ v
    let w : FiveVectors := fun i ↦ v (o i.succ) - c
    have hmom : massMoment m (translate (-c) v) = 0 := by
      rw [← center_eq_zero_iff_massMoment_eq_zero hm, center_translate hm univ_nonempty]
      exact add_neg_cancel _
    have hfill : translate (-c) v = fill o (v (o 0) - c) w := by
      ext i
      obtain ⟨j, rfl⟩ := o.surjective i
      refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp [translate, w, sub_eq_add_neg]
    rw [hfill, massMoment_fill, add_eq_zero_iff_eq_neg] at hmom
    have hhead : -(m (o 0))⁻¹ • (∑ i : Fin 5, m (o i.succ) • w i) = v (o 0) - c := by
      rw [neg_smul, ← smul_neg, ← hmom, inv_smul_smul₀ (hm (o 0)).ne']
    change translate c (velocityResidual m o w) = v
    rw [velocityResidual, hhead, ← hfill]
    ext i
    simp [translate]
  right_inv x := by
    rcases x with ⟨a, x⟩
    have hc : center m univ (translate a (velocityResidual m o x)) = a := by
      rw [center_translate hm univ_nonempty, center_velocityResidual m hm, zero_add]
    refine Prod.ext hc (funext fun i ↦ ?_)
    change translate a (velocityResidual m o x) (o i.succ) -
      center m univ (translate a (velocityResidual m o x)) = x i
    rw [hc]
    simp [translate, velocityResidual]
  map_add' q p := by
    refine Prod.ext (center_add _ _ _ _) (funext fun i ↦ ?_)
    simp only [Pi.add_apply, Prod.snd_add, center_add]
    abel
  map_smul' a q := by
    refine Prod.ext (center_smul _ _ _ _) (funext fun i ↦ ?_)
    change a • q (o i.succ) - center m univ (a • q) =
      a • (q (o i.succ) - center m univ q)
    rw [center_smul, smul_sub]

end TwoArrivals
