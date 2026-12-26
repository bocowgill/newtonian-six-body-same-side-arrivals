module

public import TwoArrivals.Kernels

/-! # A comparison with initial and terminal position data -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set MeasureTheory intervalIntegral

def envelope (a k s z t : ℝ) : ℝ := s + z * inKernel a k t ^ 2

def flightMemory (a k b y d : ℝ) (E : ℝ → ℝ) (u : ℝ) : ℝ :=
  (outKernel a u ^ 2 + inKernel a k u ^ 2 + k⁻¹ ^ 2) * E u +
    outKernel a u ^ 3 * (b + ∫ v in 0..u, E v) +
    inKernel a k u ^ 3 * (y + ∫ v in u..k, E v) +
    k⁻¹ ^ 3 * (d + ∫ v in 0..u, E v)

theorem envelope_continuousOn {a k s z : ℝ} (ha : 0 < a) :
    ContinuousOn (envelope a k s z) (Icc 0 k) :=
  continuousOn_const.add (continuousOn_const.mul ((inKernel_continuousOn ha).pow 2))

theorem envelope_monoOn {a k s z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) :
    MonotoneOn (envelope a k s z) (Icc 0 k) := by
  intro u hu v hv huv
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inKernel_nonneg ha hu.2) (inKernel_mono ha huv hv.2) 2) hz

theorem memory_continuousOn {a k b y d : ℝ} {E : ℝ → ℝ} (ha : 0 < a) (hk : 0 ≤ k)
    (hE : ContinuousOn E (Icc 0 k)) :
    ContinuousOn (flightMemory a k b y d E) (Icc 0 k) := by
  have hi : IntervalIntegrable E volume 0 k := hE.intervalIntegrable_of_Icc hk
  have hlo := continuousOn_primitive_interval' hi left_mem_uIcc
  have hhi := continuousOn_primitive_interval' hi right_mem_uIcc
  rw [uIcc_of_le hk] at hlo hhi
  have hhi' : ContinuousOn (fun u ↦ ∫ v in u..k, E v) (Icc 0 k) := by
    have hg := (continuous_neg : Continuous (fun x : ℝ ↦ -x)).comp_continuousOn hhi
    apply hg.congr
    intro u _
    exact integral_symm (f := E) (μ := volume) k u
  have hr := outKernel_continuousOn (k := k) ha
  have hh := inKernel_continuousOn (k := k) ha
  unfold flightMemory
  fun_prop

private theorem prefix_envelope {a k s z t u : ℝ} {E : ℝ → ℝ}
    (ha : 0 < a) (hz : 0 ≤ z) (hu : u ∈ Icc 0 t) (ht : t ≤ k)
    (hE : ContinuousOn E (Icc 0 k)) (hcap : ∀ v ∈ Icc 0 k, E v ≤ envelope a k s z v) :
    (∫ v in 0..u, E v) ≤ u * envelope a k s z t := by
  have hsub : Icc 0 u ⊆ Icc 0 k := Icc_subset_Icc_right (hu.2.trans ht)
  have hI : IntervalIntegrable E volume 0 u := (hE.mono hsub).intervalIntegrable_of_Icc hu.1
  have hmono := envelope_monoOn (s := s) (k := k) ha hz
  have h := integral_mono_on hu.1 hI intervalIntegrable_const fun v hv ↦
    (hcap v (hsub hv)).trans (hmono (hsub hv) ⟨hu.1.trans hu.2, ht⟩ (hv.2.trans hu.2))
  simpa [intervalIntegral.integral_const, smul_eq_mul] using h

theorem tail_envelope {a k s z u : ℝ} {E : ℝ → ℝ}
    (ha : 0 < a) (hz : 0 ≤ z) (hu : u ∈ Icc 0 k)
    (hE : ContinuousOn E (Icc 0 k)) (hcap : ∀ v ∈ Icc 0 k, E v ≤ envelope a k s z v) :
    (∫ v in u..k, E v) ≤ (k - u) * s + z * a⁻¹ := by
  have hsub : Icc u k ⊆ Icc 0 k := Icc_subset_Icc_left hu.1
  have hh := (inKernel_continuousOn (k := k) ha).mono hsub
  have hi : IntervalIntegrable (fun v ↦ z * inKernel a k v ^ 2) volume u k :=
    ((hh.pow 2).const_mul z).intervalIntegrable_of_Icc hu.2
  have h := integral_mono_on hu.2 ((hE.mono hsub).intervalIntegrable_of_Icc hu.2)
    (intervalIntegrable_const.add hi) (fun v hv ↦ hcap v (hsub hv))
  refine h.trans ?_
  rw [integral_add intervalIntegrable_const hi, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((integral_in_sq_le ha hu.1 hu.2 le_rfl).trans (inKernel_le ha le_rfl)) hz)

private theorem integral_sum_kernel_le {a k t : ℝ} (ha : 0 < a) (hak : a ≤ k)
    (ht : t ∈ Icc 0 k) :
    (∫ u in 0..t, 2 * (outKernel a u ^ 2 + inKernel a k u ^ 2 + k⁻¹ ^ 2)) ≤ 6 * a⁻¹ := by
  have hk := ha.trans_le hak
  have hsub : Icc 0 t ⊆ Icc 0 k := Icc_subset_Icc_right ht.2
  have hr : IntervalIntegrable (fun u ↦ outKernel a u ^ 2) volume 0 t :=
    ((outKernel_continuousOn ha).mono hsub).pow 2 |>.intervalIntegrable_of_Icc ht.1
  have hh : IntervalIntegrable (fun u ↦ inKernel a k u ^ 2) volume 0 t :=
    ((inKernel_continuousOn ha).mono hsub).pow 2 |>.intervalIntegrable_of_Icc ht.1
  rw [intervalIntegral.integral_const_mul, integral_add (hr.add hh) intervalIntegrable_const,
    integral_add hr hh, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have he : t * k⁻¹ ^ 2 ≤ a⁻¹ := by
    calc
      _ ≤ k * k⁻¹ ^ 2 := mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _)
      _ = k⁻¹ := by field_simp
      _ ≤ a⁻¹ := (inv_le_inv₀ hk ha).mpr hak
  linarith only [he, integral_out_sq_le ha ht.1,
    (integral_in_sq_le ha le_rfl ht.1 ht.2).trans (inKernel_le ha ht.2)]

private theorem one_le_inv_sq_bound {a : ℝ} (ha : 1 ≤ a) : a⁻¹ ^ 2 ≤ 1 := by
  have hp : 0 < a := zero_lt_one.trans_le ha
  have h := (inv_le_inv₀ hp zero_lt_one).mpr ha
  simpa only [inv_one, one_pow] using pow_le_pow_left₀ (inv_nonneg.mpr hp.le) h 2

/-- The Volterra term includes a forward integral at departure and a backward integral
at arrival. An envelope with an inverse-square term absorbs both. -/
theorem integral_memory_le {a k b y d s z : ℝ} {E : ℝ → ℝ} (ha : 0 < a) (hak : a ≤ k)
    (hb : 0 ≤ b) (hy : 0 ≤ y) (hd : 0 ≤ d) (hs : 0 ≤ s) (hz : 0 ≤ z)
    (hE : ContinuousOn E (Icc 0 k)) (hcap : ∀ u ∈ Icc 0 k, E u ≤ envelope a k s z u)
    {t : ℝ} (ht : t ∈ Icc 0 k) :
    (∫ u in 0..t, flightMemory a k b y d E u) ≤
      7 * a⁻¹ * envelope a k s z t + b * a⁻¹ ^ 2 + y * inKernel a k t ^ 2 + d * k⁻¹ ^ 2 := by
  let W := envelope a k s z t
  have hW : 0 ≤ W := by unfold W envelope; positivity
  have hk := ha.trans_le hak
  have hsub : Icc 0 t ⊆ Icc 0 k := Icc_subset_Icc_right ht.2
  let F (u : ℝ) := W * (2 * (outKernel a u ^ 2 + inKernel a k u ^ 2 + k⁻¹ ^ 2)) +
      b * outKernel a u ^ 3 + (y + z * a⁻¹) * inKernel a k u ^ 3 + d * k⁻¹ ^ 3
  have hpoint (u : ℝ) (hu : u ∈ Icc 0 t) : flightMemory a k b y d E u ≤ F u := by
    let r := outKernel a u
    let h := inKernel a k u
    have hr : 0 ≤ r := outKernel_nonneg ha hu.1
    have hh : 0 ≤ h := inKernel_nonneg ha (hsub hu).2
    have hpre := prefix_envelope ha hz hu ht.2 hE hcap
    have htail := tail_envelope ha hz (hsub hu) hE hcap
    have he : E u ≤ W :=
      (hcap u (hsub hu)).trans (envelope_monoOn ha hz (hsub hu) ht hu.2)
    have hr' : r ^ 3 * (u * W) ≤ r ^ 2 * W := by
      have hm := mul_le_mul_of_nonneg_left (mul_outKernel_le_one ha hu.1)
        (mul_nonneg (sq_nonneg r) hW)
      change r ^ 2 * W * (u * r) ≤ r ^ 2 * W * 1 at hm
      linarith only [hm, show r ^ 3 * (u * W) = r ^ 2 * W * (u * r) by ring]
    have hh' : h ^ 3 * ((k - u) * s) ≤ h ^ 2 * W := by
      have hm := mul_le_mul_of_nonneg_left (sub_mul_inKernel_le_one ha (hsub hu).2)
        (mul_nonneg (sq_nonneg h) hs)
      have hWs : s ≤ W := le_add_of_nonneg_right (by positivity)
      calc
        _ = h ^ 2 * s * ((k - u) * h) := by ring
        _ ≤ h ^ 2 * s := by simpa only [mul_one] using hm
        _ ≤ _ := mul_le_mul_of_nonneg_left hWs (sq_nonneg h)
    have hk' : k⁻¹ ^ 3 * (u * W) ≤ k⁻¹ ^ 2 * W := by
      have hm := (div_le_one hk).mpr (hsub hu).2
      rw [div_eq_mul_inv] at hm
      calc
        _ = k⁻¹ ^ 2 * W * (u * k⁻¹) := by ring
        _ ≤ k⁻¹ ^ 2 * W * 1 := mul_le_mul_of_nonneg_left hm (mul_nonneg (sq_nonneg _) hW)
        _ = _ := mul_one _
    have h1 := mul_le_mul_of_nonneg_left he (show 0 ≤ r ^ 2 + h ^ 2 + k⁻¹ ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left (add_le_add_left hpre b) (pow_nonneg hr 3)
    have h3 := mul_le_mul_of_nonneg_left (add_le_add_left htail y) (pow_nonneg hh 3)
    have h4 := mul_le_mul_of_nonneg_left (add_le_add_left hpre d) (pow_nonneg (inv_nonneg.mpr hk.le) 3)
    change (r ^ 2 + h ^ 2 + k⁻¹ ^ 2) * E u + r ^ 3 * (b + _) +
      h ^ 3 * (y + _) + k⁻¹ ^ 3 * (d + _) ≤
      W * (2 * (r ^ 2 + h ^ 2 + k⁻¹ ^ 2)) + b * r ^ 3 + (y + z * a⁻¹) * h ^ 3 + d * k⁻¹ ^ 3
    linarith only [h1, h2, h3, h4, hr', hh', hk']
  have hr := (outKernel_continuousOn ha).mono hsub
  have hh := (inKernel_continuousOn ha).mono hsub
  have h₁ : IntervalIntegrable (fun u ↦ W * (2 * (outKernel a u ^ 2 + inKernel a k u ^ 2 + k⁻¹ ^ 2)))
      volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht.1
    fun_prop
  have h₂ : IntervalIntegrable (fun u ↦ b * outKernel a u ^ 3) volume 0 t :=
    ((hr.pow 3).const_mul b).intervalIntegrable_of_Icc ht.1
  have h₃ : IntervalIntegrable (fun u ↦ (y + z * a⁻¹) * inKernel a k u ^ 3) volume 0 t :=
    ((hh.pow 3).const_mul _).intervalIntegrable_of_Icc ht.1
  have h₄ : IntervalIntegrable (fun _ ↦ d * k⁻¹ ^ 3) volume 0 t := intervalIntegrable_const
  have hF : IntervalIntegrable F volume 0 t := ((h₁.add h₂).add h₃).add h₄
  refine (integral_mono_on ht.1 ((memory_continuousOn ha hk.le hE).mono hsub
    |>.intervalIntegrable_of_Icc ht.1) hF hpoint).trans ?_
  unfold F
  rw [integral_add ((h₁.add h₂).add h₃) h₄, integral_add (h₁.add h₂) h₃, integral_add h₁ h₂]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have h4 : t * k⁻¹ ^ 3 ≤ k⁻¹ ^ 2 := by
    calc
      _ ≤ k * k⁻¹ ^ 3 := mul_le_mul_of_nonneg_right ht.2 (pow_nonneg (inv_nonneg.mpr hk.le) 3)
      _ = _ := by field_simp
  have hZ : z * inKernel a k t ^ 2 ≤ W := le_add_of_nonneg_left hs
  have ha₀ := inv_nonneg.mpr ha.le
  have h1 := mul_le_mul_of_nonneg_left (integral_sum_kernel_le ha hak ht) hW
  have h2 := mul_le_mul_of_nonneg_left (integral_out_cube_le ha ht.1) hb
  have h3 := mul_le_mul_of_nonneg_left (integral_in_cube_le ha ht.1 ht.2)
    (add_nonneg hy (mul_nonneg hz ha₀))
  have h4' := mul_le_mul_of_nonneg_left h4 hd
  have h5 := mul_le_mul_of_nonneg_right hZ ha₀
  rw [intervalIntegral.integral_const_mul] at h1
  change _ ≤ 7 * a⁻¹ * W + b * a⁻¹ ^ 2 + y * inKernel a k t ^ 2 + d * k⁻¹ ^ 2
  nlinarith only [h1, h2, h3, h4', h5]

/-- The terminal discrepancy contributes an inverse-square peak. Its time integral costs
only the discrepancy itself, uniformly over the duration of the flight. -/
theorem flight_memory_bound {a k b y d κ : ℝ} {E : ℝ → ℝ}
    (ha : 1 ≤ a) (hak : a ≤ k) (hκ : 0 ≤ κ) (hsmall : 14 * κ ≤ a)
    (hb : 0 ≤ b) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (hE : ContinuousOn E (Icc 0 k)) (hE₀ : ∀ u ∈ Icc 0 k, 0 ≤ E u)
    (h : ∀ t ∈ Icc 0 k, E t ≤ E 0 + κ * ∫ u in 0..t, flightMemory a k b y d E u) :
    let S := E 0 + b + d * k⁻¹ ^ 2
    (∀ t ∈ Icc 0 k, E t ≤ (2 * (1 + κ)) * envelope a k S y t) ∧
    (∫ t in 0..k, E t) ≤ (2 * (1 + κ)) * (k * S + y * a⁻¹) := by
  dsimp only
  let S := E 0 + b + d * k⁻¹ ^ 2
  let C := 2 * (1 + κ)
  let W := envelope a k S y
  have hap := zero_lt_one.trans_le ha
  have hk := hap.trans_le hak
  have hs₀ : 0 ≤ E 0 := hE₀ 0 ⟨le_rfl, hk.le⟩
  have hS : 0 ≤ S := by unfold S; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hWC : ContinuousOn W (Icc 0 k) := envelope_continuousOn hap
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hk.le)
    (f := fun t ↦ E t - C * W t) (hE.sub (hWC.const_mul C))
  let M := max 0 (E s - C * W s)
  have hM : 0 ≤ M := le_max_left _ _
  have hcap (u : ℝ) (hu : u ∈ Icc 0 k) : E u ≤ envelope a k (C * S + M) (C * y) u := by
    have hh := (hmax hu).trans (le_max_right 0 _)
    change E u - C * W u ≤ M at hh
    dsimp only [W, envelope] at hh ⊢
    nlinarith only [hh]
  have habs : κ * (7 * a⁻¹) ≤ 1 / 2 := by
    rw [← mul_assoc, ← div_eq_mul_inv]
    exact (div_le_iff₀ hap).mpr (by linarith only [hsmall])
  have hin (t : ℝ) (ht : t ∈ Icc 0 k) : E t ≤ C * W t + M / 2 := by
    have hi := integral_memory_le hap hak hb hy hd (by positivity : 0 ≤ C * S + M)
      (mul_nonneg hC hy) hE hcap ht
    have hsB : b * a⁻¹ ^ 2 ≤ b := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_inv_sq_bound ha) hb
    have hsW : b * a⁻¹ ^ 2 + y * inKernel a k t ^ 2 + d * k⁻¹ ^ 2 ≤ W t := by
      unfold W envelope S
      linarith only [hsB, hs₀]
    have hh : envelope a k (C * S + M) (C * y) t = C * W t + M := by unfold W envelope; ring
    have hW : 0 ≤ W t := by unfold W envelope; positivity
    have h1 := (h t ht).trans (add_le_add_right (mul_le_mul_of_nonneg_left hi hκ) _)
    have h2 := mul_le_mul_of_nonneg_right habs (by positivity : 0 ≤ C * W t + M)
    have h3 := mul_le_mul_of_nonneg_left hsW hκ
    have h4 : E 0 ≤ W t := by
      unfold W envelope S
      linarith [mul_nonneg hd (sq_nonneg k⁻¹), mul_nonneg hy (sq_nonneg (inKernel a k t))]
    rw [hh] at h1
    unfold C at *
    nlinarith only [h1, h2, h3, h4]
  have hm : M = 0 := by
    by_contra hne
    have hmpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hne)
    have he : M = E s - C * W s := (max_eq_right (by
      by_contra! hneg
      exact hne (max_eq_left hneg.le)))
    have hh := hin s hs
    linarith only [he, hh, hmpos]
  have hpoint (t : ℝ) (ht : t ∈ Icc 0 k) : E t ≤ C * W t := by
    simpa only [hm, zero_div, add_zero] using hin t ht
  refine ⟨hpoint, ?_⟩
  have hcap' (u : ℝ) (hu : u ∈ Icc 0 k) : E u ≤ envelope a k (C * S) (C * y) u := by
    have hh := hcap u hu
    rwa [hm, add_zero] at hh
  refine (tail_envelope hap (mul_nonneg hC hy) ⟨le_rfl, hk.le⟩ hE hcap').trans_eq ?_
  ring

end TwoArrivals

