module

public import TwoArrivals.RealizeTick

/-! # Reconstructing both legs of a compact replay witness -/

@[expose] public noncomputable section

namespace TwoArrivals

open Set SixBody

theorem launchArc_of_condition {m : Label → ℝ} (I : TripleLabels) {c C f L u : ℝ}
    {a b : ReplayWitness → ℝ} {p : ReplayWitness}
    (R : RealizedArc m c C p.1) (hT : 0 < p.duration)
    (ha : 0 ≤ a p) (hab : a p ≤ b p) (hb : b p ≤ 1)
    (hu : p.duration * (b p - a p) = u) (h : launchCondition I f L a b p) :
    ∃ A : LaunchArc m I c f L u,
      (A.q 0, A.v 0) = p.state (a p) ∧ (A.q u, A.v u) = p.state (b p) := by
  let α := p.duration * a p
  let β := p.duration * b p
  have hβ : α + u = β := by
    dsimp [α, β]
    rw [← hu]
    ring
  have hsub : Icc α β ⊆ Icc 0 p.1.1 := fun _ hs ↦ replayWitness_mem_duration p hT ha hb hs
  have hr : IsRegularOn m R.q R.v (Icc α (α + u)) := by
    rw [hβ]
    exact fun t ht ↦ R.regular t (hsub ht)
  have ht (s : ℝ) (hs : s ∈ Icc 0 u) : α + s ∈ Icc α β :=
    ⟨by linarith [hs.1], hβ ▸ add_le_add le_rfl hs.2⟩
  refine ⟨⟨fun s ↦ R.q (α + s), fun s ↦ R.v (α + s), time_translate_regular hr,
    fun s hs ↦ R.sep _ (hsub (ht s hs)), ?_⟩, ?_, ?_⟩
  · intro s hs i j hn hf
    have hts := ht s hs
    have hθ : (α + s) / p.duration ∈ Icc (a p) (b p) := by
      exact ⟨(le_div_iff₀ hT).mpr (by simpa only [α, mul_comm] using hts.1),
        (div_le_iff₀ hT).mpr (by simpa only [β, mul_comm] using hts.2)⟩
    obtain ⟨r, he⟩ := exists_intervalTime hθ
    have hh := h r i j hn hf
    have hv : (R.q (α + s), R.v (α + s)) = p.state ((α + s) / p.duration) :=
      R.eval_eq _ (hsub hts)
    rw [he, ← hv] at hh
    exact hh
  · dsimp only
    rw [add_zero]
    exact R.state_mul_duration hT ⟨ha, hab.trans hb⟩
  · dsimp only
    rw [hβ]
    exact R.state_mul_duration hT ⟨ha.trans hab, hb⟩

theorem EventSlice.realizes_witness (Q : EventSlice) {m : Label → ℝ} (hm : ∀ i, 0 < m i)
    (I : Itinerary) (hc : 0 < Q.c) (hC : 0 < Q.C) (hmin : 0 < Q.lowerDuration)
    {p : ReplayWitness} (hp : p ∈ Q.witnesses m I) :
    ∃ F : Arrivals m hm I Q.c Q.C Q.σ Q.f Q.L Q.A₁ Q.A₂ Q.K₁ Q.K₂ Q.u₁ Q.u₂,
      F.first.start = p.state 0 ∧
      F.first.arrival = record m I.firstLeg.binary I.target₁ (p.state p.end₁).1 ∧
      F.second.arrival = record m I.secondLeg.binary I.target₂ (p.state 1).1 := by
  have hBlock : p.1 ∈ Q.arcSet m := hp.1.1
  have hT : 0 < p.duration := hmin.trans_le hBlock.1.1.1.1
  obtain ⟨R⟩ := exists_realizedArc hc hT hBlock.1.2 hBlock.2
  obtain ⟨⟨ht₁, ht₂, hu₁, hu₂⟩, hl₁, hl₂, hk₁, hk₂⟩ := hp.2
  have hStart₁ : p.start₁ ∈ Icc (0 : ℝ) 1 := p.2.1.prop
  have hEnd₁ : p.end₁ ∈ Icc (0 : ℝ) 1 := p.2.2.1.prop
  have hStart₂ : p.start₂ ∈ Icc (0 : ℝ) 1 := p.2.2.2.prop
  obtain ⟨D₁, hd₁₀, hd₁₁⟩ := launchArc_of_condition I.firstLeg R hT le_rfl hStart₁.1 hStart₁.2
    (by simpa only [sub_zero] using hu₁) hl₁
  obtain ⟨D₂, hd₂₀, hd₂₁⟩ := launchArc_of_condition I.secondLeg R hT hEnd₁.1 ht₂ hStart₂.2 hu₂ hl₂
  obtain ⟨F₁, hf₁₀, hf₁₁, _, _⟩ := flight_of_closedTickCondition hm I.firstLeg R hc hC hT
    hStart₁.1 ht₁ hEnd₁.2 hk₁
  obtain ⟨F₂, hf₂₀, hf₂₁, _, _⟩ := flight_of_closedTickCondition hm I.secondLeg R hc hC hT
    hStart₂.1 hStart₂.2 le_rfl hk₂
  let L₁ : Leg m hm I.firstLeg I.target₁ Q.c Q.C Q.σ Q.f Q.L Q.A₁ Q.K₁ Q.u₁ :=
    ⟨D₁, F₁, congrArg Prod.fst (hf₁₀.trans hd₁₁.symm), congrArg Prod.snd (hf₁₀.trans hd₁₁.symm)⟩
  let L₂ : Leg m hm I.secondLeg I.target₂ Q.c Q.C Q.σ Q.f Q.L Q.A₂ Q.K₂ Q.u₂ :=
    ⟨D₂, F₂, congrArg Prod.fst (hf₂₀.trans hd₂₁.symm), congrArg Prod.snd (hf₂₀.trans hd₂₁.symm)⟩
  exact ⟨⟨L₁, L₂, hf₁₁.trans hd₂₀.symm⟩, hd₁₀,
    congrArg (fun x : Phase ↦ record m I.firstLeg.binary I.target₁ x.1) hf₁₁,
    congrArg (fun x : Phase ↦ record m I.secondLeg.binary I.target₂ x.1) hf₂₁⟩

end TwoArrivals
