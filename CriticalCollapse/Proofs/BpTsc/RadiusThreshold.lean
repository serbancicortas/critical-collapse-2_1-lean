module

public import CriticalCollapse.Proofs.BpTsc.Trapped

@[expose] public section

namespace CriticalCollapse.BpTsc

open Set Filter
open scoped Topology

/-- Relative width δ₀ from BRANCH-POSITIVE L.396 (H5). -/
noncomputable def relativeWidth (r : ℝ × ℝ → ℝ) (ua v₁ v₂ : ℝ) : ℝ :=
  r (ua,v₂) / r (ua,v₁) - 1

/-- The radius fraction x₁ from BRANCH-POSITIVE L.421. -/
noncomputable def thresholdFraction (δ : ℝ) : ℝ := (5 * δ / 4) / (1 + δ)

/-- Graph node BP-TSC#stepB-radius-threshold, Step B.1
(BRANCH-POSITIVE L.419): the radial width of a contained strip decreases in u. -/
theorem bpTsc_width_le {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {a b v₁ v₂ : ℝ} (hab : a ≤ b) (h12 : v₁ ≤ v₂)
    (hrect : ∀ u ∈ Icc a b, ∀ v ∈ Icc v₁ v₂, (u,v) ∈ D) :
    r (b,v₂) - r (b,v₁) ≤ r (a,v₂) - r (a,v₁) := by
  have hs := hdev.2.2.2.2.2.1
  have hr1 : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by
    have hk := hs.1; norm_cast at hk ⊢; omega)
  have hv := dvRadius_regular hdev
  have hsegA : ∀ v ∈ uIcc v₁ v₂, (a,v) ∈ D := by
    rw [uIcc_of_le h12]
    exact hrect a ⟨le_rfl,hab⟩
  have hsegB : ∀ v ∈ uIcc v₁ v₂, (b,v) ∈ D := by
    rw [uIcc_of_le h12]
    exact hrect b ⟨hab,le_rfl⟩
  have hca := hv.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hsegA
  have hcb := hv.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hsegB
  have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h12 hcb.intervalIntegrable hca.intervalIntegrable
    (fun v hv' => incoming_le hs.2.1 hv hab (fun u hu => hrect u hu v hv')
      (fun u hu => (BpMon4.gt08_radiusMixedEquation hdev hΛ (hrect u hu v hv')).2.1))
  simp only [Function.comp_apply, id_eq] at hle
  rwa [Energy2.integral_partialV_segment hs.2.1 hr1 hsegA,
    Energy2.integral_partialV_segment hs.2.1 hr1 hsegB] at hle

/-- Graph node BP-TSC#stepB-radius-threshold (BRANCH-POSITIVE L.418-423):
the endpoint upper limit lies strictly below x₁ times the initial upper radius,
and an interior incoming level attains that radius. Only the source hypotheses
used in Step B are required. -/
theorem bpTsc_stepB_radiusThreshold
    {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {ua ub v₁ v₂ : ℝ} (hab : ua < ub) (hb1 : ub ≤ v₁) (h12 : v₁ < v₂)
    (hstrip : ∀ u ∈ Ico ua ub, ∀ v ∈ Icc v₁ v₂, (u,v) ∈ D)
    (hzero : Tendsto (fun u => r (u,v₁)) (𝓝[<] ub) (𝓝 0))
    (hδ : 0 < relativeWidth r ua v₁ v₂ ∧ relativeWidth r ua v₁ v₂ ≤ 1/10) :
    limsup (fun u => r (u,v₂)) (𝓝[<] ub) ≤
        relativeWidth r ua v₁ v₂ * r (ua,v₁) ∧
    relativeWidth r ua v₁ v₂ * r (ua,v₁) <
        thresholdFraction (relativeWidth r ua v₁ v₂) * r (ua,v₂) ∧
    ∃ u₁ ∈ Ioo ua ub, r (u₁,v₂) =
        thresholdFraction (relativeWidth r ua v₁ v₂) * r (ua,v₂) := by
  let δ := relativeWidth r ua v₁ v₂
  let T := thresholdFraction δ * r (ua,v₂)
  have ha : ua ∈ Ico ua ub := ⟨le_rfl,hab⟩
  have hp := hstrip ua ha v₁ ⟨le_rfl,h12.le⟩
  have hr1 : 0 < r (ua,v₁) := by
    have hz := hdev.2.2.2.2.2.2.1 _ hp
    apply lt_of_le_of_ne hz.1
    intro heq
    have hc := hz.2.mp heq.symm
    change ua = v₁ at hc
    linarith
  have hδid : r (ua,v₂) = (1+δ)*r (ua,v₁) := by
    dsimp [δ,relativeWidth]
    field_simp
    ring
  have hd : 0 < δ := hδ.1
  have hdmax : δ ≤ 1/10 := hδ.2
  have hden : 0 < 1+δ := by linarith
  have hTid : T = (5/4)*δ*r (ua,v₁) := by
    dsimp [T,thresholdFraction]
    rw [hδid]
    field_simp
  have hgap : δ*r (ua,v₁) < T := by rw [hTid]; nlinarith
  have hstart : T < r (ua,v₂) := by rw [hTid,hδid]; nlinarith
  have hwidth : ∀ u ∈ Ico ua ub, r (u,v₂) ≤ r (u,v₁)+δ*r (ua,v₁) := by
    intro u hu
    have hw := bpTsc_width_le hdev hΛ hu.1 h12.le (by
      intro t ht v hv
      exact hstrip t ⟨ht.1,lt_of_le_of_lt ht.2 hu.2⟩ v hv)
    have heq : r (ua,v₂)-r (ua,v₁) = δ*r (ua,v₁) := by rw [hδid]; ring
    linarith
  have hcomp : Tendsto (fun u => r (u,v₁)+δ*r (ua,v₁)) (𝓝[<] ub)
      (𝓝 (δ*r (ua,v₁))) := by simpa using hzero.add_const (δ*r (ua,v₁))
  have hevent : ∀ᶠ u in 𝓝[<] ub, u ∈ Ico ua ub := by
    filter_upwards [Ioo_mem_nhdsLT hab] with u hu using ⟨hu.1.le,hu.2⟩
  have hbound : (𝓝[<] ub).IsBoundedUnder (· ≥ ·) (fun u => r (u,v₂)) := by
    refine ⟨0, ?_⟩
    change ∀ᶠ u in 𝓝[<] ub, 0 ≤ r (u,v₂)
    filter_upwards [hevent] with u hu
    exact (hdev.2.2.2.2.2.2.1 _ (hstrip u hu v₂ ⟨h12.le,le_rfl⟩)).1
  have hlim : limsup (fun u => r (u,v₂)) (𝓝[<] ub) ≤ δ*r (ua,v₁) := by
    rw [← hcomp.limsup_eq]
    exact limsup_le_limsup (hevent.mono fun u hu => hwidth u hu)
      hbound.isCobounded_flip hcomp.isBoundedUnder_le
  refine ⟨hlim,hgap,?_⟩
  have hnear : ∀ᶠ u in 𝓝[<] ub, u ∈ Ioo ua ub := Ioo_mem_nhdsLT hab
  obtain ⟨c,hc,hct⟩ := (hnear.and (hcomp.eventually_lt_const hgap)).exists
  have hcstrip : c ∈ Ico ua ub := ⟨hc.1.le,hc.2⟩
  have hcT : r (c,v₂) < T := lt_of_le_of_lt (hwidth c hcstrip) hct
  have hs := hdev.2.2.2.2.2.1
  have hcont : ContinuousOn (fun u => r (u,v₂)) (Icc ua c) :=
    hs.2.2.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn (by
      intro u hu
      exact hstrip u ⟨hu.1,hu.2.trans_lt hc.2⟩ v₂ ⟨h12.le,le_rfl⟩)
  obtain ⟨u₁,hu₁,heq⟩ := intermediate_value_Icc' hc.1.le hcont ⟨hcT.le,hstart.le⟩
  refine ⟨u₁,⟨?_,hu₁.2.trans_lt hc.2⟩,heq⟩
  have hne : u₁ ≠ ua := by intro h; rw [h] at heq; linarith
  exact lt_of_le_of_ne hu₁.1 (Ne.symm hne)

end CriticalCollapse.BpTsc
