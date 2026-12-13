module

public import CriticalCollapse.Proofs.RrChainA.AnomalyCenter
public import CriticalCollapse.Proofs.Rij276.Geometry

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Filter Topology Ri211 Rij276 DoubleNull

/-- Graph node RR-F1-H, H-Gamma (RR-F1-DOWNSTREAM L20–26): the
actual signed anomaly expressions have the asserted right limits at the
centre. The local cone and continuity follow from the original closed-domain
solution and source centre tube; no extension of the fields is assumed. -/
theorem rrF1H_centerRightLimits {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hK : 0 < K)
    (huIn : uIn < 0) (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hd : HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) Ω r φ)
    {t : ℝ} (ht : (t,t) ∈ regionK (c^2) K uIn) (eps : ℝ) :
    let D := regionK (c^2) K uIn
    Tendsto (fun v => eps*(2-eps)*(partialV D (partialV D r) (t,v)/partialV D r (t,v)))
      (𝓝[>] t) (𝓝 0) ∧
    Tendsto (fun v => eps*(2-eps)*(partialV D (partialV D (partialV D r)) (t,v)/
        partialV D r (t,v)-(partialV D (partialV D r) (t,v)/partialV D r (t,v))^2))
      (𝓝[>] t) (𝓝 (eps*(2-eps)*|Λ|/2)) := by
  intro D
  obtain ⟨b,h,htb,hb,hh,HT⟩ := regionI_centreTube (sq_nonneg c) hK huIn hP1
    (show t ∈ Ico uIn 0 from ⟨ht.1,ht.2.1⟩)
  have hcone : MapsTo (fun v : ℝ => (t,v)) (Icc t (t+h)) D := by
    intro v hv
    simpa only [add_sub_cancel] using HT t ⟨le_rfl,htb.le⟩ (v-t)
      (show v-t ∈ Icc 0 h from ⟨by linarith [hv.1],by linarith [hv.2]⟩)
  have htI : t ∈ Icc t (t+h) := ⟨le_rfl,by linarith⟩
  have hpath : ContinuousOn (fun v : ℝ => (t,v)) (Icc t (t+h)) :=
    continuous_const.prodMk continuous_id |>.continuousOn
  have hr1 : ContDiffOn ℝ 2 (partialV D r) D :=
    contDiffOn_partialV hs.2.2.2.1 hs.2.1
  have hr2 : ContDiffOn ℝ 1 (partialV D (partialV D r)) D :=
    contDiffOn_partialV hr1 hs.2.1
  have hr3 : ContDiffOn ℝ 0 (partialV D (partialV D (partialV D r))) D :=
    contDiffOn_partialV hr2 hs.2.1
  have hc1 := (hr1.continuousOn.comp hpath hcone) t htI
  have hc2 := (hr2.continuousOn.comp hpath hcone) t htI
  have hc3 := (hr3.continuousOn.comp hpath hcone) t htI
  have hv : partialV D r (t,t) ≠ 0 := by
    have hh := (hd.2 (t,t) ht rfl).1
    change partialV D r (t,t) = 1/2 at hh
    rw [hh]
    norm_num
  have H1 := ((hc2.div hc1 hv).const_mul (eps*(2-eps)))
  have H2 := ((hc3.div hc1 hv).sub ((hc2.div hc1 hv).pow 2)).const_mul (eps*(2-eps))
  have hright : 𝓝[>] t ≤ 𝓝[Icc t (t+h)] t := by
    rw [nhdsWithin_Icc_eq_nhdsGE (by linarith : t < t+h)]
    exact nhdsWithin_mono _ Ioi_subset_Ici_self
  obtain ⟨e1,e2⟩ := rrF1H_centerAnomalies hΛ hK huIn hP1 hs hd ht eps
  change eps*(2-eps)*(partialV D (partialV D r) (t,t)/partialV D r (t,t)) = 0 at e1
  change eps*(2-eps)*(partialV D (partialV D (partialV D r)) (t,t)/partialV D r (t,t)-
    (partialV D (partialV D r) (t,t)/partialV D r (t,t))^2) = eps*(2-eps)*|Λ|/2 at e2
  constructor
  · have H := H1.tendsto.mono_left hright
    simp only [Pi.div_apply,Function.comp_apply] at H
    rw [e1] at H
    exact H
  · have H := H2.tendsto.mono_left hright
    simp only [Pi.div_apply,Pi.sub_apply,Pi.pow_apply,Function.comp_apply] at H
    rw [e2] at H
    exact H

end CriticalCollapse.RrChainA
