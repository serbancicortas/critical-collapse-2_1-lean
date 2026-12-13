module

public import CriticalCollapse.Proofs.RrChainA.AnomalyCenter
public import CriticalCollapse.Proofs.RrChainA.AnomalyLowerWeights

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory GarfExact Ri211 Riabc272 Ria279 Rij276 DoubleNull CentreExt

/-- Graph node RR-F1-H, H-low ( L37–42):
the actual second radius derivative is the signed differentiated-wave
integral from Gamma. The integrand keeps its sign; no absolute-value
majorant or lower-bound hypothesis is substituted for the wave equation. -/
theorem rrF1H_radiusSecondIntegral {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hK : 0 < K)
    (huIn : uIn < 0) (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hd : HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ regionK (c^2) K uIn) :
    let D := regionK (c^2) K uIn
    partialV D (partialV D r) p = (|Λ|/2)*
      ∫ s in p.1..p.2, (r (s,p.2)*partialV D Ω (s,p.2)+Ω (s,p.2)*partialV D r (s,p.2)) := by
  intro D
  have hcl (q : ℝ × ℝ) (hq : q ∈ D) : q ∈ closure (interior D) := by
    obtain ⟨a,b,hab,hqT,hT⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 q hq
    exact (closure_mono (interior_mono hT)) (mem_closure_interior_centreTriangle hab hqT)
  have hder := radiusWave_derivatives hs hcl
  have hr2 : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_partialV hs.2.2.2.1 hs.2.1
  have hr1 : ContDiffOn ℝ 1 (partialV D (partialV D r)) D := contDiffOn_partialV hr2 hs.2.1
  have hΩv : ContDiffOn ℝ 1 (partialV D Ω) D := contDiffOn_partialV hs.2.2.1 hs.2.1
  have htri := riaEs_region_triangle (sq_nonneg c) hK hp
  have hseg (s : ℝ) (ht : s ∈ Icc p.1 p.2) : (s,p.2) ∈ D := htri ⟨ht.1,ht.2,le_rfl⟩
  have hcd : ContinuousOn (fun q => (Λ/2)*(r q*partialV D Ω q+Ω q*partialV D r q)) D :=
    ((hs.2.2.2.1.continuousOn.mul hΩv.continuousOn).add
      (hs.2.2.1.continuousOn.mul hr2.continuousOn)).const_mul _
  have htrace (s : ℝ) (ht : s ∈ Icc p.1 p.2) :
      HasDerivWithinAt (fun t => partialV D (partialV D r) (t,p.2))
        ((Λ/2)*(r (s,p.2)*partialV D Ω (s,p.2)+Ω (s,p.2)*partialV D r (s,p.2)))
        (Icc p.1 p.2) s := by
    have hl : HasDerivWithinAt (fun t : ℝ => (t,p.2)) ((1:ℝ),0) (Icc p.1 p.2) s :=
      (hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ p.2)
    have hh := (hr1.differentiableOn one_ne_zero _ (hseg s ht)).hasFDerivWithinAt.comp_hasDerivWithinAt s hl hseg
    change HasDerivWithinAt _ (partialU D (partialV D (partialV D r)) (s,p.2)) _ _ at hh
    rw [(hder _ (hseg s ht)).1] at hh
    exact hh
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.2.2.1
    (fun s ht => (htrace s ht).continuousWithinAt)
    (fun s ht => (htrace s ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    ((hcd.comp (by fun_prop) hseg).intervalIntegrable_of_Icc (μ := volume) hp.2.2.1)
  have hzero := (rrF1H_centerRadiusJets hΛ hK huIn hP1 hs hd (hseg p.2 ⟨hp.2.2.1,le_rfl⟩)).1
  change partialV D (partialV D r) (p.2,p.2) = 0 at hzero
  simp only [intervalIntegral.integral_const_mul,hzero,zero_sub] at hFTC
  rw [abs_of_neg hΛ]
  linarith only [hFTC]

end CriticalCollapse.RrChainA
