module

public import CriticalCollapse.Proofs.RrChainA.ClippedClosure
public import CriticalCollapse.Proofs.RrChainA.ClippedGamma

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull GarfExact LocRi191 Ri211 Riabc272 Ria279
open scoped ContDiff

/-- R63B-3, RR-63B-STEPS L149–150: the provisional lower bound on the
outgoing radius derivative is needed only on the clipped past. Restrict
the solution and its flux to that past before applying the gamma bound. -/
theorem r63b3_clippedGammaLocal {D : Set (ℝ × ℝ)}
    {Λ c C u v seam K δ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (huv : u < v) (hv : v < 0) (hseam : u < seam)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hK : 0 < K)
    (hU1 : |u| ≤ 1) (hsmall : C*|u|^2*(|u|/|v|)^(c^2) ≤ 1/64)
    (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ) (hD0 : D ⊆ D0)
    (hT : clippedDelta7 u v seam ⊆ D)
    (hpv : ∀ p ∈ clippedDelta7 u v seam, 1/4 ≤ partialV D r p)
    (hp : ∀ p ∈ clippedDelta7 u v seam,
      |partialV D r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ clippedDelta7 u v seam, |partialU D r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ clippedDelta7 u v seam, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hA1 : clippedEnergy7 D (fun p => φ p-phi c p) u v seam ≤ r (u,v)*|u|^δ)
    (hboundary : K*|u|^(c^2+2) ≤ |v|) :
    |Real.log (Ω (u,v)/partialV D r (u,v))-Real.log (gamma c (u,v))| ≤
      32*((C/(c^2))*K^(-(c^2))+1+2*gammaLogConstant K)*|u|^(2-alphaC c) := by
  let T := clippedDelta7 u v seam
  let f := fun p => φ p-phi c p
  have hUD : UniqueDiffOn ℝ T := r63b3_clippedPast_uniqueDiff huv hseam
  have hsT := Model2.isDoubleNullSolution_mono hs hT hUD
  have hdT := LocRi191.hasCenterData_restrict hs hdata hT hUD
  have hT0 := hT.trans hD0
  have hr := hs.2.2.2.1.differentiableOn (by norm_num)
  have hf : DifferentiableOn ℝ f D := hs.2.2.2.2.1.differentiableOn (by norm_num) |>.sub
    ((((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 1 (phi c) D0).mono hD0).differentiableOn (by norm_num))
  have hRv (p : ℝ × ℝ) (hp' : p ∈ T) : partialV T r p = partialV D r p :=
    Model2.partialV_subset hT hUD hp' (hr p (hT hp'))
  have hRu (p : ℝ × ℝ) (hp' : p ∈ T) : partialU T r p = partialU D r p :=
    Model2.partialU_subset hT hUD hp' (hr p (hT hp'))
  have hFv (p : ℝ × ℝ) (hp' : p ∈ T) : partialV T f p = partialV D f p :=
    Model2.partialV_subset hT hUD hp' (hf p (hT hp'))
  have hFu (p : ℝ × ℝ) (hp' : p ∈ T) : partialU T f p = partialU D f p :=
    Model2.partialU_subset hT hUD hp' (hf p (hT hp'))
  have ht (t : ℝ) (ht' : t ∈ Icc u v) : (u,t) ∈ T :=
    ⟨le_rfl,le_min ht'.1 hseam.le,ht'.2⟩
  have hE : clippedEnergy7 T f u v seam = clippedEnergy7 D f u v seam := by
    unfold clippedEnergy7
    congr 1
    · apply intervalIntegral.integral_congr
      intro t ht'
      rw [uIcc_of_le huv.le] at ht'
      change (partialV T f (u,t))^2 = (partialV D f (u,t))^2
      rw [hFv (u,t) (ht t ht')]
    · apply intervalIntegral.integral_congr
      intro s hs'
      rw [uIcc_of_le (le_min huv.le hseam.le)] at hs'
      change (partialU T f (s,v))^2 = (partialU D f (s,v))^2
      rw [hFu (s,v) ⟨hs'.1,hs'.2,le_rfl⟩]
  have hpvT (p : ℝ × ℝ) (hp' : p ∈ T) : 1/4 ≤ partialV T r p := by
    rw [hRv p hp']
    exact hpv p hp'
  have hh := r63b3srcClipped_gammaSource8 huv.le hv hseam.le hc hc1 hC hδ hK hU1 hsmall
    hsT hdT hT0 (Subset.rfl : T ⊆ T) hpvT
    (fun p hp' => by rw [hRv p hp']; exact hp p hp')
    (fun p hp' => by rw [hRu p hp']; exact hq p hp')
    hrr (by rw [show clippedEnergy7 T (fun p => φ p-phi c p) u v seam =
      clippedEnergy7 D f u v seam from hE]; exact hA1) hboundary
  have hInt := r63b3_gammaFromBulk hsT hdT hT0
    (fun p hp' => lt_of_lt_of_le (by norm_num) (hpvT p hp')) huv.le ht
  have h := hInt.trans hh
  change |Real.log (Ω (u,v)/partialV T r (u,v))-Real.log (gamma c (u,v))| ≤ _ at h
  rwa [hRv _ (ht v ⟨huv.le,le_rfl⟩)] at h

end CriticalCollapse.RrChainA
