module

public import CriticalCollapse.Proofs.RrChainB.SourceOutgoing

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe

/-- Graph nodes RR-63-E/RR-63-DC2-E2 (RIEPS-CLOSE §4, RR-63D-C2
§4.4): the actual epsilon gamma quotient is positive and C3 on its
original source domain. All quotient typing follows from the complete
prescribed data carrier and radius transport, not a gamma-regularity
or positivity hypothesis. -/
theorem rr63E_actualGammaRegularity {c Λ eps uIn a b : ℝ} (hΛ : Λ ≤ 0)
    (hc : cEps c eps ≠ 0) (ha : a < 0)
    (S : NonCollapsingSolutionData a b eps Λ)
    (hdom : S.domainEps = regionIEps uIn a c Λ eps)
    (hb : b = vCurveEps c Λ eps a)
    {g : ℝ → ℝ} (hd : HasCenterData S.domainEps g S.OmegaEpsSq S.radiusEps S.phiEps) :
    let ge := fun q => S.OmegaEpsSq q/partialV S.domainEps S.radiusEps q
    ContDiffOn ℝ 3 ge S.domainEps ∧ ∀ p ∈ S.domainEps, 0 < ge p := by
  intro ge
  have hp := rrF1D_epsilonOutgoing hΛ hc ha S hdom hb hd
  have hv : ContDiffOn ℝ 3 (partialV S.domainEps S.radiusEps) S.domainEps :=
    contDiffOn_partialV S.solutionEps.2.2.2.1 S.solutionEps.2.1
  exact ⟨S.solutionEps.2.2.1.div hv (fun p hpm => (hp p hpm).ne'),
    fun p hpm => div_pos (S.solutionEps.2.2.2.2.2.1 p hpm) (hp p hpm)⟩

/-- Graph nodes RR-63-E/RR-63-DC2-E2 (RIEPS-CLOSE §4, RR-63D-C2
§4.4): the background gamma and its logarithm have their full source
C3 regularity and positivity on the original enlarged Region I. -/
theorem rr63E_backgroundGammaRegularity {c K Λ uIn : ℝ} (hK : 0 < K) (hΛ : Λ ≤ 0)
    {O r phi : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (Ri211.regionK (c^2) K uIn) O r phi)
    {g : ℝ → ℝ} (hd : HasCenterData (Ri211.regionK (c^2) K uIn) g O r phi) :
    let D := Ri211.regionK (c^2) K uIn
    let gb := fun q => O q/partialV D r q
    ContDiffOn ℝ 3 gb D ∧ ContDiffOn ℝ 3 (fun q => Real.log (gb q)) D ∧
      ∀ p ∈ D, 0 < gb p := by
  intro D gb
  have hp := rrF1D_backgroundOutgoing hK hΛ hs hd
  have hv : ContDiffOn ℝ 3 (partialV D r) D := contDiffOn_partialV hs.2.2.2.1 hs.2.1
  have hg : ContDiffOn ℝ 3 gb D := hs.2.2.1.div hv (fun p hpm => (hp p hpm).ne')
  have hgpos : ∀ p ∈ D, 0 < gb p :=
    fun p hpm => div_pos (hs.2.2.2.2.2.1 p hpm) (hp p hpm)
  exact ⟨hg,hg.log (fun p hpm => (hgpos p hpm).ne'),hgpos⟩

end CriticalCollapse.RrChainB
