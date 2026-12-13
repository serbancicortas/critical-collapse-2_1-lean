module

public import CriticalCollapse.Proofs.Prio7.SourceDeltaContract
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set NCData Elem GammaCe Ri211 RiEps

/-- RR-F1-RI, consumer I-7 (RR-F1-DOWNSTREAM §§2.2, 2.4).
On the prescribed Region I family, the commuted radius difference uses
only gamma and radius jets. The solution domains, the strict epsilon
range and the centre data give the outgoing Jacobian signs and permit
commutation up to the boundary. The cone difference data vanish. -/
theorem rrF1RI_commutedConsumer {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U ∈ Ioc (0 : ℝ) 1,
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-U) (0 : ℝ),
    ∀ eps ∈ Ioo (0 : ℝ) (min (min (1/16) (1/(16*(1+|Real.log (|Λ|)/Real.log 4|))))
      (eps1 uIn)),
    ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c Λ eps (uEps eps)) eps Λ,
    S.domain = regionK (c^2) (curveCoeffEps c Λ 0/4) uIn →
    S.domainEps = regionIEps uIn (uEps eps) c Λ eps →
    HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
    HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
    let D := S.domainEps
    let g := fun q => S.OmegaSq q / partialV D S.radius q
    let ge := fun q => S.OmegaEpsSq q / partialV D S.radiusEps q
    let dp := scalarDifference S.phi S.phiEps eps
    let dr := radiusDifference S.radius S.radiusEps
    let dl := logarithmicGammaDifference g ge eps
    (∀ p ∈ D, partialU D (partialV D (partialV D dr)) p =
      (Λ/2)*((partialV D ge p*S.radiusEps p*partialV D S.radiusEps p+
        ge p*(partialV D S.radiusEps p)^2+
        ge p*S.radiusEps p*partialV D (partialV D S.radiusEps) p)-
        (partialV D g p*S.radius p*partialV D S.radius p+
        g p*(partialV D S.radius p)^2+
        g p*S.radius p*partialV D (partialV D S.radius) p))) ∧
    (∀ v ∈ Icc (uEps eps) (vCurveEps c Λ eps (uEps eps)),
      dp (uEps eps,v) = 0 ∧ partialV D dp (uEps eps,v) = 0 ∧
      dr (uEps eps,v) = 0 ∧ partialV D dr (uEps eps,v) = 0 ∧
      dl (uEps eps,v) = 0) := by
  obtain ⟨U,hU,hOrder⟩ := epsilonRegion_uniform_order hn hΛ
  refine ⟨U,⟨hU.1,hU.2.trans (by norm_num)⟩,?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D g ge dp dr dl
  have he16 : eps ≤ 1/16 :=
    (he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have heP4 : eps ≤ 1/(16*(1+|Real.log (|Λ|)/Real.log 4|)) :=
    (he.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have heOrder : eps ∈ Ioo (0 : ℝ) (min (1/16) (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (he.2.trans_le (min_le_right _ _))⟩
  have hU1 : U ≤ 1 := hU.2.trans (by norm_num)
  have heRR16 : min (1/16) (1/(16*(1+|Real.log (|Λ|)/Real.log 4|))) ≤ 1/16 :=
    min_le_left _ _
  have heRRP4 : min (1/16) (1/(16*(1+|Real.log (|Λ|)/Real.log 4|))) ≤
      1/(16*(1+|Real.log (|Λ|)/Real.log 4|)) := min_le_right _ _
  have hGamma := Prio7.rrF1D_sourceContract hn hΛ hc hU1 heRR16 heRRP4
    uIn hu eps he S hdomB hdomE hdB hdE
  have hv := Prio7.rrF1D_originalAdmissibleRange hn hΛ hc hU1 heRR16 heRRP4
    uIn hu eps he S hdomB hdomE _ _ hdB hdE
  have hcR := RrChainA.rrP_sourceParameterBounds hn hc
  have hsub : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hdomE,hdomB]
    exact RrChainA.rrP_enlargedRegionInclusion hΛ hcR.1 hcR.2 he.1 he16
      (by linarith only [hu.1,hU1]) heP4
  have hs := Model2.isDoubleNullSolution_mono S.solution hsub S.solutionEps.2.1
  have hclosure : D ⊆ closure (interior D) := by
    change S.domainEps ⊆ closure (interior S.domainEps)
    rw [hdomE]
    exact (hOrder c hc uIn hu eps heOrder).2.2
  refine ⟨?_,hGamma.2⟩
  intro p hp
  exact Prio7.rrF1D_commutedRadiusGammaOnly hs S.solutionEps
    (fun q hq => (hv q hq).1.ne') (fun q hq => (hv q hq).2.1.ne')
    hp (hclosure hp)

end CriticalCollapse.RrChainE
