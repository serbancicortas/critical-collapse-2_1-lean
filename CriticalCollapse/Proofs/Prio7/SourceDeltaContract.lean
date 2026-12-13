module

public import CriticalCollapse.Proofs.Prio7.GammaOnlyCommutation
public import CriticalCollapse.Proofs.RrChainA.TableActual

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData GammaCe RiEps Elem Ri211

/-- Graph node RR-F1-D (RR-F1-DOWNSTREAM, sections 1.2 and 2.4):
the complete gamma-form identity conclusion on the original admissible
range, with the zero cone data in the source's last paragraph. The source
solution fields, prescribed cone data, centre gauge and named domains are
spelled out by the standing source carrier. The three numerical cutoff
relations are the source RR-P4 admissibility conditions already fixed
before the cone and epsilon; this theorem chooses no new threshold.
The proof uses the equations directly, without an RR-63-C estimate,
RR-F1-H bound, or any quantitative analytic supplier. Existence of the
source development is not asserted by this identity theorem. -/
theorem rrF1D_sourceContract {n : ℕ} {c L uRR epsRR : ℝ}
    (hn : 4 ≤ n) (hL : L < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (huRR : uRR ≤ 1) (heRR : epsRR ≤ 1/16)
    (heP4 : epsRR ≤ 1/(16*(1+|Real.log (|L|)/Real.log 4|))) :
    ∀ uIn ∈ Ico (-uRR) (0 : ℝ),
    ∀ eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn)),
    ∀ (S : NonCollapsingSolutionData (uEps eps)
      (vCurveEps c L eps (uEps eps)) eps L),
    S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
    S.domainEps = regionIEps uIn (uEps eps) c L eps →
    HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
    HasCenterData S.domainEps (phiCenterLog ((1-eps)*c))
      S.OmegaEpsSq S.radiusEps S.phiEps →
    let D := S.domainEps
    let g := fun q => S.OmegaSq q/partialV D S.radius q
    let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
    let dp := scalarDifference S.phi S.phiEps eps
    let dr := radiusDifference S.radius S.radiusEps
    let dl := logarithmicGammaDifference g ge eps
    (∀ p ∈ D,
      partialU D (partialV D dr) p =
        (L/2)*g p*S.radius p*partialV D S.radius p*
          radiusDifferenceProduct D S.radius S.radiusEps g ge p ∧
      partialV D dl p =
        (S.radiusEps p/partialV D S.radiusEps p-S.radius p/partialV D S.radius p)*
            (partialV D S.phiEps p)^2+
          (S.radius p/partialV D S.radius p)*partialV D dp p*
            (partialV D S.phiEps p+partialV D (fun q => (1-eps)*S.phi q) p) ∧
      2*S.radiusEps p*partialU D (partialV D dp) p+
          partialU D S.radiusEps p*partialV D dp p+
            partialV D S.radiusEps p*partialU D dp p =
        scalarDifferenceForcing D S.radius S.radiusEps S.phi eps p ∧
      partialV D (fun q => Real.log (S.OmegaEpsSq q)) p =
        partialV D (fun q => Real.log (ge q)) p+
          partialV D (partialV D S.radiusEps) p/partialV D S.radiusEps p ∧
      partialV D (relativeGamma g ge) p =
        (1+relativeGamma g ge p)*(partialV D dl p-
          eps*(2-eps)*partialV D (fun q => Real.log (g q)) p) ∧
      partialV D (fun q => Real.log (ge q)) p =
        S.radiusEps p*(partialV D S.phiEps p)^2/partialV D S.radiusEps p ∧
      partialV D (relativeRadiusV D S.radius S.radiusEps) p =
        (partialV D (partialV D dr) p-
          relativeRadiusV D S.radius S.radiusEps p*
            partialV D (partialV D S.radius) p)/partialV D S.radius p) ∧
    (∀ v ∈ Icc (uEps eps) (vCurveEps c L eps (uEps eps)),
      dp (uEps eps,v) = 0 ∧ partialV D dp (uEps eps,v) = 0 ∧
      dr (uEps eps,v) = 0 ∧ partialV D dr (uEps eps,v) = 0 ∧
      dl (uEps eps,v) = 0) := by
  intro uIn hu eps he S hdomB hdomE hdB hdE D g ge dp dr dl
  have H := rrF1D_originalAdmissibleRange hn hL hc huRR heRR heP4
    uIn hu eps he S hdomB hdomE _ _ hdB hdE
  have hcR := RrChainA.rrP_sourceParameterBounds hn hc
  have hsub : S.domainEps ⊆ S.domain := by
    rw [hdomB,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hcR.1 hcR.2 he.1
      (((he.2.trans_le (min_le_left _ _)).le).trans heRR)
      (by linarith only [hu.1,huRR])
      (((he.2.trans_le (min_le_left _ _)).le).trans heP4)
  have hsD := Model2.isDoubleNullSolution_mono S.solution hsub S.solutionEps.2.1
  constructor
  · intro p hp
    obtain ⟨hvB,hvE,hrEq,hlEq,hpEq,hcEq,haEq⟩ := H p hp
    exact ⟨hrEq,hlEq,hpEq,hcEq,haEq,
      Ident.pDvLogGamma_fst S.solutionEps hp hvE.ne',
      rrF1D_relativeRadiusV S.solutionEps.2.1
        (hsD.2.2.2.1.of_le (by norm_num))
        (S.solutionEps.2.2.2.1.of_le (by norm_num)) hp hvB.ne'⟩
  · exact rrF1D_zeroConeData S hsub

end CriticalCollapse.Prio7
