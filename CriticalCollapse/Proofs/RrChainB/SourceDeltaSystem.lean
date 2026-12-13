module

public import CriticalCollapse.Proofs.RrChainB.SourceOutgoing
public import CriticalCollapse.Proofs.RrChainB.DeltaSystemOnDomain

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData Elem RiEps DoubleNull GammaCe

/-- Graph node RR-F1-D (RR-F1-DOWNSTREAM §2.4): on the actual epsilon
region, the complete prescribed solution/data carrier and full centre
data imply the entire gamma-form delta system, the flagged coefficient
identity and the relative-gamma derivative. Neither outgoing positivity
nor a common background domain is assumed. Those facts follow from the
radius equation, the prescribed cone data and the source region geometry.
Existence of the prescribed source carrier remains a supplier obligation. -/
theorem rrF1D_actualSystem {n : ℕ} {c Λ eps uIn : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (he : 0 < eps) (he16 : eps ≤ 1/16) (hu : -1 ≤ uIn)
    (hecut : eps ≤ 1/(16*(1+|Real.log (|Λ|)/Real.log 4|)))
    (S : NonCollapsingSolutionData (uEps eps) (vCurveEps c Λ eps (uEps eps)) eps Λ)
    (hdomB : S.domain = Ri211.regionK (c^2) (curveCoeffEps c Λ 0/4) uIn)
    (hdomE : S.domainEps = regionIEps uIn (uEps eps) c Λ eps)
    {gB gE : ℝ → ℝ}
    (hdB : HasCenterData S.domain gB S.OmegaSq S.radius S.phi)
    (hdE : HasCenterData S.domainEps gE S.OmegaEpsSq S.radiusEps S.phiEps) :
    let D := S.domainEps
    let g := fun q => S.OmegaSq q/partialV D S.radius q
    let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
    let dp := scalarDifference S.phi S.phiEps eps
    let dl := logarithmicGammaDifference g ge eps
    ∀ p ∈ D,
      partialU D (partialV D (radiusDifference S.radius S.radiusEps)) p =
        (Λ/2)*g p*S.radius p*partialV D S.radius p*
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
          eps*(2-eps)*partialV D (fun q => Real.log (g q)) p) := by
  intro D g ge dp dl p hp
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hc0 : (7/8 : ℝ) ≤ c^2 := by
    rw [hc,le_div_iff₀ (by positivity)]
    linarith only [hnR]
  have hc1 : c^2 < 1 := by
    rw [hc,div_lt_iff₀ (by positivity)]
    linarith
  have hce : cEps c eps ≠ 0 := by
    have H := (Rrx294.rrP_parameterShifts hc0 hc1 he.le he16).2.2.2.1
    intro hz
    simp only [hz] at H
    norm_num at H
  have hsub : S.domainEps ⊆ S.domain := by
    rw [hdomB,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hΛ hc0 hc1 he he16 hu hecut
  have hPE := rrF1D_epsilonOutgoing hΛ.le hce (uEps_neg he) S hdomE rfl hdE
  have hsB := S.solution
  have hdB' := hdB
  rw [hdomB] at hsB hdB'
  have hK : 0 < curveCoeffEps c Λ 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hΛ) (by norm_num)
  have hPB : ∀ q ∈ S.domain, 0 < partialV S.domain S.radius q := by
    rw [hdomB]
    exact rrF1D_backgroundOutgoing hK hΛ.le hsB hdB'
  have hsD := Model2.isDoubleNullSolution_mono S.solution hsub S.solutionEps.2.1
  have hs2 : IsDoubleNullSolution 2 Λ S.domain S.OmegaSq S.radius S.phi :=
    ⟨le_rfl,S.solution.2.1,S.solution.2.2.1.of_le (by norm_num),
      S.solution.2.2.2.1.of_le (by norm_num),S.solution.2.2.2.2.1.of_le (by norm_num),
      S.solution.2.2.2.2.2⟩
  have hdD := LocRi191.hasCenterData_restrict hs2 hdB hsub S.solutionEps.2.1
  have hP : partialV D S.radius p ≠ 0 := by
    rw [Model2.partialV_subset hsub S.solutionEps.2.1 hp
      (S.solution.2.2.2.1.differentiableOn (by norm_num) p (hsub hp))]
    exact (hPB p (hsub hp)).ne'
  exact rrF1D_onSourceDomain hsD S.solutionEps hdD hdE hp hP (hPE p hp).ne'

end CriticalCollapse.RrChainB
