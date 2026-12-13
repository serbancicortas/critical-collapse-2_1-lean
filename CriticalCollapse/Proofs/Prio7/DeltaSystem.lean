module

public import CriticalCollapse.Proofs.RrChainB.SourceOutgoing
public import CriticalCollapse.Proofs.RrChainB.DeltaSystemOnDomain

@[expose] public section
namespace CriticalCollapse.Prio7
open Set NCData GammaCe RiEps

/-- Graph node RR-F1-D (RR-F1-DOWNSTREAM, section 2.4): outgoing
positivity for the restricted background on the prescribed epsilon region.
The incoming endpoint is either the regular centre or the prescribed cone.
Only source geometry and the radius wave equation are used; no parameter
cutoff, quantitative bootstrap estimate or lapse anomaly bound is needed. -/
theorem rrF1D_restrictedBackgroundOutgoing {c L eps uIn a b : ℝ}
    (hL : L ≤ 0) (hc : cEps c eps ≠ 0) (ha : a < 0)
    (S : NonCollapsingSolutionData a b eps L)
    (hdom : S.domainEps = regionIEps uIn a c L eps)
    (hb : b = vCurveEps c L eps a)
    (hsub : S.domainEps ⊆ S.domain)
    {g : ℝ → ℝ} (hd : HasCenterData S.domain g S.OmegaSq S.radius S.phi) :
    ∀ p ∈ S.domainEps, 0 < partialV S.domainEps S.radius p := by
  have hsD := Model2.isDoubleNullSolution_mono S.solution hsub S.solutionEps.2.1
  have hs2 : IsDoubleNullSolution 2 L S.domain S.OmegaSq S.radius S.phi :=
    ⟨le_rfl,S.solution.2.1,S.solution.2.2.1.of_le (by norm_num),
      S.solution.2.2.2.1.of_le (by norm_num),
      S.solution.2.2.2.2.1.of_le (by norm_num),S.solution.2.2.2.2.2⟩
  have hdD := LocRi191.hasCenterData_restrict hs2 hd hsub S.solutionEps.2.1
  intro p hp
  have hpR : p ∈ regionIEps uIn a c L eps := hdom ▸ hp
  let e := min p.2 a
  have hpe : p.1 ≤ e := le_min hpR.2.2.1 hpR.2.1
  have hseg : ∀ s ∈ Icc p.1 e, (s,p.2) ∈ S.domainEps := by
    intro s hs
    rw [hdom]
    apply RrChainB.rr63Dc2I2_triangleInRegion hc ha hpR
    exact ⟨hs.1,hs.2.trans (min_le_right _ _),hs.2.trans (min_le_left _ _),le_rfl⟩
  have he : 0 < partialV S.domainEps S.radius (e,p.2) := by
    by_cases hle : p.2 ≤ a
    · have heq : e = p.2 := min_eq_left hle
      rw [(hdD.2 (e,p.2) (hseg e ⟨hpe,le_rfl⟩) heq).1]
      norm_num
    · have heq : e = a := min_eq_right (not_le.mp hle).le
      have hep := hseg e ⟨hpe,le_rfl⟩
      have hvB : p.2 ≤ b := by
        have hepR : (e,p.2) ∈ regionIEps uIn a c L eps := by
          rw [← hdom]
          exact hep
        have H : (a,p.2) ∈ regionIEps uIn a c L eps := by
          simpa only [heq] using hepR
        simpa only [hb] using H.2.2.2
      rw [Model2.partialV_subset hsub S.solutionEps.2.1 hep
        (S.solution.2.2.2.1.differentiableOn (by norm_num) _ (hsub hep)),heq]
      exact S.dRadius_pos p.2 ⟨(not_le.mp hle).le,hvB⟩
  exact he.trans_le (RrChainB.rrF1D_outgoingTransport hsD hL hpe hseg
    (fun s hs => (hdD.1 _ (hseg s hs)).1))

/-- Graph node RR-F1-D (RR-F1-DOWNSTREAM, section 2.4), analytic
application to the prescribed region: all three gamma-form equations,
the flagged coefficient and the relative-gamma derivative, with both
outgoing jets proved positive. This removes the old helper's extra cone
cutoff entirely. The explicit source-domain inclusion remains a geometric
supplier obligation; it is not a named fragment of RR-P. -/
theorem rrF1D_prescribedRegion {c L eps uIn a b : ℝ}
    (hL : L ≤ 0) (hc : cEps c eps ≠ 0) (ha : a < 0)
    (S : NonCollapsingSolutionData a b eps L)
    (hdom : S.domainEps = regionIEps uIn a c L eps)
    (hb : b = vCurveEps c L eps a)
    (hsub : S.domainEps ⊆ S.domain)
    {gB gE : ℝ → ℝ}
    (hdB : HasCenterData S.domain gB S.OmegaSq S.radius S.phi)
    (hdE : HasCenterData S.domainEps gE S.OmegaEpsSq S.radiusEps S.phiEps) :
    let D := S.domainEps
    let g := fun q => S.OmegaSq q / partialV D S.radius q
    let ge := fun q => S.OmegaEpsSq q / partialV D S.radiusEps q
    let dp := scalarDifference S.phi S.phiEps eps
    let dl := logarithmicGammaDifference g ge eps
    ∀ p ∈ D,
      0 < partialV D S.radius p ∧ 0 < partialV D S.radiusEps p ∧
      partialU D (partialV D (radiusDifference S.radius S.radiusEps)) p =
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
          eps*(2-eps)*partialV D (fun q => Real.log (g q)) p) := by
  intro D g ge dp dl p hp
  have hsD := Model2.isDoubleNullSolution_mono S.solution hsub S.solutionEps.2.1
  have hs2 : IsDoubleNullSolution 2 L S.domain S.OmegaSq S.radius S.phi :=
    ⟨le_rfl,S.solution.2.1,S.solution.2.2.1.of_le (by norm_num),
      S.solution.2.2.2.1.of_le (by norm_num),
      S.solution.2.2.2.2.1.of_le (by norm_num),S.solution.2.2.2.2.2⟩
  have hdD := LocRi191.hasCenterData_restrict hs2 hdB hsub S.solutionEps.2.1
  have hB := rrF1D_restrictedBackgroundOutgoing hL hc ha S hdom hb hsub hdB p hp
  have hE := RrChainB.rrF1D_epsilonOutgoing hL hc ha S hdom hb hdE p hp
  exact ⟨hB,hE,RrChainB.rrF1D_onSourceDomain hsD S.solutionEps hdD hdE hp hB.ne' hE.ne'⟩

end CriticalCollapse.Prio7
