module

public import CriticalCollapse.Proofs.Prio7.DeltaSystem
public import CriticalCollapse.Proofs.RrChainA.CurveInclusions

@[expose] public section
namespace CriticalCollapse.Prio7
open Set NCData GammaCe RiEps Elem Ri211

/-- Graph node RR-F1-D (RR-F1-DOWNSTREAM, sections 1.2 and 2.4):
the gamma-form identities on the original full admissible cone/epsilon
range. The source thresholds are fixed first; no new cone or epsilon
threshold is chosen. RR-P4(iii) is proved from its source parameter
bounds, so no background-domain inclusion is assumed. The prescribed
solution/centre family remains a source realization input. -/
theorem rrF1D_originalAdmissibleRange {n : ℕ} {c L uRR epsRR : ℝ}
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
    ∀ gB gE : ℝ → ℝ,
    HasCenterData S.domain gB S.OmegaSq S.radius S.phi →
    HasCenterData S.domainEps gE S.OmegaEpsSq S.radiusEps S.phiEps →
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
  intro uIn hu eps he S hdomB hdomE gB gE hdB hdE
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hnR]
  have hc0 : (7/8 : ℝ) ≤ c^2 := by
    rw [hc,le_div_iff₀ (by positivity)]
    linarith only [hnR]
  have hc1 : c^2 < 1 := by
    rw [hc,div_lt_iff₀ (by positivity)]
    linarith
  have he16 : eps ≤ 1/16 :=
    (he.2.trans_le (min_le_left _ _)).le.trans heRR
  have hecut : eps ≤ 1/(16*(1+|Real.log (|L|)/Real.log 4|)) :=
    (he.2.trans_le (min_le_left _ _)).le.trans heP4
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.1])
  have hsub : S.domainEps ⊆ S.domain := by
    rw [hdomB,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1 he16
      (by linarith only [hu.1,huRR]) hecut
  exact rrF1D_prescribedRegion hL.le hce (uEps_neg he.1)
    S hdomE rfl hsub hdB hdE

/-- Graph node RR-F1-D (RR-F1-DOWNSTREAM, section 2.4):
Raychaudhuri removes the lapse from both terms of the flagged coefficient.
This formula needs no quantitative lapse or anomaly hypothesis. -/
theorem rrF1D_coefficientWithoutLapse {D : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} {L : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    {p : ℝ × ℝ} (hp : p ∈ D) (hv : partialV D r p ≠ 0) :
    partialV D (fun q => Real.log (O q)) p =
      r p*(partialV D phi p)^2/partialV D r p+
        partialV D (partialV D r) p/partialV D r p := by
  rw [RrChainB.rrF1D_coefficient hs hp hv]
  exact congrArg (fun x => x+partialV D (partialV D r) p/partialV D r p)
    (Ident.pDvLogGamma_fst hs hp hv)

end CriticalCollapse.Prio7
