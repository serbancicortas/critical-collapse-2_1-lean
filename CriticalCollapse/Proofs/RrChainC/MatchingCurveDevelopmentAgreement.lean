module

public import CriticalCollapse.Proofs.Prio12.MixedRegionICoverage
public import CriticalCollapse.Proofs.RrChainC.MatchingConeChartAgreement
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section
namespace CriticalCollapse.RrChainC

open Set Elem NCData GammaCe Rrx294 RrChainB

/-- RR-F1-T2 and RR-64-B2-SIDES, same-development identification.
Two source carriers having the same standing radius and scalar on the
outgoing background cone give the same perturbed Region I fields
and their frozen jets. Their corrected coordinate is the same on
the full first-strip outgoing range. -/
theorem rrF1T2_matchingDevelopmentsAgree {c Λ eps uIn m : ℝ}
    (D E : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ)
    (hΛ : Λ < 0) (he : 0 < eps) (hc : cEps c eps ≠ 0) (hm : 0 < m) (hIn : uIn ≤ uEps eps)
    (hD : D.domainEps = regionIEps uIn (uEps eps) c Λ eps)
    (hE : E.domainEps = regionIEps uIn (uEps eps) c Λ eps)
    (hDC : HasCenterData D.domainEps (phiCenterLog (cEps c eps)) D.OmegaEpsSq D.radiusEps D.phiEps)
    (hEC : HasCenterData E.domainEps (phiCenterLog (cEps c eps)) E.OmegaEpsSq E.radiusEps E.phiEps) :
    let a := uEps eps
    let b := epsilonSeam c Λ eps
    let S := regionIEps uIn a c Λ eps
    let I := Icc a b
    EqOn (fun v => D.radius (a,v)) (fun v => E.radius (a,v)) I →
    EqOn (fun v => D.phi (a,v)) (fun v => E.phi (a,v)) I →
    let Q := fun t : ℝ => -|t|^(1/(2*m))
    let anomaly := fun P : NonCollapsingSolutionData a b eps Λ => fun t =>
      let z := outgoingPowerInverse m (max (Q a) t)
      eps*(2-eps)*Real.log (2*partialV P.domain P.radius (a,z))
    let F := fun P => renormalizedV (anomaly P) (Q b)
    EqOn D.OmegaEpsSq E.OmegaEpsSq S ∧ EqOn D.radiusEps E.radiusEps S ∧
    EqOn D.phiEps E.phiEps S ∧
    (∀ j : ℕ,
      EqOn ((partialV S)^[j] D.OmegaEpsSq) ((partialV S)^[j] E.OmegaEpsSq) S ∧
      EqOn ((partialV S)^[j] D.radiusEps) ((partialV S)^[j] E.radiusEps) S ∧
      EqOn ((partialV S)^[j] D.phiEps) ((partialV S)^[j] E.phiEps) S) ∧
    EqOn (anomaly D) (anomaly E) (Iic (Q b)) ∧ EqOn (F D) (F E) (Iic (Q b)) := by
  intro a b S I hR hP Q anomaly F
  change D.domainEps = S at hD
  change E.domainEps = S at hE
  have ha := uEps_neg he
  have hb : b < 0 := vCurveEps_neg c Λ eps a hΛ hc ha
  have cR v (hv : v ∈ I) : D.radiusEps (a,v) = E.radiusEps (a,v) :=
    (D.radius_data v hv).trans ((hR hv).trans (E.radius_data v hv).symm)
  have cP v (hv : v ∈ I) : D.phiEps (a,v) = E.phiEps (a,v) :=
    (D.scalar_data v hv).trans ((congrArg ((1-eps)*·) (hP hv)).trans (E.scalar_data v hv).symm)
  have hRad v (hv : v ∈ I) : 0 < partialV S E.radiusEps (a,v) := by
    change E.domainEps = S at hE
    rw [← hE,E.dRadius_eq hv]
    exact E.dRadius_pos v hv
  have hSolD : IsDoubleNullSolution 3 Λ S D.OmegaEpsSq D.radiusEps D.phiEps := hD ▸ D.solutionEps
  have hSolE : IsDoubleNullSolution 3 Λ S E.OmegaEpsSq E.radiusEps E.phiEps := hE ▸ E.solutionEps
  have hCenterD : HasCenterData S (phiCenterLog (cEps c eps)) D.OmegaEpsSq D.radiusEps D.phiEps := by
    rw [← hD]
    exact hDC
  have hCenterE : HasCenterData S (phiCenterLog (cEps c eps)) E.OmegaEpsSq E.radiusEps E.phiEps := by
    rw [← hE]
    exact hEC
  have fields := Prio12.rr64A_regionIPrescribedUniqueness hΛ ha hIn D.hab
    hSolD hSolE hCenterD hCenterE cR cP hRad
  have hΩe : EqOn D.OmegaEpsSq E.OmegaEpsSq S := fun _ hp => (fields _ hp).1
  have hRe : EqOn D.radiusEps E.radiusEps S := fun _ hp => (fields _ hp).2.1
  have hPe : EqOn D.phiEps E.phiEps S := fun _ hp => (fields _ hp).2.2
  have hder : EqOn (fun v => partialV D.domain D.radius (a,v))
      (fun v => partialV E.domain E.radius (a,v)) I := by
    intro v hv
    have h₁ := trace_hasDerivWithinAt D.cone
      (D.solution.2.2.2.1.differentiableOn (by norm_num) (a,v) (D.cone v hv))
    have h₂ := trace_hasDerivWithinAt E.cone
      (E.solution.2.2.2.1.differentiableOn (by norm_num) (a,v) (E.cone v hv))
    exact (uniqueDiffOn_Icc D.hab v hv).eq_deriv _ h₁ (h₂.congr_of_mem hR hv)
  obtain ⟨hH,hF,_⟩ := rrF1T2_matchingConeChartAgreement D E hb hm hder
  exact ⟨hΩe,hRe,hPe,fun j => ⟨Calc.iterate_partialV_congr j hΩe,
    Calc.iterate_partialV_congr j hRe,Calc.iterate_partialV_congr j hPe⟩,hH,hF⟩

end CriticalCollapse.RrChainC
