module

public import CriticalCollapse.Proofs.RrChainA.PrescribedRegionIUniqueness
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData RrChainA GammaCe Elem

/-- Graph node RR-64-A, RR-64A-CLOSE §2. The same prescribed radius
and scalar on the common cone give equality on the whole clipped
perturbed Region I and equality of the three background radius jets
used in the anomaly. The background domains may have different cutoffs. -/
theorem rr64A_prescribedCurveAgreement {a c Λ eps uIn : ℝ}
    {S T : NonCollapsingSolutionData a (vCurveEps c Λ eps a) eps Λ}
    (hΛ : Λ < 0) (ha : a < 0) (hu : uIn ≤ a)
    (hS : S.domainEps = regionIEps uIn a c Λ eps)
    (hT : T.domainEps = regionIEps uIn a c Λ eps)
    (hSC : HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps)
    (hTC : HasCenterData T.domainEps (phiCenterLog (cEps c eps)) T.OmegaEpsSq T.radiusEps T.phiEps)
    (hR : ∀ v ∈ Icc a (vCurveEps c Λ eps a), S.radiusEps (a,v) = T.radiusEps (a,v))
    (hP : ∀ v ∈ Icc a (vCurveEps c Λ eps a), S.phiEps (a,v) = T.phiEps (a,v)) :
    let E := regionIEps uIn a c Λ eps
    let I := Icc a (vCurveEps c Λ eps a)
    EqOn S.OmegaEpsSq T.OmegaEpsSq E ∧ EqOn S.radiusEps T.radiusEps E ∧
    EqOn S.phiEps T.phiEps E ∧
    (∀ v ∈ I,
      partialV S.domain S.radius (a,v) = partialV T.domain T.radius (a,v) ∧
      partialV S.domain (partialV S.domain S.radius) (a,v) =
        partialV T.domain (partialV T.domain T.radius) (a,v) ∧
      partialV S.domain (partialV S.domain (partialV S.domain S.radius)) (a,v) =
        partialV T.domain (partialV T.domain (partialV T.domain T.radius)) (a,v)) := by
  intro E I
  have hSolS : IsDoubleNullSolution 3 Λ E S.OmegaEpsSq S.radiusEps S.phiEps := by
    simpa only [E, ← hS] using S.solutionEps
  have hSolT : IsDoubleNullSolution 3 Λ E T.OmegaEpsSq T.radiusEps T.phiEps := by
    simpa only [E, ← hT] using T.solutionEps
  have hPos v (hv : v ∈ I) : 0 < partialV E T.radiusEps (a,v) := by
    change 0 < partialV (regionIEps uIn a c Λ eps) T.radiusEps (a,v)
    rw [← hT,T.dRadius_eq hv]
    exact T.dRadius_pos v hv
  have hSame := r63b4_prescribedRegionI_eq hΛ ha hu S.hab hSolS hSolT
    (hS ▸ hSC) (hT ▸ hTC) hR hP hPos
  refine ⟨fun p hp => (hSame p hp).1,fun p hp => (hSame p hp).2.1,
    fun p hp => (hSame p hp).2.2,?_⟩
  have hSameR v (hv : v ∈ I) : T.radius (a,v) = S.radius (a,v) :=
    (T.radius_data v hv).symm.trans ((hR v hv).symm.trans (S.radius_data v hv))
  have hs0 : ContDiffOn ℝ 4 S.radius S.domain := S.solution.2.2.2.1
  have ht0 : ContDiffOn ℝ 4 T.radius T.domain := T.solution.2.2.2.1
  have hs1 : ContDiffOn ℝ 3 (partialV S.domain S.radius) S.domain := DoubleNull.contDiffOn_partialV hs0 S.solution.2.1
  have ht1 : ContDiffOn ℝ 3 (partialV T.domain T.radius) T.domain := DoubleNull.contDiffOn_partialV ht0 T.solution.2.1
  have hs2 : ContDiffOn ℝ 2 (partialV S.domain (partialV S.domain S.radius)) S.domain := DoubleNull.contDiffOn_partialV hs1 S.solution.2.1
  have ht2 : ContDiffOn ℝ 2 (partialV T.domain (partialV T.domain T.radius)) T.domain := DoubleNull.contDiffOn_partialV ht1 T.solution.2.1
  have h1 v (hv : v ∈ I) :
      partialV T.domain T.radius (a,v) = partialV S.domain S.radius (a,v) := by
    simpa only [one_mul] using partialV_eq_of_scaled_cone_data S.hab S.cone T.cone
      (hs0.differentiableOn (by norm_num)) (ht0.differentiableOn (by norm_num))
      (fun t ht => by simpa only [one_mul] using hSameR t ht) (c := 1) hv
  have h2 v (hv : v ∈ I) :
      partialV T.domain (partialV T.domain T.radius) (a,v) =
        partialV S.domain (partialV S.domain S.radius) (a,v) := by
    simpa only [one_mul] using partialV_eq_of_scaled_cone_data S.hab S.cone T.cone
      (hs1.differentiableOn (by norm_num)) (ht1.differentiableOn (by norm_num))
      (fun t ht => by simpa only [one_mul] using h1 t ht) (c := 1) hv
  have h3 v (hv : v ∈ I) :
      partialV T.domain (partialV T.domain (partialV T.domain T.radius)) (a,v) =
        partialV S.domain (partialV S.domain (partialV S.domain S.radius)) (a,v) := by
    simpa only [one_mul] using partialV_eq_of_scaled_cone_data S.hab S.cone T.cone
      (hs2.differentiableOn (by norm_num)) (ht2.differentiableOn (by norm_num))
      (fun t ht => by simpa only [one_mul] using h2 t ht) (c := 1) hv
  exact fun v hv => ⟨(h1 v hv).symm,(h2 v hv).symm,(h3 v hv).symm⟩

end CriticalCollapse.RrChainB
