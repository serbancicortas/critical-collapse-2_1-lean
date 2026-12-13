module

public import CriticalCollapse.Proofs.RrChainC.ComparabilityClosed
public import CriticalCollapse.Proofs.MiscBGB.SourceCharts

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Elem GammaCe Rrx294 RrChainC RrChainA MeasureTheory

/-- S2-C0/S2-SLOPE-E actual chart supplier (arXiv v1 L.2745--2689):
the landed complete tilde-V comparability theorem supplies the actual
integral-coordinate Jacobian and both coordinate-size comparisons.
There is no named comparability hypothesis. Source background solution,
centre data and the two undifferentiated chart definitions are the same
standing setup as in the complete landed export. -/
theorem source_coordinate_comparability (n : ℕ) (hn : 4 ≤ n)
    (Lambda : ℝ) (hLambda : Lambda < 0) :
    ∃ U > 0, ∃ At ≥ (1:ℝ), ∀ c eps uIn V0 : ℝ,
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      0 < eps → eps < 1 → uIn ∈ Ico (-U) 0 → uIn ≤ uEps eps → 0 ≤ V0 →
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Lambda)
        (E : NonCollapsingExteriorData D (epsilonSeam c Lambda eps)
          (epsilonVSeam n c Lambda eps) V0),
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Lambda S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc (epsilonVSeam n c Lambda eps) 0, V < 0 →
        E.radius (uEps eps,V) = D.radius (Eiib299.chartW n (uEps eps,V))) →
      (∀ V ∈ Icc (epsilonVSeam n c Lambda eps) 0, V < 0 →
        E.OmegaSq (uEps eps,V) = (2*(n:ℝ)*|V|^(2*(n:ℝ)-1))*
          D.OmegaSq (Eiib299.chartW n (uEps eps,V))) →
      let gamma := fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)
      let chi := stripOutgoingCoordinate (uEps eps) c eps gamma
      ∀ V ∈ Icc (epsilonVSeam n c Lambda eps) 0,
        HasDerivWithinAt chi ((2*|uEps eps|^(c^2)/gamma V)^(eps*(2-eps)))
          (Icc (epsilonVSeam n c Lambda eps) 0) V ∧
        At⁻¹*(4:ℝ)^(-(c^2+2)) ≤ (2*|uEps eps|^(c^2)/gamma V)^(eps*(2-eps)) ∧
        (2*|uEps eps|^(c^2)/gamma V)^(eps*(2-eps)) ≤ 4*At ∧
        At⁻¹*(4:ℝ)^(-(c^2+2))*|V| ≤ |chi V| ∧ |chi V| ≤ 4*At*|V| := by
  obtain ⟨U,hU,At,hAt,H⟩ := RrChainC.tildeVComparability n hn Lambda hLambda
  refine ⟨U,hU,At,hAt,?_⟩
  intro c eps uIn V0 hc he he1 huIn hu hV0 D E S hsol hcenter hr hO gamma chi V hV
  have hh := H c eps uIn V0 hc he he1 huIn hu hV0 D E hsol hcenter hr hO V hV
  have hseam := rrP_actualVSeamUnit D E he
  have hF := (renormalizedCoordinate_jacobianContinuous (a := c^2) E).mono
    (Icc_subset_Icc le_rfl hV0)
  rw [tildeV_derivWithin hseam.1 hV hF] at hh
  refine ⟨?_,hh.1,hh.2.1,?_,?_⟩
  · let : Fact (V ∈ Icc (epsilonVSeam n c Lambda eps) 0) := ⟨hV⟩
    have hInt : IntervalIntegrable
        (fun x => (2*|uEps eps|^(c^2)/gamma x)^(eps*(2-eps))) volume 0 V := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_ge hV.2]
      exact hF.mono (Icc_subset_Icc hV.1 le_rfl)
    exact intervalIntegral.integral_hasDerivWithinAt_right hInt
      (hF.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc V) (hF V hV)
  · simpa only [chi,gamma,stripOutgoingCoordinate,tildeV] using hh.2.2.1
  · simpa only [chi,gamma,stripOutgoingCoordinate,tildeV] using hh.2.2.2

end CriticalCollapse.MiscBGB
