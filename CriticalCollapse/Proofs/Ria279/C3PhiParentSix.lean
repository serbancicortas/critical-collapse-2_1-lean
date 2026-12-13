module

public import CriticalCollapse.Proofs.Ria279.C3PhiWeightedParentSix
public import CriticalCollapse.Proofs.Ria279.C3PhiScalarParentFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull

/-- Graph node P:main-proposition-region-i#c3-phi-estimates
(arXiv v1 L.1263): both source clauses on all frozen Region I, including
Gamma, with one constant and cutoff fixed before initial time and fields. -/
theorem mainPropositionRegionI_c3_phiEstimates6 (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ Q > 0, ∃ U > 0, ∀ uIn ∈ Ico (-U) 0,
    let D := regionI c Λ uIn
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
    ∀ p ∈ D,
      |partialU D (partialV D (partialV D (partialV D
        (fun q => Real.sqrt (r q)*(φ q-garfinklePhi c q))))) p| ≤
        Q*(r p)^(-(1:ℝ)/2)*|p.1|^(c^2+1)*|p.2|^(-c^2-2) ∧
      |partialV D (partialV D (partialV D (fun q => φ q-garfinklePhi c q))) p| ≤
        Q*|p.1|^(c^2+1)*|p.2|^(-c^2-2) := by
  obtain ⟨QW,hQW,UW,hUW,HW⟩ := mainPropositionRegionI_c3_phiWeighted6 c Λ hΛ hc hc1
  obtain ⟨QS,hQS,US,hUS,HS⟩ := mainPropositionRegionI_c3_phiThird5 c Λ hΛ hc hc1
  refine ⟨QW+QS,add_pos hQW hQS,min UW US,lt_min hUW hUS,?_⟩
  intro uIn huIn D Ω r φ hs hdata p hp
  have hw : uIn ∈ Ico (-UW) 0 :=
    ⟨by have hh := min_le_left UW US; linarith only [huIn.1,hh],huIn.2⟩
  have hS : uIn ∈ Ico (-US) 0 :=
    ⟨by have hh := min_le_right UW US; linarith only [huIn.1,hh],huIn.2⟩
  have bW := HW uIn hw Ω r φ hs hdata p hp
  have bS := HS uIn hS Ω r φ hs hdata p hp
  constructor
  · have hq : QW ≤ QW+QS := le_add_of_nonneg_right hQS.le
    exact bW.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq
        (Real.rpow_nonneg (hdata.1 p hp).1 _)) (Real.rpow_nonneg (abs_nonneg p.1) _))
      (Real.rpow_nonneg (abs_nonneg p.2) _))
  · have hq : QS ≤ QW+QS := le_add_of_nonneg_left hQW.le
    exact bS.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg (abs_nonneg p.1) _))
      (Real.rpow_nonneg (abs_nonneg p.2) _))

end CriticalCollapse.Ria279
