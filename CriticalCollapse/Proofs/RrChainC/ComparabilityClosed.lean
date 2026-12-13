module

public import CriticalCollapse.Proofs.RrChainA.SourceOutgoingWeights
public import CriticalCollapse.Proofs.RrChainC.Coordinate

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Elem GammaCe Rrx294 RrChainA

/-- Graph node P:region-ii-epsilon-part-2-proposition#tilde-v-comparability
(arXiv v1 L.2745--2689; BNASM-CLOSE L.57--59): the four comparisons on the
actual closed negative cone. The landed whole-cone background supplier
handles Region I and Region II and derives its C0 input internally.
The common background constant precedes c, epsilon, the initial cone,
and the fields. The two chart equalities are the undifferentiated source
definitions of radius and lapse; no quantitative comparison is assumed. -/
theorem tildeVComparability (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ A ≥ (1 : ℝ), ∀ c eps uIn V0 : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps < 1 → uIn ∈ Ico (-U) 0 → uIn ≤ uEps eps → 0 ≤ V0 →
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
          (epsilonVSeam n c Λ eps) V0),
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.radius (uEps eps,V) = D.radius (Eiib299.chartW n (uEps eps,V))) →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.OmegaSq (uEps eps,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
          D.OmegaSq (Eiib299.chartW n (uEps eps,V))) →
      ∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0,
        A⁻¹*(4 : ℝ)^(-(c^2+2)) ≤ derivWithin
          (tildeV eps (c^2) |uEps eps|
            (fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)))
          (Icc (epsilonVSeam n c Λ eps) 0) V ∧
        derivWithin
          (tildeV eps (c^2) |uEps eps|
            (fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)))
          (Icc (epsilonVSeam n c Λ eps) 0) V ≤ 4*A ∧
        A⁻¹*(4 : ℝ)^(-(c^2+2))*|V| ≤
          |tildeV eps (c^2) |uEps eps|
            (fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)) V| ∧
        |tildeV eps (c^2) |uEps eps|
            (fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)) V| ≤
          4*A*|V| := by
  obtain ⟨U,hU,_,A,hA,HO⟩ := rr651_sourceOutgoingWeights n hn Λ hΛ
  refine ⟨U,hU,A,hA,?_⟩
  intro c eps uIn V0 hc heps heps1 huIn hu hV0 D E S hSol hData hradius hlapse
  have hout := HO c hc uIn huIn eps heps hu V0 hV0 D E hSol hData hradius hlapse
  have hseam := rrP_actualVSeamUnit D E heps
  have hT : 0 < |uEps eps| := abs_pos.mpr (uEps_neg heps).ne
  have hT1 : |uEps eps| ≤ 1 := by
    rw [abs_uEps]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.mpr (one_div_pos.mpr heps).le)
  have hm : 0 ≤ 2*(n : ℝ)-1 := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hnR]
  have hpoint : ∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0,
      A⁻¹*(4 : ℝ)^(-(c^2+2)) ≤
        (2*|uEps eps|^(c^2)/(E.OmegaSq (uEps eps,V)/
          partialV E.domain E.radius (uEps eps,V)))^(eps*(2-eps)) ∧
      (2*|uEps eps|^(c^2)/(E.OmegaSq (uEps eps,V)/
          partialV E.domain E.radius (uEps eps,V)))^(eps*(2-eps)) ≤ 4*A := by
    intro V hV
    have hV1 : |V| ≤ 1 :=
      (abs_le_abs_of_nonpos hV.2 hV.1).trans hseam.2
    exact rrP_coordinateJacobianBounds hA hT hT1 (abs_nonneg V) hV1
      (by positivity) hm heps heps1 (NCAsym.uEpsChoice eps heps).2
      (hout V hV).1.1 (hout V hV).1.2
  have hF := (renormalizedCoordinate_jacobianContinuous (a := c^2) E).mono
    (Icc_subset_Icc le_rfl hV0)
  intro V hV
  obtain ⟨lo,hi⟩ := rrP_tildeV_comparability hV.1 hV.2 (by positivity) hF hpoint
  rw [tildeV_derivWithin hseam.1 hV hF]
  exact ⟨(hpoint V hV).1,(hpoint V hV).2,lo,hi⟩

end CriticalCollapse.RrChainC
