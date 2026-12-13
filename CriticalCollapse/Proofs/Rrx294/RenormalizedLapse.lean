module

public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set GammaCe

/-- Graph node P:region-ii-epsilon-part-2-proposition#renormalized-coordinate
(arXiv v1 L.2742): the actual lapse logarithms have the exact source relation
on the outgoing cone. This follows from the landed gamma identity and
unchanged radius data, not from defining a lapse by a scaling formula. -/
theorem rrP_actualLapseLogRelation {uEnd eps Λ vC VC V0 V : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ} (E : NonCollapsingExteriorData D vC VC V0)
    (hV : V ∈ Icc VC V0) :
    Real.log (E.OmegaEpsSq (uEnd,V)) = Real.log (E.OmegaSq (uEnd,V)) -
      eps*(2-eps)*Real.log (E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V)) +
      eps*(2-eps)*Real.log 2 := by
  have hO : 0 < E.OmegaSq (uEnd,V) := E.solution.2.2.2.2.2.1 _ (E.cone V hV)
  have hOE : 0 < E.OmegaEpsSq (uEnd,V) := E.solutionEps.2.2.2.2.2.1 _ (E.coneEps V hV)
  have hd : 0 < partialV E.domain E.radius (uEnd,V) := E.dRadius_pos V hV
  have hh := gammaFormulaOnCEps_exterior E V hV
  rw [E.dRadius_eq hV,Real.log_div hOE.ne' hd.ne',Real.log_div hO.ne' hd.ne'] at hh
  rw [Real.log_div hO.ne' hd.ne']
  nlinarith [hh]

/-- Graph node P:region-ii-epsilon-part-2-proposition#renormalized-coordinate
(arXiv v1 L.2749-2750; RR-P6-prime): reparametrizing the actual epsilon lapse
by the literal source first Jacobian gives the exact normalized background
lapse on the outgoing cone. -/
theorem rrP_actualLapseNormalization {uEnd eps Λ vC VC V0 V T a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ} (E : NonCollapsingExteriorData D vC VC V0)
    (hV : V ∈ Icc VC V0) (hT : 0 < T) :
    E.OmegaEpsSq (uEnd,V) /
      (2*T^a/(E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V)))^(eps*(2-eps)) =
      T^(-a*eps*(2-eps))*E.OmegaSq (uEnd,V) := by
  have hO : 0 < E.OmegaSq (uEnd,V) := E.solution.2.2.2.2.2.1 _ (E.cone V hV)
  have hOE : 0 < E.OmegaEpsSq (uEnd,V) := E.solutionEps.2.2.2.2.2.1 _ (E.coneEps V hV)
  have hd : 0 < partialV E.domain E.radius (uEnd,V) := E.dRadius_pos V hV
  have hg : 0 < E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V) := div_pos hO hd
  have hTp : 0 < T^a := Real.rpow_pos_of_pos hT _
  have hbase : 0 < 2*T^a/(E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V)) := by positivity
  have hF : 0 < (2*T^a/(E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V)))^(eps*(2-eps)) :=
    Real.rpow_pos_of_pos hbase _
  apply Real.log_injOn_pos (div_pos hOE hF) (mul_pos (Real.rpow_pos_of_pos hT _) hO)
  rw [Real.log_div hOE.ne' hF.ne',Real.log_rpow hbase,
    Real.log_div (mul_pos (by norm_num) hTp).ne' hg.ne',
    Real.log_mul (by norm_num) hTp.ne',Real.log_rpow hT,
    Real.log_mul (Real.rpow_pos_of_pos hT _).ne' hO.ne',Real.log_rpow hT,
    rrP_actualLapseLogRelation E hV]
  ring

end CriticalCollapse.Rrx294
