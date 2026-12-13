module

public import CriticalCollapse.Proofs.RrChainC.Coordinate

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set GammaCe

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.2): the derivative of the
literal source first Jacobian is -epsilon(2-epsilon) F times the actual
Raychaudhuri quotient. This is proved from actual solution fields, within
the full closed cone interval, including V=0. -/
theorem strip2Dt_actualJacobianDerivative {uEnd eps Λ vC VC V0 V a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ} (E : NonCollapsingExteriorData D vC VC V0)
    (hV : V ∈ Icc VC V0) :
    HasDerivWithinAt
      (fun x => (2*|uEnd|^a/(E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))^(eps*(2-eps)))
      (-eps*(2-eps)*
        (2*|uEnd|^a/(E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V)))^(eps*(2-eps))*
        (E.radius (uEnd,V)*(partialV E.domain E.phi (uEnd,V))^2/partialV E.domain E.radius (uEnd,V)))
      (Icc VC V0) V := by
  have hT : 0 < |uEnd| := abs_pos.mpr D.ha.ne
  have hc : 0 < 2*|uEnd|^a := mul_pos (by norm_num) (Real.rpow_pos_of_pos hT _)
  have heq : ∀ x ∈ Icc VC V0,
      (2*|uEnd|^a/(E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))^(eps*(2-eps)) =
        Real.exp (eps*(2-eps)*(Real.log (2*|uEnd|^a)-
          Real.log (E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))) := by
    intro x hx
    have hg := div_pos (E.solution.2.2.2.2.2.1 _ (E.cone x hx)) (E.dRadius_pos x hx)
    rw [Real.rpow_def_of_pos (div_pos hc hg),Real.log_div hc.ne' hg.ne']
    congr 1
    ring
  have hlog := solution_logGamma_derivative E.solution E.cone E.dRadius_pos hV
  have h := (((hasDerivWithinAt_const V (Icc VC V0) (Real.log (2*|uEnd|^a))).sub hlog).const_mul
    (eps*(2-eps))).exp
  dsimp only [Pi.sub_apply] at h
  convert h.congr_of_mem heq hV using 1
  rw [heq V hV]
  ring

end CriticalCollapse.RrChainC
