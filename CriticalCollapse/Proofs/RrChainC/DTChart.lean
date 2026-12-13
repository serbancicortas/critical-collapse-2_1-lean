module

public import CriticalCollapse.Proofs.RrChainC.DTActual

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set GammaCe RrChainB

/-- Graph node STRIP2-DT (source L.2686, STRIP2-CLOSE §3.2): the
weighted operator in the actual data-jet formulas is exactly the outgoing
derivative for the literal integral-defined tilde-V coordinate. -/
theorem strip2Dt_outgoingDerivative_eq_hat {uEnd eps Λ vC VC V0 V a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ} (E : NonCollapsingExteriorData D vC VC V0)
    (hV : V ∈ Icc VC V0) (f : ℝ → ℝ) :
    outgoingDerivative eps a |uEnd|
      (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)) (Icc VC V0) f V =
    hatDerivative (coneLogJacobian E a) (Icc VC V0) f V := by
  have hp : 0 <
      (2*|uEnd|^a/(E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V)))^(eps*(2-eps)) := by
    apply Real.rpow_pos_of_pos
    exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr D.ha.ne) _))
      (div_pos (E.solution.2.2.2.2.2.1 _ (E.cone V hV)) (E.dRadius_pos V hV))
  change _ = Real.exp (-Real.log _)*derivWithin f (Icc VC V0) V
  rw [Real.exp_neg,Real.exp_log hp]
  rfl

/-- Graph node STRIP2-DT (source L.2686, STRIP2-CLOSE §3.2): every
finite literal outgoing-coordinate jet equals the operator used to prove
the actual radius, scalar and lapse data formulas, on the full closed cone. -/
theorem strip2Dt_outgoingJets_eq_hat {uEnd eps Λ vC VC V0 a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ} (E : NonCollapsingExteriorData D vC VC V0)
    (f : ℝ → ℝ) (k : ℕ) :
    EqOn
      ((outgoingDerivative eps a |uEnd|
        (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)) (Icc VC V0))^[k] f)
      ((hatDerivative (coneLogJacobian E a) (Icc VC V0))^[k] f) (Icc VC V0) := by
  induction k with
  | zero => intro V hV; rfl
  | succ k ih =>
    intro V hV
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',strip2Dt_outgoingDerivative_eq_hat E hV]
    change Real.exp (-coneLogJacobian E a V)*derivWithin
      ((outgoingDerivative eps a |uEnd|
        (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)) (Icc VC V0))^[k] f)
      (Icc VC V0) V =
      Real.exp (-coneLogJacobian E a V)*derivWithin
        ((hatDerivative (coneLogJacobian E a) (Icc VC V0))^[k] f) (Icc VC V0) V
    rw [derivWithin_congr ih (ih hV)]

end CriticalCollapse.RrChainC
