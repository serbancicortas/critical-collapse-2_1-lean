module

public import CriticalCollapse.Proofs.RrChainC.Jacobian
public import CriticalCollapse.Proofs.RrChainC.DataTransfer

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set GammaCe DoubleNull RrChainB

/-- STRIP2-CLOSE §3.2, L.164-L.175: logarithm of the literal outgoing source Jacobian,
formed from the actual background metric and outgoing radius derivative. -/
noncomputable def coneLogJacobian {uEnd eps Λ vC VC V0 : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0) (a V : ℝ) : ℝ :=
  Real.log ((2*|uEnd|^a/(E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V)))^(eps*(2-eps)))

/-- STRIP2-CLOSE §3.2, L.164-L.175: the actual Raychaudhuri quotient L on the closed
outgoing cone; it is never assigned an isolated uniform bound. -/
noncomputable def coneRayQuotient {uEnd eps Λ vC VC V0 : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0) (V : ℝ) : ℝ :=
  E.radius (uEnd,V)*(partialV E.domain E.phi (uEnd,V))^2/partialV E.domain E.radius (uEnd,V)

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.2): the first derivative of
the actual log Jacobian equals -kappa L, including both closed endpoints. -/
theorem strip2Dt_actualLogJacobianDerivative {uEnd eps Λ vC VC V0 V a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ} (E : NonCollapsingExteriorData D vC VC V0)
    (hV : V ∈ Icc VC V0) :
    HasDerivWithinAt (coneLogJacobian E a) (-eps*(2-eps)*coneRayQuotient E V) (Icc VC V0) V := by
  have hp : 0 <
      (2*|uEnd|^a/(E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V)))^(eps*(2-eps)) := by
    apply Real.rpow_pos_of_pos
    exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr D.ha.ne) _))
      (div_pos (E.solution.2.2.2.2.2.1 _ (E.cone V hV)) (E.dRadius_pos V hV))
  have h := (strip2Dt_actualJacobianDerivative (a := a) E hV).log hp.ne'
  convert h using 1
  · rfl
  · let F := (2*|uEnd|^a/(E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V)))^(eps*(2-eps))
    have hF : F ≠ 0 := hp.ne'
    change -eps*(2-eps)*coneRayQuotient E V =
      (-eps*(2-eps)*F*coneRayQuotient E V)/F
    rw [mul_right_comm (-eps*(2-eps)) F (coneRayQuotient E V),mul_div_cancel_right₀ _ hF]

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.2): differentiating the actual
Raychaudhuri quotient gives the full numerator L' r_V, with its radius
second derivative term. All jets are frozen within-domain partials. -/
theorem strip2Dt_actualRayQuotientDerivative {uEnd eps Λ vC VC V0 V : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ} (E : NonCollapsingExteriorData D vC VC V0)
    (hV : V ∈ Icc VC V0) :
    HasDerivWithinAt (coneRayQuotient E)
      ((partialV E.domain E.radius (uEnd,V)*(partialV E.domain E.phi (uEnd,V))^2+
        2*E.radius (uEnd,V)*partialV E.domain E.phi (uEnd,V)*
          partialV E.domain (partialV E.domain E.phi) (uEnd,V)-
        coneRayQuotient E V*partialV E.domain (partialV E.domain E.radius) (uEnd,V))/
        partialV E.domain E.radius (uEnd,V)) (Icc VC V0) V := by
  have hru : ContDiffOn ℝ 1 (partialV E.domain E.radius) E.domain :=
    contDiffOn_partialV (E.solution.2.2.2.1.of_le (by norm_num)) E.solution.2.1
  have hpu : ContDiffOn ℝ 1 (partialV E.domain E.phi) E.domain :=
    contDiffOn_partialV (E.solution.2.2.2.2.1.of_le (by norm_num)) E.solution.2.1
  have hr := trace_hasDerivWithinAt E.cone
    (E.solution.2.2.2.1.differentiableOn (by norm_num) _ (E.cone V hV))
  have hp := trace_hasDerivWithinAt E.cone
    (hpu.differentiableOn (by norm_num) _ (E.cone V hV))
  have hrv := trace_hasDerivWithinAt E.cone
    (hru.differentiableOn (by norm_num) _ (E.cone V hV))
  convert (hr.mul (hp.pow 2)).div hrv (E.dRadius_pos V hV).ne' using 1
  · rfl
  · dsimp [coneRayQuotient]
    field_simp [(E.dRadius_pos V hV).ne']

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.2): C2 regularity and the
first two derivatives of the actual log Jacobian follow from the source
solutions and Raychaudhuri, without a chart-regularity premise. -/
theorem strip2Dt_actualLogJacobianJets {uEnd eps Λ vC VC V0 a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ} (E : NonCollapsingExteriorData D vC VC V0) :
    ContDiffOn ℝ 2 (coneLogJacobian E a) (Icc VC V0) ∧
    ∀ V ∈ Icc VC V0,
      derivWithin (coneLogJacobian E a) (Icc VC V0) V = -eps*(2-eps)*coneRayQuotient E V ∧
      derivWithin (derivWithin (coneLogJacobian E a) (Icc VC V0)) (Icc VC V0) V =
        -eps*(2-eps)*
        ((partialV E.domain E.radius (uEnd,V)*(partialV E.domain E.phi (uEnd,V))^2+
          2*E.radius (uEnd,V)*partialV E.domain E.phi (uEnd,V)*
            partialV E.domain (partialV E.domain E.phi) (uEnd,V)-
          coneRayQuotient E V*partialV E.domain (partialV E.domain E.radius) (uEnd,V))/
          partialV E.domain E.radius (uEnd,V)) := by
  have hmap : ContDiffOn ℝ 2 (fun x : ℝ => (uEnd,x)) (Icc VC V0) := by fun_prop
  have hO : ContDiffOn ℝ 2 (fun x => E.OmegaSq (uEnd,x)) (Icc VC V0) :=
    (E.solution.2.2.1.of_le (by norm_num)).comp hmap E.cone
  have hr : ContDiffOn ℝ 2 (fun x => partialV E.domain E.radius (uEnd,x)) (Icc VC V0) :=
    (contDiffOn_partialV (E.solution.2.2.2.1.of_le (by norm_num)) E.solution.2.1).comp hmap E.cone
  have hgpos : ∀ x ∈ Icc VC V0, 0 < E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x) :=
    fun x hx => div_pos (E.solution.2.2.2.2.2.1 _ (E.cone x hx)) (E.dRadius_pos x hx)
  have hg := (hO.div hr (fun x hx => (E.dRadius_pos x hx).ne')).log
    (fun x hx => (hgpos x hx).ne')
  have hc : 0 < 2*|uEnd|^a :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr D.ha.ne) _)
  have hH : ContDiffOn ℝ 2 (coneLogJacobian E a) (Icc VC V0) := by
    have hreg : ContDiffOn ℝ 2
        (fun x => eps*(2-eps)*(Real.log (2*|uEnd|^a)-
          Real.log (E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))) (Icc VC V0) :=
      contDiffOn_const.mul (contDiffOn_const.sub hg)
    apply hreg.congr
    intro x hx
    dsimp [coneLogJacobian]
    rw [Real.log_rpow (div_pos hc (hgpos x hx)),Real.log_div hc.ne' (hgpos x hx).ne']
  have heq : EqOn (derivWithin (coneLogJacobian E a) (Icc VC V0))
      (fun x => -eps*(2-eps)*coneRayQuotient E x) (Icc VC V0) := by
    intro x hx
    exact (strip2Dt_actualLogJacobianDerivative E hx).derivWithin (uniqueDiffOn_Icc E.hVCV0 x hx)
  refine ⟨hH,?_⟩
  intro V hV
  refine ⟨heq hV,?_⟩
  rw [derivWithin_congr heq (heq hV)]
  exact ((strip2Dt_actualRayQuotientDerivative E hV).const_mul (-eps*(2-eps))).derivWithin
    (uniqueDiffOn_Icc E.hVCV0 V hV)

end CriticalCollapse.RrChainC
