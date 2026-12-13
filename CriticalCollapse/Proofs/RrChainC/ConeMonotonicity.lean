module

public import CriticalCollapse.Proofs.RrChainC.Jacobian

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set GammaCe Rrx294

/-- Graph node P:region-ii-epsilon-part-2-proposition#tilde-v-comparability
(source Ray V, L.791--795): the actual radius trace is strictly increasing
on the whole outgoing cone interval, including any Region I portion. -/
theorem tildeVComparability_radiusStrictMono {uEnd eps Λ vC VC V0 : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0) :
    StrictMonoOn (fun V => E.radius (uEnd,V)) (Icc VC V0) := by
  have hd := fun (x : ℝ) (hx : x ∈ Icc VC V0) => trace_hasDerivWithinAt E.cone
    (E.solution.2.2.2.1.differentiableOn (by norm_num) _ (E.cone x hx))
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc VC V0)
    (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
    (fun x hx => E.dRadius_pos x (interior_subset hx))

/-- Graph node P:region-ii-epsilon-part-2-proposition#tilde-v-comparability
(source Ray V, L.791--795): nonnegative radius at the left endpoint
propagates along the actual outgoing cone by the positive radius derivative. -/
theorem tildeVComparability_radiusNonneg {uEnd eps Λ vC VC V0 : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0)
    (hr : 0 ≤ E.radius (uEnd,VC)) :
    ∀ V ∈ Icc VC V0, 0 ≤ E.radius (uEnd,V) := by
  intro V hV
  exact hr.trans ((tildeVComparability_radiusStrictMono E).monotoneOn
    ⟨le_rfl,E.hVCV0.le⟩ hV hV.1)

/-- Graph node P:region-ii-epsilon-part-2-proposition#tilde-v-comparability
(source Ray V, L.791--795): the actual quotient lapse increases along
the full nonnegative-radius outgoing cone. No supplier-domain identity
is used. -/
theorem tildeVComparability_gammaMonotone {uEnd eps Λ vC VC V0 : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0)
    (hr : 0 ≤ E.radius (uEnd,VC)) :
    MonotoneOn (fun V => E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V))
      (Icc VC V0) := by
  have hd := fun (x : ℝ) (hx : x ∈ Icc VC V0) =>
    solution_logGamma_derivative E.solution E.cone E.dRadius_pos hx
  have hrall := tildeVComparability_radiusNonneg E hr
  have hlog : MonotoneOn
      (fun V => Real.log (E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V)))
      (Icc VC V0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc VC V0)
      (fun x hx => (hd x hx).continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
    intro x hx
    exact div_nonneg (mul_nonneg (hrall x (interior_subset hx)) (sq_nonneg _))
      (E.dRadius_pos x (interior_subset hx)).le
  intro x hx y hy hxy
  have hp := fun z hz => div_pos (E.solution.2.2.2.2.2.1 _ (E.cone z hz)) (E.dRadius_pos z hz)
  exact (Real.log_le_log_iff (hp x hx) (hp y hy)).mp (hlog hx hy hxy)

/-- Graph node P:region-ii-epsilon-part-2-proposition#tilde-v-comparability
(source L.2686): Raychaudhuri makes the literal first Jacobian antitone
on the full actual cone. The radius sign is required only at its left
endpoint and is propagated inside the proof. -/
theorem tildeVComparability_jacobianAntitone {uEnd eps Λ vC VC V0 a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0)
    (hr : 0 ≤ E.radius (uEnd,VC)) (heps : 0 ≤ eps) (heps2 : eps ≤ 2) :
    AntitoneOn (fun V =>
      (2*|uEnd|^a/(E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V)))^(eps*(2-eps)))
      (Icc VC V0) := by
  have hd := fun (x : ℝ) (hx : x ∈ Icc VC V0) =>
    strip2Dt_actualJacobianDerivative (a := a) E hx
  have hrall := tildeVComparability_radiusNonneg E hr
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc VC V0)
    (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
  intro x hx
  have hq : 0 ≤ E.radius (uEnd,x)*(partialV E.domain E.phi (uEnd,x))^2/
      partialV E.domain E.radius (uEnd,x) :=
    div_nonneg (mul_nonneg (hrall x (interior_subset hx)) (sq_nonneg _))
      (E.dRadius_pos x (interior_subset hx)).le
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr heps) (sub_nonneg.mpr heps2))
      (Real.rpow_nonneg
        (div_nonneg (by positivity) (div_nonneg
          (E.solution.2.2.2.2.2.1 _ (E.cone x (interior_subset hx))).le
          (E.dRadius_pos x (interior_subset hx)).le)) _)) hq

end CriticalCollapse.RrChainC
