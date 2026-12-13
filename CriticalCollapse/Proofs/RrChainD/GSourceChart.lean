module

public import CriticalCollapse.Proofs.RrChainC.DTActual
public import CriticalCollapse.Proofs.RrChainB.ChartInverse

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set GammaCe RrChainB RrChainC Rrx294 DoubleNull

/-- Graph nodes STRIP2-G and STRIP2-J, qualitative chart step
(STRIP2J-CLOSE section 2.1(2), source L.2686): the actual log Jacobian
is jointly supplied by the C3 lapse and C4 radius on the whole closed
outgoing interval. No derivative of the Jacobian is a hypothesis. -/
theorem strip2G_actualLogJacobianC3 {uEnd eps Λ vC VC V0 a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0) :
    ContDiffOn ℝ 3 (coneLogJacobian E a) (Icc VC V0) := by
  have hmap : ContDiffOn ℝ 3 (fun x : ℝ => (uEnd,x)) (Icc VC V0) := by fun_prop
  have hO := E.solution.2.2.1.comp hmap E.cone
  have hr : ContDiffOn ℝ 3 (fun x => partialV E.domain E.radius (uEnd,x))
      (Icc VC V0) :=
    (contDiffOn_partialV (n := 3)
      (by convert E.solution.2.2.2.1 using 1; norm_num) E.solution.2.1).comp hmap E.cone
  have hgpos : ∀ x ∈ Icc VC V0,
      0 < E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x) :=
    fun x hx => div_pos (E.solution.2.2.2.2.2.1 _ (E.cone x hx)) (E.dRadius_pos x hx)
  have hg := (hO.div hr (fun x hx => (E.dRadius_pos x hx).ne')).log
    (fun x hx => (hgpos x hx).ne')
  have hc : 0 < 2*|uEnd|^a := by
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr D.ha.ne) _)
  apply (contDiffOn_const.mul (contDiffOn_const.sub hg)).congr
  intro x hx
  dsimp [coneLogJacobian]
  rw [Real.log_rpow (div_pos hc (hgpos x hx)),
    Real.log_div hc.ne' (hgpos x hx).ne']

/-- Graph nodes STRIP2-G and STRIP2-J, source L.2686: the literal
zero-normalized coordinate equals the integral chart used by the proved
inverse-function theorem on the full negative closed cone interval. -/
theorem strip2G_actualChart_eq_integral {uEnd eps Λ vC VC V0 a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0) (hV0 : 0 ≤ V0) :
    EqOn (tildeV eps a |uEnd|
      (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))
      (renormalizedV (coneLogJacobian E a) 0) (Icc VC 0) := by
  intro V hV
  dsimp [tildeV,renormalizedV]
  rw [zero_add]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_ge hV.2] at hx
  have hxE : x ∈ Icc VC V0 := ⟨hV.1.trans hx.1,hx.2.trans hV0⟩
  have hp : 0 < (2*|uEnd|^a/
      (E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))^(eps*(2-eps)) :=
    Real.rpow_pos_of_pos
      (div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr D.ha.ne) _))
        (div_pos (E.solution.2.2.2.2.2.1 _ (E.cone x hxE)) (E.dRadius_pos x hxE))) _
  exact (Real.exp_log hp).symm

/-- Graph nodes STRIP2-G and STRIP2-J, closed chart regularity
(STRIP2J-CLOSE section 2.1(2)): the actual zero-normalized w coordinate
is a C4 increasing diffeomorphism onto its exact closed image, including
the seam and zero endpoint. Its inverse is the canonical invFunOn. -/
theorem strip2G_actualChartC4 {uEnd eps Λ vC VC V0 a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0) (hVC : VC < 0) (hV0 : 0 ≤ V0) :
    let w := tildeV eps a |uEnd|
      (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x))
    IsIncrDiffeoOn 4 w (Function.invFunOn w (Icc VC 0))
      (Icc VC 0) (Icc (w VC) 0) := by
  intro w
  have hH := (strip2G_actualLogJacobianC3 (a := a) E).mono
    (Icc_subset_Icc le_rfl hV0)
  have heq := strip2G_actualChart_eq_integral (a := a) E hV0
  have hw : ContDiffOn ℝ 4 w (Icc VC 0) :=
    (rrF1ChDef_Ck hVC 3 hH).congr heq
  have hd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show (Icc VC 0).Nontrivial from
      ⟨VC,⟨le_rfl,hVC.le⟩,0,⟨hVC.le,le_rfl⟩,hVC.ne⟩) hw (by norm_num)
    (fun x hx => by
      rw [derivWithin_congr heq (heq hx),
        (rrF1ChDef_hasDerivWithinAt hH.continuousOn hx).derivWithin
          (uniqueDiffOn_Icc hVC x hx)]
      exact Real.exp_pos _)
  have himage := hw.continuousOn.image_Icc_of_monotoneOn hVC.le hd.strictMonoOn.monotoneOn
  have hw0 : w 0 = 0 := by simp [w,tildeV]
  rw [hw0] at himage
  rwa [himage] at hd

/-- Graph nodes STRIP2-G and STRIP2-J, source L.2686: the derivative
of the actual inverse chart equals the exact reciprocal Jacobian at all
points of its closed image. -/
theorem strip2G_actualInverseDerivative {uEnd eps Λ vC VC V0 a y : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0) (hVC : VC < 0) (hV0 : 0 ≤ V0) :
    let w := tildeV eps a |uEnd|
      (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x))
    let fi := Function.invFunOn w (Icc VC 0)
    y ∈ Icc (w VC) 0 →
      derivWithin fi (Icc (w VC) 0) y = Real.exp (-coneLogJacobian E a (fi y)) := by
  intro w fi hy
  have hd := strip2G_actualChartC4 (a := a) E hVC hV0
  have heq := strip2G_actualChart_eq_integral (a := a) E hV0
  have hH := (strip2G_actualLogJacobianC3 (a := a) E).continuousOn.mono
    (Icc_subset_Icc le_rfl hV0)
  rw [hd.derivWithin_inv_eq (by norm_num) hy,
    derivWithin_congr heq (heq (hd.mapsTo_inv hy)),
    (rrF1ChDef_hasDerivWithinAt hH (hd.mapsTo_inv hy)).derivWithin
      (uniqueDiffOn_Icc hVC _ (hd.mapsTo_inv hy)),Real.exp_neg]

end CriticalCollapse.RrChainD
