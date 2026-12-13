module

public import CriticalCollapse.Proofs.RrChainD.GChartEdge

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set GammaCe Rrx294 RrChainB RrChainC DoubleNull

/-- STRIP2-CLOSE §4.1 and arXiv v1 L.2745–2756. In the actual strip chart,
the first radius derivative and squared lapse acquire the same inverse
Jacobian, so the quotient lapse is unchanged. This supplies the exact
conversion of the source Z0 coefficients to the G0 chart. -/
theorem strip2G_actualChartCoefficients {uIn uEnd eps Λ vC VC V0 a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0)
    (hu : uIn < uEnd) (hVC : VC < 0) (hV0 : 0 ≤ V0)
    (hcover : strip2 uIn uEnd VC ⊆ E.domainEps) :
    let w := tildeV eps a |uEnd|
      (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x))
    let fi := Function.invFunOn w (Icc VC 0)
    let Dw := strip2 uIn uEnd (w VC)
    let rw := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
    let Ωw := fun p : ℝ × ℝ => E.OmegaEpsSq (p.1,fi p.2)*
      Real.exp (-coneLogJacobian E a (fi p.2))
    ∀ p ∈ strip2 uIn uEnd VC,
      let q := (p.1,w p.2)
      partialV Dw rw q = Real.exp (-coneLogJacobian E a p.2)*partialV E.domainEps E.radiusEps p ∧
      Ωw q = Real.exp (-coneLogJacobian E a p.2)*E.OmegaEpsSq p ∧
      Ωw q/partialV Dw rw q = E.OmegaEpsSq p/partialV E.domainEps E.radiusEps p := by
  intro w fi Dw rw Ωw p hp q
  have hd : IsIncrDiffeoOn 4 w fi (Icc VC 0) (Icc (w VC) 0) :=
    strip2G_actualChartC4 (a := a) E hVC hV0
  have hw0 : w 0 = 0 := by simp [w,tildeV]
  have hwVC : w VC < 0 := by
    rw [← hw0]
    exact hd.strictMonoOn ⟨le_rfl,hVC.le⟩ ⟨hVC.le,le_rfl⟩ hVC
  have hc (V : ℝ) (hV : V ∈ Icc VC 0) : (p.1,V) ∈ E.domainEps :=
    hcover ⟨hp.1,hp.2.1,hV⟩
  have hcw (y : ℝ) (hy : y ∈ Icc (w VC) 0) : (p.1,y) ∈ Dw := ⟨hp.1,hp.2.1,hy⟩
  have hMap : ContDiffOn ℝ 4 (fun V : ℝ => (p.1,V)) (Icc VC 0) := by fun_prop
  have hR : ContDiffOn ℝ 4 (fun V => E.radiusEps (p.1,V)) (Icc VC 0) :=
    E.solutionEps.2.2.2.1.comp hMap hc
  have hsol := strip2G_actualChartSolution (a := a) E hu hVC hV0 hcover
  have hJ (V : ℝ) (hV : V ∈ Icc VC 0) :
      derivWithin w (Icc VC 0) V = Real.exp (coneLogJacobian E a V) := by
    have h := strip2G_actualChart_eq_integral (a := a) E hV0
    change derivWithin _ _ _ = _
    rw [derivWithin_congr h (h hV)]
    exact (rrF1ChDef_hasDerivWithinAt ((strip2G_actualLogJacobianC3
      (a := a) E).continuousOn.mono (Icc_subset_Icc le_rfl hV0)) hV).derivWithin
        (uniqueDiffOn_Icc hVC _ hV)
  have hTr (V : ℝ) (hV : V ∈ Icc VC 0) :
      rw (p.1,w V) = E.radiusEps (p.1,V) := by
    change E.radiusEps (p.1,fi (w V)) = _
    have hi : fi (w V) = V := hd.leftInvOn hV
    rw [hi]
  have hRv := strip2G_chartEdgeJets (by norm_num : 1 ≤ 4) hwVC hd hJ hsol.1.2.1
    hR hsol.2.2.2 hcw hTr (by norm_num : 1 ≤ 4) p.2 hp.2.2
  have htrace : derivWithin (fun V => E.radiusEps (p.1,V)) (Icc VC 0) p.2 =
      partialV E.domainEps E.radiusEps p := by
    have hbase := (trace_hasDerivWithinAt hc
      (E.solutionEps.2.2.2.1.differentiableOn (by norm_num) _ (hc p.2 hp.2.2))).derivWithin
        (uniqueDiffOn_Icc hVC _ hp.2.2)
    simpa only [Prod.mk.eta] using hbase
  have hr : partialV Dw rw q =
      Real.exp (-coneLogJacobian E a p.2)*partialV E.domainEps E.radiusEps p := by
    change partialV Dw rw q =
      Real.exp (-coneLogJacobian E a p.2)*
        derivWithin (fun V => E.radiusEps (p.1,V)) (Icc VC 0) p.2 at hRv
    exact hRv.trans (congrArg (fun x => Real.exp (-coneLogJacobian E a p.2)*x) htrace)
  have hl : Ωw q = Real.exp (-coneLogJacobian E a p.2)*E.OmegaEpsSq p := by
    change E.OmegaEpsSq (p.1,fi (w p.2))*Real.exp (-coneLogJacobian E a (fi (w p.2))) = _
    have hi : fi (w p.2) = p.2 := hd.leftInvOn hp.2.2
    rw [hi,Prod.mk.eta,mul_comm]
  exact ⟨hr,hl,by rw [hr,hl,mul_div_mul_left _ _ (Real.exp_pos _).ne']⟩

end CriticalCollapse.RrChainD
