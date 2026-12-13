module

public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set B0 GammaCe

/-- STRIP2-B (STRIP2-CLOSE §§2.1–2.2, Definition 6.1).
The two prescribed cone traces agree in the physical chart at every
negative overlap point. The positive lapse matching on the full overlap
follows from the two integrated Raychaudhuri identities and the actual
radius derivative transformation. -/
theorem strip2B_prescribedConeOverlap {n : ℕ} (hn : 1 ≤ n)
    {a eps Λ VC V0 : ℝ} (hV0 : 0 ≤ V0)
    {D : NonCollapsingInteriorData a eps Λ}
    (E : NonCollapsingExteriorData D (inverseOutgoingChart n VC) VC V0)
    (hR : ∀ V ∈ Ico VC 0, E.radius (a,V) = D.radius (a,inverseOutgoingChart n V))
    (hP : ∀ V ∈ Ico VC 0, E.phi (a,V) = D.phi (a,inverseOutgoingChart n V))
    (hO : ∀ V ∈ Ico VC 0, E.OmegaSq (a,V) =
      outgoingJacobian n V * D.OmegaSq (a,inverseOutgoingChart n V)) :
    ∀ V ∈ Ico VC 0,
      E.radiusEps (a,V) = D.radiusEps (a,inverseOutgoingChart n V) ∧
      E.phiEps (a,V) = D.phiEps (a,inverseOutgoingChart n V) ∧
      E.OmegaEpsSq (a,V) = outgoingJacobian n V * D.OmegaEpsSq (a,inverseOutgoingChart n V) := by
  have hMap (V : ℝ) (hV : V ∈ Ico VC 0) : inverseOutgoingChart n V ∈ Ico a 0 := by
    have hq := pow_le_pow_left₀ (neg_nonneg.mpr hV.2.le) (neg_le_neg hV.1) (2*n)
    exact ⟨E.hvC.1.trans (neg_le_neg hq),
      neg_neg_of_pos (pow_pos (neg_pos.mpr hV.2) _)⟩
  have hSub : Ico VC 0 ⊆ Icc VC V0 := fun V hV => ⟨hV.1,hV.2.le.trans hV0⟩
  have hRE (V : ℝ) (hV : V ∈ Ico VC 0) :
      E.radiusEps (a,V) = D.radiusEps (a,inverseOutgoingChart n V) := by
    rw [E.radius_data V (hSub hV),hR V hV,D.radius_data _ (hMap V hV)]
  intro V hV
  let v := inverseOutgoingChart n V
  let J := outgoingJacobian n V
  have hv := hMap V hV
  have hJ := outgoingJacobian_pos hn hV.2
  have hVm : V < V/2 := by linarith only [hV.2]
  have hSeg (w : ℝ) (hw : w ∈ Icc V (V/2)) : w ∈ Ico VC 0 :=
    ⟨hV.1.trans hw.1, hw.2.trans_lt (by linarith only [hV.2])⟩
  have hDer : partialV E.domain E.radius (a,V) = J * partialV D.domain D.radius (a,v) :=
    partialV_chart_change hVm
      (fun w hw => D.cone _ (hMap w (hSeg w hw)))
      (fun w hw => E.cone w (hSub (hSeg w hw)))
      (D.solution.2.2.2.1.differentiableOn (by norm_num) _ (D.cone _ hv))
      (E.solution.2.2.2.1.differentiableOn (by norm_num) _ (E.cone V (hSub hV)))
      (inverseOutgoingChart_hasDerivAt n V) (fun w hw => hR w (hSeg w hw))
  have hDerE : partialV E.domainEps E.radiusEps (a,V) =
      J * partialV D.domainEps D.radiusEps (a,v) :=
    partialV_chart_change hVm
      (fun w hw => D.coneEps _ (hMap w (hSeg w hw)))
      (fun w hw => E.coneEps w (hSub (hSeg w hw)))
      (D.solutionEps.2.2.2.1.differentiableOn (by norm_num) _ (D.coneEps _ hv))
      (E.solutionEps.2.2.2.1.differentiableOn (by norm_num) _ (E.coneEps V (hSub hV)))
      (inverseOutgoingChart_hasDerivAt n V) (fun w hw => hRE w (hSeg w hw))
  have hInt := gammaFormulaOnCEps_interior D hv
  have hExt := gammaFormulaOnCEps_exterior E V (hSub hV)
  have hGamma : Real.log (E.OmegaEpsSq (a,V) / (J * partialV D.domainEps D.radiusEps (a,v))) =
      Real.log (D.OmegaEpsSq (a,v) / partialV D.domainEps D.radiusEps (a,v)) := by
    rw [hDerE,hO V hV,hDer,mul_div_mul_left _ _ hJ.ne'] at hExt
    exact hExt.trans hInt.symm
  have hslope : 0 < J * partialV D.domainEps D.radiusEps (a,v) := by
    rw [← hDerE,E.dRadius_eq (hSub hV)]
    exact E.dRadius_pos V (hSub hV)
  have hvSlope : 0 < partialV D.domainEps D.radiusEps (a,v) :=
    pos_of_mul_pos_right hslope hJ.le
  have hEq := Real.log_injOn_pos
    (div_pos (E.solutionEps.2.2.2.2.2.1 _ (E.coneEps V (hSub hV))) hslope)
    (div_pos (D.solutionEps.2.2.2.2.2.1 _ (D.coneEps _ hv)) hvSlope) hGamma
  refine ⟨hRE V hV,?_,?_⟩
  · rw [E.scalar_data V (hSub hV),hP V hV,D.scalar_data _ hv]
  · change E.OmegaEpsSq (a,V) = J * D.OmegaEpsSq (a,v)
    calc
      _ = (D.OmegaEpsSq (a,v) / partialV D.domainEps D.radiusEps (a,v)) *
          (J * partialV D.domainEps D.radiusEps (a,v)) :=
        (div_eq_iff hslope.ne').mp hEq
      _ = _ := by field_simp

end CriticalCollapse.RrChainC
