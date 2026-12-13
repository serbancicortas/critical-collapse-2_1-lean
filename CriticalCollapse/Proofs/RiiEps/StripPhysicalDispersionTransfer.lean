module

public import CriticalCollapse.Proofs.RiiEps.StripApproximateRechart
public import CriticalCollapse.Proofs.RiiEps.SourceDataWidth
public import CriticalCollapse.Proofs.RrChainD.GChartSolution

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36 BondiConv2 GammaCe Rrx294 RrChainC RrChainD

/-- RIIE2-M (L.2655–2657 and L.2676–2677). The two physical dispersion
rows stated with prescribed outgoing data are the rows for the model
defined from the actual physical strip fields. The outgoing derivatives
are identified on the closed edge by the radius trace. -/
theorem strip_physical_dispersion_transfer {uIn uEnd eps L vC VC V0 a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps L}
    (E : NonCollapsingExteriorData D vC VC V0)
    (hu : uIn ≤ uEnd) (hVC : VC < 0) (hV0 : 0 ≤ V0)
    {O r : ℝ × ℝ → ℝ}
    (hr : DifferentiableOn ℝ r (strip uIn uEnd VC))
    (hTrace : ∀ V ∈ Icc VC 0, O (uEnd,V) = E.OmegaEpsSq (uEnd,V) ∧
      r (uEnd,V) = E.radiusEps (uEnd,V)) :
    let Q := strip uIn uEnd VC
    let g := bondiGamma Q O r
    let R := partialV Q r
    let gEnd := fun V => E.OmegaEpsSq (uEnd,V)/partialV E.domainEps E.radiusEps (uEnd,V)
    let rVEnd := fun V => partialV E.domain E.radius (uEnd,V)
    ∀ p ∈ Q,
      |(|p.1|^a/g p)-(|p.1|^a/gammaApprox L a uEnd g p)| =
        |(|p.1|^a/g p)-stripInvGammaWeight L a uEnd gEnd p| ∧
      radiusVApprox L a uEnd g R p = stripDvRA L a uEnd gEnd rVEnd p := by
  intro Q g R gEnd rVEnd p hp
  have hsub : Icc VC 0 ⊆ Icc VC V0 := Icc_subset_Icc le_rfl hV0
  have htrace (V : ℝ) (hV : V ∈ Icc VC 0) :
      r (uEnd,V) = E.radius (uEnd,V) :=
    (hTrace V hV).2.trans (E.radius_data V (hsub hV))
  have htraceO : O (uEnd,p.2) = gEnd p.2 * rVEnd p.2 / 1 := by
    rw [(hTrace _ hp.2).1]
    dsimp only [gEnd,rVEnd]
    rw [E.dRadius_eq (hsub hp.2),
      div_mul_cancel₀ _ (E.dRadius_pos _ (hsub hp.2)).ne',div_one]
  have hpneg : p.1 < 0 := hp.1.2.trans_lt D.ha
  have hU : 0 < |p.1|^a := Real.rpow_pos_of_pos (abs_pos.mpr hpneg.ne) _
  obtain ⟨hg,hR⟩ := strip_approximate_rechart (a := a) (L := L) (w := id) (D := Q)
    hVC hp.2 (hasDerivAt_id p.2).hasDerivWithinAt (by norm_num)
    (fun V hV => ⟨⟨hu,le_rfl⟩,hV⟩) (fun V hV => E.cone V (hsub hV)) hr
    (E.solution.2.2.2.1.differentiableOn (by norm_num)) htrace htraceO
    (E.dRadius_pos _ (hsub hp.2)) hpneg
  rcases p with ⟨u,V⟩
  change gammaApprox L a uEnd g (u,V) = stripGammaA L a uEnd gEnd (u,V) at hg
  change radiusVApprox L a uEnd g R (u,V) =
    stripDvRA L a uEnd gEnd rVEnd (u,V) / 1 at hR
  refine ⟨?_,by simpa only [div_one] using hR⟩
  rw [hg,stripGammaA,div_div_eq_mul_div,mul_div_cancel_left₀ _ hU.ne']

end CriticalCollapse.RiiEps
