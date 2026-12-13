module

public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set GammaCe

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.1–2.2): equality of the
physical prescribed traces identifies the actual mixed-development
radius slope, gamma seed and outgoing scalar derivative. The comparison
uses a nondegenerate common cone interval, so includes both endpoints. -/
theorem strip2B_outgoingIdentification {uEnd eps Λ vC VC V0 : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0) (hVC : VC < 0) (hV0 : 0 ≤ V0)
    {S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ S Ω r φ)
    (hCone : ∀ V ∈ Icc VC 0, (uEnd,V) ∈ S)
    (hTrace : ∀ V ∈ Icc VC 0,
      Ω (uEnd,V) = E.OmegaEpsSq (uEnd,V) ∧
      r (uEnd,V) = E.radiusEps (uEnd,V) ∧ φ (uEnd,V) = E.phiEps (uEnd,V)) :
    let gEnd := fun V => E.OmegaEpsSq (uEnd,V)/
      partialV E.domainEps E.radiusEps (uEnd,V)
    let rVEnd := fun V => partialV E.domain E.radius (uEnd,V)
    ∀ V ∈ Icc VC 0, 0 < rVEnd V ∧
      gEnd V = Ω (uEnd,V)/partialV S r (uEnd,V) ∧
      rVEnd V = partialV S r (uEnd,V) ∧
      partialV S φ (uEnd,V) = partialV E.domainEps E.phiEps (uEnd,V) := by
  intro gEnd rVEnd V hV
  have hSub := Icc_subset_Icc (a₁ := VC) (b₁ := (0 : ℝ)) le_rfl hV0
  have hConeE : ∀ V ∈ Icc VC 0, (uEnd,V) ∈ E.domainEps := fun V hV => E.coneEps V (hSub hV)
  have hr : partialV S r (uEnd,V) = partialV E.domainEps E.radiusEps (uEnd,V) := by
    simpa only [one_mul] using partialV_eq_of_scaled_cone_data (c := 1) hVC hConeE hCone
      (E.solutionEps.2.2.2.1.differentiableOn (by norm_num))
      (hSol.2.2.2.1.differentiableOn (by norm_num))
      (fun V hV => by simpa only [one_mul] using (hTrace V hV).2.1) hV
  have hphi : partialV S φ (uEnd,V) = partialV E.domainEps E.phiEps (uEnd,V) := by
    simpa only [one_mul] using partialV_eq_of_scaled_cone_data (c := 1) hVC hConeE hCone
      (E.solutionEps.2.2.2.2.1.differentiableOn (by norm_num))
      (hSol.2.2.2.2.1.differentiableOn (by norm_num))
      (fun V hV => by simpa only [one_mul] using (hTrace V hV).2.2) hV
  refine ⟨E.dRadius_pos V (hSub hV),?_,(hr.trans (E.dRadius_eq (hSub hV))).symm,hphi⟩
  rw [(hTrace V hV).1,hr]

end CriticalCollapse.RrChainC
