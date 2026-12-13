module

public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.RiiOwnerB.CenterRestriction
public import CriticalCollapse.Proofs.LocRi191.RegionGeometry

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set GammaCe

/-- RR-F1-T2 (RR-F1-DOWNSTREAM T2 and RR-64A-CLOSE §1.3).
The background part of the Region I curve data can be restricted
to a smaller background domain containing the cone. The perturbed
solution and its domain agree exactly, and the background cone
derivative defining the chart anomaly is preserved. -/
theorem rrF1T2_restrictCurveBackground {a b eps Λ : ℝ}
    (D : NonCollapsingSolutionData a b eps Λ) {S : Set (ℝ × ℝ)} {F : ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hSD : S ⊆ D.domain)
    (hCone : ∀ w ∈ Icc a b, (a,w) ∈ S)
    (hCenter : HasCenterData D.domain F D.OmegaSq D.radius D.phi) :
    ∃ E : NonCollapsingSolutionData a b eps Λ,
      E.domain = S ∧ E.domainEps = D.domainEps ∧
      E.OmegaSq = D.OmegaSq ∧ E.radius = D.radius ∧ E.phi = D.phi ∧
      E.OmegaEpsSq = D.OmegaEpsSq ∧ E.radiusEps = D.radiusEps ∧ E.phiEps = D.phiEps ∧
      HasCenterData E.domain F E.OmegaSq E.radius E.phi ∧
      EqOn (fun w => partialV E.domain E.radius (a,w))
        (fun w => partialV D.domain D.radius (a,w)) (Icc a b) := by
  have hR := D.solution.2.2.2.1.differentiableOn (by norm_num)
  have hJets (w : ℝ) (hw : w ∈ Icc a b) :
      partialV S D.radius (a,w) = partialV D.domain D.radius (a,w) :=
    Model2.partialV_subset hSD hS (hCone w hw) (hR (a,w) (D.cone w hw))
  let E : NonCollapsingSolutionData a b eps Λ := { D with
    domain := S
    solution := Model2.isDoubleNullSolution_mono D.solution hSD hS
    cone := hCone
    dRadius_pos := fun w hw => (hJets w hw).symm ▸ D.dRadius_pos w hw
    dRadius_vertex := (hJets a ⟨le_rfl,D.hab.le⟩).trans D.dRadius_vertex }
  refine ⟨E,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,hJets⟩
  exact RiiOwnerB.centerData_restrict (LocRi191.gtContU_solution_two D.solution) hS hSD hCenter

end CriticalCollapse.RrChainC
