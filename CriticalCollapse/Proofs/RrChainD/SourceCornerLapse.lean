module

public import CriticalCollapse.Proofs.RrChainD.OutgoingTraceUniqueness

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set GammaCe

/-- STRIP2-G source preparation (Definition 6.1, L.2303–2328).
The radius and scaled scalar on the negative outgoing segment,
together with centre normalization, determine the lapse at the
epsilon seam. The exterior value is then the same lapse multiplied
by the prescribed forward Jacobian. -/
theorem strip2G_outgoingCorner_fromPrescribedNegativeTrace
    {Λ t eps v V V0 : ℝ} {D : Set (ℝ × ℝ)} {O R F : ℝ × ℝ → ℝ}
    (I : NonCollapsingInteriorData t eps Λ)
    (E : NonCollapsingExteriorData I v V V0)
    (htv : t < v) (hV : V < 0) {ξ : ℝ → ℝ}
    (hξe : ξ V = v)
    (hξ : HasDerivAt ξ E.jacobian V)
    (hSol : IsDoubleNullSolution 3 Λ D O R F)
    (hCone : ∀ w ∈ Icc t v, (t,w) ∈ D)
    (hRadius : ∀ w ∈ Icc t v, R (t,w) = I.radius (t,w))
    (hScalar : ∀ w ∈ Icc t v, F (t,w) = (1-eps)*I.phi (t,w))
    (hVertex : O (t,t) = 1) :
    O (t,ξ V)*derivWithin ξ (Icc V 0) V = E.OmegaEpsSq (t,V) := by
  have hSub : Icc t v ⊆ Ico t 0 := fun _ hw => ⟨hw.1,hw.2.trans_lt E.hvC.2⟩
  have hIC (w : ℝ) (hw : w ∈ Icc t v) : (t,w) ∈ I.domain :=
    I.cone w (hSub hw)
  have hIE (w : ℝ) (hw : w ∈ Icc t v) : (t,w) ∈ I.domainEps :=
    I.coneEps w (hSub hw)
  have hRadE (w : ℝ) (hw : w ∈ Icc t v) : R (t,w) = I.radiusEps (t,w) :=
    (hRadius w hw).trans (I.radius_data w (hSub hw)).symm
  have hPhiE (w : ℝ) (hw : w ∈ Icc t v) : F (t,w) = I.phiEps (t,w) :=
    (hScalar w hw).trans (I.scalar_data w (hSub hw)).symm
  have hPos (w : ℝ) (hw : w ∈ Icc t v) :
      0 < partialV I.domainEps I.radiusEps (t,w) := by
    have hEq := partialV_eq_of_scaled_cone_data htv hIC hIE
      (I.solution.2.2.2.1.differentiableOn (by norm_num))
      (I.solutionEps.2.2.2.1.differentiableOn (by norm_num)) (c := 1)
      (fun s hs => by simpa only [one_mul] using I.radius_data s (hSub hs)) hw
    rw [hEq,one_mul]
    exact I.dRadius_pos w (hSub hw)
  have hLapse := strip2G_outgoingLapse_unique htv hSol I.solutionEps hCone hIE
    hRadE hPhiE hPos (hVertex.trans I.OmegaEps_vertex.symm) v ⟨htv.le,le_rfl⟩
  rw [hξe,hLapse,hξ.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hV V ⟨le_rfl,hV.le⟩),E.matchOmegaEps,mul_comm]

end CriticalCollapse.RrChainD
