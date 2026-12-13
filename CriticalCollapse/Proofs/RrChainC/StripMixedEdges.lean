module

public import CriticalCollapse.Proofs.RrChainC.StripPhysicalDatum
public import CriticalCollapse.Proofs.RrChainC.StripFirstStripBridge
public import CriticalCollapse.Proofs.RrChainC.ZeroOrderSourceGeometry
public import CriticalCollapse.Proofs.RrChainA.ClippedInitial

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set B0 BnChainA DoubleNull Elem GammaCe Gcc258 Geom LocRi191 NCData Rrx294 RrChainA

/-- STRIP2-B (STRIP2-CLOSE §2.10). In the maximal development of the
prescribed common datum, the closed original-coordinate solution up to
the seam fixes the known part of the domain and all four physical
incoming reads. The outgoing trace follows from the same prescription.
The incoming derivatives are restricted to the actual first strip. -/
theorem strip2B_prescribedMixedEdges {n : ℕ} (hn : 4 ≤ n)
    {Λ c eps uIn vStar V0 : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hce : cEps c eps ≠ 0)
    (hEnd : uIn ≤ uEps eps)
    (hSmall : curveCoeffEps c Λ eps*|uIn|^((cEps c eps)^2+1) < 1)
    (hv : epsilonSeam c Λ eps < vStar) (hStar : vStar < 0) (hV0 : 0 ≤ V0)
    (I : NonCollapsingInteriorData (uEps eps) eps Λ) :
    let t := uEps eps
    let v := epsilonSeam c Λ eps
    let V := epsilonVSeam n c Λ eps
    ∀ (E : NonCollapsingExteriorData I v V V0),
    (∀ w ∈ Ico V 0, E.radius (t,w) = I.radius (t,inverseOutgoingChart n w)) →
    (∀ w ∈ Ico V 0, E.phi (t,w) = I.phi (t,inverseOutgoingChart n w)) →
    (∀ w ∈ Ico V 0, E.OmegaSq (t,w) = outgoingJacobian n w * I.OmegaSq (t,inverseOutgoingChart n w)) →
    ∃ R P G : ℝ → ℝ,
      (∀ w ∈ Ico (b0VGamma n t) 0,
        R w = I.radiusEps (t,inverseOutgoingChart n w) ∧
        P w = I.phiEps (t,inverseOutgoingChart n w) ∧
        G w = outgoingJacobian n w * I.OmegaEpsSq (t,inverseOutgoingChart n w)) ∧
      (∀ w ∈ Icc V V0,
        R w = E.radiusEps (t,w) ∧ P w = E.phiEps (t,w) ∧ G w = E.OmegaEpsSq (t,w)) ∧
      let H := bnc01CommonCoordinate n vStar
      let F := Function.invFunOn H (Icc (b0VGamma n t) V0)
      let X := H V0
      let XL := fun x => (R (F x), Real.log (derivWithin F (Icc t X) x * G (F x)), P (F x))
      let a := fun s => -((1-eps)*b0c n)*Real.log (-s)
      let Q := kM uIn t v
      let S := firstStrip c Λ uIn eps
      ∀ {η : ℝ} {Ωc rc φc : ℝ × ℝ → ℝ},
      MixedData 3 Λ uIn t X η a XL Ωc rc φc →
      ∀ (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
        (fun p => Real.exp (mixedDatum t a XL p).2.1)
        (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2)),
      IsMaximalBackwardDevelopment d →
      IsDoubleNullSolution 3 Λ Q I.OmegaEpsSq I.radiusEps I.phiEps →
      HasCenterData Q a I.OmegaEpsSq I.radiusEps I.phiEps →
      UniqueDiffOn ℝ S →
      let K := fun p : ℝ × ℝ => (p.1,H p.2)
      let D := strip2 uIn t V ∩ K ⁻¹' d.domain
      let Ω := fun p => d.lapse (K p)*derivWithin H (Icc V 0) p.2
      let r := d.radius ∘ K
      let φ := d.scalar ∘ K
      t < H V ∧ H 0 ≤ X ∧
      IsIncrDiffeoOn 4 H (Function.invFunOn H (Icc V 0)) (Icc V 0) (Icc (H V) (H 0)) ∧
      (kM uIn t X ∩ {p : ℝ × ℝ | p.2 ≤ H V}) ⊆ d.domain ∧
      (∀ w ∈ Icc V 0, Ω (t,w) = E.OmegaEpsSq (t,w) ∧
        r (t,w) = E.radiusEps (t,w) ∧ φ (t,w) = E.phiEps (t,w)) ∧
      (∀ u ∈ Icc uIn t, r (u,V) = I.radiusEps (u,v) ∧
        partialU D r (u,V) = partialU S I.radiusEps (u,v) ∧
        partialU D φ (u,V) = partialU S I.phiEps (u,v) ∧
        Ω (u,V)/partialV D r (u,V) = I.OmegaEpsSq (u,v)/partialV S I.radiusEps (u,v)) := by
  intro t v V E hR hP hG
  have hn1 : 1 ≤ n := by omega
  obtain ⟨htv,hInitial⟩ := r63b3_mixedData_le_regionIEps hEnd (uEps_neg he) hΛ hce hSmall
  have hv0 := hv.trans hStar
  have hV : V < 0 := b0Vchart_neg hv0
  have hInverse : inverseOutgoingChart n V = v := bnc01_power_inverse hn1 hv0
  let E' : NonCollapsingExteriorData I (inverseOutgoingChart n V) V V0 := {
    toExteriorSolutionFields := E.toExteriorSolutionFields
    hvC := hInverse.symm ▸ E.hvC
    jacobian := E.jacobian
    jacobian_pos := E.jacobian_pos
    matchOmega := by rw [hInverse]; exact E.matchOmega
    matchOmegaEps := by rw [hInverse]; exact E.matchOmegaEps
    matchRadius := by rw [hInverse]; exact E.matchRadius
    matchRadiusEps := by rw [hInverse]; exact E.matchRadiusEps }
  obtain ⟨R,P,G,hInterior,hExterior,hOutgoing⟩ :=
    strip2B_physicalDatum hn1 htv hv.le hStar hV0 I E' hR hP hG
  refine ⟨R,P,G,hInterior,hExterior,?_⟩
  intro H F X XL a Q S η Ωc rc φc hData d hMax hQ hCentre hS K D Ω r φ
  have hHV : H V = v := bnc01_common_centre hn1 hStar hv.le
  have hHtop : H 0 ≤ X := (bnc01_common_smooth hn1 hStar).2.1.monotone hV0
  obtain ⟨hKnown,hSeam⟩ := strip2B_firstStripBridge hn hΛ htv hv hStar hV0 I
    hInterior hData d hMax hQ hCentre
  have hSQ : S ⊆ Q := by
    intro p hp
    have hDiag : (p.1,p.1) ∈ dataM uIn t v := Or.inl ⟨rfl,hp.1.1,hp.1.2.1⟩
    exact ⟨hp.1.1,hp.1.2.1,(hInitial hDiag).2.2.2.trans hp.1.2.2.1,hp.2⟩
  refine ⟨hHV.symm ▸ htv,hHtop,(bnc01_common_compact_charts hn1 hStar hV).1,
    hKnown,hOutgoing d,?_⟩
  intro u hu
  have hp : (u,v) ∈ S := strip2Z0_incomingInFirstStrip hΛ hce he hu
  obtain ⟨_,hr,hru,hpu,_,hγ⟩ := hSeam u hu
  have hrDiff := hQ.2.2.2.1.differentiableOn (by norm_num) _ (hSQ hp)
  have hφDiff := hQ.2.2.2.2.1.differentiableOn (by norm_num) _ (hSQ hp)
  rw [Model2.partialU_subset hSQ hS hp hrDiff, Model2.partialU_subset hSQ hS hp hφDiff,
    Model2.partialV_subset hSQ hS hp hrDiff]
  exact ⟨hr,hru,hpu,hγ⟩

end CriticalCollapse.RrChainC
