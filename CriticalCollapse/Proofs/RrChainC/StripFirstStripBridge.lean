module

public import CriticalCollapse.Proofs.RrChainC.StripInitialCoverage
public import CriticalCollapse.Proofs.RrChainC.StripPhysicalSeam
public import CriticalCollapse.Proofs.RrChainC.StripPrescribedFirstStrip

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set B0 Elem BnChainA GammaCe Gcc258 Geom LocRi191 Rrx294

/-- STRIP2-CLOSE §2.10. Identify the original epsilon solution through
the closed seam in the maximal development of the Def. 6.1 data.
The known region for the mixed bootstrap and its physical seam reads
follow from the same closed original-coordinate solution. -/
theorem strip2B_firstStripBridge {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn uEnd eps v vStar V0 η : ℝ} (hΛ : Λ < 0)
    (huv : uEnd < v) (hv : v < vStar) (hStar : vStar < 0) (hV0 : 0 ≤ V0)
    (D : NonCollapsingInteriorData uEnd eps Λ) {R P G : ℝ → ℝ}
    (hTrace : ∀ V ∈ Ico (b0VGamma n uEnd) 0,
      R V = D.radiusEps (uEnd,inverseOutgoingChart n V) ∧
      P V = D.phiEps (uEnd,inverseOutgoingChart n V) ∧
      G V = outgoingJacobian n V * D.OmegaEpsSq (uEnd,inverseOutgoingChart n V)) :
    let H := bnc01CommonCoordinate n vStar
    let F := Function.invFunOn H (Icc (b0VGamma n uEnd) V0)
    let X := H V0
    let Xi := Icc uEnd X
    let XL := fun t => (R (F t),Real.log (derivWithin F Xi t * G (F t)),P (F t))
    let a := fun t => -((1-eps)*b0c n)*Real.log (-t)
    let Q := kM uIn uEnd v
    ∀ {Ωc rc φc : ℝ × ℝ → ℝ},
      MixedData 3 Λ uIn uEnd X η a XL Ωc rc φc →
      ∀ (d : BackwardDevelopment 3 Λ (kM uIn uEnd X) (dataM uIn uEnd X)
        centerLine a (fun p => Real.exp (mixedDatum uEnd a XL p).2.1)
        (fun p => (mixedDatum uEnd a XL p).1) (fun p => (mixedDatum uEnd a XL p).2.2)),
        IsMaximalBackwardDevelopment d →
      IsDoubleNullSolution 3 Λ Q D.OmegaEpsSq D.radiusEps D.phiEps →
      HasCenterData Q a D.OmegaEpsSq D.radiusEps D.phiEps →
      let V := b0Vchart n v
      let K := fun p : ℝ × ℝ => (p.1,H p.2)
      let S := strip2 uIn uEnd V ∩ K ⁻¹' d.domain
      let Ω := fun p => d.lapse (K p) * derivWithin H (Icc V 0) p.2
      let r := d.radius ∘ K
      let φ := d.scalar ∘ K
      (kM uIn uEnd X ∩ {p : ℝ × ℝ | p.2 ≤ H V}) ⊆ d.domain ∧
      ∀ u ∈ Icc uIn uEnd, (u,V) ∈ S ∧
        r (u,V) = D.radiusEps (u,v) ∧
        partialU S r (u,V) = partialU Q D.radiusEps (u,v) ∧
        partialU S φ (u,V) = partialU Q D.phiEps (u,v) ∧
        partialV S r (u,V) = outgoingJacobian n V * partialV Q D.radiusEps (u,v) ∧
        Ω (u,V) / partialV S r (u,V) = D.OmegaEpsSq (u,v) / partialV Q D.radiusEps (u,v) := by
  intro H F X Xi XL a Q Ωc rc φc hData d hMax hSol hCentre V K S Ω r φ
  have hn1 : 1 ≤ n := by omega
  have hV : V < 0 := b0Vchart_neg (hv.trans hStar)
  have hHV : H V = v := bnc01_common_centre hn1 hStar hv.le
  have hMono := (bnc01_common_smooth hn1 hStar).2.1.monotone
  have htop : H 0 ≤ X := hMono hV0
  have hX : v ≤ X := by
    rw [← hHV]
    exact (hMono hV.le).trans htop
  have hCone : ∀ t ∈ Icc uEnd v,
      D.radiusEps (uEnd,t) = (XL t).1 ∧
      D.OmegaEpsSq (uEnd,t) = Real.exp (XL t).2.1 ∧ D.phiEps (uEnd,t) = (XL t).2.2 := by
    intro t ht
    obtain ⟨hR,hG,hP⟩ := strip2B_firstStripCommonDatum hn huv hv.le hStar hV0 D hTrace t ht
    exact ⟨hR.symm,hG.symm,hP.symm⟩
  let e := strip2B_firstStripDevelopment hData.u_lt huv hSol hCentre hCone
  obtain ⟨hCov,hΩ,hr,hφ,_,_,_,_⟩ := strip2B_initialCoverage hΛ huv hX hData d hMax e rfl
  refine ⟨?_, strip2B_physicalSeamIdentification hn1 d hData.u_lt huv hv hStar
    htop hSol hCov hΩ hr hφ⟩
  intro p hp
  exact hCov ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,hHV ▸ hp.2⟩

end CriticalCollapse.RrChainC
