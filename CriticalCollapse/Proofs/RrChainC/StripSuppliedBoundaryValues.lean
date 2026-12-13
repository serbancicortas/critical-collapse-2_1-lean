module

public import CriticalCollapse.Proofs.RrChainC.StripFirstStripBridge
public import CriticalCollapse.Proofs.RrChainC.StripPhysicalSeam

@[expose] public section
namespace CriticalCollapse.RrChainC

open Set B0 BnChainA Elem GammaCe LocRi191 Gcc258 Geom Rrx294

/-- STRIP2-B and STRIP2-Z0 (STRIP2-CLOSE §2.10). The complete
incoming boundary values of the physical strip are the actual
first-strip lapse, radius and scalar at the seam. The lapse
is multiplied by the fixed Jacobian of the source chart. -/
theorem strip2B_suppliedIncomingValues {n : ℕ} (hn : 4 ≤ n)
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
      let Ω := fun p => d.lapse (K p)*derivWithin H (Icc V 0) p.2
      let r := d.radius ∘ K
      let φ := d.scalar ∘ K
      ∀ u ∈ Icc uIn uEnd,
        Ω (u,V) = outgoingJacobian n V * D.OmegaEpsSq (u,v) ∧
        r (u,V) = D.radiusEps (u,v) ∧ φ (u,V) = D.phiEps (u,v) := by
  intro H F X Xi XL a Q Ωc rc φc hData d hMax hSol hCentre V K Ω r φ
  have hn1 : 1 ≤ n := by omega
  have hV : V < 0 := b0Vchart_neg (hv.trans hStar)
  obtain ⟨hHV,hJ⟩ := strip2B_commonSeamJacobian hn1 hv hStar
  change H V = v at hHV
  change derivWithin H (Icc V 0) V = outgoingJacobian n V at hJ
  have hMono := (bnc01_common_smooth hn1 hStar).2.1.monotone
  have hX : v ≤ X := by
    rw [← hHV]
    exact (hMono hV.le).trans (hMono hV0)
  have hCone : ∀ t ∈ Icc uEnd v,
      D.radiusEps (uEnd,t) = (XL t).1 ∧
      D.OmegaEpsSq (uEnd,t) = Real.exp (XL t).2.1 ∧ D.phiEps (uEnd,t) = (XL t).2.2 := by
    intro t ht
    obtain ⟨hR,hG,hP⟩ := strip2B_firstStripCommonDatum hn huv hv.le hStar hV0 D hTrace t ht
    exact ⟨hR.symm,hG.symm,hP.symm⟩
  let short := strip2B_firstStripDevelopment hData.u_lt huv hSol hCentre hCone
  obtain ⟨_,hΩ,hr,hφ,_,_,_,_⟩ := strip2B_initialCoverage hΛ huv hX hData d hMax short rfl
  intro u hu
  have hq : (u,v) ∈ Q := ⟨hu.1,hu.2,hu.2.trans huv.le,le_rfl⟩
  have hK : K (u,V) = (u,v) := Prod.ext rfl hHV
  have hO' : d.lapse (u,v) = D.OmegaEpsSq (u,v) := hΩ hq
  have hR' : d.radius (u,v) = D.radiusEps (u,v) := hr hq
  have hP' : d.scalar (u,v) = D.phiEps (u,v) := hφ hq
  refine ⟨?_,?_,?_⟩
  · change d.lapse (K (u,V))*derivWithin H (Icc V 0) V = _
    rw [hK,hJ,hO',mul_comm]
  · change d.radius (K (u,V)) = _
    rw [hK,hR']
  · change d.scalar (K (u,V)) = _
    rw [hK,hP']

end CriticalCollapse.RrChainC
