module

public import CriticalCollapse.Proofs.RrChainD.GIncomingTrace

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set GammaCe Rrx294

/-- RIIE2-CLOSE §4 (C4). Both zeroth-order radius errors keep their
weights under the outgoing-coordinate change. The tangential error
uses the original frozen within-domain derivative. -/
theorem strip2G_renormalizedRadiusErrors {uIn uEnd eps Λ vC VC V0 a C : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0)
    (hu : uIn < uEnd) (hVC : VC < 0) (hV0 : 0 ≤ V0)
    (hcover : strip2 uIn uEnd VC ⊆ E.domainEps) :
    let w := tildeV eps a |uEnd|
      (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x))
    let fi := Function.invFunOn w (Icc VC 0)
    let Dw := strip2 uIn uEnd (w VC)
    let rw := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
    (∀ p ∈ strip2 uIn uEnd VC,
      |E.radiusEps p-|p.1|/2| ≤ C*|p.1|^(a+2) ∧
      |partialU E.domainEps E.radiusEps p+1/2| ≤ C*|p.1|^(a+1)) →
    ∀ p ∈ Dw,
      |rw p-|p.1|/2| ≤ C*|p.1|^(a+2) ∧
      |partialU Dw rw p+1/2| ≤ C*|p.1|^(a+1) := by
  intro w fi Dw rw hRows p hp
  have hd := strip2G_actualChartC4 (a := a) E hVC hV0
  let q := (p.1,fi p.2)
  have hq : q ∈ strip2 uIn uEnd VC := ⟨hp.1,hp.2.1,hd.mapsTo_inv hp.2.2⟩
  have hU := (strip2G_actualChartTangential (a := a) E hu hVC hV0 hcover).1 p hp
  change partialU Dw rw p = partialU E.domainEps E.radiusEps q at hU
  rw [hU]
  exact hRows q hq

end CriticalCollapse.RrChainD
