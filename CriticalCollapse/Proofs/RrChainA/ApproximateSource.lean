module

public import CriticalCollapse.Proofs.RrChainA.ApproximateStrip
public import CriticalCollapse.Proofs.RrChainA.Parameters

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Elem NCData Rrx294 GammaCe DoubleNull

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2712–2729), actual-data construction: all three approximate fields
are C3 on the literal closed epsilon strip, attain the actual characteristic
data, and satisfy the two geometric ODEs and the scalar equation with frozen
within-strip derivatives. Data regularity and positive quotient lapse are
derived from the source fields. Only incoming-edge domain membership is
read from the first strip; this is an intermediate until its full export and
the uniform C0 comparisons are assembled. -/
theorem approximateSolutionStrip_actualConstruction {n : ℕ}
    {eps c Λ uIn V0 : ℝ}
    (D : NonCollapsingInteriorData (uEps eps) eps Λ)
    (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
      (epsilonVSeam n c Λ eps) V0)
    (heps : 0 < eps) (hV0 : 0 ≤ V0) (huIn : uIn < uEps eps)
    (hIncoming : ∀ u ∈ Icc uIn (uEps eps),
      (u,epsilonVSeam n c Λ eps) ∈ E.domainEps) :
    let a := (cEps c eps)^2
    let uEnd := uEps eps
    let VEnd := epsilonVSeam n c Λ eps
    let gEnd := fun V => E.OmegaEpsSq (uEnd,V)/
      partialV E.domainEps E.radiusEps (uEnd,V)
    let rVEnd := fun V => partialV E.domain E.radius (uEnd,V)
    let S := strip2 uIn uEnd VEnd
    ContDiffOn ℝ 3 (stripGammaA Λ a uEnd gEnd) S ∧
    ContDiffOn ℝ 3 (stripDvRA Λ a uEnd gEnd rVEnd) S ∧
    ContDiffOn ℝ 3 (stripPhiA uEnd VEnd E.phiEps) S ∧
    (∀ V ∈ Icc VEnd 0,
      stripGammaA Λ a uEnd gEnd (uEnd,V) = gEnd V ∧
      stripDvRA Λ a uEnd gEnd rVEnd (uEnd,V) =
        partialV E.domainEps E.radiusEps (uEnd,V)) ∧
    (∀ u, stripPhiA uEnd VEnd E.phiEps (u,VEnd) = E.phiEps (u,VEnd)) ∧
    (∀ V, stripPhiA uEnd VEnd E.phiEps (uEnd,V) = E.phiEps (uEnd,V)) ∧
    ∀ p ∈ S,
      |p.1|^a/stripGammaA Λ a uEnd gEnd p =
        |uEnd|^a/gEnd p.2 + |Λ|/(4*(a+2))*(|p.1|^(a+2)-|uEnd|^(a+2)) ∧
      partialU S (stripGammaA Λ a uEnd gEnd) p =
        |p.1|⁻¹*stripGammaA Λ a uEnd gEnd p*
          ((|Λ|/4)*|p.1|^2*stripGammaA Λ a uEnd gEnd p-a) ∧
      partialU S (fun q => Real.log (stripDvRA Λ a uEnd gEnd rVEnd q)) p =
        -(|Λ|/4)*|p.1| * stripGammaA Λ a uEnd gEnd p ∧
      2*partialU S (partialV S (stripPhiA uEnd VEnd E.phiEps)) p =
        |p.1|⁻¹*partialV S (stripPhiA uEnd VEnd E.phiEps) p := by
  intro a uEnd VEnd gEnd rVEnd S
  have huEnd : uEnd < 0 := uEps_neg heps
  have hVEnd : VEnd < 0 := by
    exact neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr E.hvC.2.ne) _)
  have hcone : MapsTo (fun V : ℝ => (uEnd,V)) (Icc VEnd 0) E.domain :=
    fun V hV => E.cone V ⟨hV.1,hV.2.trans hV0⟩
  have hconeE : MapsTo (fun V : ℝ => (uEnd,V)) (Icc VEnd 0) E.domainEps :=
    fun V hV => E.coneEps V ⟨hV.1,hV.2.trans hV0⟩
  have hpath : ContDiffOn ℝ 3 (fun V : ℝ => (uEnd,V)) (Icc VEnd 0) := by fun_prop
  have hr : ContDiffOn ℝ 3 (partialV E.domain E.radius) E.domain :=
    contDiffOn_partialV (E.solution.2.2.2.1.of_le (by norm_num)) E.solution.2.1
  have hrE : ContDiffOn ℝ 3 (partialV E.domainEps E.radiusEps) E.domainEps :=
    contDiffOn_partialV (E.solutionEps.2.2.2.1.of_le (by norm_num)) E.solutionEps.2.1
  have hRp (V : ℝ) (hV : V ∈ Icc VEnd 0) : 0 < rVEnd V :=
    E.dRadius_pos V ⟨hV.1,hV.2.trans hV0⟩
  have hREp (V : ℝ) (hV : V ∈ Icc VEnd 0) :
      0 < partialV E.domainEps E.radiusEps (uEnd,V) := by
    rw [E.dRadius_eq ⟨hV.1,hV.2.trans hV0⟩]
    exact hRp V hV
  have hGp (V : ℝ) (hV : V ∈ Icc VEnd 0) : 0 < gEnd V :=
    div_pos (E.solutionEps.2.2.2.2.2.1 _ (hconeE hV)) (hREp V hV)
  have hG : ContDiffOn ℝ 3 gEnd (Icc VEnd 0) :=
    (E.solutionEps.2.2.1.comp hpath hconeE).div (hrE.comp hpath hconeE)
      (fun V hV => (hREp V hV).ne')
  have hR : ContDiffOn ℝ 3 rVEnd (Icc VEnd 0) := hr.comp hpath hcone
  have hU : ContDiffOn ℝ 3 (fun u => E.phiEps (u,VEnd)) (Icc uIn uEnd) :=
    E.solutionEps.2.2.2.2.1.comp (by fun_prop) hIncoming
  have hV : ContDiffOn ℝ 3 (fun V => E.phiEps (uEnd,V)) (Icc VEnd 0) :=
    E.solutionEps.2.2.2.2.1.comp hpath hconeE
  have ha : 0 ≤ a := sq_nonneg _
  have hgeo := approximateSolutionStrip_geometricRegularity (Λ := Λ) (uIn := uIn) ha huEnd hG hR hGp
  obtain ⟨hφU,hφV⟩ := approximateSolutionStrip_scalarData uEnd VEnd E.phiEps huEnd
  refine ⟨hgeo.2.1,hgeo.2.2,approximateSolutionStrip_scalarRegularity huEnd hU hV,
    ?_,hφU,hφV,?_⟩
  · intro V hV
    have hdata := approximateSolutionStrip_geometricData (Λ := Λ) (a := a)
      (rVEnd := rVEnd) huEnd (hGp V hV)
    exact ⟨hdata.1,hdata.2.trans (E.dRadius_eq ⟨hV.1,hV.2.trans hV0⟩).symm⟩
  · intro p hp
    exact ⟨approximateSolutionStrip_normalizedGamma (Λ := Λ) (a := a) (gEnd := gEnd) hp.2.1 huEnd,
      approximateSolutionStrip_partialU_gamma ha huIn huEnd
        (hG.of_le (by norm_num)) (hR.of_le (by norm_num)) hGp p hp,
      approximateSolutionStrip_partialU_logDvR ha huIn huEnd
        (hG.of_le (by norm_num)) (hR.of_le (by norm_num)) hGp hRp p hp,
      approximateSolutionStrip_scalarWave huIn huEnd hVEnd
        (hU.of_le (by norm_num)) (hV.of_le (by norm_num)) p hp⟩

end CriticalCollapse.RrChainA
