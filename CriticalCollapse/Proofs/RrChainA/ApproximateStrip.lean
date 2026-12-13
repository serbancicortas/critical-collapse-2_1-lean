module

public import CriticalCollapse.Proofs.Rrx294.ApproximateComparison
public import CriticalCollapse.Proofs.Rrx294.ApproximateScalarWithin

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Rrx294

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip,
analytic assembly (arXiv v1 L.2712–2729): the three source formulas are C3 on
the closed strip, match their characteristic data, satisfy all three within-strip
equations, and obey the explicit uniform comparisons from their outgoing
weights. Applying this theorem to the actual solution still requires the
gamma, radius and first-strip trace estimates. -/
theorem approximateSolutionStrip_analyticAssembly
    {Λ a uIn uEnd VEnd m C : ℝ} {gEnd rVEnd : ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha0 : (3/4 : ℝ) ≤ a) (ha1 : a ≤ 1)
    (huIn : uIn < uEnd) (huEnd : uEnd < 0) (hVEnd : VEnd < 0)
    (hG : ContDiffOn ℝ 3 gEnd (Icc VEnd 0))
    (hR : ContDiffOn ℝ 3 rVEnd (Icc VEnd 0))
    (hU : ContDiffOn ℝ 3 (fun u => φ (u,VEnd)) (Icc uIn uEnd))
    (hV : ContDiffOn ℝ 3 (fun V => φ (uEnd,V)) (Icc VEnd 0))
    (hGp : ∀ V ∈ Icc VEnd 0, 0 < gEnd V)
    (hRp : ∀ V ∈ Icc VEnd 0, 0 < rVEnd V) (hC : 0 < C)
    (hlo : ∀ V ∈ Icc VEnd 0,
      C⁻¹*(|uEnd|^(a+2)+|V|^m) ≤ |uEnd|^a/gEnd V)
    (hhi : ∀ V ∈ Icc VEnd 0,
      |uEnd|^a/gEnd V ≤ C*(|uEnd|^(a+2)+|V|^m))
    (hRlo : ∀ V ∈ Icc VEnd 0, C⁻¹*(|uEnd|^a/gEnd V) ≤ rVEnd V)
    (hRhi : ∀ V ∈ Icc VEnd 0, rVEnd V ≤ C*(|uEnd|^a/gEnd V)) :
    ContDiffOn ℝ 3 (stripGammaA Λ a uEnd gEnd) (strip2 uIn uEnd VEnd) ∧
    ContDiffOn ℝ 3 (stripDvRA Λ a uEnd gEnd rVEnd) (strip2 uIn uEnd VEnd) ∧
    ContDiffOn ℝ 3 (stripPhiA uEnd VEnd φ) (strip2 uIn uEnd VEnd) ∧
    (∀ V ∈ Icc VEnd 0,
      stripGammaA Λ a uEnd gEnd (uEnd,V) = gEnd V ∧
      stripDvRA Λ a uEnd gEnd rVEnd (uEnd,V) = rVEnd V) ∧
    (∀ u, stripPhiA uEnd VEnd φ (u,VEnd) = φ (u,VEnd)) ∧
    (∀ V, stripPhiA uEnd VEnd φ (uEnd,V) = φ (uEnd,V)) ∧
    ∀ p ∈ strip2 uIn uEnd VEnd,
      |p.1|^a/stripGammaA Λ a uEnd gEnd p =
        |uEnd|^a/gEnd p.2 + |Λ|/(4*(a+2))*(|p.1|^(a+2)-|uEnd|^(a+2)) ∧
      partialU (strip2 uIn uEnd VEnd) (stripGammaA Λ a uEnd gEnd) p =
        |p.1|⁻¹*stripGammaA Λ a uEnd gEnd p*
          ((|Λ|/4)*|p.1|^2*stripGammaA Λ a uEnd gEnd p-a) ∧
      partialU (strip2 uIn uEnd VEnd)
        (fun q => Real.log (stripDvRA Λ a uEnd gEnd rVEnd q)) p =
          -(|Λ|/4)*|p.1| *stripGammaA Λ a uEnd gEnd p ∧
      2*partialU (strip2 uIn uEnd VEnd)
        (partialV (strip2 uIn uEnd VEnd) (stripPhiA uEnd VEnd φ)) p =
          |p.1|⁻¹*partialV (strip2 uIn uEnd VEnd) (stripPhiA uEnd VEnd φ) p ∧
      min (|Λ|/12) C⁻¹*(|p.1|^(a+2)+|p.2|^m) ≤
        |p.1|^a/stripGammaA Λ a uEnd gEnd p ∧
      |p.1|^a/stripGammaA Λ a uEnd gEnd p ≤
        max (|Λ|/11) C*(|p.1|^(a+2)+|p.2|^m) ∧
      C⁻¹*(|p.1|^a/stripGammaA Λ a uEnd gEnd p) ≤
        stripDvRA Λ a uEnd gEnd rVEnd p ∧
      stripDvRA Λ a uEnd gEnd rVEnd p ≤
        C*(|p.1|^a/stripGammaA Λ a uEnd gEnd p) := by
  have ha : 0 ≤ a := by linarith
  have hgeo := approximateSolutionStrip_geometricRegularity (uIn := uIn) (Λ := Λ)
    ha huEnd hG hR hGp
  obtain ⟨hφU,hφV⟩ := approximateSolutionStrip_scalarData uEnd VEnd φ huEnd
  refine ⟨hgeo.2.1,hgeo.2.2,approximateSolutionStrip_scalarRegularity huEnd hU hV,
    (fun V hV => approximateSolutionStrip_geometricData huEnd (hGp V hV)),hφU,hφV,?_⟩
  intro p hp
  have hVp : p.2 ∈ Icc VEnd 0 := ⟨hp.2.2.1,hp.2.2.2⟩
  have hnorm := approximateSolutionStrip_normalizedGamma
    (Λ := Λ) (a := a) (gEnd := gEnd) (V := p.2) hp.2.1 huEnd
  have hcomp := approximateSolutionStrip_weightComparison hΛ ha0 ha1 hp.2.1 huEnd
    (hGp p.2 hVp) (Real.rpow_nonneg (abs_nonneg p.2) m) hC
    (hlo p.2 hVp) (hhi p.2 hVp) (hRlo p.2 hVp) (hRhi p.2 hVp)
  refine ⟨hnorm,
    approximateSolutionStrip_partialU_gamma ha huIn huEnd
      (hG.of_le (by norm_num)) (hR.of_le (by norm_num)) hGp p hp,
    approximateSolutionStrip_partialU_logDvR ha huIn huEnd
      (hG.of_le (by norm_num)) (hR.of_le (by norm_num)) hGp hRp p hp,
    approximateSolutionStrip_scalarWave huIn huEnd hVEnd
      (hU.of_le (by norm_num)) (hV.of_le (by norm_num)) p hp,?_⟩
  rw [hnorm]
  exact hcomp

end CriticalCollapse.RrChainA
