module

public import CriticalCollapse.Proofs.RrChainA.SourceComparisons
public import CriticalCollapse.Proofs.RrChainA.ApproximateStrip

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Elem NCData Rrx294 GammaCe DoubleNull

/-- The geometric part of the approximate-solution-strip node (paper
L2653–2666). The actual outgoing data give the C3 fields, their exact
matching and transport equations, and all four uniform bounds. -/
theorem approximateSolutionStrip_geometric_source {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ B > 0, ∀ c eps uIn V0 : ℝ,
    c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 < eps → eps ≤ 1/16 →
    uIn ∈ Ico (-U) 0 → uIn < uEps eps → 0 ≤ V0 →
    ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
      (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
        (epsilonVSeam n c Λ eps) V0),
    let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
    IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
    HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
    (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
      E.radius (uEps eps,V) = D.radius (Eiib299.chartW n (uEps eps,V))) →
    (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
      E.OmegaSq (uEps eps,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
        D.OmegaSq (Eiib299.chartW n (uEps eps,V))) →
    let a := (cEps c eps)^2
    let m := (2*(n : ℝ)-1)*(1-eps)^2
    let uEnd := uEps eps
    let VEnd := epsilonVSeam n c Λ eps
    let T := strip2 uIn uEnd VEnd
    let gEnd := fun V => E.OmegaEpsSq (uEnd,V)/partialV E.domainEps E.radiusEps (uEnd,V)
    let rVEnd := fun V => partialV E.domain E.radius (uEnd,V)
    let g := stripGammaA Λ a uEnd gEnd
    let rV := stripDvRA Λ a uEnd gEnd rVEnd
    ContDiffOn ℝ 3 g T ∧ ContDiffOn ℝ 3 rV T ∧
    (∀ V ∈ Icc VEnd 0, g (uEnd,V) = gEnd V ∧
      rV (uEnd,V) = partialV E.domainEps E.radiusEps (uEnd,V)) ∧
    (∀ u, stripPhiA uEnd VEnd E.phiEps (u,VEnd) = E.phiEps (u,VEnd)) ∧
    (∀ V, stripPhiA uEnd VEnd E.phiEps (uEnd,V) = E.phiEps (uEnd,V)) ∧
    ∀ p ∈ T,
      |p.1|^a/g p = |uEnd|^a/gEnd p.2 +
        |Λ|/(4*(a+2))*(|p.1|^(a+2)-|uEnd|^(a+2)) ∧
      partialU T g p = |p.1|⁻¹*g p*((|Λ|/4)*|p.1|^2*g p-a) ∧
      partialU T (fun q => Real.log (rV q)) p = -(|Λ|/4)*|p.1| *g p ∧
      B⁻¹*(|p.1|^(a+2)+|p.2|^m) ≤ |p.1|^a/g p ∧
      |p.1|^a/g p ≤ B*(|p.1|^(a+2)+|p.2|^m) ∧
      B⁻¹*(|p.1|^(a+2)+|p.2|^m) ≤ rV p ∧
      rV p ≤ B*(|p.1|^(a+2)+|p.2|^m) := by
  obtain ⟨U,hU,B,hB,H⟩ := rr651_sourceComparisons n hn Λ hΛ
  refine ⟨U,hU,B,hB,?_⟩
  intro c eps uIn V0 hc heps he16 huIn hu hV0 D E S hSol hData hradius hlapse
    a m uEnd VEnd T gEnd rVEnd g rV
  have hweights := (H c eps uIn V0 hc heps he16 huIn hu.le hV0 D E
    hSol hData hradius hlapse).2.2
  have huEnd : uEnd < 0 := uEps_neg heps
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
  have ha : 0 ≤ a := sq_nonneg _
  have hgeo := approximateSolutionStrip_geometricRegularity (Λ := Λ) (uIn := uIn) ha huEnd hG hR hGp
  obtain ⟨hφU,hφV⟩ := approximateSolutionStrip_scalarData uEnd VEnd E.phiEps huEnd
  refine ⟨hgeo.2.1,hgeo.2.2,?_,hφU,hφV,?_⟩
  · intro V hV
    have hmatch := approximateSolutionStrip_geometricData (Λ := Λ) (a := a)
      (rVEnd := rVEnd) huEnd (hGp V hV)
    exact ⟨hmatch.1,hmatch.2.trans (E.dRadius_eq ⟨hV.1,hV.2.trans hV0⟩).symm⟩
  · intro p hp
    obtain ⟨hlo,hhi,hrlo,hrhi,_⟩ := hweights p hp
    exact ⟨approximateSolutionStrip_normalizedGamma hp.2.1 huEnd,
      approximateSolutionStrip_partialU_gamma ha hu huEnd
        (hG.of_le (by norm_num)) (hR.of_le (by norm_num)) hGp p hp,
      approximateSolutionStrip_partialU_logDvR ha hu huEnd
        (hG.of_le (by norm_num)) (hR.of_le (by norm_num)) hGp hRp p hp,
      hlo,hhi,hrlo,hrhi⟩

end CriticalCollapse.RrChainA
