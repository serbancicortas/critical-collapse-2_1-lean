module

public import CriticalCollapse.Proofs.RrChainA.SourceOutgoingWeights

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Elem NCData Rrx294 GammaCe

/-- Graph node RR-65-1 (P63-65-RERUNS L404–415; arXiv v1 L.2723):
the actual quotient identity, both cutoff comparisons, the outgoing weight,
and every bulk reciprocal-lapse/radius comparison, including the background
weights, on the closed source strip. All quantitative predecessor inputs
are proved internally. One coefficient and source cutoff precede either
sign of c, epsilon, the initial cone and all fields. The background source
solution has its full centre datum; the exterior identities are the literal
undifferentiated chart definitions from L2303,L2326. No whole-cone Region II
inclusion, independent weight bound, or derivative matching is assumed. -/
theorem rr651_sourceComparisons (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ B > 0, ∀ c eps uIn V0 : ℝ,
    c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    0 < eps → eps ≤ 1/16 → uIn ∈ Ico (-U) 0 → uIn ≤ uEps eps → 0 ≤ V0 →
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
    let gEnd := fun V => E.OmegaEpsSq (uEps eps,V)/
      partialV E.domainEps E.radiusEps (uEps eps,V)
    let rVEnd := fun V => partialV E.domain E.radius (uEps eps,V)
    (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0,
      |uEps eps|^a/gEnd V =
        (2*|uEps eps|^(c^2)/(E.OmegaSq (uEps eps,V)/
          partialV E.domain E.radius (uEps eps,V)))^((1-eps)^2)/2 ∧
      B⁻¹*(|uEps eps|^(a+2)+|V|^m) ≤ |uEps eps|^a/gEnd V ∧
      |uEps eps|^a/gEnd V ≤ B*(|uEps eps|^(a+2)+|V|^m)) ∧
    (4*|uEps eps|^(a+2) ≤ (|uEps eps|^(c^2+2))^((1-eps)^2) ∧
      (|uEps eps|^(c^2+2))^((1-eps)^2) ≤ 16*|uEps eps|^(a+2)) ∧
    ∀ p ∈ strip2 uIn (uEps eps) (epsilonVSeam n c Λ eps),
      B⁻¹*(|p.1|^(a+2)+|p.2|^m) ≤
        |p.1|^a/stripGammaA Λ a (uEps eps) gEnd p ∧
      |p.1|^a/stripGammaA Λ a (uEps eps) gEnd p ≤
        B*(|p.1|^(a+2)+|p.2|^m) ∧
      B⁻¹*(|p.1|^(a+2)+|p.2|^m) ≤ stripDvRA Λ a (uEps eps) gEnd rVEnd p ∧
      stripDvRA Λ a (uEps eps) gEnd rVEnd p ≤ B*(|p.1|^(a+2)+|p.2|^m) ∧
      B⁻¹*(|p.1|^(c^2+2)+|p.2|^(2*(n : ℝ)-1)) ≤
        |p.1|^a/stripGammaA Λ a (uEps eps) gEnd p ∧
      |p.1|^a/stripGammaA Λ a (uEps eps) gEnd p ≤
        B*(|p.1|^(c^2+2)+|p.2|^(2*(n : ℝ)-1)) ∧
      B⁻¹*(|p.1|^(c^2+2)+|p.2|^(2*(n : ℝ)-1)) ≤
        stripDvRA Λ a (uEps eps) gEnd rVEnd p ∧
      stripDvRA Λ a (uEps eps) gEnd rVEnd p ≤
        B*(|p.1|^(c^2+2)+|p.2|^(2*(n : ℝ)-1)) := by
  obtain ⟨U,hU,hU1,A,hA,HO⟩ := rr651_sourceOutgoingWeights n hn Λ hΛ
  obtain ⟨B,hB,HB⟩ := rr651_analyticAssembly hn hΛ hA
  refine ⟨U,hU,B,hB,?_⟩
  intro c eps uIn V0 hc heps heps1 huIn hu hV0 D E S hSol hData hradius hlapse
  have hout := HO c hc uIn huIn eps heps hu V0 hV0 D E hSol hData hradius hlapse
  apply HB c eps uIn V0 hc heps heps1
    (by linarith only [huIn.1,hU1]) hu hV0 D E
  · intro V hV
    exact (hout V hV).1
  · intro V hV
    exact (hout V hV).2

end CriticalCollapse.RrChainA
