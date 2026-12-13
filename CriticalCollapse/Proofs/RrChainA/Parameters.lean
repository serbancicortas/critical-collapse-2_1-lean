module

public import CriticalCollapse.Proofs.Rrx294.ParameterComparabilities
public import CriticalCollapse.Proofs.Rrx294.ApproximateActual

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Elem NCData Rrx294 GammaCe

/-- Graph node P:region-ii-epsilon-part-2-proposition#parameter-comparabilities
(arXiv v1 L.2703-2710): all four source parameter-comparison clauses, with
one constant and one epsilon threshold chosen before c, uIn, epsilon or the
strip point. The curve is the actual NCData curve and V=0 is included. -/
theorem regionIIEpsilonPart2_parameterComparabilities {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ epsB > 0, epsB ≤ 1/16 ∧
      ∀ c eps : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 < eps → eps ≤ epsB →
      (C⁻¹ * |uEps eps| ^ (((cEps c eps)^2+2)/(2*(n : ℝ))) ≤ |epsilonVSeam n c Λ eps| ∧
       |epsilonVSeam n c Λ eps| ≤ C * |uEps eps| ^ (((cEps c eps)^2+2)/(2*(n : ℝ)))) ∧
      ∀ uIn : ℝ, -1 ≤ uIn → uIn < 0 →
      ∀ p ∈ strip2 uIn (uEps eps) (epsilonVSeam n c Λ eps),
        eps * |Real.log (|p.1|)| ≤ Real.log 2 ∧
        (∀ z : ℝ, (2 : ℝ)^(-|z|) ≤ |p.1|^(z*eps) ∧ |p.1|^(z*eps) ≤ (2 : ℝ)^|z|) ∧
        C⁻¹ * (|p.1|^(c^2+2) + |p.2|^(2*(n : ℝ)-1)) ≤
          |p.1|^((cEps c eps)^2+2) + |p.2|^((2*(n : ℝ)-1)*(1-eps)^2) ∧
        |p.1|^((cEps c eps)^2+2) + |p.2|^((2*(n : ℝ)-1)*(1-eps)^2) ≤
          C * (|p.1|^(c^2+2) + |p.2|^(2*(n : ℝ)-1)) := by
  exact Rrx294.regionIIEpsilonPart2_parameterComparabilities hn hΛ

/-- Graph node RR-65-1: the actual
source quotient lapse, rather than a lapse defined by scaling, satisfies
the G-power identity. The landed source Raychaudhuri/overlap proof supplies
the scaling relation; the cutoff factor is exactly between four and sixteen. -/
theorem rr651_actualQuotients {eps c Λ vC VC V0 V : ℝ}
    (D : NonCollapsingInteriorData (uEps eps) eps Λ)
    (E : NonCollapsingExteriorData D vC VC V0)
    (heps : 0 < eps) (heps1 : eps ≤ 1/16) (hV : V ∈ Icc VC V0) :
    |uEps eps| ^ ((cEps c eps) ^ 2) /
        (E.OmegaEpsSq (uEps eps, V) /
          partialV E.domainEps E.radiusEps (uEps eps, V)) =
      (2 * |uEps eps| ^ (c ^ 2) /
        (E.OmegaSq (uEps eps, V) / partialV E.domain E.radius (uEps eps, V))) ^
          ((1-eps)^2) / 2 ∧
    4 * |uEps eps| ^ ((cEps c eps) ^ 2 + 2) ≤
      (|uEps eps| ^ (c ^ 2 + 2)) ^ ((1-eps)^2) ∧
    (|uEps eps| ^ (c ^ 2 + 2)) ^ ((1-eps)^2) ≤
      16 * |uEps eps| ^ ((cEps c eps) ^ 2 + 2) := by
  exact Rrx294.rr651_actualQuotients D E heps heps1 hV

end CriticalCollapse.RrChainA
