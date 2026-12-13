module

public import CriticalCollapse.Proofs.RrChainA.RadiusBootstrap
public import CriticalCollapse.Proofs.RrChainA.ClippedFullSource

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set NCData Elem MiscBGB GarfExact
open scoped ContDiff

/-- Graph node R63B-5 (RR-63B-STEPS L175–188):
the mixed epsilon development and the landed background estimates give
the sharp radius bounds on the closed Region I strip. The quotient
comparison is asserted at strictly off-centre points. -/
theorem r63b5_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧
      ∃ epsP4 > 0, ∃ epsRR > 0, epsRR ≤ epsP4 ∧ epsRR ≤ 1/(200*(n : ℝ)^2) ∧
      ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ U →
      ∀ eps : ℝ, 0 < eps → eps < epsRR → uIn < uEps eps →
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        let G := regionIEps uIn (uEps eps) c Λ eps
        let ce := cEps c eps
        IsDoubleNullSolution 3 Λ G Ω r φ ∧ HasCenterData G (phiCenterLog ce) Ω r φ ∧
        (∀ v, (uEps eps,v) ∈ G →
          r (uEps eps,v) = bgSourceRadius hn hΛ uIn (uEps eps,v) ∧
          φ (uEps eps,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (uEps eps,v))) ∧
        ∀ p ∈ G,
          let rb := bgSourceRadius hn hΛ uIn p
          let X := |p.1|/|p.2|
          partialV G r p ∈ Icc (1/3) (3/4) ∧
          partialV G r p ∈ Icc (1/4) (3/4) ∧
          -partialU G r p ∈ Icc (1/4) (3/4) ∧
          (p.2-p.1)/4 ≤ r p ∧ r p ≤ 3*(p.2-p.1)/4 ∧
          (p.1 < p.2 → 0 < rb ∧ 0 < r p ∧ r p/rb ∈ Icc (1/3) 3) ∧
          |partialV G r p-1/2| ≤ C*(rb^2*X^(ce^2)) ∧
          C*(rb^2*X^(ce^2)) ≤ C*(rb^2*X^(c^2)) ∧
          |partialU G r p+1/2| ≤ C*min (rb^2*X^(ce^2)) (rb*|p.1|) :=
  r63b5_of_r63b3 hn hΛ (r63b3_source hn hΛ)

end CriticalCollapse.RrChainA
