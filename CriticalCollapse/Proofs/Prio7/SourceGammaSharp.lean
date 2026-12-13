module

public import CriticalCollapse.Proofs.RrChainB.DBSourceLogJet

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData Ri211 RiEps Elem GammaCe

/-- Graph node RR-63-DB, outgoing commuted source (RR-63D-64C1 §1.5).
Apply the complete first gamma-difference estimates at a quarter of the
prescribed positive loss. This supplies the two absolute gamma differences
with exponent c²+theta on one common source range. -/
theorem rr63Db_sourceGammaSharp {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ C > 0, ∃ uRR > 0, ∃ epsRR > 0, ∀ c : ℝ,
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uRR) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let g := fun q => S.OmegaSq q/partialV S.domain S.radius q
      let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
      ∀ p ∈ D,
        |ge p-g p| ≤ C*eps*|p.1/p.2|^(c^2+theta) ∧
        |partialV D (fun q => ge q-g q) p| ≤
          C*eps*|p.2|⁻¹*|p.1/p.2|^(c^2+theta) := by
  have ht' : theta/4 ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨by linarith only [ht.1],(by linarith only [ht.1] : theta/4 ≤ theta).trans ht.2⟩
  obtain ⟨C,hC,U,hU,e,he,H⟩ := RrChainB.rr63E_sourceContract hn hL ht'
  refine ⟨C,hC,U,hU,e,he,?_⟩
  simpa only [show 4*(theta/4) = theta by ring] using H

end CriticalCollapse.Prio7
