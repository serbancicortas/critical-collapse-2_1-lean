module

public import CriticalCollapse.Proofs.RrChainB.DBSourceLogJet

@[expose] public section
namespace CriticalCollapse.RiEps

open Set DoubleNull NCData GammaCe Ri211 Elem

/-- Graph node RIE-G01 (RIEPS-CLOSE §§4.2–4.3): the zeroth and first outgoing
gamma-difference weights hold on the actual epsilon region for every
prescribed solution pair. The cutoff and estimate coefficient are fixed
before the exponent sign, cone, epsilon, and solution fields. -/
theorem rieG01_source {n : ℕ} {Lambda theta : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0)
    (htheta : theta ∈ Ioc (0 : ℝ) (1/(40*(n : ℝ)))) :
    ∃ C > 0, ∃ uD > 0, ∃ epsD ∈ Ioc (0 : ℝ) (1/16),
      ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      ∀ uIn ∈ Ico (-uD) (0 : ℝ),
      ∀ eps ∈ Ioo (0 : ℝ) (min epsD (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData
          (uEps eps) (vCurveEps c Lambda eps (uEps eps)) eps Lambda,
      S.domain = regionK (c^2) (curveCoeffEps c Lambda 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c Lambda eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c))
        S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let g := fun q => S.OmegaSq q / partialV S.domain S.radius q
      let ge := fun q => S.OmegaEpsSq q / partialV D S.radiusEps q
      ∀ p ∈ D,
        |ge p-g p| ≤ C*theta⁻¹*eps*|p.1/p.2|^(c^2+4*theta) ∧
        |partialV D (fun q => ge q-g q) p| ≤
          C*theta⁻¹*eps*|p.2|⁻¹*|p.1/p.2|^(c^2+4*theta) := by
  obtain ⟨B, hB, U, hU, e, he, H⟩ :=
    RrChainB.rr63E_sourceContract hn hLambda htheta
  let epsD : ℝ := min e (1/16)
  refine ⟨B*theta, mul_pos hB htheta.1, U, hU, epsD,
    ⟨lt_min he (by norm_num), min_le_right _ _⟩, ?_⟩
  intro c hc uIn hu eps heps S hD hDE hCenter hCenterE
  have hrange : eps ∈ Ioo 0 (min e (eps1 uIn)) :=
    ⟨heps.1, heps.2.trans_le (min_le_min_right _ (min_le_left _ _))⟩
  have hC : B * theta * theta⁻¹ = B := by
    rw [mul_assoc, mul_inv_cancel₀ htheta.1.ne', mul_one]
  simpa only [hC] using H c hc uIn hu eps hrange S hD hDE hCenter hCenterE

end CriticalCollapse.RiEps
