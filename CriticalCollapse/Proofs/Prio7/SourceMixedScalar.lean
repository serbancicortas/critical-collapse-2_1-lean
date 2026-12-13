module

public import CriticalCollapse.Proofs.RrChainB.I2UniformContract

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData Ri211 RiEps Elem GammaCe

/-- Graph node RR-63-DC2, D2uv (RR-63D-C2 sections 2.6 and 6):
apply the full source I2 theorem to obtain the mixed scalar difference
on the original admissible region, including at the centre. The I2
absorption constant and its threshold are inherited without change. -/
theorem rr63Dc2_sourceMixedScalar {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0 : ℝ) 1) :
    let theta := eta/(40*(n : ℝ))
    ∃ uRR > 0, ∃ epsRR > 0, ∃ C > 0, ∃ C2 > 0,
      ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      ∀ uIn ∈ Ico (-uRR) (0 : ℝ), |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*C2) →
      ∀ eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn)),
      ∀ T : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      T.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      T.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData T.domain (phiCenterLog c) T.OmegaSq T.radius T.phi →
      HasCenterData T.domainEps (phiCenterLog ((1-eps)*c)) T.OmegaEpsSq T.radiusEps T.phiEps →
      let D := T.domainEps
      let f := scalarDifference T.phi T.phiEps eps
      ∀ p ∈ D,
        |partialU D (partialV D f) p| ≤ C*eps*theta⁻¹*T.radius p*
          |p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta) := by
  intro theta
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hden : 0 < 40*(n : ℝ) := by positivity
  have ht : theta ∈ Ioc (0 : ℝ) (1/(40*(n : ℝ))) :=
    ⟨div_pos heta.1 hden,div_le_div_of_nonneg_right heta.2 hden.le⟩
  obtain ⟨uRR,huRR,e,he,C,hC,C2,hC2,H⟩ :=
    RrChainB.rr63Dc2I2_uniformSourceContract hn hL ht
  refine ⟨uRR,huRR,e,he,C,hC,C2,hC2,?_⟩
  intro c hc uIn hu hsmall eps heps T hB hD hdB hdE D f p hp
  have h := (H c hc uIn hu hsmall eps heps T hB hD hdB hdE p hp).2.2.2.2
  exact h.trans_eq (by rw [mul_assoc (C*eps*theta⁻¹*T.radius p)])

end CriticalCollapse.Prio7
