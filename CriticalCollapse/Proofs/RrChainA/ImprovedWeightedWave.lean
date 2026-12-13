module

public import CriticalCollapse.Proofs.Ria279.FifthWeightedAlgebra
public import CriticalCollapse.Proofs.Rij276.WeightedWave

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact Ria279 Ri211 Rij276

/-- K4b–K4c weighted wave majorant, from the cubic scalar error and the
improved forcing at the same off-centre point. -/
theorem r63b4_improvedWeightedWave {D : Set (ℝ × ℝ)} {Λ c C : ℝ} {p : ℝ × ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hp : p ∈ D) (hD0 : D ⊆ D0) (hlt : p.1 < p.2) (hR : 0 < r p) (hC : 0 ≤ C)
    (hU : |partialU D r p| ≤ 3/4) (hV : |partialV D r p| ≤ 3/4) :
    let X := (|p.1|/|p.2|)^(c^2)
    let Z := |p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)
    Ω p ≤ C*X → (r p)^2*X ≤ 1 →
    |scalarForcing D r c p| ≤ 4*C*(r p)^2*Z →
    |φ p-phi c p| ≤ 32*C*(r p)^3*Z →
    |partialU D (partialV D (weightedScalar r φ c)) p| ≤
      (7*C+8*|Λ| *C^2)*r p*Real.sqrt (r p)*Z := by
  intro X Z hΩ hsmall hF hf
  have hO := (hs.2.2.2.2.2.1 p hp).le
  exact c2phiE_weighted_algebra hR (Real.sqrt_pos.mpr hR) (Real.sq_sqrt hR.le)
    hC (by dsimp [Z]; positivity) (by dsimp [X]; positivity) hO hΩ hsmall hF hf hU hV
    (rr63aC1_weightedWave hs hD0 hp hlt hR)

end CriticalCollapse.RrChainA
