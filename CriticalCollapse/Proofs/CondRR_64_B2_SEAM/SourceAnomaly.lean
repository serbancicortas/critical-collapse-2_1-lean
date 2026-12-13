module

public import CriticalCollapse.Proofs.CondRR_64_B2_SEAM.Anomaly
public import CriticalCollapse.Proofs.CondRR_64_B2_SEAM.CentreJet

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem GammaCe NCData Ri211 RrChainB RrChainC Rrx294

set_option autoImplicit false

/-- The first and second anomaly-jet clauses on the supplied solution of
RR-64-B2-SEAM. The perturbed centre normalizes the actual background
radius jet through the prescribed equality of outgoing radius data. -/
theorem rr64b2Seam_exactSourceAnomaly {n : ℕ} {Λ c eps uIn z : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)))
    (he : eps ∈ Ioc (0:ℝ) (1/16))
    (source : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ)
    (hz : z < firstStripPowerV c eps (uEps eps)) :
    let t := uEps eps
    let G := regionIEps uIn t c Λ eps
    ∀ {Ω r φ : ℝ × ℝ → ℝ},
      source.domainEps = G → HasCenterData G (phiCenterLog (cEps c eps)) Ω r φ →
      EqOn Ω source.OmegaEpsSq G → EqOn r source.radiusEps G → EqOn φ source.phiEps G →
      let m := 1/(2*(1-(cEps c eps)^2))
      let σ := firstStripPowerV c eps t
      let Vend := firstStripPowerV c eps (epsilonSeam c Λ eps)
      let H₀ := fun v => eps*(2-eps)*Real.log (2*partialV source.domain source.radius (t,v))
      let H := fun W => if σ < W then H₀ (outgoingPowerInverse m W)
        else H₀ (outgoingPowerInverse m σ)
      let δ := (2*m*|σ|^(2*m-1))^2*(eps*(2-eps)*|Λ|/2)
      ContDiffOn ℝ 1 H (Icc z Vend) →
      derivWithin H (Icc z σ) σ = 0 ∧ derivWithin H (Icc σ Vend) σ = 0 ∧
      iteratedDerivWithin 2 H (Icc σ Vend) σ - iteratedDerivWithin 2 H (Icc z σ) σ = δ ∧
      0 ≤ δ ∧ δ ≤ ((2*(n:ℝ))^2*|Λ|)*eps*|t|^(2*(cEps c eps)^2) ∧
      H σ = 0 ∧ ContDiffOn ℝ 3 H (Icc σ Vend) := by
  intro t G Ω r φ hG hC hΩ hr hφ m σ Vend H₀ H δ hH
  have hThird := rr64b2Seam_thirdRadiusFromPerturbedCentre hΛ he.1 source hG hC hΩ hr hφ
  obtain ⟨hZero, hSmooth, hLeft, hRight, hJump⟩ :=
    rr64b2Seam_anomalyJetsOnSource hn hΛ hc he source hz hH
  rw [hThird] at hJump
  obtain ⟨hδPos, hδBound⟩ := rr64b2Seam_anomalyCoefficientBound (Λ := Λ) hn hc ⟨he.1.le, he.2⟩ t
  refine ⟨hLeft, hRight, hJump.trans ?_, hδPos, hδBound, hZero, hSmooth⟩
  dsimp only [δ]
  ring

end CriticalCollapse.Cond
