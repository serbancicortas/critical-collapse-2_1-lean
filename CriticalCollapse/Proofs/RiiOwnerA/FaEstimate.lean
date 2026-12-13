module

public import CriticalCollapse.Proofs.Faest305.FaEstimate

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set

/-- Graph node P:dv-phi-a-leading-asymptotic#Fa-estimate
(arXiv v1 L.1528–1531): all three error bounds with one parameter-only constant. -/
theorem dvPhiALeadingAsymptotic_faEstimate
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        let RI := regionI c Λ uIn
        let R := regionII c Λ uIn
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
          partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
        let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
        let φa := phiA c Λ θC φC
        let Fa : ℝ × ℝ → ℝ := fun q =>
          2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
            (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
        IsDoubleNullSolution 2 Λ RI Ω2 r φ →
        HasCenterData RI (phiCenterLog c) Ω2 r φ →
        ∀ p ∈ R,
          |Fa p| ≤ C * (|p.1| ^ (1 - alphaC c) * |partialV R φa p| +
              |p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|) ∧
          |Fa p| ≤ C * (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ)) +
              |p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2))) ∧
          |Fa p| ≤ C * (|p.1| ^ (1 / 2 - alphaC c) * |coordV n p.2| ^ (-(n : ℝ)) +
              |p.1| ^ (c ^ 2) * |coordV n p.2| ^ (-2 * (n : ℝ) + 1)) := by
  exact Faest305.dvPhiALeadingAsymptotic_faEstimate_of_centerData n hn Λ hΛ

end CriticalCollapse.RiiOwnerA
