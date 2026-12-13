module

public import CriticalCollapse.Proofs.EpsChainB.Bootstrap
public import CriticalCollapse.Proofs.O2Chain.BondiTransport
public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 Elem Geom NCData O2Chain

set_option autoImplicit false

/-- The second Bondi radial scalar difference on the first strip, at paired null points. -/
def P_region_ii_epsilon_part_1_proposition_bondi_dr2_phi_transport : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc 0 η₀,
    let θ := η / (40 * (n : ℝ))
    ∀ C₁ > 0, ∀ CRI > 0, ∀ CD₂ > 0,
    ∃ C > 0, ∃ U > 0, U ≤ 1 ∧ ∃ E > 0, E ≤ 1 / (200 * (n : ℝ)^2) ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo 0 (min E (eps1 uIn)),
      let cε := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let T := EpsChainB.firstStripV n c Λ uIn ε
      let DB := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      ∀ (D : Set (ℝ × ℝ)) (Ωε rε φε : ℝ × ℝ → ℝ),
        S ⊆ D → IsDoubleNullSolution 3 Λ D Ωε rε φε →
      let γ := Model2.renormLapse DB Ω r
      let γε := Model2.renormLapse D Ωε rε
      let inv := fun p : ℝ × ℝ => (p.1, b0vOfV n p.2)
      let R := rε ∘ inv
      let Φ := φε ∘ inv
      let scaled := fun p => (1 - ε) * φb p
      let Θ := bondiRadial DB r (bondiRadial DB r φ)
      let Θε := bondiRadial D rε (bondiRadial D rε φε)
      let Ψ := fun p => Θε p - (1 - ε) * Θ p
      (∀ p ∈ T,
        let x := |p.1|
        let W := |p.2|
        |R p - rb p| ≤ C₁ * ε * x^(c^2 + 2 - η) ∧
        |differenceU T R rb p| ≤ C₁ * ε * x^(2 - η) ∧
        |differenceV T n ε (partialU T R) (partialU T rb) p| ≤
          C₁ * ε * (x^(c^2 + 1 - η) + W^(2 * (n : ℝ) - 1 - η) * x⁻¹) ∧
        |differenceU T Φ scaled p| ≤ C₁ * ε * x^(1 - α - η) ∧
        |differenceV T n ε Φ scaled p| ≤ C₁ * ε *
          (x^(c^2 + 1 - η) + W^((n : ℝ) - 1 - η) * x^(-(1 / 2 : ℝ))) ∧
        |differenceV T n ε (γε ∘ inv) (γ ∘ inv) p| ≤ C₁ * ε *
          (x^(c^2 - 1 - η) + W^(2 * (n : ℝ) - 2 - η) * x^(-c^2 - 4))) →
      (∀ u ∈ Icc uIn (uEps ε),
        let p := (u, vCurve cε Λ u)
        |Ψ p| ≤ CRI * ε * r p * |p.2|⁻¹ * |u / p.2|^(c^2 + 1 / 2 + 4 * θ)) →
      (∀ p ∈ S,
        let b := uCurve cε Λ p.2
        let x := |p.1|
        let W := |b0Vchart n p.2|
        let K := fun t : ℝ => Real.sqrt (rε (t, p.2) / rε p) *
          (partialV D rε (t, p.2) / partialV D rε p)^2
        let Pe := bondiSecondCoefficient Λ D Ωε rε
        let Pb := bondiSecondCoefficient Λ DB Ω r
        let F := fun z => bondiSecondSource Λ D Ωε rε φε z -
          (1 - ε) * bondiSecondSource Λ DB Ω r φ z
        let source := fun z => F z - (1 - ε) * (Pe z - Pb z) * Θ z
        let I := ∫ t in p.1..b, K t * source (t, p.2)
        partialU D Ψ p = -Pe p * Ψ p + source p ∧
        Ψ p = K b * Ψ (b, p.2) - I ∧
        K b * |Ψ (b, p.2)| ≤ CD₂ * ε * W * x^(-10 : ℝ) ∧
        |I| ≤ CD₂ * ε * (x^(-2 - η) + W * x^(-10 : ℝ))) →
      ∀ p ∈ S,
        |Ψ p| ≤ C * ε * (|p.1|^(-2 - η) + |b0Vchart n p.2| * |p.1|^(-10 : ℝ))

end CriticalCollapse.Skel
