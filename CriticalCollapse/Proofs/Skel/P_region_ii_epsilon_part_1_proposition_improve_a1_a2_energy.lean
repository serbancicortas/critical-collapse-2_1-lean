module

public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.EpsChainB.Bootstrap
public import CriticalCollapse.Proofs.RiEps.DifferenceFields

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 Elem Geom NCData EpsChainB RiEps

set_option autoImplicit false

/-- Proposition 6.4's two scalar difference energy improvements on a first-strip bootstrap domain. -/
def P_region_ii_epsilon_part_1_proposition_improve_a1_a2_energy : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, ∀ η ∈ Ioc (0 : ℝ) η₀,
    let d₁ := 2 - (8 * (n : ℝ) - 1) / (2 * (n : ℝ)^2) - 2 * η
    let d₂ := (5 * (n : ℝ) - 1) / (4 * (n : ℝ)^2) - 2 * η
    2 - α < d₁ →
    let θ := η / (40 * (n : ℝ))
    let β₁ := α + c^2 - 1 - 4 * θ
    let β₂ := (5 * (n : ℝ) - 1) / (4 * (n : ℝ)^2) - 4 * θ
    ∀ A > 0,
    ∃ M₁ > 0, ∃ M₂ > 0,
    ∀ M₃ M₄ : ℝ, 0 ≤ M₃ → 0 ≤ M₄ →
    ∃ U > 0, ∃ e > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let cε := cEps c ε
      let I := regionIEps uIn (uEps ε) c Λ ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let T := firstStripV n c Λ uIn ε
      let P₀ := b0P n uIn V₀
      let γ := Model2.renormLapse P₀ Ωb rb
      ∀ (D : Set (ℝ × ℝ)) (Ωε rε φε : ℝ × ℝ → ℝ),
        I ∪ S ⊆ D → IsDoubleNullSolution 2 Λ D Ωε rε φε →
        IsDoubleNullSolution 3 Λ S Ωε rε φε →
        HasCenterData I (phiCenterLog cε) Ωε rε φε →
        (∀ v, (uEps ε, v) ∈ I →
          rε (uEps ε, v) = rb (toUV n (uEps ε, v)) ∧
          φε (uEps ε, v) = (1 - ε) * φb (toUV n (uEps ε, v))) →
      let δφ := scalarDifference (φb ∘ toUV n) φε ε
      let δr := radiusDifference (rb ∘ toUV n) rε
      (∀ u ∈ Icc uIn (uEps ε),
        let p := (u, vCurveEps c Λ ε u)
        let s := |u|
        let X := |u / p.2|
        let δ₁ := 1 + α / (2 * c^2) - α
        |partialU I δφ p| ≤ A * ε * s^(δ₁ - 4 * θ) ∧
        |partialV I δφ p| ≤ A * ε * (s * X^(c^2 + θ) + s^(δ₁ - 4 * θ)) ∧
        |partialU I δr p| ≤ A * ε * (rb (toUV n p)) * s) →
      let toPhysical := fun p : ℝ × ℝ => (p.1, b0vOfV n p.2)
      let R := rε ∘ toPhysical
      let Φ := φε ∘ toPhysical
      let γε := Model2.renormLapse D Ωε rε ∘ toPhysical
      let E₁ := differenceEnergyV n c Λ uIn ε Φ φb
      let E₂ := differenceEnergyU n c Λ uIn ε Φ φb
      ∀ T' : Set (ℝ × ℝ),
        IsBPast T T' →
        (∀ u ∈ Icc uIn (uEps ε), toUV n (u, vCurveEps c Λ ε u) ∈ T') →
        (∀ p ∈ T',
          let U := |p.1|
          let ℓ := 1 + Real.log (1 / U)
          E₁ p ≤ M₁ * ε^2 * U^β₁ ∧
          E₂ p ≤ M₂ * ε^2 * U^β₂ ∧
          |Real.log (γε p / γ p)| ≤ M₃ * ε * ℓ ∧
          |Real.log (vEpsFactor n ε p.2 * partialV T R p) -
            Real.log (partialV P₀ rb p)| ≤ M₄ * ε * ℓ) →
        ∀ p ∈ T',
          E₁ p ≤ (M₁ / 2) * ε^2 * |p.1|^β₁ ∧
          E₂ p ≤ (M₂ / 2) * ε^2 * |p.1|^β₂ ∧
          E₁ p ≤ (M₁ / 2) * ε^2 * |p.1|^d₁ ∧
          E₂ p ≤ (M₂ / 2) * ε^2 * |p.1|^d₂

end CriticalCollapse.Skel
