module

public import CriticalCollapse.Proofs.EpsChainB.Bootstrap
public import CriticalCollapse.Proofs.O2Chain.ChartConversion
public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 Elem Geom NCData O2Chain

set_option autoImplicit false

/-- The four printed difference estimates on the full first strip. -/
def P_region_ii_epsilon_part_1_proposition_difference_bootstrap_closure : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc 0 η₀,
    let θ := η / (40 * (n : ℝ))
    ∀ C₀ > 0, ∀ Cb₁ > 0, ∀ Cb₂ > 0, ∀ C₃ > 0, ∀ C₄ > 0,
    let M₁ := 8 * Cb₁
    let M₂ := 4 * Cb₂
    let M₃ := 2 * C₀
    let M₄ := 2 * C₀
    ∃ C > 0, ∃ U > 0, ∃ E > 0, E ≤ 1 / (200 * (n : ℝ)^2) ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo 0 (min E (eps1 uIn)),
      let cε := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let T := EpsChainB.firstStripV n c Λ uIn ε
      let DB := b0D uIn
      let r := rb ∘ toUV n
      ∀ (D : Set (ℝ × ℝ)) (Ωε rε φε : ℝ × ℝ → ℝ),
        S ⊆ D → IsDoubleNullSolution 2 Λ D Ωε rε φε →
      let γε := Model2.renormLapse D Ωε rε
      let γ := Model2.renormLapse DB (paperLapse n Ωb) r
      let dvε := chartVPartial (RrChainC.firstStripIndex c ε) (cε^2) D rε
      let dv := chartVPartial n (c^2) DB r
      let inv := fun p : ℝ × ℝ => (p.1, b0vOfV n p.2)
      let R := rε ∘ inv
      let Φ := φε ∘ inv
      let E₁ := EpsChainB.differenceEnergyV n c Λ uIn ε Φ φb ∘ toUV n
      let E₂ := EpsChainB.differenceEnergyU n c Λ uIn ε Φ φb ∘ toUV n
      let β₁ := α + c^2 - 1 - 4 * θ
      let β₂ := (5 * (n : ℝ) - 1) / (4 * (n : ℝ)^2) - 4 * θ
      let d₁ := 2 - (8 * (n : ℝ) - 1) / (2 * (n : ℝ)^2) - 2 * η
      let d₂ := (5 * (n : ℝ) - 1) / (4 * (n : ℝ)^2) - 2 * η
      let ℓ := fun u : ℝ => 1 + Real.log (1 / |u|)
      let bootstrap := fun p : ℝ × ℝ =>
        E₁ p ≤ M₁ * ε^2 * |p.1|^β₁ ∧ E₂ p ≤ M₂ * ε^2 * |p.1|^β₂ ∧
        |Real.log (γε p / γ p)| ≤ M₃ * ε * ℓ p.1 ∧
        |Real.log (dvε p) - Real.log (dv p)| ≤ M₄ * ε * ℓ p.1
      (∀ p ∈ S, bootstrap p) →
      (∀ S' : Set (ℝ × ℝ), IsBPast S S' →
        (∀ u ∈ Icc uIn (uEps ε), (u, vCurve cε Λ u) ∈ S') →
        (∀ p ∈ S', bootstrap p) →
        ∀ p ∈ S',
          E₁ p ≤ (M₁ / 2) * ε^2 * |p.1|^d₁ ∧
          E₂ p ≤ (M₂ / 2) * ε^2 * |p.1|^d₂) →
      (∀ p ∈ S,
        |(γε p)⁻¹ - (γ p)⁻¹| ≤ C₃ * ε * (|p.2 / p.1|^(c^2 - η) + |p.1|^(2 - η))) →
      (∀ p ∈ S, |differenceV T n ε R rb (toUV n p)| ≤
        C₄ * ε * (|b0Vchart n p.2|^(2 * (n : ℝ) - 1 - η) + |p.1|^(c^2 + 2 - η))) →
      ∀ p ∈ S,
        E₁ p ≤ C * ε^2 * |p.1|^d₁ ∧
        E₂ p ≤ C * ε^2 * |p.1|^d₂ ∧
        |(γε p)⁻¹ - (γ p)⁻¹| ≤ C * ε * (|p.2 / p.1|^(c^2 - η) + |p.1|^(2 - η)) ∧
        |differenceV T n ε R rb (toUV n p)| ≤ C * ε *
          (|b0Vchart n p.2|^(2 * (n : ℝ) - 1 - η) + |p.1|^(c^2 + 2 - η))

end CriticalCollapse.Skel
