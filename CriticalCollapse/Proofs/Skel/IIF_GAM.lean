module

public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.O2Chain.ChartConversion
public import CriticalCollapse.Proofs.EpsChainB.Bootstrap

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 Elem Geom NCData O2Chain Rrx294

set_option autoImplicit false

/-- Corollary IIH in the two outgoing power charts at the same physical point. -/
def IIF_GAM : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ (Λ : ℝ), Λ < 0 →
    ∀ η ∈ Ioc 0 η₀,
    let θ := η / (40 * (n : ℝ))
    ∀ B > 0,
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
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      ∀ (D : Set (ℝ × ℝ)) (Ωε rε φε : ℝ × ℝ → ℝ),
        S ⊆ D → IsDoubleNullSolution 2 Λ D Ωε rε φε →
      let γ := Model2.renormLapse DB Ω r
      let γε := Model2.renormLapse D Ωε rε
      let V := fun p : ℝ × ℝ => |b0Vchart n p.2|
      let dv := chartVPartial (n : ℝ) (c^2) DB
      let dvε := chartVPartial (RrChainC.firstStripIndex c ε) (cε^2) D
      let ℓ := fun x : ℝ => 1 + Real.log (1 / x)
      let X := fun x : ℝ => x^(c^2 + 2)
      let Y := fun p => (V p)^(2 * (n : ℝ) - 1)
      let inv := fun z : ℝ × ℝ => (z.1, b0vOfV n z.2)
      let Φ := φε ∘ inv
      let scaled := fun z => (1 - ε) * φb z
      let P := differenceV T n ε Φ scaled
      let δm := fun p => Real.log (dvε rε p) - Real.log (dv r p)
      (∀ p ∈ S,
        let x := |p.1|
        0 < dv r p ∧ 0 < dvε rε p ∧
        (X x + Y p) / B ≤ dv r p ∧
        γ p * dv r p ≤ B * x^(c^2) ∧
        x / 3 ≤ r p ∧ r p ≤ x ∧
        |dv φ p| ≤ B * ((V p)^((n : ℝ) - 1) * x^(-(1/2 : ℝ)) + x^(c^2 + 1)) ∧
        |Real.log (γε p / γ p)| ≤ B * ε * ℓ x ∧
        |δm p| ≤ B * ε * ℓ x) →
      (∀ z ∈ T,
        |rε (inv z) - rb z| ≤ B * θ⁻¹ * ε * |z.1|^(c^2 + 2 - θ) ∧
        |P z| ≤ B * θ⁻¹^2 * ε *
          (|z.1|^(c^2 + 1 - 2 * θ) + ℓ |z.2| * |z.2|^((n : ℝ) - 1) * |z.1|^(-(1/2 : ℝ)))) →
      ∀ z ∈ T,
        let p := inv z
        let x := |z.1|
        let W := γ p * r p / dv r p
        let a := γε p / γ p - 1
        let κ := (1 + a) * (1 + (rε p - rb z) / rb z) * Real.exp (-δm p) - 1
        let Δγ := differenceV T n ε (γε ∘ inv) (γ ∘ inv) z
        Δγ = W * (((1 + κ) * (1 - ε)^2 - 1) * (dv φ p)^2 +
          (1 + κ) * (2 * (1 - ε) * P z * dv φ p + (P z)^2)) ∧
        |Δγ| ≤ C * ε * (x^(c^2 - 1 - η) + |z.2|^(2 * (n : ℝ) - 2 - η) * x^(-c^2 - 4))

end CriticalCollapse.Skel
